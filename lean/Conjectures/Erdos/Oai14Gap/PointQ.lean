import Conjectures.Erdos.Oai14Gap.ParamsQ

/-
SPDX-License-Identifier: Apache-2.0
Degree-12 coordinate point PointQ over x = N / D (coprime N > D > 0),
its Galois orbit, complex moduli, scaled integral rows, finite place
height correction (1/12) log (D / gcd(2, D)), and wedge stability bound.
-/

namespace Oai14Gap
open Real Filter Topology NumberField IntermediateField
open BealWork.Triples BealWork.Cover BealWork.Weighted Oai14Neighbors
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators ComplexConjugate IntermediateField
noncomputable section

section CoordSection
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {s i z w : K} {N D : ℕ}

structure PointQ (i : K) (N D : ℕ) (z : K) : Prop where
  imag_sq : i ^ 2 = -1
  d_pos : 0 < D
  lt : D < N
  coprime : Nat.Coprime N D
  eqn : (D : K) * z ^ 12 - 2 * i * (N : K) * z ^ 6 - (D : K) = 0

lemma PointQ.d_ne (h : PointQ i N D z) : (D : K) ≠ 0 := by
  exact_mod_cast (show D ≠ 0 by have := h.d_pos; omega)

lemma PointQ.n_ne (h : PointQ i N D z) : (N : K) ≠ 0 := by
  exact_mod_cast (show N ≠ 0 by have := h.d_pos; have := h.lt; omega)

lemma PointQ.map (h : PointQ i N D z) (σ : K →+* L) : PointQ (σ i) N D (σ z) := by
  refine ⟨by simpa using congrArg σ h.imag_sq, h.d_pos, h.lt, h.coprime, ?_⟩
  simpa [map_ofNat] using congrArg σ h.eqn

lemma PointQ.ne (h : PointQ i N D z) : z ≠ 0 := by
  intro he
  have hq := h.eqn
  simp [he] at hq
  exact h.d_pos.ne' hq

lemma PointQ.twelfth_ne (h : PointQ i N D z) : z ^ 12 ≠ 1 := by
  intro he
  have hq := h.eqn
  rw [he, mul_one, sub_right_comm, sub_self, zero_sub, neg_eq_zero] at hq
  have hi := imag_ne_zero h.imag_sq
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hi) h.n_ne)
    (pow_ne_zero 6 h.ne)) hq

lemma PointQ.add_one_ne (h : PointQ i N D z) : z + 1 ≠ 0 := by
  intro he
  apply h.twelfth_ne
  rw [show z = -1 by linear_combination he]
  norm_num

lemma PointQ.sub_one_ne (h : PointQ i N D z) : z - 1 ≠ 0 := by
  intro he
  apply h.twelfth_ne
  rw [sub_eq_zero.mp he, one_pow]

lemma PointQ.equation (h : PointQ i N D z) : z ^ 6 - (z ^ 6)⁻¹ = 2 * i * ((N : K) / (D : K)) := by
  apply mul_left_cancel₀ (mul_ne_zero h.d_ne (pow_ne_zero 6 h.ne))
  have hd := h.d_ne
  have hz6 := pow_ne_zero 6 h.ne
  have h1 : (D : K) * z ^ 6 * (z ^ 6 - (z ^ 6)⁻¹) = (D : K) * z ^ 12 - (D : K) := by
    rw [mul_sub, mul_assoc (D : K) (z ^ 6) (z ^ 6)⁻¹, mul_inv_cancel₀ hz6, mul_one]
    ring
  have h2 : (D : K) * z ^ 6 * (2 * i * ((N : K) / (D : K))) = 2 * i * (N : K) * z ^ 6 := by
    field_simp
  rw [h1, h2]
  linear_combination h.eqn

lemma PointQ.of_eqn (hi : i ^ 2 = -1) (hD : 0 < D) (hlt : D < N) (hcop : Nat.Coprime N D)
    (hz : z ≠ 0) (he : z ^ 6 - (z ^ 6)⁻¹ = 2 * i * ((N : K) / (D : K))) :
    PointQ i N D z := by
  refine ⟨hi, hD, hlt, hcop, ?_⟩
  have hd : (D : K) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hz6 : z ^ 6 ≠ 0 := pow_ne_zero 6 hz
  have hx := congrArg (fun y => (D : K) * z ^ 6 * y) he
  have h1 : (D : K) * z ^ 6 * (z ^ 6 - (z ^ 6)⁻¹) = (D : K) * z ^ 12 - (D : K) := by
    rw [mul_sub, mul_assoc (D : K) (z ^ 6) (z ^ 6)⁻¹, mul_inv_cancel₀ hz6, mul_one]
    ring
  have h2 : (D : K) * z ^ 6 * (2 * i * ((N : K) / (D : K))) = 2 * i * (N : K) * z ^ 6 := by
    field_simp
  linear_combination hx - h1 + h2

lemma PointQ.invert (h : PointQ i N D z) : PointQ (-i) N D z⁻¹ := by
  refine .of_eqn (by simpa using h.imag_sq) h.d_pos h.lt h.coprime (inv_ne_zero h.ne) ?_
  rw [inv_pow, inv_inv]
  linear_combination -h.equation

lemma PointQ.other (h : PointQ i N D z) (a : Axis s i) : PointQ i N D (phase s i / z) := by
  refine .of_eqn h.imag_sq h.d_pos h.lt h.coprime (div_ne_zero a.phase_ne h.ne) ?_
  rw [div_pow, a.phase_six, neg_div, one_div, inv_neg, inv_inv]
  linear_combination h.equation

lemma PointQ.either (h : PointQ i N D z) (g : PointQ i N D w) :
    w ^ 6 = z ^ 6 ∨ w ^ 6 = -1 / z ^ 6 := by
  have h1 : (D : K) * ((w ^ 6 - z ^ 6) * (w ^ 6 * z ^ 6 + 1)) = 0 := by
    linear_combination z ^ 6 * g.eqn - w ^ 6 * h.eqn
  have h2 := (mul_eq_zero.mp h1).resolve_left h.d_ne
  rcases mul_eq_zero.mp h2 with hh | hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · right
    apply (eq_div_iff (pow_ne_zero 6 h.ne)).mpr
    linear_combination hh

theorem PointQ.orbit (h : PointQ i N D z) (a : Axis s i) (g : PointQ i N D w) :
    (∃ k : ℕ, k < 6 ∧ w = phase s i ^ (2 * k) * z) ∨
    (∃ k : ℕ, k < 6 ∧ w = phase s i ^ (2 * k + 1) * z⁻¹) := by
  rcases h.either g with e | e
  · exact Or.inl (orbit_of_six a h.ne e)
  · right
    have he : w ^ 6 = (phase s i / z) ^ 6 := by rw [div_pow, a.phase_six, e]
    obtain ⟨k, hk, hp⟩ := orbit_of_six a (h.other a).ne he
    exact ⟨k, hk, by rw [hp, pow_succ, div_eq_mul_inv, mul_assoc]⟩

lemma PointQ.chart_eq (h : PointQ i N D z) (s : K) :
    chart s i z = (s + cayley i z) / 2 := by
  have h1 := h.add_one_ne
  unfold chart phase cayley
  field_simp
  ring

lemma PointQ.cayley_inj (h : PointQ i N D z) (g : PointQ i N D w)
    (he : cayley i z = cayley i w) : z = w := by
  have hi := imag_ne_zero h.imag_sq
  have hl := (div_eq_div_iff h.add_one_ne g.add_one_ne).mp he
  apply mul_left_cancel₀ (show 2 * i ≠ 0 from mul_ne_zero (by norm_num) hi)
  linear_combination hl

lemma PointQ.cayley_mem (h : PointQ i N D z) (a : Axis s i) {F : IntermediateField ℚ K}
    (hs : s ∈ F) (hc : cayley i z ∈ F) (g : PointQ i N D w) :
    cayley i w ∈ F := by
  rcases h.orbit a g with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
  · exact a.rotate_mem hs hc h.twelfth_ne _
  · apply a.rotate_mem hs _ h.invert.twelfth_ne
    rw [cayley_inv i h.ne]
    exact F.neg_mem hc

lemma PointQ.conjugate (h : PointQ i N D z) (σ : K →+* L) {j : L} (hj : j ^ 2 = -1) :
    ∃ y : L, PointQ j N D y ∧ σ (cayley i z) = cayley j y := by
  have g := h.map σ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans g.imag_sq.symm) with he | he
  · subst j; exact ⟨_, g, cayley_map σ i z⟩
  · subst j
    refine ⟨_, g.invert, ?_⟩
    rw [cayley_map, cayley_neg, cayley_inv _ g.ne, neg_neg]

lemma PointQ.turn (h : PointQ i N D z) (a : Axis s i) (k : Fin 6) :
    PointQ i N D (BealWork.Cover.turn s i k * z) := by
  refine ⟨h.imag_sq, h.d_pos, h.lt, h.coprime, ?_⟩
  rw [show 12 = 6 * 2 from rfl, pow_mul, mul_pow, a.turn_pow, one_mul, ← pow_mul]
  exact h.eqn

lemma PointQ.branch_sep (h : PointQ i N D z) (a : Axis s i) :
    (phase s i / z) ^ 6 ≠ z ^ 6 := by
  rw [div_pow, a.phase_six]
  intro e
  have h0 : z ^ 6 ≠ 0 := pow_ne_zero _ h.ne
  have he : -(z ^ 6)⁻¹ = z ^ 6 := by simpa [div_eq_mul_inv] using e
  have ht : z ^ 6 = i * ((N : K) / (D : K)) := by linear_combination h.equation / 2 - he / 2
  have hm := (div_eq_iff h0).mp e
  rw [ht, ← sq, mul_pow, h.imag_sq] at hm
  have hx : ((N : K) / (D : K)) ^ 2 = 1 := by linear_combination hm
  have hd := h.d_ne
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hd)] at hx
  have hnd : N ^ 2 = D ^ 2 := by exact_mod_cast hx
  have hlt := h.lt
  nlinarith

lemma PointQ.enumerated (h : PointQ i N D z) (a : Axis s i) (j : Index) :
    PointQ i N D (rootAt s i z j) := by
  unfold rootAt
  apply PointQ.turn _ a
  split
  · exact h.other a
  · exact h

lemma PointQ.rootAt_inj (h : PointQ i N D z) (a : Axis s i) :
    Function.Injective (rootAt s i z) := by
  have he (k : Fin 6) (t : K) : (BealWork.Cover.turn s i k * t) ^ 6 = t ^ 6 := by
    rw [mul_pow, a.turn_pow, one_mul]
  rintro ⟨b, k⟩ ⟨d, l⟩ eq
  cases b <;> cases d <;> simp only [rootAt, Bool.false_eq_true, ite_false, ite_true] at eq
  · rw [a.turn_inj (mul_right_cancel₀ h.ne eq)]
  · have ht := congrArg (fun x : K => x ^ 6) eq
    rw [he, he] at ht
    exact (h.branch_sep a ht.symm).elim
  · have ht := congrArg (fun x : K => x ^ 6) eq
    rw [he, he] at ht
    exact (h.branch_sep a ht).elim
  · rw [a.turn_inj (mul_right_cancel₀ (h.other a).ne eq)]

lemma PointQ.onto (h : PointQ i N D z) (a : Axis s i) {w : K} (hw : PointQ i N D w) :
    ∃ j : Index, rootAt s i z j = w := by
  rcases h.orbit a hw with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
  · exact ⟨⟨false, ⟨k, hk⟩⟩, by simp only [rootAt, BealWork.Cover.turn, Bool.false_eq_true, ite_false, pow_mul, he]⟩
  · refine ⟨⟨true, ⟨k, hk⟩⟩, ?_⟩
    simp only [rootAt, BealWork.Cover.turn, ite_true, pow_mul, he, pow_succ, div_eq_mul_inv, mul_assoc]

def PointQ.equiv (h : PointQ i N D z) (a : Axis s i) : Index ≃ {w : K // PointQ i N D w} :=
  Equiv.ofBijective (fun j => ⟨rootAt s i z j, h.enumerated a j⟩)
    ⟨fun _ _ he => h.rootAt_inj a (congrArg Subtype.val he), by
      rintro ⟨w, hw⟩
      obtain ⟨j, hj⟩ := h.onto a hw
      exact ⟨j, Subtype.ext hj⟩⟩

theorem PointQ.card (h : PointQ i N D z) (a : Axis s i) :
    Nat.card {w : K // PointQ i N D w} = 12 := by
  rw [← Nat.card_congr (h.equiv a), Nat.card_eq_fintype_card]
  decide

lemma pointQ_exists [IsAlgClosed K] (i : K) (hi : i ^ 2 = -1)
    (hD : 0 < D) (hlt : D < N) (hcop : Nat.Coprime N D) :
    ∃ z : K, PointQ i N D z := by
  let x : K := (N : K) / (D : K)
  have hd : (D : K) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 - x ^ 2) (by decide : 0 < 2)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (i * x + r) (by decide : 0 < 6)
  refine ⟨z, hi, hD, hlt, hcop, ?_⟩
  have h1 : z ^ 12 - 2 * i * x * z ^ 6 - 1 = 0 := by
    rw [show 12 = 6 * 2 from rfl, pow_mul, hz]
    linear_combination hr - x ^ 2 * hi
  have h2 := congrArg (fun t => (D : K) * t) h1
  dsimp only [x] at h2
  field_simp at h2
  linear_combination h2

omit [CharZero K] in
lemma PointQ.mul_D_int (h : PointQ i N D z) : IsIntegral ℤ ((D : K) * z) := by
  have he : ((D : K) * z ^ 6 - i * (N : K)) ^ 2 = (D : K) ^ 2 - (N : K) ^ 2 := by
    linear_combination (D : K) * h.eqn + (N : K) ^ 2 * h.imag_sq
  have hDi : IsIntegral ℤ (D : K) := isIntegral_natCast _
  have hNi : IsIntegral ℤ (N : K) := isIntegral_natCast _
  have hx : IsIntegral ℤ ((D : K) * z ^ 6 - i * (N : K)) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [he]
    exact (hDi.pow 2).sub (hNi.pow 2)
  have hDz6 : IsIntegral ℤ ((D : K) * z ^ 6) :=
    sub_add_cancel ((D : K) * z ^ 6) (i * (N : K)) ▸ hx.add ((int_imag h.imag_sq).mul hNi)
  apply IsIntegral.of_pow (by decide : 0 < 6)
  rw [mul_pow, show (D : K) ^ 6 * z ^ 6 = (D : K) ^ 5 * ((D : K) * z ^ 6) by ring]
  exact (hDi.pow 5).mul hDz6

lemma PointQ.mul_D_inv_int (h : PointQ i N D z) : IsIntegral ℤ ((D : K) * z⁻¹) :=
  h.invert.mul_D_int

lemma PointQ.trace_eq (h : PointQ i N D z) : traceArg (cayley i z) = z + z⁻¹ := by
  have hp := h.add_one_ne
  have hz := h.ne
  have he : 1 + cayley i z ^ 2 = 4 * z / (z + 1) ^ 2 := by
    unfold cayley
    rw [div_pow, mul_pow, h.imag_sq]
    field_simp
    ring
  rw [traceArg, he]
  unfold cayley
  rw [div_pow, mul_pow, h.imag_sq]
  field_simp
  ring

lemma PointQ.rowX_eq (h : PointQ i N D z) (m : ℕ) :
    rowX (cayley i z) m = scalar z m * (z + 1) := by
  rw [rowX, h.trace_eq, tracePoly_value h.ne, tracePoly_value h.ne, scalar,
    pow_succ z, pow_succ z⁻¹]
  generalize z ^ m = x
  generalize z⁻¹ ^ m = y
  field_simp [h.ne]
  ring

lemma PointQ.rowY_eq (h : PointQ i N D z) (s : K) (m : ℕ) :
    rowY s (cayley i z) m = scalar z m * (phase s i * z + phase s (-i)) := by
  rw [rowY, h.rowX_eq, ← h.chart_eq, chart]
  field_simp [h.add_one_ne]

lemma PointQ.scaled_scalar_int (h : PointQ i N D z) (m : ℕ) :
    IsIntegral ℤ ((D : K) ^ (m + 1) * scalar z m) := by
  have h1 : (D : K) ^ (m + 1) * scalar z m =
      (D : K) * ((D : K) * z) ^ m + ((D : K) * z⁻¹) ^ (m + 1) := by
    unfold scalar
    rw [mul_pow, mul_pow]
    ring
  rw [h1]
  exact ((isIntegral_natCast D).mul (h.mul_D_int.pow m)).add (h.mul_D_inv_int.pow (m + 1))

lemma PointQ.scaled_rowX_int (h : PointQ i N D z) (m : ℕ) :
    IsIntegral ℤ ((D : K) ^ (m + 2) * rowX (cayley i z) m) := by
  rw [h.rowX_eq, show (D : K) ^ (m + 2) * (scalar z m * (z + 1)) =
      ((D : K) ^ (m + 1) * scalar z m) * ((D : K) * z + (D : K)) by ring]
  exact (h.scaled_scalar_int m).mul (h.mul_D_int.add (isIntegral_natCast D))

lemma PointQ.scaled_rowY_int (h : PointQ i N D z) (a : Axis s i) (m : ℕ) :
    IsIntegral ℤ ((D : K) ^ (m + 2) * rowY s (cayley i z) m) := by
  rw [h.rowY_eq, show (D : K) ^ (m + 2) * (scalar z m * (phase s i * z + phase s (-i))) =
      ((D : K) ^ (m + 1) * scalar z m) *
        (phase s i * ((D : K) * z) + (D : K) * phase s (-i)) by ring]
  exact (h.scaled_scalar_int m).mul
    ((a.phase_int.mul h.mul_D_int).add ((isIntegral_natCast D).mul a.phase_bar_int))

end CoordSection

section ComplexSection
variable {i z t : ℂ} {N D : ℕ}

lemma PointQ.six (h : PointQ i N D z) :
    let x : ℝ := (N : ℝ) / (D : ℝ)
    z ^ 6 = i * (major x : ℂ) ∨ z ^ 6 * (i * (major x : ℂ)) = -1 := by
  intro x
  have hDpos : (0 : ℝ) < D := by exact_mod_cast h.d_pos
  have hx : 1 < x := (one_lt_div hDpos).mpr (by exact_mod_cast h.lt)
  let v : ℝ := √(x ^ 2 - 1)
  have he : (v : ℂ) ^ 2 = (x : ℂ) ^ 2 - 1 := by
    have hv : v ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    exact_mod_cast hv
  have hxc : (x : ℂ) = (N : ℂ) / (D : ℂ) := by unfold x; push_cast; rfl
  have heqn1 : z ^ 12 - 2 * i * (x : ℂ) * z ^ 6 - 1 = 0 := by
    rw [hxc]
    have hd : (D : ℂ) ≠ 0 := h.d_ne
    apply mul_left_cancel₀ hd
    rw [mul_zero]
    field_simp
    linear_combination h.eqn
  have hf : (z ^ 6 - i * ((x : ℂ) + v)) * (z ^ 6 - i * ((x : ℂ) - v)) = 0 := by
    linear_combination heqn1 + ((x : ℂ) ^ 2 - (v : ℂ) ^ 2) * h.imag_sq + he
  have hm : (major x : ℂ) = (x : ℂ) + v := by unfold major; push_cast; rfl
  rw [hm]
  rcases mul_eq_zero.mp hf with a | a
  · exact Or.inl (sub_eq_zero.mp a)
  · right
    rw [sub_eq_zero.mp a]
    linear_combination ((x : ℂ) ^ 2 - (v : ℂ) ^ 2) * h.imag_sq + he

theorem PointQ.norm_or_inv (h : PointQ i N D z) :
    ‖z‖ = modulus ((N : ℝ) / (D : ℝ)) ∨ ‖z‖ = (modulus ((N : ℝ) / (D : ℝ)))⁻¹ := by
  let x : ℝ := (N : ℝ) / (D : ℝ)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast h.d_pos
  have hx : 0 < x := div_pos (by exact_mod_cast (show 0 < N by have := h.d_pos; have := h.lt; omega)) hDpos
  have hm := major_pos hx
  have hnrm : ‖i * (major x : ℂ)‖ = major x := by
    rw [norm_mul, imag_norm h.imag_sq, one_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
  have hp := modulus_pos x
  rcases h.six with he | he
  · left
    apply (pow_left_inj₀ (norm_nonneg z) hp.le (by decide : 6 ≠ 0)).mp
    rw [← norm_pow, he, hnrm, modulus_pow hx]
  · right
    apply (pow_left_inj₀ (norm_nonneg z) (inv_nonneg.mpr hp.le) (by decide : 6 ≠ 0)).mp
    rw [inv_pow, modulus_pow hx, ← norm_pow]
    have ht := congrArg norm he
    rw [norm_mul, hnrm, norm_neg, norm_one] at ht
    exact eq_inv_of_mul_eq_one_left ht

lemma PointQ.norm_ne (h : PointQ i N D z) : ‖z‖ ≠ 1 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast h.d_pos
  have hM := modulus_gt ((one_lt_div hDpos).mpr (by exact_mod_cast h.lt) : 1 < (N : ℝ) / (D : ℝ))
  rcases h.norm_or_inv with e | e
  · exact e ▸ hM.ne'
  · rw [e]
    exact (inv_lt_one_of_one_lt₀ hM).ne

lemma PointQ.conj_inv (h : PointQ i N D z) : PointQ i N D (conj z)⁻¹ := by
  have g := (h.map (starRingEnd ℂ)).invert
  rw [imag_conj h.imag_sq, neg_neg] at g
  exact g

lemma PointQ.cayley_conj (h : PointQ i N D z) : conj (cayley i z) = cayley i (conj z)⁻¹ := by
  rw [cayley_map, imag_conj h.imag_sq, cayley_neg, cayley_inv _ (by simpa using h.ne)]

theorem PointQ.nonreal (h : PointQ i N D z) : conj (cayley i z) ≠ cayley i z := by
  intro he
  rw [h.cayley_conj] at he
  have ht := congrArg norm (h.cayley_inj h.conj_inv he.symm)
  rw [norm_inv, Complex.norm_conj] at ht
  have hpos := norm_pos_iff.mpr h.ne
  have hs : ‖z‖ ^ 2 = 1 := by
    calc
      _ = ‖z‖ * ‖z‖⁻¹ := by rw [sq, ← ht]
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  exact h.norm_ne (by nlinarith)

lemma PointQ.split_log (h : PointQ i N D z) :
    log (‖z‖ ^ 2 + 1) / 2 = log ‖z‖ / 2 + splitHeight ((N : ℝ) / (D : ℝ)) := by
  let x : ℝ := (N : ℝ) / (D : ℝ)
  have hm := modulus_pos x
  have h1 : exp (-4 * rawHeight x) = (modulus x ^ 2)⁻¹ := by
    rw [show -4 * rawHeight x = -(↑(2 : ℕ) * (2 * rawHeight x)) by norm_num; ring,
      exp_neg, exp_nat_mul]
    rfl
  rw [splitHeight, h1]
  rcases h.norm_or_inv with he | he
  · rw [he, show modulus x ^ 2 + 1 = modulus x ^ 2 * (1 + (modulus x ^ 2)⁻¹) by
      rw [mul_add, mul_one, mul_inv_cancel₀ (by positivity)],
      log_mul (by positivity) (by positivity), log_pow, modulus_log]
    norm_num
    ring
  · rw [he, inv_pow, log_inv, modulus_log, add_comm _ (1 : ℝ)]
    ring

def scaleSqBase (x : ℝ) (m : ℕ) : ℝ := (modulus x ^ m) ^ 2 * (modulus x ^ 2 + 1)
def scaleSqQ (N D m : ℕ) : ℝ := ((D : ℝ) ^ (m + 2)) ^ 2 * scaleSqBase ((N : ℝ) / (D : ℝ)) m
def ratioSqBase (x : ℝ) (t : ℂ) (m : ℕ) : ℝ := rowEnergy t m / scaleSqBase x m

lemma scaleSqBase_pos (x : ℝ) (m : ℕ) : 0 < scaleSqBase x m := by
  have := modulus_pos x
  unfold scaleSqBase
  positivity

lemma scaleSqQ_pos {D : ℕ} (hD : 0 < D) (N m : ℕ) : 0 < scaleSqQ N D m := by
  have : (0 : ℝ) < D := by exact_mod_cast hD
  have := scaleSqBase_pos ((N : ℝ) / (D : ℝ)) m
  unfold scaleSqQ
  positivity

lemma PointQ.scalar_ne (h : PointQ i N D t) (m : ℕ) : scalar t m ≠ 0 := by
  intro e
  have he := eq_neg_of_add_eq_zero_left e
  have hv : ‖t‖ ^ m = (‖t‖⁻¹) ^ (m + 1) := by
    rw [← norm_pow, he, norm_neg, norm_pow, norm_inv]
  have hp := norm_pos_iff.mpr h.ne
  have hx : ‖t‖ ^ (m + (m + 1)) = 1 := by
    rw [pow_add, hv, inv_pow, inv_mul_cancel₀ (by positivity)]
  exact h.norm_ne ((pow_left_inj₀ hp.le zero_le_one (by omega : m + (m + 1) ≠ 0)).mp
    (hx.trans (one_pow _).symm))

lemma PointQ.rowEnergy_pos (h : PointQ i N D t) (m : ℕ) : 0 < rowEnergy t m := by
  have := norm_pos_iff.mpr (h.scalar_ne m)
  unfold rowEnergy
  positivity

lemma ratioSqBase_major {x : ℝ} (ht : ‖t‖ = modulus x) (m : ℕ) :
    ratioSqBase x t m = ‖1 + t⁻¹ * (t⁻¹ ^ 2) ^ m‖ ^ 2 := by
  have hp := modulus_pos x
  have hn : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ hp)
  rw [ratioSqBase, rowEnergy, scalar_factor hn, norm_mul, norm_pow, ht, scaleSqBase]
  field_simp

lemma ratioSqBase_tendsto_major {x : ℝ} (ht : ‖t‖ = modulus x) (hx : 1 < x) :
    Tendsto (ratioSqBase x t) atTop (𝓝 1) := by
  have hp : 1 < modulus x := modulus_gt hx
  have hm : ‖t⁻¹ ^ 2‖ < 1 := by
    rw [norm_pow, norm_inv, ht]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) (by decide)
  have hc := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm
  have hl := ((tendsto_const_nhds (x := (1 : ℂ))).add (hc.const_mul t⁻¹)).norm.pow 2
  simp only [mul_zero, add_zero, norm_one, one_pow] at hl
  simpa only [funext (ratioSqBase_major ht)] using hl

theorem PointQ.ratioSqBase_tendsto (h : PointQ i N D t) :
    Tendsto (ratioSqBase ((N : ℝ) / (D : ℝ)) t) atTop (𝓝 1) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast h.d_pos
  have hx : 1 < (N : ℝ) / (D : ℝ) := (one_lt_div hDpos).mpr (by exact_mod_cast h.lt)
  rcases h.norm_or_inv with he | he
  · exact ratioSqBase_tendsto_major he hx
  · have he' : ‖t⁻¹‖ = modulus ((N : ℝ) / (D : ℝ)) := by rw [norm_inv, he, inv_inv]
    have hi := ratioSqBase_tendsto_major he' hx
    exact hi.congr fun m => by rw [ratioSqBase, ratioSqBase, energy_inv h.ne]

theorem PointQ.log_balanced_Q (h : PointQ i N D t) :
    Tendsto (fun m => log (((D : ℝ) ^ (m + 2)) ^ 2 * rowEnergy t m) / 2 - log (scaleSqQ N D m) / 2)
      atTop (𝓝 0) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast h.d_pos
  have hl := (h.ratioSqBase_tendsto.log (by norm_num)).div_const 2
  simp only [log_one, zero_div] at hl
  refine hl.congr fun m => ?_
  have hDm : 0 < ((D : ℝ) ^ (m + 2)) ^ 2 := by positivity
  rw [ratioSqBase, scaleSqQ, log_mul hDm.ne' (h.rowEnergy_pos m).ne',
    log_mul hDm.ne' (scaleSqBase_pos _ _).ne',
    log_div (h.rowEnergy_pos m).ne' (scaleSqBase_pos _ _).ne']
  ring

lemma scaleQ_inv_zero {N D : ℕ} (hD : 0 < D) (hlt : D < N) :
    Tendsto (fun m => (scaleSqQ N D m)⁻¹) atTop (𝓝 0) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hDge : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hx : 1 < (N : ℝ) / (D : ℝ) := (one_lt_div hDpos).mpr (by exact_mod_cast hlt)
  have hp : 1 < modulus ((N : ℝ) / (D : ℝ)) := modulus_gt hx
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (modulus ((N : ℝ) / (D : ℝ)))⁻¹)
    (inv_lt_one_of_one_lt₀ hp)
  have hbase : Tendsto (fun m => (scaleSqBase ((N : ℝ) / (D : ℝ)) m)⁻¹) atTop (𝓝 0) := by
    simpa only [scaleSqBase, mul_inv, ← inv_pow, zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (h0.pow 2).mul_const ((modulus ((N : ℝ) / (D : ℝ)) ^ 2 + 1)⁻¹)
  refine squeeze_zero (fun m => (inv_pos.mpr (scaleSqQ_pos hD N m)).le) ?_ hbase
  intro m
  unfold scaleSqQ
  have hDm : (1 : ℝ) ≤ ((D : ℝ) ^ (m + 2)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) ^ (m + 2) := one_le_pow₀ hDge
    nlinarith
  have hsb := scaleSqBase_pos ((N : ℝ) / (D : ℝ)) m
  rw [inv_le_inv₀ (mul_pos (by positivity) hsb) hsb]
  nlinarith

end ComplexSection

section GaloisSection
variable {s i z w : Ω} {N D : ℕ}

theorem pointQ_galois (a : Axis s i) (h : PointQ i N D z) : IsGalois ℚ (pointField s i z) := by
  have hn : Normal ℚ (pointField s i z) := by
    refine normal_iff_forall_map_le.mpr fun σ => map_le_iff_le_comap.mpr ?_
    apply adjoin_le_iff.mpr
    intro x hx
    change σ x ∈ pointField s i z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rcases sqrt_cases a σ with e | e <;> rw [e]
      · exact sqrt_mem _ _ _
      · exact (pointField _ i z).neg_mem (sqrt_mem _ _ _)
    · obtain ⟨y, hy, eq⟩ := h.conjugate σ.toRingHom a.imag_sq
      rw [show σ (cayley i z) = cayley i y from eq]
      exact h.cayley_mem a (sqrt_mem _ _ _) (coord_mem _ _ _) hy
  exact IsGalois.mk

lemma coordQ_image {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (s : Ω) (h : PointQ i N D z) (σ : pointField s i z →+* L) {j : L} (hj : j ^ 2 = -1) :
    ∃ y : L, PointQ j N D y ∧ σ ⟨cayley i z, coord_mem s i z⟩ = cayley j y := by
  obtain ⟨τ, ht⟩ := extend_embedding _ σ
  rw [← ht]
  exact h.conjugate τ hj

theorem pointQ_totally_complex (s : Ω) (h : PointQ i N D z) :
    IsTotallyComplex (pointField s i z) := by
  constructor
  intro v
  rw [InfinitePlace.isComplex_iff, ComplexEmbedding.isReal_iff]
  intro hr
  obtain ⟨w, hw, he⟩ := coordQ_image s h v.embedding Complex.I_sq
  apply hw.nonreal
  rw [← he]
  exact DFunLike.congr_fun hr _

lemma relativeQ_galois (a : Axis s i) (h : PointQ i N D z) :
    IsGalois (subBase s i z) (pointField s i z) := by
  have := pointQ_galois a h
  exact IsGalois.tower_top_of_isGalois ℚ _ _

lemma degreeQ_even (a : Axis s i) (h : PointQ i N D z) : Even (degree s i z) := by
  let E := pointField s i z
  let F := subBase s i z
  have := relativeQ_galois a h
  have := subBase_real a z
  have := pointQ_totally_complex s h
  let w : InfinitePlace E := Classical.arbitrary _
  have hu : ¬ InfinitePlace.IsUnramified F w := InfinitePlace.not_isUnramified_iff.mpr
    ⟨IsTotallyComplex.isComplex _, IsTotallyReal.isReal _⟩
  exact InfinitePlace.even_finrank_of_not_isUnramified hu

lemma degreeQ_ge_two (a : Axis s i) (h : PointQ i N D z) : 2 ≤ degree s i z := by
  obtain ⟨k, hk⟩ := degreeQ_even a h
  have := degree_pos s i z
  omega

lemma fieldQ_independent (a : Axis s i) (h : PointQ i N D z) (g : PointQ i N D w) :
    pointField s i z = pointField s i w := by
  have hle : ∀ v t, PointQ i N D v → PointQ i N D t → pointField s i v ≤ pointField s i t := by
    intro v t hv ht
    apply adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact sqrt_mem _ _ _
    · exact ht.cayley_mem a (sqrt_mem _ _ _) (coord_mem _ _ _) hv
  exact le_antisymm (hle _ _ h g) (hle _ _ g h)

abbrev DirectionsQ (s i z : Ω) (N D : ℕ) :=
  {r : pointField s i z // ∃ w : Ω, PointQ i N D w ∧ r.val = cayley i w}

def directionsQEquiv (a : Axis s i) (h : PointQ i N D z) :
    {w : Ω // PointQ i N D w} ≃ DirectionsQ s i z N D :=
  Equiv.ofBijective
    (fun w => ⟨⟨cayley i w.val, h.cayley_mem a (sqrt_mem _ _ _) (coord_mem _ _ _) w.2⟩,
      w.val, w.2, rfl⟩) <| by
    constructor
    · intro u v he
      exact Subtype.ext (u.2.cayley_inj v.2 (congrArg (fun x : DirectionsQ s i z N D => x.1.val) he))
    · rintro ⟨x, w, hw, he⟩
      exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext he.symm)⟩

lemma directionsQ_card (a : Axis s i) (h : PointQ i N D z) :
    Nat.card (DirectionsQ s i z N D) = 12 := by
  rw [← Nat.card_congr (directionsQEquiv a h), h.card a]

lemma directionQ_mapped (g : GroupE s i z) (x : DirectionsQ s i z N D) :
    ∃ w : Ω, PointQ i N D w ∧ (g x.val).val = cayley i w := by
  obtain ⟨w, hw, he⟩ := x.2
  let σ := ((pointField s i z).val.toRingHom).comp g.toRingEquiv.toRingHom
  obtain ⟨τ, hτ⟩ := extend_embedding (pointField s i z) σ
  change ∃ y : Ω, PointQ i N D y ∧ σ x.val = cayley i y
  rw [← hτ, he]
  exact hw.conjugate τ hw.imag_sq

def actQ (g : GroupE s i z) (x : DirectionsQ s i z N D) : DirectionsQ s i z N D :=
  ⟨g x.val, directionQ_mapped g x⟩

theorem embeddingQ_inj (a : Axis s i) (h : PointQ i N D z) {x : pointField s i z}
    (g : PointQ i N D w) (he : x.val = cayley i w) :
    Function.Injective (fun τ : GroupE s i z => τ x) := by
  intro u v huv
  have hE : pointField s i z = adjoin ℚ {s, cayley i w} := fieldQ_independent a h g
  have hu : u.toAlgHom.restrictScalars ℚ = v.toAlgHom.restrictScalars ℚ := by
    apply algHom_ext_of_eq_adjoin ℚ hE
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with e | e
    · subst y
      exact (real_fixed u).trans (real_fixed v).symm
    · subst y
      have hx : ∀ h' : cayley i w ∈ pointField s i z,
          (⟨cayley i w, h'⟩ : pointField s i z) = x := fun _ => Subtype.ext he.symm
      rw [hx]
      exact huv
  apply AlgEquiv.ext
  intro y
  exact DFunLike.congr_fun hu y

theorem degreeQ_dvd_twelve (a : Axis s i) (h : PointQ i N D z) : degree s i z ∣ 12 := by
  have := relativeQ_galois a h
  have hx := directionsQ_card a h
  have : Finite (DirectionsQ s i z N D) := Nat.finite_of_card_ne_zero (by rw [hx]; decide)
  rw [degree, ← IsGalois.card_aut_eq_finrank, ← hx]
  apply card_dvd_of_free (actQ (s := s) (i := i) (z := z) (N := N) (D := D))
  · exact fun _ => rfl
  · exact fun _ _ _ => rfl
  · intro x g f he
    obtain ⟨w, hw, hw'⟩ := x.2
    apply embeddingQ_inj a h hw hw'
    exact congrArg (fun r : DirectionsQ s i z N D => r.val) he

theorem degreeQ_bounds (a : Axis s i) (h : PointQ i N D z) :
    2 ≤ degree s i z ∧ degree s i z ≤ 12 ∧ degree s i z ∣ 24 := by
  have hd := degreeQ_dvd_twelve a h
  exact ⟨degreeQ_ge_two a h, Nat.le_of_dvd (by norm_num) hd, hd.trans (by decide)⟩

theorem relativeQ_inj (a : Axis s i) (h : PointQ i N D z) :
    Function.Injective (fun τ : GroupE s i z => τ (coordEntry s i z)) :=
  embeddingQ_inj a h h rfl

lemma degreeQ_card (a : Axis s i) (h : PointQ i N D z) :
    Nat.card (GroupE s i z) = degree s i z := by
  have := relativeQ_galois a h
  exact IsGalois.card_aut_eq_finrank _ _

def ratioQ (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) : ℂ :=
  (coordQ_image s h (through σ τ) Complex.I_sq).choose

lemma ratioQ_point (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) :
    PointQ Complex.I N D (ratioQ h σ τ) :=
  (coordQ_image s h (through σ τ) Complex.I_sq).choose_spec.1

lemma ratioQ_eq (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) :
    σ (τ (coordEntry s i z)) = cayley Complex.I (ratioQ h σ τ) :=
  (coordQ_image s h (through σ τ) Complex.I_sq).choose_spec.2

lemma ratioQ_inj (a : Axis s i) (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) :
    Function.Injective (ratioQ h σ) := by
  intro τ ν he
  apply relativeQ_inj a h
  apply σ.injective
  rw [ratioQ_eq h, ratioQ_eq h, he]

lemma ratioQ_conjugation (a : Axis s i) (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) :
    ∃ e : Equiv.Perm (GroupE s i z), ∀ τ, ratioQ h σ (e τ) = (conj (ratioQ h σ τ))⁻¹ := by
  have := relativeQ_galois a h
  have := subBase_real a z
  let f := algebraMap (subBase s i z) (pointField s i z)
  have hr : σ.comp f = (ComplexEmbedding.conjugate σ).comp f :=
    (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal (σ.comp f))).symm
  obtain ⟨g, hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq σ _ hr
  refine ⟨Equiv.mulLeft g.symm, fun τ => ?_⟩
  apply (ratioQ_point h σ _).cayley_inj (ratioQ_point h σ τ).conj_inv
  rw [← (ratioQ_point h σ τ).cayley_conj, ← ratioQ_eq, ← ratioQ_eq]
  exact DFunLike.congr_fun hg (τ (coordEntry s i z))

def fullRatioQ (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) :
    {t : ℂ // PointQ Complex.I N D t} := ⟨ratioQ h σ τ, ratioQ_point h σ τ⟩

lemma ratioQ_bij (a : Axis s i) (h : PointQ i N D z) (σ : pointField s i z →+* ℂ)
    (hd : degree s i z = 12) : Function.Bijective (fullRatioQ h σ) := by
  have hc := (ratioQ_point h σ 1).card (complex_axis a σ)
  have : Finite {t : ℂ // PointQ Complex.I N D t} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [hc, degreeQ_card a h, hd]⟩
  exact fun _ _ he => ratioQ_inj a h σ (congrArg Subtype.val he)

lemma ratioQ_rotation (a : Axis s i) (h : PointQ i N D z) (σ : pointField s i z →+* ℂ)
    (hd : degree s i z = 12) :
    ∃ (r : ℂ) (e : Equiv.Perm (GroupE s i z)), r ≠ 1 ∧ ‖r‖ = 1 ∧
      ∀ τ, ratioQ h σ (e τ) = r * ratioQ h σ τ := by
  let b := complex_axis a σ
  let r := BealWork.Cover.turn (σ (realEntry s i z)) Complex.I 1
  have hr : r ^ 6 = 1 := b.turn_pow 1
  have hr0 : r ≠ 0 := by intro e; simp [e] at hr
  have hr1 : r ≠ 1 := by
    intro e
    have : (1 : Fin 6) = 0 := b.turn_inj (e.trans (by simp [BealWork.Cover.turn]))
    exact (by decide : (1 : Fin 6) ≠ 0) this
  have hr2 : ‖r‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp
    rw [← norm_pow, hr, norm_one, one_pow]
  let d := Equiv.ofBijective _ (ratioQ_bij a h σ hd)
  let f := fun τ => d.symm ⟨r * ratioQ h σ τ, (ratioQ_point h σ τ).turn b 1⟩
  have hf : ∀ τ, ratioQ h σ (f τ) = r * ratioQ h σ τ :=
    fun τ => congrArg Subtype.val (d.apply_symm_apply ⟨r * ratioQ h σ τ, (ratioQ_point h σ τ).turn b 1⟩)
  have hi : Function.Injective f := by
    intro x y he
    apply ratioQ_inj a h σ
    exact mul_left_cancel₀ hr0 (by rw [← hf, ← hf, he])
  exact ⟨r, Equiv.ofBijective f (hi.bijective_of_nat_card_le le_rfl), hr1, hr2, hf⟩

end GaloisSection

section IntegralAndHeightSection
variable {s i z : Ω} {N D : ℕ}

def reprXQ (s i z : Ω) (D m : ℕ) : pointField s i z :=
  (D : pointField s i z) ^ (m + 2) * reprX s i z m

def reprYQ (s i z : Ω) (D m : ℕ) : pointField s i z :=
  (D : pointField s i z) ^ (m + 2) * reprY s i z m

def reprFormQ (s i z : Ω) (D m : ℕ) : pointField s i z :=
  quad (realEntry s i z) (reprXQ s i z D m) (reprYQ s i z D m)

theorem integralQ_descent (a : Axis s i) (h : PointQ i N D z) (m : ℕ) :
    IsIntegral ℤ (reprXQ s i z D m) ∧ IsIntegral ℤ (reprYQ s i z D m) := by
  let f := algebraMap (pointField s i z) Ω
  constructor
  · apply (isIntegral_algebraMap_iff (B := Ω)).mp
    simp only [reprXQ, reprX, map_mul, map_pow, map_natCast, rowX_map]
    exact h.scaled_rowX_int m
  · apply (isIntegral_algebraMap_iff (B := Ω)).mp
    simp only [reprYQ, reprY, map_mul, map_pow, map_natCast, rowY_map]
    exact h.scaled_rowY_int a m

def integralPairQ (a : Axis s i) (h : PointQ i N D z) (m : ℕ) :
    𝓞 (pointField s i z) × 𝓞 (pointField s i z) :=
  (⟨reprXQ s i z D m, (integralQ_descent a h m).1⟩,
   ⟨reprYQ s i z D m, (integralQ_descent a h m).2⟩)

lemma embeddedXQ (h : PointQ i N D z) (m : ℕ) (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) :
    σ (τ (reprXQ s i z D m)) =
      (D : ℂ) ^ (m + 2) * (scalar (ratioQ h σ τ) m * (ratioQ h σ τ + 1)) := by
  change through σ τ ((D : pointField s i z) ^ (m + 2) * rowX (coordEntry s i z) m) = _
  rw [map_mul, map_pow, map_natCast, rowX_map,
    show through σ τ (coordEntry s i z) = _ from ratioQ_eq h σ τ]
  rw [(ratioQ_point h σ τ).rowX_eq m]

lemma embeddedYQ (h : PointQ i N D z) (m : ℕ) (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) :
    σ (τ (reprYQ s i z D m)) =
      (D : ℂ) ^ (m + 2) * (scalar (ratioQ h σ τ) m *
        (phase (σ (realEntry s i z)) Complex.I * ratioQ h σ τ +
          phase (σ (realEntry s i z)) (-Complex.I))) := by
  change through σ τ ((D : pointField s i z) ^ (m + 2) * rowY (realEntry s i z) (coordEntry s i z) m) = _
  have hs : through σ τ (realEntry s i z) = σ (realEntry s i z) := congrArg σ (real_fixed τ)
  rw [map_mul, map_pow, map_natCast, rowY_map, hs,
    show through σ τ (coordEntry s i z) = _ from ratioQ_eq h σ τ]
  rw [(ratioQ_point h σ τ).rowY_eq _ m]

lemma reprXQ_ne (h : PointQ i N D z) (m : ℕ) (s : Ω) : reprXQ s i z D m ≠ 0 := by
  let φ : pointField s i z →+* ℂ := Classical.arbitrary _
  have hv := embeddedXQ h m φ 1
  intro e
  have hp := ratioQ_point h φ 1
  have hD : (D : ℂ) ^ (m + 2) ≠ 0 := pow_ne_zero _ hp.d_ne
  exact mul_ne_zero hD (mul_ne_zero (hp.scalar_ne m) hp.add_one_ne)
    (hv.symm.trans (by rw [e, map_zero, map_zero]))

lemma reprYQ_eq (s i z : Ω) (D m : ℕ) :
    reprYQ s i z D m = reprXQ s i z D m * ((realEntry s i z + coordEntry s i z) / 2) := by
  unfold reprYQ reprXQ reprY reprX rowY
  ring

lemma conjugateQ_det_ne (a : Axis s i) (h : PointQ i N D z) (m : ℕ)
    {τ υ : GroupE s i z} (hne : τ ≠ υ) :
    τ (reprXQ s i z D m) * υ (reprYQ s i z D m) -
      τ (reprYQ s i z D m) * υ (reprXQ s i z D m) ≠ 0 := by
  have ht := (map_ne_zero_iff τ τ.injective).mpr (reprXQ_ne h m s)
  have hu := (map_ne_zero_iff υ υ.injective).mpr (reprXQ_ne h m s)
  have hr : υ (coordEntry s i z) ≠ τ (coordEntry s i z) := (relativeQ_inj a h).ne hne.symm
  rw [reprYQ_eq, map_mul, map_mul, map_div₀, map_div₀, map_add, map_add, real_fixed, real_fixed,
    map_ofNat, map_ofNat]
  convert div_ne_zero (mul_ne_zero (mul_ne_zero ht hu) (sub_ne_zero.mpr hr))
    (by norm_num : (2 : pointField s i z) ≠ 0) using 1
  ring

theorem conjugateQ_rank (a : Axis s i) (h : PointQ i N D z) (m : ℕ) :
    ∃ τ υ : GroupE s i z,
      τ (reprXQ s i z D m) * υ (reprYQ s i z D m) -
        τ (reprYQ s i z D m) * υ (reprXQ s i z D m) ≠ 0 := by
  let _ := Fintype.ofFinite (GroupE s i z)
  have : Nontrivial (GroupE s i z) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card, degreeQ_card a h]; exact degreeQ_ge_two a h)
  obtain ⟨τ, υ, hne⟩ := exists_pair_ne (GroupE s i z)
  exact ⟨τ, υ, conjugateQ_det_ne a h m hne⟩

theorem embeddedQ_energy (a : Axis s i) (h : PointQ i N D z) (m : ℕ)
    (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) :
    energy (σ (realEntry s i z)) (σ (τ (reprXQ s i z D m))) (σ (τ (reprYQ s i z D m))) =
      ((D : ℝ) ^ (m + 2)) ^ 2 * rowEnergy (ratioQ h σ τ) m := by
  rw [embeddedXQ h, embeddedYQ h, ← mul_assoc, ← mul_assoc, energy_scaled (complex_axis a σ),
    norm_mul, mul_pow, norm_pow, Complex.norm_natCast]
  unfold rowEnergy
  ring

private lemma norm_sub_le_max' {K : Type*} [NormedField K] [IsUltrametricDist K] (a b : K) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

private lemma norm_sub_eq_max_of_ne' {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (h : ‖a‖ ≠ ‖b‖) : ‖a - b‖ = max ‖a‖ ‖b‖ := by
  apply le_antisymm (norm_sub_le_max' a b)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [max_eq_right hlt.le]
    have := norm_sub_le_max' (a - b) a
    rw [sub_sub_cancel_left, norm_neg] at this
    rcases le_max_iff.mp this with h1 | h1
    · exact h1
    · linarith
  · rw [max_eq_left hgt.le]
    have := norm_sub_le_max' (a - b) (-b)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    rcases le_max_iff.mp this with h1 | h1
    · exact h1
    · linarith

-- P-adic norm of w satisfying PointQ over PadicAlgCl p
lemma PointQ.padic_norm_max {p : ℕ} [hp : Fact p.Prime] {j w : PadicAlgCl p}
    (h : PointQ j N D w) :
    max ‖w‖ ‖w‖⁻¹ = (p : ℝ) ^ (((D / Nat.gcd 2 D).factorization p : ℝ) / 6) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hD_ne : D ≠ 0 := h.d_pos.ne'
  have hN_ne : N ≠ 0 := by have := h.d_pos; have := h.lt; omega
  have h2N : VExact p (2 * j * (N : PadicAlgCl p)) (twoVal p + (N.factorization p : ℝ)) := by
    have h1 := ((two_exact (p := p)).mul (imag_exact h.imag_sq)).mul (val_nat hN_ne)
    simpa [add_zero] using h1
  have hDval : VExact p (D : PadicAlgCl p) (D.factorization p : ℝ) := val_nat hD_ne
  have hq : VExact p (2 * j * ((N : PadicAlgCl p) / (D : PadicAlgCl p)))
      (twoVal p + (N.factorization p : ℝ) - (D.factorization p : ℝ)) := by
    rw [← mul_div_assoc]
    exact h2N.div hDval
  have heq : w ^ 6 - (w ^ 6)⁻¹ = 2 * j * ((N : PadicAlgCl p) / (D : PadicAlgCl p)) := h.equation
  have hfac_eq : ((D / Nat.gcd 2 D).factorization p : ℝ) =
      max ((D.factorization p : ℝ) - twoVal p) 0 := by
    have hgdvd : Nat.gcd 2 D ∣ D := Nat.gcd_dvd_right 2 D
    have hgne : Nat.gcd 2 D ≠ 0 := (Nat.gcd_pos_of_pos_left D (by decide)).ne'
    have hmul : D = Nat.gcd 2 D * (D / Nat.gcd 2 D) := (Nat.mul_div_cancel' hgdvd).symm
    have hf : D.factorization p = (Nat.gcd 2 D).factorization p + (D / Nat.gcd 2 D).factorization p := by
      conv_lhs => rw [hmul]
      rw [Nat.factorization_mul hgne (Nat.div_pos (Nat.le_of_dvd h.d_pos hgdvd) (Nat.gcd_pos_of_pos_left D (by decide))).ne',
        Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [twoVal, ↓reduceIte]
      by_cases hd2 : 2 ∣ D
      · have hg : Nat.gcd 2 D = 2 := Nat.gcd_eq_left hd2
        rw [hg, Nat.prime_two.factorization_self] at hf
        have hd1 : 1 ≤ D.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hD_ne hd2
        have h1 : ((D / 2).factorization 2 : ℝ) = (D.factorization 2 : ℝ) - 1 := by
          have : (D / 2).factorization 2 + 1 = D.factorization 2 := by omega
          have : ((D / 2).factorization 2 : ℝ) + 1 = (D.factorization 2 : ℝ) := by exact_mod_cast this
          linarith
        have hhd1 : (1 : ℝ) ≤ D.factorization 2 := by exact_mod_cast hd1
        rw [hg, h1, max_eq_left (by linarith)]
      · have hg : Nat.gcd 2 D = 1 := (Nat.prime_two.coprime_iff_not_dvd.mpr hd2).gcd_eq_one
        have hd0 : D.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hd2
        rw [hg, Nat.div_one, hd0]
        norm_num
    · simp only [twoVal, ite_eq_right hp2, sub_zero]
      have hg_nd : ¬ p ∣ Nat.gcd 2 D := fun hdiv => by
        have h2 : p ∣ 2 := hdiv.trans (Nat.gcd_dvd_left 2 D)
        have := Nat.le_of_dvd (by decide) h2
        have := hp.out.two_le
        omega
      have hg0 : (Nat.gcd 2 D).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hg_nd
      rw [hg0, zero_add] at hf
      rw [← hf, max_eq_left (Nat.cast_nonneg _)]
  rw [hfac_eq]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr h.ne
  -- Compute ‖w^6 - (w^6)⁻¹‖ = (p : ℝ)^(-(twoVal p + v_p(N) - v_p(D)))
  have hnorm_rhs : ‖w ^ 6 - (w ^ 6)⁻¹‖ =
      (p : ℝ) ^ ((D.factorization p : ℝ) - twoVal p - (N.factorization p : ℝ)) := by
    rw [heq]
    have := hq
    unfold VExact at this
    rw [this]
    congr 1
    ring
  by_cases hgt : (D.factorization p : ℝ) - twoVal p > 0
  · -- p | D so p nmid N, hence N.factorization p = 0 and rhs norm > 1
    have hd_pos_p : 0 < D.factorization p := by
      by_contra h0
      have : D.factorization p = 0 := by omega
      rw [this, Nat.cast_zero] at hgt
      have : 0 ≤ twoVal p := two_nonneg p
      linarith
    have hd_dvd : p ∣ D := (hp.out.dvd_iff_one_le_factorization hD_ne).mpr (by omega)
    have hnd_N : ¬ p ∣ N := fun hn => hp.out.not_dvd_one (h.coprime.gcd_eq_one ▸ Nat.dvd_gcd hn hd_dvd)
    have hN0 : N.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd_N
    rw [hN0, Nat.cast_zero, sub_zero] at hnorm_rhs
    rw [max_eq_left hgt.le]
    have hnorm_gt1 : 1 < ‖w ^ 6 - (w ^ 6)⁻¹‖ := by
      rw [hnorm_rhs]
      exact Real.one_lt_rpow hp_gt hgt
    have hneq : ‖w‖ ≠ 1 := by
      intro hw1
      have hle : ‖w ^ 6 - (w ^ 6)⁻¹‖ ≤ 1 := by
        calc ‖w ^ 6 - (w ^ 6)⁻¹‖ ≤ max ‖w ^ 6‖ ‖(w ^ 6)⁻¹‖ :=
              norm_sub_le_max' _ _
          _ = 1 := by rw [norm_pow, norm_inv, norm_pow, hw1]; norm_num
      linarith
    have h6 : (max ‖w‖ ‖w‖⁻¹) ^ 6 = ‖w ^ 6 - (w ^ 6)⁻¹‖ := by
      rcases lt_or_gt_of_ne hneq with hlt | hgtw
      · have hlt6 : ‖w ^ 6‖ < ‖(w ^ 6)⁻¹‖ := by
          rw [norm_pow, norm_inv, norm_pow]
          have h1 : ‖w‖ ^ 6 < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by decide)
          have h2 : 1 < (‖w‖ ^ 6)⁻¹ := one_lt_inv_iff₀.mpr ⟨by positivity, h1⟩
          linarith
        have hmax : max ‖w‖ ‖w‖⁻¹ = ‖w‖⁻¹ := max_eq_right (le_of_lt (hlt.trans (one_lt_inv_iff₀.mpr ⟨hwpos, hlt⟩)))
        rw [hmax, inv_pow, ← norm_pow, ← norm_inv]
        rw [norm_sub_eq_max_of_ne' hlt6.ne, max_eq_right hlt6.le]
      · have hgt6 : ‖(w ^ 6)⁻¹‖ < ‖w ^ 6‖ := by
          rw [norm_pow, norm_inv, norm_pow]
          have h1 : 1 < ‖w‖ ^ 6 := one_lt_pow₀ hgtw (by decide)
          have h2 : (‖w‖ ^ 6)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
          linarith
        have hmax : max ‖w‖ ‖w‖⁻¹ = ‖w‖ := max_eq_left (le_of_lt ((inv_lt_one_of_one_lt₀ hgtw).trans hgtw))
        rw [hmax, ← norm_pow]
        rw [norm_sub_eq_max_of_ne' hgt6.ne', max_eq_left hgt6.le]
    apply (pow_left_inj₀ (le_max_of_le_left (norm_nonneg _)) (by positivity) (by decide : 6 ≠ 0)).mp
    rw [h6, hnorm_rhs, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  · -- rhs norm ≤ 1, hence ‖w‖ = 1
    push Not at hgt
    rw [max_eq_right hgt, zero_div, Real.rpow_zero]
    have hnorm_le1 : ‖w ^ 6 - (w ^ 6)⁻¹‖ ≤ 1 := by
      rw [hnorm_rhs]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp_gt.le (by linarith [Nat.cast_nonneg (α := ℝ) (N.factorization p)])
    have hw1 : ‖w‖ = 1 := by
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hlt | hgtw
      · have h1 : ‖w‖ ^ 6 < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by decide)
        have h2 : 1 < (‖w‖ ^ 6)⁻¹ := one_lt_inv_iff₀.mpr ⟨by positivity, h1⟩
        have hlt6 : ‖w ^ 6‖ < ‖(w ^ 6)⁻¹‖ := by rw [norm_pow, norm_inv, norm_pow]; linarith
        have := norm_sub_eq_max_of_ne' hlt6.ne
        rw [max_eq_right hlt6.le, norm_inv, norm_pow] at this
        linarith
      · have h1 : 1 < ‖w‖ ^ 6 := one_lt_pow₀ hgtw (by decide)
        have h2 : (‖w‖ ^ 6)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        have hgt6 : ‖(w ^ 6)⁻¹‖ < ‖w ^ 6‖ := by rw [norm_pow, norm_inv, norm_pow]; linarith
        have := norm_sub_eq_max_of_ne' hgt6.ne'
        rw [max_eq_left hgt6.le, norm_pow] at this
        linarith
    rw [hw1]; norm_num

lemma plain_max_general {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p}
    (a : Axis u v) (w : PadicAlgCl p) :
    max ‖plainX w‖ ‖plainY u v w‖ = max ‖w‖ 1 := by
  have hJ := trivial_guard a.real_sq
  have hu : ‖phase u v‖ ≤ 1 := by simpa [VBound] using (phase_guard a hJ).val
  have hb : ‖phase u (-v)‖ ≤ 1 := by simpa [VBound] using (phase_bar_guard a hJ).val
  have hi : ‖v‖ = 1 := by simpa [VExact] using imag_exact a.imag_sq
  apply le_antisymm
  · refine max_le ?_ ?_
    · calc ‖plainX w‖ = ‖w + 1‖ := rfl
        _ ≤ max ‖w‖ ‖(1 : PadicAlgCl p)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖w‖ 1 := by rw [norm_one]
    · calc ‖plainY u v w‖ = ‖phase u v * w + phase u (-v) * 1‖ := by unfold plainY; ring_nf
        _ ≤ max ‖w‖ ‖(1 : PadicAlgCl p)‖ := lin_max hu hb w 1
        _ = max ‖w‖ 1 := by rw [norm_one]
  · refine max_le ?_ ?_
    · have hh := lin_max hb (by simp : ‖(-1 : PadicAlgCl p)‖ ≤ 1) (plainX w) (plainY u v w)
      have heq : phase u (-v) * plainX w + -1 * plainY u v w = -v * w := by
        unfold plainX plainY phase; ring
      rw [heq, norm_mul, norm_neg, hi, one_mul] at hh
      exact hh
    · have hh := lin_max hu (by simp : ‖(-1 : PadicAlgCl p)‖ ≤ 1) (plainX w) (plainY u v w)
      have heq : phase u v * plainX w + -1 * plainY u v w = v := by
        unfold plainX plainY phase; ring
      rw [heq, hi] at hh
      exact hh

lemma chartQ_image {p : ℕ} [Fact p.Prime] (a : Axis s i) (h : PointQ i N D z)
    (σ : pointField s i z →+* PadicAlgCl p) :
    ∃ j w : PadicAlgCl p, Axis (σ (realEntry s i z)) j ∧ PointQ j N D w ∧
      σ (coordEntry s i z) = cayley j w := by
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl p) (by decide : 0 < 2)
  obtain ⟨w, hw, he⟩ := coordQ_image s h σ hj
  have hs : (σ (realEntry s i z)) ^ 2 = 3 := by
    rw [← map_pow, entry_sq a, map_ofNat]
  exact ⟨j, w, ⟨hs, hj⟩, hw, he⟩

lemma finite_quad_Q (a : Axis s i) (h : PointQ i N D z) (m : ℕ)
    (p : FinPlace (pointField s i z)) :
    (max (p.abv (reprXQ s i z D m)) (p.abv (reprYQ s i z D m))) ^ 2 =
      p.abv (reprFormQ s i z D m) *
        (p.resPrime.val : ℝ) ^ (((D / Nat.gcd 2 D).factorization p.resPrime.val : ℝ) / 6) := by
  let σ := p.embedding
  obtain ⟨j, w, ha, hw, he⟩ := chartQ_image a h σ
  have h1 : p.abv (reprXQ s i z D m) = ‖σ (reprXQ s i z D m)‖ := (FinPlace.norm_embedding p _).symm
  have h2 : p.abv (reprYQ s i z D m) = ‖σ (reprYQ s i z D m)‖ := (FinPlace.norm_embedding p _).symm
  have h3 : p.abv (reprFormQ s i z D m) = ‖σ (reprFormQ s i z D m)‖ := (FinPlace.norm_embedding p _).symm
  rw [h1, h2, h3]
  let c : PadicAlgCl p.resPrime.val := (D : PadicAlgCl p.resPrime.val) ^ (m + 2) * scalar w m
  have hx : σ (reprXQ s i z D m) = c * plainX w := by
    change σ ((D : pointField s i z) ^ (m + 2) * rowX (coordEntry s i z) m) = _
    rw [map_mul, map_pow, map_natCast, rowX_map, he, hw.rowX_eq m, mul_assoc]
    rfl
  have hy : σ (reprYQ s i z D m) = c * plainY (σ (realEntry s i z)) j w := by
    change σ ((D : pointField s i z) ^ (m + 2) * rowY (realEntry s i z) (coordEntry s i z) m) = _
    rw [map_mul, map_pow, map_natCast, rowY_map, he, hw.rowY_eq _ m, mul_assoc]
    rfl
  have hq : σ (reprFormQ s i z D m) = c ^ 2 * w := by
    rw [reprFormQ, map_quad, hx, hy]
    exact scaled_quad ha c w
  have hnm1 : ‖c * plainX w‖ = ‖c‖ * ‖plainX w‖ := norm_mul _ _
  have hnm2 : ‖c * plainY (σ (realEntry s i z)) j w‖ = ‖c‖ * ‖plainY (σ (realEntry s i z)) j w‖ :=
    norm_mul _ _
  have hnm3 : ‖c ^ 2 * w‖ = ‖c‖ ^ 2 * ‖w‖ := by rw [norm_mul, norm_pow]
  rw [hx, hy, hq, hnm1, hnm2, hnm3, ← mul_max_of_nonneg _ _ (norm_nonneg c),
    mul_pow, plain_max_general ha w, ← hw.padic_norm_max]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw.ne
  rw [mul_assoc]
  congr 1
  rcases le_total ‖w‖ 1 with hle | hge
  · rw [max_eq_right hle, one_pow, max_eq_right (hle.trans (one_le_inv_iff₀.mpr ⟨hwpos, hle⟩)),
      mul_inv_cancel₀ hwpos.ne']
  · rw [max_eq_left hge, max_eq_left ((inv_le_one_of_one_le₀ hge).trans hge), sq]

def deltaQ (s i z : Ω) (D m : ℕ) (p : FinPlace (pointField s i z)) : ℝ :=
  -log (max (p.abv (reprXQ s i z D m)) (p.abv (reprYQ s i z D m)))

def infinitySumQ (s i z : Ω) (D m : ℕ) : ℝ :=
  𝔼 σ : pointField s i z →+* ℂ,
    log (energy (σ (realEntry s i z)) (σ (reprXQ s i z D m)) (σ (reprYQ s i z D m))) / 2

lemma finite_log_Q (a : Axis s i) (h : PointQ i N D z) (m : ℕ)
    (p : FinPlace (pointField s i z)) :
    deltaQ s i z D m p =
      -log (p.abv (reprFormQ s i z D m)) / 2 -
        ((D / Nat.gcd 2 D).factorization p.resPrime.val : ℝ) * log (p.resPrime.val : ℝ) / 12 := by
  have hq_ne : reprFormQ s i z D m ≠ 0 := by
    let φ : pointField s i z →+* ℂ := Classical.arbitrary _
    intro e
    have h0 : φ (reprFormQ s i z D m) = 0 := by rw [e, map_zero]
    have hx : φ (reprXQ s i z D m) = _ := embeddedXQ h m φ 1
    have hy : φ (reprYQ s i z D m) = _ := embeddedYQ h m φ 1
    rw [reprFormQ, map_quad, hx, hy, ← mul_assoc, ← mul_assoc,
      scaled_quad (complex_axis a φ)] at h0
    have hp := ratioQ_point h φ 1
    have hc : (D : ℂ) ^ (m + 2) * scalar (ratioQ h φ 1) m ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.d_ne) (hp.scalar_ne m)
    exact mul_ne_zero (pow_ne_zero 2 hc) hp.ne h0
  have hmax_pos : 0 < max (p.abv (reprXQ s i z D m)) (p.abv (reprYQ s i z D m)) :=
    lt_of_lt_of_le (p.abv.pos (reprXQ_ne h m s)) (le_max_left _ _)
  have hp_pos : (0 : ℝ) < p.resPrime.val := by exact_mod_cast p.resPrime.2.pos
  have heq := congrArg Real.log (finite_quad_Q a h m p)
  rw [Real.log_pow, Real.log_mul (p.abv.pos hq_ne).ne' (Real.rpow_pos_of_pos hp_pos _).ne',
    Real.log_rpow hp_pos] at heq
  unfold deltaQ
  norm_num at heq
  linarith

lemma arch_log_Q (a : Axis s i) (h : PointQ i N D z) (m : ℕ)
    (σ : pointField s i z →+* ℂ) :
    log (energy (σ (realEntry s i z)) (σ (reprXQ s i z D m)) (σ (reprYQ s i z D m))) / 2 =
      log ‖σ (reprFormQ s i z D m)‖ / 2 + splitHeight ((N : ℝ) / (D : ℝ)) := by
  have hx : σ (reprXQ s i z D m) = _ := embeddedXQ h m σ 1
  have hy : σ (reprYQ s i z D m) = _ := embeddedYQ h m σ 1
  have he : energy (σ (realEntry s i z)) (σ (reprXQ s i z D m)) (σ (reprYQ s i z D m)) = _ :=
    embeddedQ_energy a h m σ 1
  rw [he, reprFormQ, map_quad, hx, hy, ← mul_assoc, ← mul_assoc,
    scaled_quad (complex_axis a σ)]
  have hp := ratioQ_point h σ 1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast h.d_pos
  have hc := norm_pos_iff.mpr (hp.scalar_ne m)
  have ht := norm_pos_iff.mpr hp.ne
  rw [rowEnergy, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_natCast, mul_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  linarith only [hp.split_log]

theorem split_height_Q (a : Axis s i) (h : PointQ i N D z) (m : ℕ) :
    Total (deltaQ s i z D m) (infinitySumQ s i z D m - splitHeightQ N D) := by
  have he : infinitySumQ s i z D m =
      (𝔼 σ : pointField s i z →+* ℂ, log ‖σ (reprFormQ s i z D m)‖) / 2 +
        splitHeight ((N : ℝ) / (D : ℝ)) := by
    unfold infinitySumQ
    simp_rw [arch_log_Q a h]
    rw [Finset.expect_add_distrib, ← Finset.expect_div, Finset.expect_const Finset.univ_nonempty]
  let Q := D / Nat.gcd 2 D
  have hQ_pos : 0 < Q :=
    Nat.div_pos (Nat.le_of_dvd h.d_pos (Nat.gcd_dvd_right 2 D))
      (Nat.gcd_pos_of_pos_left D (by decide))
  have htot_Q : Total (fun v : FinPlace (pointField s i z) =>
      ((Q.factorization v.resPrime.val : ℝ) * log (v.resPrime.val : ℝ)) / 12)
      (log (Q : ℝ) / 12) := by
    have hlogQ : ∑ p ∈ Q.primeFactors, (Q.factorization p : ℝ) * log (p : ℝ) / 12 =
        log (Q : ℝ) / 12 := by
      rw [← Finset.sum_div, sum_log hQ_pos (Finset.Subset.refl _)]
    rw [← hlogQ]
    have ht := Total.sum (K := pointField s i z) (s := Q.primeFactors)
      (f := fun p v => if p = v.resPrime.val then (Q.factorization p : ℝ) * log p / 12 else 0)
      (a := fun p => (Q.factorization p : ℝ) * log p / 12)
      (fun p hp => prime_atom (Nat.prime_of_mem_primeFactors hp) _)
    apply ht.congr
    intro v
    rw [Finset.sum_ite_eq']
    split_ifs with hv
    · rfl
    · have h0 : Q.factorization v.resPrime.val = 0 := by
        by_contra hne
        exact hv (Nat.support_factorization Q ▸ Finsupp.mem_support_iff.mpr hne)
      simp [h0]
  have hf := ((total_log (reprFormQ s i z D m)).neg.div 2).sub htot_Q
  rw [neg_neg] at hf
  have hgoal : (𝔼 σ : pointField s i z →+* ℂ, log ‖σ (reprFormQ s i z D m)‖) / 2 - log (Q : ℝ) / 12 =
      infinitySumQ s i z D m - splitHeightQ N D := by
    unfold splitHeightQ
    rw [he]
    dsimp [Q]
    ring
  rw [hgoal] at hf
  exact hf.congr fun v => (finite_log_Q a h m v).symm

theorem infiniteQ_limit (a : Axis s i) (h : PointQ i N D z) :
    Tendsto (fun m => infinitySumQ s i z D m - log (scaleSqQ N D m) / 2) atTop (𝓝 0) := by
  let f := fun m (σ : pointField s i z →+* ℂ) =>
    log (energy (σ (realEntry s i z)) (σ (reprXQ s i z D m)) (σ (reprYQ s i z D m))) / 2 -
      log (scaleSqQ N D m) / 2
  have hl (σ : pointField s i z →+* ℂ) : Tendsto (fun m => f m σ) atTop (𝓝 0) := by
    have he (m : ℕ) : energy (σ (realEntry s i z)) (σ (reprXQ s i z D m)) (σ (reprYQ s i z D m)) =
        ((D : ℝ) ^ (m + 2)) ^ 2 * rowEnergy (ratioQ h σ 1) m := embeddedQ_energy a h m σ 1
    simp only [f, he]
    exact (ratioQ_point h σ 1).log_balanced_Q
  have hm := expect_converges (f := f) (g := fun _ => 0) hl
  simpa only [f, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    infinitySumQ] using hm

theorem deltaQ_limit (a : Axis s i) (h : PointQ i N D z) :
    Tendsto (fun m => wsum (deltaQ s i z D m) - log (scaleSqQ N D m) / 2)
      atTop (𝓝 (-splitHeightQ N D)) := by
  have hl := (infiniteQ_limit a h).sub_const (splitHeightQ N D)
  rw [zero_sub] at hl
  refine hl.congr fun m => ?_
  rw [(split_height_Q a h m).eq]
  ring

def wedgeQ (s i z : Ω) (D m j : ℕ) : pointField s i z :=
  (flag (realEntry s i z) j).x * reprYQ s i z D m -
    (flag (realEntry s i z) j).y * reprXQ s i z D m

theorem wedgeQ_ne (a : Axis s i) (h : PointQ i N D z) (m j : ℕ) :
    wedgeQ s i z D m j ≠ 0 := by
  intro e
  let b := flag (realEntry s i z) j
  have he (τ : GroupE s i z) :
      b.x * τ (reprYQ s i z D m) - b.y * τ (reprXQ s i z D m) = 0 := by
    have hg := congrArg τ e
    rw [wedgeQ, map_sub, map_mul, map_mul, map_zero, (flag_fixed τ j).1, (flag_fixed τ j).2] at hg
    exact hg
  obtain ⟨τ, υ, hd⟩ := conjugateQ_rank a h m
  have hx : b.x = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hd
    linear_combination τ (reprXQ s i z D m) * he υ - υ (reprXQ s i z D m) * he τ
  have hy : b.y = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (reprXQ_ne h m s)
    change b.x * reprYQ s i z D m - b.y * reprXQ s i z D m = 0 at e
    simpa [hx] using e
  have hu : b.det = 1 := flag_det (entry_sq a z) j
  simp [BasisRow.det, hx, hy] at hu

lemma arch_wedge_Q (a : Axis s i) (h : PointQ i N D z) (m j : ℕ)
    (σ : pointField s i z →+* ℂ) :
    log ‖σ (wedgeQ s i z D m j)‖ ≤
      log (flagEnergy (σ (realEntry s i z)) j) / 2 +
      log (energy (σ (realEntry s i z)) (σ (reprXQ s i z D m)) (σ (reprYQ s i z D m))) / 2 := by
  have hn := (map_ne_zero_iff σ σ.injective).mpr (wedgeQ_ne a h m j)
  have hx := congrArg BasisRow.x (map_flag (realEntry s i z) σ j)
  have hy := congrArg BasisRow.y (map_flag (realEntry s i z) σ j)
  simp only [BasisRow.map] at hx hy
  rw [wedgeQ, map_sub, map_mul, map_mul, hx, hy] at hn ⊢
  have he : energy (σ (realEntry s i z)) (σ (reprXQ s i z D m)) (σ (reprYQ s i z D m)) =
      ((D : ℝ) ^ (m + 2)) ^ 2 * rowEnergy (ratioQ h σ 1) m := embeddedQ_energy a h m σ 1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast h.d_pos
  have he_pos : 0 < energy (σ (realEntry s i z)) (σ (reprXQ s i z D m)) (σ (reprYQ s i z D m)) := by
    rw [he]
    exact mul_pos (by positivity) ((ratioQ_point h σ 1).rowEnergy_pos m)
  exact split_cross_log (complex_axis a σ) hn (flag_energy_pos (complex_axis a σ).real_sq j) he_pos

lemma avg_wedge_Q (a : Axis s i) (h : PointQ i N D z) (m j : ℕ) :
    (𝔼 σ : pointField s i z →+* ℂ, log ‖σ (wedgeQ s i z D m j)‖) ≤
      log 2 / 2 + infinitySumQ s i z D m := by
  have hb := Finset.expect_le_expect (s := Finset.univ) (fun σ _ => arch_wedge_Q a h m j σ)
  rw [Finset.expect_add_distrib] at hb
  have he : (𝔼 σ : pointField s i z →+* ℂ, log (flagEnergy (σ (realEntry s i z)) j) / 2) =
      log 2 / 2 := by
    rw [Finset.expect_eq_sum_div_card, flag_height_sum (entry_sq a z), Finset.card_univ]
    have hc : 0 < (Fintype.card (pointField s i z →+* ℂ) : ℝ) := by positivity
    field_simp
  rw [he] at hb
  exact hb

theorem wedgeQ_bound (a : Axis s i) (h : PointQ i N D z) (m j : ℕ)
    {c : FinPlace (pointField s i z) → ℝ} {C : ℝ} (ht : Total c C)
    (hv : ∀ v, log (v.abv (wedgeQ s i z D m j)) ≤ -deltaQ s i z D m v - c v) :
    C ≤ splitHeightQ N D + log 2 / 2 := by
  have hf := (total_log (wedgeQ s i z D m j)).le ((split_height_Q a h m).neg.sub ht) hv
  linarith only [hf, avg_wedge_Q a h m j]

lemma finite_wedgeQ_le (a : Axis s i) (h : PointQ i N D z) (m j : ℕ)
    (p : FinPlace (pointField s i z)) :
    log (p.abv (wedgeQ s i z D m j)) ≤ -deltaQ s i z D m p := by
  rw [deltaQ, neg_neg]
  exact Real.log_le_log (p.abv.pos (wedgeQ_ne a h m j))
    (finite_cross_le (int_sqrt (entry_sq a z)) j _ _ p)

def ImprovedQ (s i z : Ω) (N D m : ℕ) (l : FinPlace (pointField s i z) → ℕ) : Prop :=
  ∀ p, log (p.abv (wedgeQ s i z D m (l p))) ≤ -deltaQ s i z D m p - near N p.resPrime.val

theorem alongQ_bound (a : Axis s i) (h : PointQ i N D z)
    {l : FinPlace (pointField s i z) → ℕ} {m : ℕ} (hi : ImprovedQ s i z N D m l) (j : ℕ) :
    wsum (along N j l) ≤ splitHeightQ N D + log 2 / 2 := by
  apply wedgeQ_bound a h m j (along_total _ _ _)
  intro p
  rw [along]
  split_ifs with hp
  · rw [← hp]; exact hi p
  · rw [sub_zero]; exact finite_wedgeQ_le a h _ _ _

theorem concentrationQ (a : Axis s i) (h : PointQ i N D z)
    {l : FinPlace (pointField s i z) → ℕ} {m : ℕ}
    (hl : ∀ p, l p < 12) (hi : ImprovedQ s i z N D m l)
    {x y : pointField s i z} (hne : x ≠ 0 ∨ y ≠ 0) :
    wsum (onLine N l x y) ≤ sStar * (splitHeightQ N D + log 2 / 2) := by
  obtain ⟨j, hj⟩ := line_index a hl hne
  apply le_trans _ (mul_le_mul_of_nonneg_left (alongQ_bound a h hi j) sStar_pos.le)
  apply (line_total _ _ _ _).le ((along_total N j l).mul sStar)
  intro p
  have hc := charge_bounds N p.resPrime.val
  unfold onLine along
  split_ifs with he hp hp
  · exact hc.2.2
  · exact (hp (hj p he)).elim
  · exact mul_nonneg sStar_pos.le hc.1
  · rw [mul_zero]

end IntegralAndHeightSection

end
end Oai14Gap
