import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Forms

open Filter Finset
open scoped Topology

namespace BilateralAnchor
noncomputable section

open scoped ComplexConjugate

def stepTri {L : ℕ} [NeZero L] (r : ZMod L) (a b c : ZMod L → ℂ) : ℂ :=
  ∑ x : ZMod L, ∑ v : ZMod L, ZMod.stdAddChar (r * v) * a x * b (x - 6 * v) * c (x + 6 * v)

private lemma step_dft_inv {L : ℕ} [NeZero L] (f : ZMod L → ℂ) (x : ZMod L) :
    (L : ℂ) * f x = ∑ k : ZMod L, ZMod.stdAddChar (k * x) * ZMod.dft f k := by
  have hi := congrFun (ZMod.dft_dft f) (-x)
  rw [ZMod.dft_apply] at hi
  simpa only [neg_neg, mul_neg, smul_eq_mul] using hi.symm

theorem step_dft_energy {L : ℕ} [NeZero L] (f : ZMod L → ℂ) :
    (∑ k, ‖ZMod.dft f k‖ ^ 2) = (L : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have h : (∑ k, ZMod.dft f k * conj (ZMod.dft f k)) =
      (L : ℂ) * ∑ x, f x * conj (f x) := by
    calc
      _ = ∑ k : ZMod L, ∑ x : ZMod L,
          f x * conj (ZMod.stdAddChar (k * x) * ZMod.dft f k) := by
        apply sum_congr rfl
        intro k _
        conv_lhs => lhs; rw [ZMod.dft_apply]
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        rw [smul_eq_mul, mul_comm x k, AddChar.map_neg_eq_conj, map_mul (starRingEnd ℂ)]
        ring
      _ = _ := by
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro x _
        rw [← mul_sum, ← map_sum, ← step_dft_inv, map_mul, Complex.conj_natCast]
        ring
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

private lemma step_dft_affine {L : ℕ} [NeZero L] (f : ZMod L → ℂ)
    (F : ZMod L → ZMod L) (hF : Function.Injective F) :
    (∑ k, ‖ZMod.dft f (F k)‖ ^ 2) = (L : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  rw [← step_dft_energy]
  exact Fintype.sum_equiv (Equiv.ofBijective F (Finite.injective_iff_bijective.mp hF))
    _ _ (fun _ => rfl)

private lemma step_six {L : ℕ} [Fact L.Prime] (hL : 3 < L) :
    (2 : ZMod L) ≠ 0 ∧ (6 : ZMod L) ≠ 0 := by
  have hsmall {n : ℕ} (hn : 0 < n) (hnL : n < L) : (n : ZMod L) ≠ 0 := by
    intro he
    exact hnL.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n L).mp he))
  have h2 : (2 : ZMod L) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hsmall (show 0 < 2 by decide) (by omega)
  have h3 : (3 : ZMod L) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hsmall (show 0 < 3 by decide) hL
  exact ⟨h2, by rw [show (6 : ZMod L) = 2 * 3 by ring]; exact mul_ne_zero h2 h3⟩

private lemma step_phase {R : Type*} [CommRing R] (d k x v : R) :
    6 * d * v + k * (x - 6 * v) = -(x * (d - 2 * k)) + -((x + 6 * v) * (k - d)) := by
  ring

private lemma step_pairing {L : ℕ} [NeZero L] (d k x v : ZMod L) (z t : ℂ) :
    ZMod.stdAddChar (6 * d * v) * ZMod.stdAddChar (k * (x - 6 * v)) * z * t =
      (ZMod.stdAddChar (-(x * (d - 2 * k))) • z) *
        (ZMod.stdAddChar (-((x + 6 * v) * (k - d))) • t) := by
  have h := congrArg (ZMod.stdAddChar : ZMod L → ℂ) (step_phase d k x v)
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at h
  rw [h, smul_eq_mul, smul_eq_mul]
  ac_rfl

private lemma step_reindex {L : ℕ} [Fact L.Prime] (h6 : (6 : ZMod L) ≠ 0)
    (x : ZMod L) (f : ZMod L → ℂ) :
    (∑ y : ZMod L, f y) = ∑ v : ZMod L, f (x + 6 * v) := by
  have hi : Function.Injective (fun v : ZMod L => x + 6 * v) := by
    intro u v h
    exact mul_left_cancel₀ h6 (add_left_cancel h)
  symm
  exact Fintype.sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi))
    _ _ (fun _ => rfl)

private lemma step_character_sum {L : ℕ} [Fact L.Prime] (h6 : (6 : ZMod L) ≠ 0)
    (d k : ZMod L) (a c : ZMod L → ℂ) :
    (∑ x : ZMod L, ∑ v : ZMod L,
      ZMod.stdAddChar (6 * d * v) * ZMod.stdAddChar (k * (x - 6 * v)) *
        a x * c (x + 6 * v)) = ZMod.dft a (d - 2 * k) * ZMod.dft c (k - d) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, sum_mul]
  apply sum_congr rfl
  intro x _
  conv_rhs => rhs; rw [step_reindex h6 x]
  rw [mul_sum]
  exact sum_congr rfl (fun v _ => step_pairing d k x v (a x) (c (x + 6 * v)))

set_option maxHeartbeats 800000 in
/-- One frequency parametrizes all three Fourier factors. -/
theorem stepTri_spectrum {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (r : ZMod L) (a b c : ZMod L → ℂ) :
    (L : ℂ) * stepTri r a b c = ∑ k : ZMod L,
      ZMod.dft b k * ZMod.dft a (r / 6 - 2 * k) * ZMod.dft c (k - r / 6) := by
  have h6 := (step_six hL).2
  have hr : 6 * (r / 6) = r := mul_div_cancel₀ _ h6
  symm
  calc
    _ = ∑ k : ZMod L, ∑ x : ZMod L, ∑ v : ZMod L,
        ZMod.stdAddChar (r * v) * a x * (ZMod.stdAddChar (k * (x - 6 * v)) * ZMod.dft b k) *
          c (x + 6 * v) := by
      apply sum_congr rfl
      intro k _
      rw [mul_assoc, ← step_character_sum h6 (r / 6) k a c, hr, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by
      unfold stepTri
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro v _
      rw [← sum_mul, ← mul_sum, ← step_dft_inv]
      ring

private lemma step_profile_bound {L : ℕ} [NeZero L] (T : ℂ)
    (f g : ZMod L → ℂ) (F G : ZMod L → ZMod L) (hF : Function.Injective F)
    (hG : Function.Injective G) (e : ZMod L → ℂ) (B : ℝ) (he : ∀ k, ‖e k‖ ≤ B)
    (ht : (L : ℂ) * T = ∑ k, e k * ZMod.dft f (F k) * ZMod.dft g (G k)) :
    ‖T‖ ≤ B * Real.sqrt (∑ x, ‖f x‖ ^ 2) * Real.sqrt (∑ x, ‖g x‖ ^ 2) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hb : 0 ≤ B := (norm_nonneg _).trans (he 0)
  apply le_of_mul_le_mul_left _ hL
  calc
    _ = ‖(L : ℂ) * T‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ B * ∑ k, ‖ZMod.dft f (F k)‖ * ‖ZMod.dft g (G k)‖ := by
      rw [ht, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (he k) (by positivity)
    _ ≤ B * (Real.sqrt (∑ k, ‖ZMod.dft f (F k)‖ ^ 2) *
        Real.sqrt (∑ k, ‖ZMod.dft g (G k)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hb
    _ = _ := by
      rw [step_dft_affine f F hF, step_dft_affine g G hG,
        Real.sqrt_mul hL.le, Real.sqrt_mul hL.le]
      have hl := Real.sq_sqrt hL.le
      linear_combination B * Real.sqrt (∑ x, ‖f x‖ ^ 2) * Real.sqrt (∑ x, ‖g x‖ ^ 2) * hl

private lemma step_inj {L : ℕ} [Fact L.Prime] (hL : 3 < L) (r : ZMod L) :
    Function.Injective (fun k : ZMod L => r / 6 - 2 * k) ∧
    Function.Injective (fun k : ZMod L => k - r / 6) := by
  constructor
  · intro x y he
    exact mul_left_cancel₀ (step_six hL).1 (sub_right_injective he)
  · intro x y he
    exact sub_left_injective he

theorem stepTri_le_b {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (r : ZMod L) (a b c : ZMod L → ℂ) (B : ℝ) (hb : ∀ k, ‖ZMod.dft b k‖ ≤ B) :
    ‖stepTri r a b c‖ ≤ B * Real.sqrt (∑ x, ‖a x‖ ^ 2) * Real.sqrt (∑ x, ‖c x‖ ^ 2) :=
  step_profile_bound _ a c _ _ (step_inj hL r).1 (step_inj hL r).2
    _ B hb (stepTri_spectrum hL r a b c)

theorem stepTri_le_a {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (r : ZMod L) (a b c : ZMod L → ℂ) (B : ℝ) (ha : ∀ k, ‖ZMod.dft a k‖ ≤ B) :
    ‖stepTri r a b c‖ ≤ B * Real.sqrt (∑ x, ‖b x‖ ^ 2) * Real.sqrt (∑ x, ‖c x‖ ^ 2) := by
  apply step_profile_bound _ b c id _ Function.injective_id (step_inj hL r).2
    (fun k => ZMod.dft a (r / 6 - 2 * k)) B (fun _ => ha _)
  rw [stepTri_spectrum hL]
  apply sum_congr rfl
  intro k _
  dsimp only [id]
  ring

theorem stepTri_le_c {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (r : ZMod L) (a b c : ZMod L → ℂ) (B : ℝ) (hc : ∀ k, ‖ZMod.dft c k‖ ≤ B) :
    ‖stepTri r a b c‖ ≤ B * Real.sqrt (∑ x, ‖a x‖ ^ 2) * Real.sqrt (∑ x, ‖b x‖ ^ 2) := by
  apply step_profile_bound _ a b _ id (step_inj hL r).1 Function.injective_id
    (fun k => ZMod.dft c (k - r / 6)) B (fun _ => hc _)
  rw [stepTri_spectrum hL]
  apply sum_congr rfl
  intro k _
  dsimp only [id]
  ring

def kernelMass {L : ℕ} [NeZero L] (f : ZMod L → ℝ) : ℝ :=
  (∑ r, ‖ZMod.dft (fun z => (f z : ℂ)) r‖) / L

theorem kernelMass_nonneg {L : ℕ} [NeZero L] (f : ZMod L → ℝ) : 0 ≤ kernelMass f := by
  unfold kernelMass
  positivity

theorem kernel_expand {L : ℕ} [NeZero L] (f a b c : ZMod L → ℂ) :
    (L : ℂ) * (∑ x, ∑ v, f v * a x * b (x - 6 * v) * c (x + 6 * v)) =
      ∑ r, ZMod.dft f r * stepTri r a b c := by
  unfold stepTri
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  calc
    _ = ((L : ℂ) * f v) * a x * b (x - 6 * v) * c (x + 6 * v) := by ring
    _ = _ := by
      rw [step_dft_inv, sum_mul, sum_mul, sum_mul]
      apply sum_congr rfl
      intro r _
      ring

private lemma kernel_energy {L : ℕ} [NeZero L] (g : ZMod L → ℝ)
    (B : ℝ) (hg : ∀ x, |g x| ≤ B) :
    (∑ x, ‖(g x : ℂ)‖ ^ 2) ≤ (L : ℝ) * B ^ 2 := by
  calc
    _ ≤ ∑ _x : ZMod L, B ^ 2 := by
      apply sum_le_sum
      intro x _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

/-- An arbitrary real step weight costs its normalized Fourier L¹ norm. -/
theorem kernel_bound {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (f a b c : ZMod L → ℝ) (A B : ℝ)
    (ha : ∀ k, ‖ZMod.dft (fun z => (a z : ℂ)) k‖ ≤ A)
    (hb : ∀ x, |b x| ≤ B) (hc : ∀ x, |c x| ≤ B) :
    |∑ x, ∑ v, f v * a x * b (x - 6 * v) * c (x + 6 * v)| ≤
      kernelMass f * A * L * B ^ 2 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have htri (r : ZMod L) :
      ‖stepTri r (fun z => (a z : ℂ)) (fun z => (b z : ℂ)) (fun z => (c z : ℂ))‖ ≤
        A * (L : ℝ) * B ^ 2 := by
    refine (stepTri_le_a hL r _ _ _ A ha).trans ?_
    calc
      _ ≤ A * Real.sqrt ((L : ℝ) * B ^ 2) * Real.sqrt ((L : ℝ) * B ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (kernel_energy b B hb)) hA)
          (Real.sqrt_le_sqrt (kernel_energy c B hc)) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (by positivity), mul_assoc]
  let g := fun z => (f z : ℂ)
  have hex := kernel_expand g (fun z => (a z : ℂ)) (fun z => (b z : ℂ)) (fun z => (c z : ℂ))
  apply le_of_mul_le_mul_left _ hl
  calc
    _ = ‖(L : ℂ) * (∑ x, ∑ v, g v * (a x : ℂ) * b (x - 6 * v) * c (x + 6 * v))‖ := by
      rw [norm_mul, Complex.norm_natCast]
      simp only [g, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ r, ‖ZMod.dft g r‖ * (A * (L : ℝ) * B ^ 2) := by
      rw [hex]
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (htri r) (norm_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      unfold kernelMass g
      field_simp

private lemma kernel_uniform {L : ℕ} [NeZero L] (f a b c : ZMod L → ℝ) (M : ℝ)
    (ht : ∀ r : ZMod L, ‖stepTri r (fun z => (a z : ℂ)) (fun z => (b z : ℂ))
      (fun z => (c z : ℂ))‖ ≤ M) :
    |tri f a b c| ≤ kernelMass f * M := by
  have hl : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  let g := fun z => (f z : ℂ)
  have hex := kernel_expand g (fun z => (a z : ℂ)) (fun z => (b z : ℂ)) (fun z => (c z : ℂ))
  apply le_of_mul_le_mul_left _ hl
  calc
    _ = ‖(L : ℂ) * (∑ x, ∑ v, g v * (a x : ℂ) * b (x - 6 * v) * c (x + 6 * v))‖ := by
      rw [norm_mul, Complex.norm_natCast]
      simp only [tri, g, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ r, ‖ZMod.dft g r‖ * M := by
      rw [hex]
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht r) (norm_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      unfold kernelMass g
      field_simp

private lemma kernel_pair_energy {L : ℕ} [NeZero L] (g j : ZMod L → ℝ) (A B : ℝ)
    (ha : 0 ≤ A) (hg : ∀ x, |g x| ≤ B) (hj : ∀ x, |j x| ≤ B) :
    A * Real.sqrt (∑ x, ‖(g x : ℂ)‖ ^ 2) * Real.sqrt (∑ x, ‖(j x : ℂ)‖ ^ 2) ≤
      A * (L : ℝ) * B ^ 2 := by
  have h (d : ZMod L → ℝ) (hd : ∀ x, |d x| ≤ B) :
      (∑ x, ‖(d x : ℂ)‖ ^ 2) ≤ (L : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _x : ZMod L, B ^ 2 := by
        apply sum_le_sum
        intro x _
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd x) 2
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  calc
    _ ≤ A * Real.sqrt ((L : ℝ) * B ^ 2) * Real.sqrt ((L : ℝ) * B ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h g hg)) ha)
        (Real.sqrt_le_sqrt (h j hj)) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (by positivity), mul_assoc]

theorem kernel_bound_b {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (f a b c : ZMod L → ℝ) (A B : ℝ)
    (hb : ∀ k, ‖ZMod.dft (fun z => (b z : ℂ)) k‖ ≤ A)
    (ha : ∀ x, |a x| ≤ B) (hc : ∀ x, |c x| ≤ B) :
    |∑ x, ∑ v, f v * a x * b (x - 6 * v) * c (x + 6 * v)| ≤
      kernelMass f * A * L * B ^ 2 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hb 0)
  rw [mul_assoc (kernelMass f * A), mul_assoc (kernelMass f), ← mul_assoc A]
  refine kernel_uniform f a b c _ (fun r => ?_)
  exact (stepTri_le_b hL r _ _ _ A hb).trans (kernel_pair_energy _ _ A B hA ha hc)

theorem kernel_bound_c {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (f a b c : ZMod L → ℝ) (A B : ℝ)
    (hc : ∀ k, ‖ZMod.dft (fun z => (c z : ℂ)) k‖ ≤ A)
    (ha : ∀ x, |a x| ≤ B) (hb : ∀ x, |b x| ≤ B) :
    |∑ x, ∑ v, f v * a x * b (x - 6 * v) * c (x + 6 * v)| ≤
      kernelMass f * A * L * B ^ 2 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hc 0)
  rw [mul_assoc (kernelMass f * A), mul_assoc (kernelMass f), ← mul_assoc A]
  refine kernel_uniform f a b c _ (fun r => ?_)
  exact (stepTri_le_c hL r _ _ _ A hc).trans (kernel_pair_energy _ _ A B hA ha hb)

/-- Replace the three long factors one at a time. Only the unchanged
companions in each step need a pointwise bound. -/
theorem kernel_compare {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (f a b c a' b' c' : ZMod L → ℝ) (A B : ℝ)
    (ha : ∀ k, ‖ZMod.dft (fun z => ((a z - a' z : ℝ) : ℂ)) k‖ ≤ A)
    (hb : ∀ k, ‖ZMod.dft (fun z => ((b z - b' z : ℝ) : ℂ)) k‖ ≤ A)
    (hc : ∀ k, ‖ZMod.dft (fun z => ((c z - c' z : ℝ) : ℂ)) k‖ ≤ A)
    (ha' : ∀ x, |a' x| ≤ B) (hb₁ : ∀ x, |b x| ≤ B)
    (hb₂ : ∀ x, |b' x| ≤ B) (hc₁ : ∀ x, |c x| ≤ B) :
    |tri f a b c - tri f a' b' c'| ≤ 3 * kernelMass f * A * L * B ^ 2 := by
  let M := kernelMass f * A * L * B ^ 2
  have t₁ : |tri f (a - a') b c| ≤ M := kernel_bound hL f (a - a') b c A B ha hb₁ hc₁
  have t₂ : |tri f a' (b - b') c| ≤ M := kernel_bound_b hL f a' (b - b') c A B hb ha' hc₁
  have t₃ : |tri f a' b' (c - c')| ≤ M := kernel_bound_c hL f a' b' (c - c') A B hc ha' hb₂
  have he : tri f a b c - tri f a' b' c' =
      tri f (a - a') b c + tri f a' (b - b') c + tri f a' b' (c - c') := by
    simp only [tri, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro v _
    simp only [Pi.sub_apply]
    ring
  rw [he]
  calc
    _ ≤ M + M + M := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add t₁ t₂)) t₃)
    _ = _ := by unfold M; ring

/-- Largest unnormalized Fourier error on the center or the extended block. -/
def blockError (N L : ℕ) [NeZero L] (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  (univ : Finset (ZMod L)).sup' univ_nonempty fun k =>
    max ‖ZMod.dft (fun z => ((center N L t w z - center N L t a z : ℝ) : ℂ)) k‖
      ‖ZMod.dft (fun z => ((wing N L t w z - wing N L t a z : ℝ) : ℂ)) k‖

theorem blockError_spec (N L : ℕ) [NeZero L] (a : ℕ → ℝ) (t : ℕ) (k : ZMod L) :
    ‖ZMod.dft (fun z => ((center N L t w z - center N L t a z : ℝ) : ℂ)) k‖ ≤
      blockError N L a t ∧
    ‖ZMod.dft (fun z => ((wing N L t w z - wing N L t a z : ℝ) : ℂ)) k‖ ≤
      blockError N L a t := by
  rw [← max_le_iff]
  unfold blockError
  exact le_sup' (fun r : ZMod L =>
    max ‖ZMod.dft (fun z => ((center N L t w z - center N L t a z : ℝ) : ℂ)) r‖
      ‖ZMod.dft (fun z => ((wing N L t w z - wing N L t a z : ℝ) : ℂ)) r‖) (mem_univ k)

theorem blockError_nonneg (N L : ℕ) [NeZero L] (a : ℕ → ℝ) (t : ℕ) :
    0 ≤ blockError N L a t := (norm_nonneg _).trans (blockError_spec N L a t 0).1

def longLoss (N L : ℕ) [NeZero L] (g a : ℕ → ℝ) (B : ℝ) : ℝ :=
  3 * kernelMass (onBand (H N) L g) *
    (∑ t ∈ range (N / H N + 1), blockError N L a t) * L * B ^ 2

theorem longLoss_nonneg (N L : ℕ) [NeZero L] (g a : ℕ → ℝ) (B : ℝ) :
    0 ≤ longLoss N L g a B := by
  have hk := kernelMass_nonneg (onBand (H N) L g)
  have hb : 0 ≤ ∑ t ∈ range (N / H N + 1), blockError N L a t :=
    sum_nonneg fun t _ => blockError_nonneg N L a t
  unfold longLoss
  positivity

/-- The comparison uses the average of the local Fourier maxima via a
sum over all blocks, including the final incomplete block. -/
theorem long_compare (N L : ℕ) [Fact L.Prime] (hL : 25 * H N < L)
    (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N) (g a : ℕ → ℝ) (B : ℝ)
    (hw : ∀ x ≤ N, |w x| ≤ B) (ha : ∀ x ≤ N, |a x| ≤ B) :
    |boxSum N g w w w - boxSum N g a a a| ≤ longLoss N L g a B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hc (t : ℕ) (x : ZMod L) : |center N L t a x| ≤ B := by
    unfold center
    split
    next => exact ha _ (Nat.sub_le _ _)
    next => exact (abs_zero (α := ℝ)).le.trans hB
  have hw' (t : ℕ) (x : ZMod L) : |wing N L t w x| ≤ B :=
    hw _ (min_le_left _ _)
  have ha' (t : ℕ) (x : ZMod L) : |wing N L t a x| ≤ B :=
    ha _ (min_le_left _ _)
  rw [boxSum_eq N L hL hn hh, boxSum_eq N L hL hn hh, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [longLoss, mul_sum, sum_mul, sum_mul]
  refine sum_le_sum fun t _ => ?_
  exact kernel_compare (show 3 < L by omega) (onBand (H N) L g)
    (center N L t w) (wing N L t w) (wing N L t w)
    (center N L t a) (wing N L t a) (wing N L t a) (blockError N L a t) B
    (fun k => (blockError_spec N L a t k).1)
    (fun k => (blockError_spec N L a t k).2)
    (fun k => (blockError_spec N L a t k).2)
    (hc t) (hw' t) (ha' t) (hw' t)

end
end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable section

private lemma ap_char_lower {L : ℕ} [NeZero L] (k : ZMod L)
    (hk : 2 * k.val ≤ L) :
    4 * (k.val : ℝ) / L ≤ ‖ZMod.stdAddChar k - 1‖ := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hπ := Real.pi_pos
  have hk' : 2 * (k.val : ℝ) ≤ L := by exact_mod_cast hk
  let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / L
  have hχ : ZMod.stdAddChar k = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp]
    unfold θ
    push_cast
    congr 1
    ring
  rw [hχ, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hθ : θ / 2 ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hk' hπ.le]
  have hs := Real.mul_le_sin (x := θ / 2) (by unfold θ; positivity) hθ
  calc
    _ = 2 * (2 / Real.pi * (θ / 2)) := by unfold θ; field_simp; ring
    _ ≤ 2 * Real.sin (θ / 2) := by gcongr
    _ ≤ _ := le_abs_self _

private lemma ap_left_bound {L : ℕ} [NeZero L] (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ L) (k : ZMod L) (hk : 2 * k.val ≤ L) :
    ‖∑ n ∈ Ico (a + 1) (b + 1), ZMod.stdAddChar k ^ n‖ ≤
      (L : ℝ) * ((k.val : ℝ) + 1)⁻¹ := by
  have hχ : ‖ZMod.stdAddChar k‖ = 1 := Circle.norm_coe _
  by_cases hzero : k = 0
  · subst k
    calc
      _ ≤ ∑ _n ∈ Ico (a + 1) (b + 1), (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
        rw [norm_pow, hχ, one_pow]
      _ ≤ _ := by
        simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, ZMod.val_zero,
          Nat.cast_zero, zero_add, inv_one]
        exact_mod_cast (show b + 1 - (a + 1) ≤ L by omega)
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hpos : 1 ≤ (k.val : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero _).mpr hzero)
  let S := ∑ n ∈ Ico (a + 1) (b + 1), ZMod.stdAddChar k ^ n
  have ht : ‖S‖ * (4 * (k.val : ℝ) / L) ≤ 2 := by
    calc
      _ ≤ ‖S‖ * ‖ZMod.stdAddChar k - 1‖ :=
        mul_le_mul_of_nonneg_left (ap_char_lower k hk) (norm_nonneg _)
      _ = ‖ZMod.stdAddChar k ^ (b + 1) - ZMod.stdAddChar k ^ (a + 1)‖ := by
        rw [← norm_mul]
        unfold S
        rw [geom_sum_Ico_mul _ (Nat.add_le_add_right hab 1)]
      _ ≤ ‖ZMod.stdAddChar k ^ (b + 1)‖ + ‖ZMod.stdAddChar k ^ (a + 1)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hχ, one_pow, one_pow]; norm_num
  rw [← mul_div_assoc, div_le_iff₀ hL] at ht
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (k.val : ℝ) + 1)]
  change ‖S‖ * ((k.val : ℝ) + 1) ≤ (L : ℝ)
  nlinarith [mul_le_mul_of_nonneg_left hpos (norm_nonneg S)]

private lemma ap_geom_bound {L : ℕ} [NeZero L] (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ L) (k : ZMod L) :
    ‖∑ n ∈ Ico (a + 1) (b + 1), ZMod.stdAddChar k ^ n‖ ≤
      (L : ℝ) * (((k.val : ℝ) + 1)⁻¹ + (((-k).val : ℝ) + 1)⁻¹) := by
  rw [mul_add]
  by_cases hk : 2 * k.val ≤ L
  · exact (ap_left_bound a b hab hb k hk).trans (le_add_of_nonneg_right (by positivity))
  have hne : NeZero k := ⟨by intro h; simp [h] at hk⟩
  have hk' : 2 * (-k).val ≤ L := by rw [ZMod.val_neg_of_ne_zero]; omega
  have h := ap_left_bound a b hab hb (-k) hk'
  rw [AddChar.map_neg_eq_conj] at h
  simp only [← map_pow, ← map_sum, Complex.norm_conj] at h
  exact h.trans (le_add_of_nonneg_left (by positivity))

private lemma ap_harmonic (L : ℕ) [NeZero L] :
    (∑ k : ZMod L, ((k.val : ℝ) + 1)⁻¹) ≤ 1 + Real.log L := by
  refine le_trans ?_ (harmonic_le_one_add_log L)
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add, Nat.cast_one]
  apply le_of_eq
  apply sum_nbij' ZMod.val (fun n : ℕ => (n : ZMod L))
  · exact fun k _ => mem_range.mpr (ZMod.val_lt k)
  · exact fun _ _ => mem_univ _
  · exact fun k _ => ZMod.natCast_zmod_val k
  · exact fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn)
  · exact fun _ _ => rfl

private lemma ap_dft (h L : ℕ) [NeZero L] (hL : 2 * h < L)
    (d : ℕ) (hd : 0 < d) (r : ZMod L) :
    ZMod.dft (fun z => (onBand h L (fun v => if d ∣ v then 1 else 0) z : ℂ)) r =
      ∑ n ∈ Ico (h / d + 1) (2 * h / d + 1), ZMod.stdAddChar (r * -(d : ZMod L)) ^ n := by
  have hn (n : ℕ) : n ∈ Ico (h / d + 1) (2 * h / d + 1) ↔
      h < n * d ∧ n * d ≤ 2 * h := by
    rw [mem_Ico, Nat.add_one_le_iff, Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd,
      Nat.le_div_iff_mul_le hd]
  have hv (n : ℕ) (hn' : n ∈ Ico (h / d + 1) (2 * h / d + 1)) :
      ((↑(n * d) : ZMod L)).val = n * d :=
    ZMod.val_natCast_of_lt (((hn n).mp hn').2.trans_lt hL)
  let P : ZMod L → Prop := fun z => (h < z.val ∧ z.val ≤ 2 * h) ∧ d ∣ z.val
  let : DecidablePred P := by unfold P; infer_instance
  rw [ZMod.dft_apply]
  calc
    _ = ∑ z ∈ univ.filter P, ZMod.stdAddChar (-(z * r)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro z _
      by_cases hz : h < z.val ∧ z.val ≤ 2 * h <;> by_cases hdz : d ∣ z.val <;>
        simp [smul_eq_mul, onBand, hz, hdz]
    _ = _ := by
      symm
      apply sum_nbij' (fun n => (↑(n * d) : ZMod L)) (fun z => z.val / d)
      · intro n hn'
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        unfold P
        rw [hv n hn']
        exact ⟨(hn n).mp hn', dvd_mul_left d n⟩
      · intro z hz
        have hp := (mem_filter.mp hz).2
        rw [hn, Nat.div_mul_cancel hp.2]
        exact hp.1
      · intro n hn'
        rw [hv n hn', Nat.mul_div_cancel _ hd]
      · intro z hz
        rw [Nat.div_mul_cancel (mem_filter.mp hz).2.2, ZMod.natCast_zmod_val]
      · intro n _
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]
        congr 1
        ring

private lemma ap_geom_total (L : ℕ) [NeZero L] (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L) :
    (∑ k : ZMod L, ‖∑ n ∈ Ico (a + 1) (b + 1), ZMod.stdAddChar k ^ n‖) ≤
      (2 + 2 * Real.log L) * L := by
  have hsum := Equiv.sum_comp (Equiv.neg (ZMod L)) (fun k : ZMod L => ((k.val : ℝ) + 1)⁻¹)
  change (∑ k : ZMod L, (((-k).val : ℝ) + 1)⁻¹) =
    ∑ k : ZMod L, ((k.val : ℝ) + 1)⁻¹ at hsum
  refine (sum_le_sum fun k _ => ap_geom_bound a b hab hb k).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, hsum, mul_comm (2 + 2 * Real.log L)]
  exact mul_le_mul_of_nonneg_left (by linarith [ap_harmonic L]) (Nat.cast_nonneg L)

/-- A divisor restriction on the step band costs at most two harmonic sums. -/
theorem kernel_divisor_sharp (h L : ℕ) [Fact L.Prime] (hL : 25 * h < L)
    (d : ℕ) (hd : 0 < d) :
    kernelMass (onBand h L (fun v => if d ∣ v then 1 else 0)) ≤ 2 + 2 * Real.log L := by
  have hpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hlog : 0 ≤ Real.log L :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L))
  unfold kernelMass
  rw [div_le_iff₀ hpos]
  simp only [ap_dft h L (by omega) d hd]
  by_cases hdl : d < L
  · have hdn : (d : ZMod L) ≠ 0 :=
      (ZMod.val_ne_zero _).mp (by rw [ZMod.val_natCast_of_lt hdl]; omega)
    let e := Equiv.mulRight₀ (-(d : ZMod L)) (neg_ne_zero.mpr hdn)
    let G := fun k : ZMod L =>
      ‖∑ n ∈ Ico (h / d + 1) (2 * h / d + 1), ZMod.stdAddChar k ^ n‖
    change (∑ r : ZMod L, G (e r)) ≤ _
    rw [Equiv.sum_comp e G]
    exact ap_geom_total L (h / d) (2 * h / d) (Nat.div_le_div_right (by omega))
      ((Nat.div_le_self _ _).trans (by omega))
  · have hz : h / d = 0 := Nat.div_eq_of_lt (by omega)
    have hz' : 2 * h / d = 0 := Nat.div_eq_of_lt (by omega)
    simp only [hz, hz', Ico_self, sum_empty, norm_zero, sum_const_zero]
    positivity

theorem kernel_divisor (h L : ℕ) [Fact L.Prime] (hL : 25 * h < L)
    (d : ℕ) (hd : 0 < d) :
    kernelMass (onBand h L (fun v => if d ∣ v then 1 else 0)) ≤ 10 + 10 * Real.log L := by
  have hlog : 0 ≤ Real.log L :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L))
  linarith [kernel_divisor_sharp h L hL d hd]

end

end BilateralAnchor
