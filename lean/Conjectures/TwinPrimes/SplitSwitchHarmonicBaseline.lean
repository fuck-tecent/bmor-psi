import Mathlib
import Conjectures.Goldbach.LiLiuMissErhSplitPairCubicIndicator
import Conjectures.Goldbach.CubicTraceUniformCharacterPrefix
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.TwistedPrimes

/-!
The splitting weight is the sum of the quadratic sign and twice the
standard cubic trace. Both logarithmically weighted sums use the same
upper parameter. A discrete monotone-weight argument then covers every
subinterval without a factor counting the possible endpoints.
-/

open Finset
noncomputable section
namespace SplitHarmonic229

def roots (r : ℕ) : ℕ :=
  ((range r).filter (fun a => (a^3+1) % r = (4*a) % r)).card

def bias (r : ℕ) : ℝ := if roots r = 3 then 5 else -1

def z (r : ℕ) : ℝ :=
  if r.Prime ∧ r ≠ 229 then bias r * Real.log r else 0

def trm (r : ℕ) : ℂ :=
  if r.Prime ∧ r ≠ 229 then ((roots r : ℂ) - 1) * (Real.log r : ℂ) else 0

local instance fact229 : Fact (Nat.Prime 229) := ⟨by norm_num⟩

def quad : DirichletCharacter ℂ 229 :=
  (quadraticChar (ZMod 229)).ringHomComp (Int.castRingHom ℂ)

lemma quad_ne : quad ≠ 1 := by
  apply (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
    (Int.cast_injective (α := ℂ))).2
  apply quadraticChar_ne_one
  rw [ringChar.eq (ZMod 229) 229]
  decide

def qterm (r : ℕ) : ℂ :=
  if r.Prime then (Real.log r : ℂ) * quad (r : ZMod 229) else 0

def IdentityInput : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 229 →
    (if roots p = 3 then (1 : ℝ) else 0) =
      (1 + 2 * ((roots p : ℝ) - 1) + (jacobiSym (p : ℤ) 229 : ℝ)) / 6

lemma z_split (hi : IdentityInput) (p : ℕ) :
    (z p : ℂ) = 2 * trm p + qterm p := by
  by_cases hp : p.Prime
  · by_cases he : p = 229
    · subst p
      have hz : ((229 : ℕ) : ZMod 229) = 0 := (ZMod.natCast_eq_zero_iff ..).2 dvd_rfl
      simp only [z, trm, qterm, ne_eq, not_true_eq_false, and_false, ite_false, ite_eq_left hp, hz, MulChar.map_zero, mul_zero]
      simp
    have hq : quad (p : ZMod 229) = ((jacobiSym (p : ℤ) 229 : ℝ) : ℂ) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      simp [quad, MulChar.ringHomComp_apply, legendreSym]
    have h := hi p hp he
    have hb : bias p = 2 * ((roots p : ℝ) - 1) + (jacobiSym (p : ℤ) 229 : ℝ) := by
      unfold bias
      by_cases h3 : roots p = 3
      · rw [ite_eq_left h3] at h ⊢
        linarith
      · rw [ite_eq_right h3] at h ⊢
        linarith
    simp only [z, trm, qterm, ite_eq_left hp, ite_eq_left (And.intro hp he), hb, hq]
    push_cast
    ring
  · simp [z, trm, qterm, hp]

lemma trm_sum (y : ℕ) :
    (∑ p ∈ range (y+1), trm p) =
    ∑ p ∈ (Icc 2 y).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 229 * 1),
      ((roots p : ℂ) - 1) * (1 : DirichletCharacter ℂ 1) (p : ZMod 1) *
        (Real.log p : ℂ) := by
  have hs : (range (y+1)).filter (fun p => p.Prime ∧ p ≠ 229) =
      (Icc 2 y).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 229 * 1) := by
    ext p
    simp only [mem_filter, mem_range, mem_Icc, mul_one]
    by_cases hp : p.Prime
    · rw [Nat.prime_dvd_prime_iff_eq hp fact229.out]
      simp [hp, hp.two_le]
    · simp [hp]
  unfold trm
  rw [← sum_filter, hs]
  apply sum_congr rfl
  intro p _
  have hu : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 :=
    congrFun (DirichletCharacter.modOne_eq_one (χ := (1 : DirichletCharacter ℂ 1))) p
  rw [hu, mul_one]

def TraceInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b ≥ N, ∀ y : ℕ, 2 ≤ y → y ≤ b →
    ‖∑ p ∈ range (y+1), trm p‖ ≤
      C * Real.sqrt b * Real.log (229 * (b : ℝ))^2

def QuadInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ b y : ℕ, 2 ≤ y → y ≤ b →
    ‖∑ p ∈ range (y+1), qterm p‖ ≤
      C * Real.sqrt b * Real.log (458 * (b : ℝ))^2

def initial (n : ℕ) : ℝ := ∑ p ∈ range (n+1), z p

lemma initial_estimate (hi : IdentityInput) (ht : TraceInput) (hq : QuadInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b ≥ N, ∀ y : ℕ, 2 ≤ y → y ≤ b →
      |initial y| ≤ C * Real.sqrt b * Real.log (458 * (b : ℝ))^2 := by
  obtain ⟨T,hT,N,htr⟩ := ht
  obtain ⟨Q,hQ,hqu⟩ := hq
  refine ⟨2*T+Q, by positivity, N, ?_⟩
  intro b hb y hy hyb
  have hb2 : 2 ≤ (b : ℝ) := by exact_mod_cast le_trans hy hyb
  have hlog : Real.log (229 * (b : ℝ))^2 ≤ Real.log (458 * (b : ℝ))^2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) (by linarith)) 2
  have hs : (initial y : ℂ) =
      2 * (∑ p ∈ range (y+1), trm p) + ∑ p ∈ range (y+1), qterm p := by
    unfold initial
    rw [Complex.ofReal_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun p _ => z_split hi p)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ 2 * (T * Real.sqrt b * Real.log (229 * (b : ℝ))^2) +
        Q * Real.sqrt b * Real.log (458 * (b : ℝ))^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (htr b hb y hy hyb) (by norm_num))
        (hqu b y hy hyb)
    _ ≤ 2 * (T * Real.sqrt b * Real.log (458 * (b : ℝ))^2) +
        Q * Real.sqrt b * Real.log (458 * (b : ℝ))^2 := by gcongr
    _ = _ := by ring

def weight (n : ℕ) : ℝ := (((n : ℝ)-1) * Real.log n)⁻¹

lemma weight_pos {n : ℕ} (hn : 2 ≤ n) : 0 < weight n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact inv_pos.mpr (mul_pos (sub_pos.mpr hn') (Real.log_pos hn'))

lemma weight_step {n : ℕ} (hn : 2 ≤ n) : weight (n+1) ≤ weight n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hle : (n : ℝ) ≤ ((n+1:ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  unfold weight
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hn') (Real.log_pos hn'))
    (mul_le_mul (sub_le_sub hle (le_refl 1)) (Real.log_le_log (by linarith) hle)
      (Real.log_pos hn').le (by linarith))

lemma weight_le {n : ℕ} (hn : 2 ≤ n) : weight n ≤ 4 / (n : ℝ) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 1/2 ≤ Real.log (n : ℝ) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn')
  unfold weight
  rw [← one_div, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ n by linarith))
    (sub_nonneg.mpr hlog)]

/-- Keep the boundary term inside the induction so both endpoints can move. -/
lemma abel_estimate {Y Z : ℕ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) {M : ℝ}
    (h : ∀ n, Y ≤ n → n ≤ Z → |initial n| ≤ M) :
    |∑ p ∈ Ioc Y Z, z p * weight p| ≤ 2 * M * weight Y := by
  have aux (k : ℕ) (hk : Y ≤ k) (hkZ : k ≤ Z) :
      |(∑ p ∈ Ioc Y k, z p * weight p) - initial k * weight k| ≤
        M * (2 * weight Y - weight k) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Ioc_self, sum_empty, zero_sub, abs_neg, abs_mul,
        abs_of_pos (weight_pos hY), two_mul, add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_right (h Y le_rfl hkZ) (weight_pos hY).le
    | succ k hk ih =>
      have hk' := le_trans hY hk
      have hkZ' : k ≤ Z := by omega
      have hi : initial (k+1) = initial k + z (k+1) := sum_range_succ z (k+1)
      rw [sum_Ioc_succ_top hk, hi]
      calc
        _ = |((∑ p ∈ Ioc Y k, z p * weight p) - initial k * weight k) +
              initial k * (weight k - weight (k+1))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ M * (2 * weight Y - weight k) + M * (weight k - weight (k+1)) := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (weight_step hk'))]
          exact add_le_add (ih hkZ') (mul_le_mul_of_nonneg_right (h k hk hkZ')
            (sub_nonneg.mpr (weight_step hk')))
        _ = _ := by ring
  have hw := weight_pos (le_trans hY hYZ)
  have hu := abs_sub_le (∑ p ∈ Ioc Y Z, z p * weight p) (initial Z * weight Z) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_pos hw] at hu
  linarith only [hu, aux Z hYZ le_rfl, mul_le_mul_of_nonneg_right (h Z hYZ le_rfl) hw.le]

lemma restore {Y Z : ℕ} (hY : 2 ≤ Y) :
    (∑ p ∈ (Ioc Y Z).filter (fun p => p.Prime ∧ 2 < p ∧ p ≠ 229),
       bias p / ((p : ℝ)-1)) =
    ∑ p ∈ Ioc Y Z, z p * weight p := by
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  have hp2 := lt_of_le_of_lt hY (mem_Ioc.mp hp).1
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  simp only [hp2, true_and, z, weight]
  split
  · field_simp [(Real.log_pos hp').ne', (sub_pos.mpr hp').ne']
  · simp

/-- sqrt Z * X^(1/5) ≤ Y from the two integer inequalities in the task. -/
lemma size_bound (X Y Z : ℕ) (hX : 3 ≤ X) (hXY : X^9 ≤ Y^20)
    (hZX : Z^100 ≤ X^49) :
    Real.sqrt Z * (X : ℝ) ^ (1/5 : ℝ) ≤ (Y : ℝ) := by
  have hX1 : 1 ≤ X := by omega
  have hZ2 : Z^2 ≤ X := by
    apply le_of_pow_le_pow_left₀ (by decide : (50 : ℕ) ≠ 0) (Nat.zero_le X)
    rw [← pow_mul]
    exact hZX.trans (pow_le_pow_right₀ hX1 (by decide : (49 : ℕ) ≤ 50))
  have hZr : (Z : ℝ)^2 ≤ X := by exact_mod_cast hZ2
  have hroot : (Real.sqrt Z)^4 ≤ (X : ℝ) := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg Z)]
    exact hZr
  have hpow : ((X : ℝ) ^ (1/5 : ℝ))^5 = X := by
    simpa using Real.rpow_inv_natCast_pow (x := (X : ℝ)) (Nat.cast_nonneg X)
      (by decide : (5:ℕ) ≠ 0)
  apply le_of_pow_le_pow_left₀ (by decide : (20 : ℕ) ≠ 0) (Nat.cast_nonneg Y)
  rw [mul_pow]
  calc
    _ = ((Real.sqrt Z)^4)^5 * (((X : ℝ) ^ (1/5 : ℝ))^5)^4 := by ring
    _ ≤ (X : ℝ)^5 * (X : ℝ)^4 := by rw [hpow]; gcongr
    _ = (X : ℝ)^9 := by ring
    _ ≤ _ := by exact_mod_cast hXY

lemma absorb (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 < X →
      (Real.log X)^2 * (Real.log X)^A ≤ K * X ^ (1/5 : ℝ) := by
  let e : ℝ := (1/5)/(2+A)
  have he : 0 < e := by unfold e; positivity
  refine ⟨(1/e)^(2+A), by positivity, ?_⟩
  intro X hX
  have hx : 0 < X := by linarith
  have hl := Real.log_pos hX
  calc
    _ = (Real.log X)^(2+A) := by rw [Real.rpow_add hl, Real.rpow_two]
    _ ≤ (X^e/e)^(2+A) :=
      Real.rpow_le_rpow hl.le (Real.log_le_rpow_div hx.le he) (by positivity)
    _ = _ := by
      rw [show X^e/e = (1/e)*X^e by ring, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hx.le, show e*(2+A) = (1/5:ℝ) from div_mul_cancel₀ _ (by positivity)]

lemma log_bound (D X Z : ℕ) (hD : 1 ≤ D) (hX : 3 ≤ X) (hZ : 2 ≤ Z)
    (hZX : Z^100 ≤ X^49) :
    Real.log (458 * ((D*Z : ℕ) : ℝ))^2 ≤
      (458 * (D : ℝ) + 1)^2 * Real.log (X : ℝ)^2 := by
  have hZle : Z ≤ X := by
    apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (Nat.zero_le X)
    exact hZX.trans (pow_le_pow_right₀ (by omega : 1 ≤ X) (by decide : (49:ℕ) ≤ 100))
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hl : 1 ≤ Real.log (X : ℝ) :=
    le_trans (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hXr)
  rw [Nat.cast_mul, ← mul_pow, ← mul_assoc]
  apply pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) _ 2
  rw [Real.log_mul (by positivity) (by positivity)]
  have hz := Real.log_le_log (by linarith : (0:ℝ) < Z) (by exact_mod_cast hZle : (Z:ℝ) ≤ X)
  have hd := Real.log_le_sub_one_of_pos (by positivity : 0 < 458 * (D : ℝ))
  nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 458 * (D : ℝ))]

lemma finish (hi : IdentityInput) (ht : TraceInput) (hq : QuadInput) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ∀ Y Z : ℕ, X^9 ≤ Y^20 → Y ≤ Z → Z^100 ≤ X^49 →
        |∑ r ∈ (Ioc Y Z).filter (fun r => r.Prime ∧ 2 < r ∧ r ≠ 229),
          bias r / ((r:ℝ)-1)| ≤ C / Real.log (X:ℝ)^A := by
  intro A hA
  obtain ⟨P,hP,N,hpre⟩ := initial_estimate hi ht hq
  obtain ⟨K,hK,hab⟩ := absorb A hA
  let D := N + 1
  have hD : 1 ≤ D := by unfold D; omega
  let R := P * Real.sqrt D * (458 * (D : ℝ) + 1)^2
  have hR : 0 < R := by unfold R; positivity
  refine ⟨8 * R * K, by positivity, ?_⟩
  intro X hX Y Z hXY hYZ hZX
  have hY : 2 ≤ Y := by
    by_contra! hy
    have hl : 3^9 ≤ Y^20 := (Nat.pow_le_pow_left hX 9).trans hXY
    have hu : Y^20 ≤ 1^20 := Nat.pow_le_pow_left (by omega) _
    exact (by decide : ¬ (3:ℕ)^9 ≤ 1^20) (hl.trans hu)
  have hZ := hY.trans hYZ
  have hXr : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hYr : 0 < (Y : ℝ) := by positivity
  have hDZ : Z ≤ D * Z := Nat.le_mul_of_pos_left Z hD
  have hN : N ≤ D * Z := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right D (by omega))
  let M := P * Real.sqrt ((D*Z:ℕ):ℝ) * Real.log (458 * ((D*Z:ℕ):ℝ))^2
  have hM : 0 ≤ M := by unfold M; positivity
  have hl := Real.log_pos hXr
  have ha : M * Real.log (X:ℝ)^A ≤ R * K * Y := by
    calc
      _ ≤ P * Real.sqrt ((D*Z:ℕ):ℝ) *
          ((458 * (D : ℝ) + 1)^2 * Real.log (X:ℝ)^2) * Real.log (X:ℝ)^A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_bound D X Z hD hX hZ hZX)
          (by positivity)) (by positivity)
      _ = R * Real.sqrt Z * (Real.log (X:ℝ)^2 * Real.log (X:ℝ)^A) := by
        unfold R
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg D)]
        ring
      _ ≤ R * Real.sqrt Z * (K * (X:ℝ)^(1/5:ℝ)) :=
        mul_le_mul_of_nonneg_left (hab X hXr) (by positivity)
      _ = R * K * (Real.sqrt Z * (X:ℝ)^(1/5:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (size_bound X Y Z hX hXY hZX) (by positivity)
  rw [restore hY]
  calc
    _ ≤ 2*M*weight Y := abel_estimate hY hYZ
      (fun n hn hnZ => hpre (D*Z) hN n (hY.trans hn) (hnZ.trans hDZ))
    _ ≤ 2*M*(4 / (Y:ℝ)) := mul_le_mul_of_nonneg_left (weight_le hY) (by positivity)
    _ = 8*M / (Y:ℝ) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ hYr (by positivity)]
      linarith only [ha]

/-- Apply the three estimates with their published quantifiers. -/
lemma transfer
    (hI : by
      classical
      exact
        let rootCount : ℕ → ℕ := fun p =>
          ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
        rootCount 229 = 2 ∧
        ∀ (p : ℕ), p.Prime → p ≠ 229 →
          (rootCount p = 0 ∨ rootCount p = 1 ∨ rootCount p = 3) ∧
          (if rootCount p = 3 then (1 : ℝ) else 0) =
            (1 + 2 * ((rootCount p : ℝ) - 1) + (jacobiSym (p : ℤ) 229 : ℝ)) / 6)
    (hT : by
      classical
      exact
        let t := fun p : ℕ =>
          (((Finset.range p).filter fun x => (x^3+1) % p = (4*x) % p).card : ℂ) - 1
        ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
          ∀ q : ℕ, [NeZero q] → (q : ℝ) ≤ (Real.log X)^A →
          ∀ χ : DirichletCharacter ℂ q, ∀ y : ℕ, 2 ≤ y → y ≤ X →
          ‖∑ p ∈ (Finset.Icc 2 y).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 229*q),
            t p * χ p * (Real.log p : ℂ)‖ ≤ C * Real.sqrt X * Real.log (229*(q : ℝ)*X)^2)
    (hQ : ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b n : ℕ),
          χ ≠ 1 → 3 ≤ n → n ≤ b+1 →
          ‖∑ m ∈ range n, (if m.Prime then (Real.log (m:ℝ):ℂ)*χ (m:ZMod q) else 0)‖ ≤ C*Real.sqrt b*(Real.log (2*(q:ℝ)*b))^2)
    : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ∀ Y Z : ℕ, X^9 ≤ Y^20 → Y ≤ Z → Z^100 ≤ X^49 →
        |∑ r ∈ (Ioc Y Z).filter (fun r => r.Prime ∧ 2 < r ∧ r ≠ 229),
          bias r / ((r:ℝ)-1)| ≤ C / Real.log (X:ℝ)^A := by
  classical
  have hi : IdentityInput := by
    intro p hp he
    exact (hI.2 p hp he).2
  have ht : TraceInput := by
    obtain ⟨C,hC,N,h⟩ := hT 1 (by norm_num)
    refine ⟨C,hC,max 3 N,?_⟩
    intro b hb y hy hyb
    have h3 : (3:ℝ) ≤ b := by exact_mod_cast le_trans (le_max_left 3 N) hb
    have hu : ((1:ℕ) : ℝ) ≤ Real.log (b:ℝ) ^ (1:ℝ) := by
      rw [Nat.cast_one, Real.rpow_one]
      exact le_trans (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) h3)
    rw [trm_sum]
    simpa only [roots, Nat.cast_one, mul_one] using
      h b ((le_max_right 3 N).trans hb) 1 hu 1 y hy hyb
  have hq : QuadInput := by
    obtain ⟨C,hC,h⟩ := hQ
    refine ⟨C,hC,?_⟩
    intro b y hy hyb
    have h' := h quad b (y+1) quad_ne (by omega) (by omega)
    rw [show 2 * ((229:ℕ) : ℝ) = 458 by norm_num] at h'
    exact h'
  exact finish hi ht hq

end SplitHarmonic229
end

theorem Conjectures.TwinPrimes.SplitSwitchHarmonicBaseline : (by
  classical
  exact
    let t := fun r : ℕ =>
      ((Finset.range r).filter (fun a => (a^3+1) % r = (4*a) % r)).card
    let b := fun r : ℕ => if t r = 3 then (5:ℝ) else -1
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ∀ Y Z : ℕ, X^9 ≤ Y^20 → Y ≤ Z → Z^100 ≤ X^49 →
        |∑ r ∈ (Finset.Ioc Y Z).filter (fun r => r.Prime ∧ 2 < r ∧ r ≠ 229),
          b r / ((r:ℝ)-1)| ≤ C / Real.log (X:ℝ)^A) := by
  exact SplitHarmonic229.transfer
    Conjectures.Goldbach.LiLiuMissErhSplitPairCubicIndicator
    Conjectures.Goldbach.CubicTraceUniformCharacterPrefix
    GoldbachPowers113.Twist.theta_prefix
