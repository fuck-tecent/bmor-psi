import Mathlib

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

theorem typeI_vaughan_cofactor_exp_lower {X i : ℕ} (hX : 0 < X) (hi : i ≤ Nat.log 2 X.sqrt)
    (u : ℝ) (hbig : Real.exp (2 * (u + 1)) ≤ (X : ℝ)) :
    let L : ℕ := 2 ^ (i + 1) - 1
    Real.exp u ≤ (X : ℝ) / L := by
  intro L
  have hpow : (2 : ℕ) ^ i ≤ X.sqrt :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
      (Nat.pow_log_le_self 2 (Nat.sqrt_pos.mpr hX).ne')
  have hL0 : 0 < L := by
    change 0 < 2 ^ (i + 1) - 1
    rw [pow_succ]
    have hpow₀ : 0 < (2 : ℕ) ^ i := pow_pos (by decide) _
    omega
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL0
  have hL : (L : ℝ) ≤ 2 * (X.sqrt : ℝ) := by
    have hNat : L ≤ 2 * X.sqrt := by
      change 2 ^ (i + 1) - 1 ≤ 2 * X.sqrt
      rw [pow_succ]
      omega
    exact_mod_cast hNat
  have hLsq : (L : ℝ) ^ 2 ≤ 4 * (X : ℝ) := calc
    _ ≤ (2 * (X.sqrt : ℝ)) ^ 2 := pow_le_pow_left₀ hLpos.le hL _
    _ = 4 * (X.sqrt : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sqrt_le' X) (by norm_num)
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXsq : 4 * Real.exp u ^ 2 ≤ (X : ℝ) := calc
    _ = (2 * Real.exp u) ^ 2 := by ring
    _ ≤ (Real.exp 1 * Real.exp u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le) _
    _ = Real.exp (2 * (u + 1)) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      apply congrArg Real.exp
      push_cast
      ring
    _ ≤ _ := hbig
  apply (le_div_iff₀ hLpos).mpr
  apply (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).mp
  calc
    _ = (L : ℝ) ^ 2 * Real.exp u ^ 2 := by ring
    _ ≤ (4 * (X : ℝ)) * Real.exp u ^ 2 := mul_le_mul_of_nonneg_right hLsq (by positivity)
    _ = (X : ℝ) * (4 * Real.exp u ^ 2) := by ring
    _ ≤ (X : ℝ) ^ 2 := by
      rw [pow_two (X : ℝ)]
      exact mul_le_mul_of_nonneg_left hXsq (Nat.cast_nonneg _)

def typeIVaughanLogBudget (s : ℕ) (p P : ℝ) : ℝ :=
  let Z := p + ((P + 1) + ((P + 1) + 2) ^ 7 + 2) ^ 9
  let b := (2 * P + Z + 1 + 2) ^ 7
  let n₀ := P * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)
  1 + ((P + 2) ^ 5 + P + 21 * p) + (b + 1) * (n₀ + 1) + n₀ + 2 * P + 2 * s * P

private theorem typeI_log_budget_arithmetic {b N P c loss t : ℝ}
    (hb : 0 ≤ b) (hN : 0 ≤ N) (hP : 0 ≤ P) (hc : 0 ≤ c) (hloss : 0 ≤ loss)
    (ht : t = 1 + loss + (b + 1) * (N + 1) + N + 2 * P + c) :
    1 ≤ t ∧ P ≤ t ∧ c ≤ t ∧ b + 1 ≤ t ∧
      (b + 1) * N + P ≤ t ∧ P + N + (b + 1) * N + P ≤ t ∧ loss ≤ t := by
  have hprod : 0 ≤ (b + 1) * N := by positivity
  simp only [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hb, hN, hP, hc, hloss, hprod]

theorem typeI_vaughan_log_budget {s n l : ℕ} {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hn : (n : ℝ) ≤ P) (hl : (l : ℝ) ≤ Real.exp P) :
    let Z := p + ((P + 1) + ((P + 1) + 2) ^ 7 + 2) ^ 9
    let B := ⌈Real.exp ((2 * P + Z + 1 + 2) ^ 7)⌉₊
    let N := n * (s + 1) * 2 ^ s
    let A := B ^ N
    let t := typeIVaughanLogBudget s p P
    1 ≤ t ∧ (n : ℝ) ≤ t ∧ (2 : ℝ) * s * n ≤ t ∧ (B : ℝ) ≤ Real.exp t ∧
      ((A * l : ℕ) : ℝ) ≤ Real.exp t ∧ (l : ℝ) * N * A * Real.exp P ≤ Real.exp t ∧
      Real.exp (-t) ≤ Real.exp (-((P + 2) ^ 5 + P + 21 * p)) := by
  intro Z B N A t
  let b := (2 * P + Z + 1 + 2) ^ 7
  let n₀ := P * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)
  let loss := (P + 2) ^ 5 + P + 21 * p
  have hb : 0 ≤ b := by
    dsimp [b, Z]
    positivity
  have hn₀ : 0 ≤ n₀ := by
    dsimp [n₀]
    positivity
  have hloss : 0 ≤ loss := by
    dsimp [loss]
    positivity
  have ht : t = 1 + loss + (b + 1) * (n₀ + 1) + n₀ + 2 * P + 2 * s * P := rfl
  have hN : (N : ℝ) ≤ n₀ := by
    dsimp [N, n₀]
    push_cast
    gcongr
  have hB : (B : ℝ) ≤ Real.exp (b + 1) := calc
    _ ≤ Real.exp b + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    _ ≤ 2 * Real.exp b := by linarith only [Real.one_le_exp hb]
    _ ≤ Real.exp (b + 1) := by
      rw [Real.exp_add, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
  have hA : (A : ℝ) ≤ Real.exp ((b + 1) * n₀) := calc
    _ ≤ Real.exp (b + 1) ^ N := by
      simp only [A, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg B) hB _
    _ = Real.exp ((N : ℝ) * (b + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [mul_comm (b + 1)]
      exact mul_le_mul_of_nonneg_right hN (by positivity)
  have hNexp : (N : ℝ) ≤ Real.exp n₀ := hN.trans (by linarith only [Real.add_one_le_exp n₀])
  have hcard : (2 : ℝ) * s * n ≤ 2 * s * P := by gcongr
  obtain ⟨ht1, htP, htc, htb, htA, htError, htLoss⟩ := typeI_log_budget_arithmetic hb hn₀ hP
    (by positivity : 0 ≤ (2 : ℝ) * s * P) hloss ht
  have hAl : ((A * l : ℕ) : ℝ) ≤ Real.exp ((b + 1) * n₀ + P) := by
    rw [Nat.cast_mul, Real.exp_add]
    gcongr
  have hError : (l : ℝ) * N * A * Real.exp P ≤ Real.exp (P + n₀ + (b + 1) * n₀ + P) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    gcongr
  exact ⟨ht1, hn.trans htP, hcard.trans htc, hB.trans (Real.exp_le_exp.mpr htb),
    hAl.trans (Real.exp_le_exp.mpr htA), hError.trans (Real.exp_le_exp.mpr htError),
    Real.exp_le_exp.mpr (neg_le_neg htLoss)⟩

end PrimeUniformity

end

section
namespace PrimeUniformity

open scoped BigOperators

def arithmeticLowCutoff {R : Type*} [Zero R] (U : ℕ) (f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

def arithmeticHighCutoff {R : Type*} [Zero R] (U : ℕ) (f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  ⟨fun n => if U < n then f n else 0, by simp⟩

theorem arithmeticLowCutoff_apply {R : Type*} [Zero R] (U : ℕ)
    (f : ArithmeticFunction R) (n : ℕ) :
    arithmeticLowCutoff U f n = if n ≤ U then f n else 0 :=
  rfl

theorem arithmeticHighCutoff_apply {R : Type*} [Zero R] (U : ℕ)
    (f : ArithmeticFunction R) (n : ℕ) :
    arithmeticHighCutoff U f n = if U < n then f n else 0 :=
  rfl

theorem arithmeticLowCutoff_add_highCutoff {R : Type*} [AddMonoid R] (U : ℕ)
    (f : ArithmeticFunction R) :
    arithmeticLowCutoff U f + arithmeticHighCutoff U f = f := by
  ext n
  by_cases hn : n ≤ U
  · simp [arithmeticLowCutoff_apply, arithmeticHighCutoff_apply, hn, not_lt_of_ge hn]
  · simp [arithmeticLowCutoff_apply, arithmeticHighCutoff_apply, hn, lt_of_not_ge hn]

noncomputable def vaughanTypeICoefficient (U V : ℕ) : ArithmeticFunction ℝ :=
  arithmeticLowCutoff U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
    arithmeticLowCutoff V ArithmeticFunction.vonMangoldt

noncomputable def vaughanTypeIIRight (V : ℕ) : ArithmeticFunction ℝ :=
  arithmeticHighCutoff V ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta

theorem vonMangoldt_eq_vaughan (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      arithmeticLowCutoff U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log +
        arithmeticLowCutoff V ArithmeticFunction.vonMangoldt -
        vaughanTypeICoefficient U V * ArithmeticFunction.zeta +
        arithmeticHighCutoff U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          vaughanTypeIIRight V := by
  let M : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  let Z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  let F := ArithmeticFunction.vonMangoldt
  let M₀ := arithmeticLowCutoff U M
  let M₁ := arithmeticHighCutoff U M
  let F₀ := arithmeticLowCutoff V F
  let F₁ := arithmeticHighCutoff V F
  have hM : M₀ + M₁ = M := arithmeticLowCutoff_add_highCutoff U M
  have hF : F₀ + F₁ = F := arithmeticLowCutoff_add_highCutoff V F
  have hMZ : M * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hFZ : F * Z = ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  have hM₁Z : M₁ * Z = 1 - M₀ * Z := by
    calc
      _ = (M₀ + M₁) * Z - M₀ * Z := by ring
      _ = _ := by rw [hM, hMZ]
  have hcross : M₁ * (F₀ * Z) = F₀ - (M₀ * F₀) * Z := by
    calc
      _ = (M₁ * Z) * F₀ := by ring
      _ = _ := by rw [hM₁Z]; ring
  change F = M₀ * ArithmeticFunction.log + F₀ - (M₀ * F₀) * Z + M₁ * (F₁ * Z)
  calc
    F = M * (F * Z) := by rw [hFZ]; exact ArithmeticFunction.moebius_mul_log_eq_vonMangoldt.symm
    _ = M₀ * (F * Z) + M₁ * (F * Z) := by rw [← add_mul, hM]
    _ = M₀ * ArithmeticFunction.log + (M₁ * (F₀ * Z) + M₁ * (F₁ * Z)) := by
      congr 1
      · rw [hFZ]
      · rw [← hF]; ring
    _ = _ := by rw [hcross]; ring

theorem vaughanTypeICoefficient_eq_zero_of_cutoff_lt {U V n : ℕ} (hn : U * V < n) :
    vaughanTypeICoefficient U V n = 0 := by
  rw [vaughanTypeICoefficient, ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases h₁ : x.1 ≤ U
  · have h₂ : ¬ x.2 ≤ V := by
      intro h₂
      apply (not_le_of_gt hn)
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1]
      exact Nat.mul_le_mul h₁ h₂
    simp [arithmeticLowCutoff_apply, h₂]
  · simp [arithmeticLowCutoff_apply, h₁]

theorem abs_vaughanTypeICoefficient_le_log (U V n : ℕ) :
    |vaughanTypeICoefficient U V n| ≤ Real.log (n : ℝ) := by
  rw [vaughanTypeICoefficient, ArithmeticFunction.mul_apply]
  calc
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal,
        |arithmeticLowCutoff U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.1 *
          arithmeticLowCutoff V ArithmeticFunction.vonMangoldt x.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2 := by
      apply Finset.sum_le_sum
      intro x _
      have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := x.2)
      by_cases h₁ : x.1 ≤ U
      · by_cases h₂ : x.2 ≤ V
        · have hM : |((ArithmeticFunction.moebius x.1 : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := x.1))
          simp only [arithmeticLowCutoff_apply, if_pos h₁, if_pos h₂,
            ArithmeticFunction.intCoe_apply, abs_mul, abs_of_nonneg hΛ]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hΛ
        · simpa only [arithmeticLowCutoff_apply, if_neg h₂, mul_zero, abs_zero] using hΛ
      · simpa only [arithmeticLowCutoff_apply, if_neg h₁, zero_mul, abs_zero] using hΛ
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ j => ArithmeticFunction.vonMangoldt j),
        ArithmeticFunction.vonMangoldt_sum]

theorem vaughanTypeIIRight_eq_zero_of_le_cutoff {V n : ℕ} (hn : n ≤ V) :
    vaughanTypeIIRight V n = 0 := by
  rw [vaughanTypeIIRight, ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have hdiv := Nat.mem_divisors.mp hm
  have hmV : m ≤ V := (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1).trans hn
  simp [arithmeticHighCutoff_apply, not_lt_of_ge hmV]

theorem vaughanTypeIIRight_bounds (V n : ℕ) :
    0 ≤ vaughanTypeIIRight V n ∧ vaughanTypeIIRight V n ≤ Real.log (n : ℝ) := by
  rw [vaughanTypeIIRight, ArithmeticFunction.coe_mul_zeta_apply,
    ← ArithmeticFunction.vonMangoldt_sum]
  have hbound (m : ℕ) :
      0 ≤ arithmeticHighCutoff V ArithmeticFunction.vonMangoldt m ∧
        arithmeticHighCutoff V ArithmeticFunction.vonMangoldt m ≤
          ArithmeticFunction.vonMangoldt m := by
    by_cases hm : V < m <;>
      simp [arithmeticHighCutoff_apply, hm, ArithmeticFunction.vonMangoldt_nonneg]
  exact ⟨Finset.sum_nonneg fun m _ => (hbound m).1, Finset.sum_le_sum fun m _ => (hbound m).2⟩

theorem sum_map_convolution_eq_bilinear {R S : Type*} [Semiring R] [Semiring S]
    (j : R →+* S)
    (X : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 X)
    (f g : ArithmeticFunction R) (F : ℕ → S) :
    (∑ n ∈ A, j ((f * g) n) * F n) =
      ∑ d ∈ Finset.Ioc 0 X, ∑ m ∈ Finset.Ioc 0 X,
        if d * m ∈ A then j (f d) * j (g m) * F (d * m) else 0 := by
  let B := Finset.Ioc 0 X
  let P := (B ×ˢ B).filter (fun a : ℕ × ℕ => a.1 * a.2 ∈ A)
  let val (a : ℕ × ℕ) := a.1 * a.2
  let term (a : ℕ × ℕ) := j (f a.1) * j (g a.2) * F (val a)
  have he : (∑ a ∈ P, term a) =
      ∑ d ∈ B, ∑ m ∈ B, if d * m ∈ A then j (f d) * j (g m) * F (d * m) else 0 := by
    simp only [P, Finset.sum_filter, Finset.sum_product, term, val]
  rw [← he]
  have hmap : ∀ a ∈ P, val a ∈ A := fun _ ha => (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap term]
  apply Finset.sum_congr rfl
  intro n hn
  have hpos := (Finset.mem_Ioc.mp (hA hn)).1
  have hle := (Finset.mem_Ioc.mp (hA hn)).2
  have hset : P.filter (fun a => val a = n) = n.divisorsAntidiagonal := by
    ext a
    simp only [P, val, Finset.mem_filter, Finset.mem_product, B, Finset.mem_Ioc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · intro ha
      exact ⟨ha.2, hpos.ne'⟩
    · rintro ⟨hprod, hn₀⟩
      have ha : 0 < a.1 * a.2 := hprod.symm ▸ hpos
      have ha₁ : 0 < a.1 := Nat.pos_of_ne_zero (fun h => by simpa [h] using ha)
      have ha₂ : 0 < a.2 := Nat.pos_of_ne_zero (fun h => by simpa [h] using ha)
      have h₁ : a.1 ≤ n := hprod ▸ Nat.le_mul_of_pos_right _ ha₂
      have h₂ : a.2 ≤ n := hprod ▸ Nat.le_mul_of_pos_left _ ha₁
      exact ⟨⟨⟨⟨ha₁, h₁.trans hle⟩, ha₂, h₂.trans hle⟩, hprod.symm ▸ hn⟩, hprod⟩
  rw [ArithmeticFunction.mul_apply, map_sum, Finset.sum_mul, hset]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [term, val, (Nat.mem_divisorsAntidiagonal.mp ha).1, map_mul]

theorem sum_convolution_eq_bilinear {R : Type*} [Semiring R]
    (X : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 X)
    (f g : ArithmeticFunction R) (F : ℕ → R) :
    (∑ n ∈ A, (f * g) n * F n) =
      ∑ d ∈ Finset.Ioc 0 X, ∑ m ∈ Finset.Ioc 0 X,
        if d * m ∈ A then f d * g m * F (d * m) else 0 :=
  sum_map_convolution_eq_bilinear (RingHom.id R) X A hA f g F

end PrimeUniformity

end

section
namespace PrimeUniformity

open scoped BigOperators

noncomputable def primeWeight (n : ℤ) : ℝ :=
  if n.toNat.Prime then Real.log (n : ℝ) else 0

noncomputable def cramerPrimeSet (Q : ℕ) : Finset ℕ :=
  (Finset.range (Q + 1)).filter Nat.Prime

noncomputable def cramerNormalization (Q : ℕ) : ℝ :=
  ∏ p ∈ cramerPrimeSet Q, (1 - 1 / (p : ℝ))⁻¹

noncomputable def cramerWeight (Q : ℕ) (n : ℤ) : ℝ := by
  classical
  exact if ∀ p ∈ cramerPrimeSet Q, ¬ (p : ℤ) ∣ n then cramerNormalization Q else 0

noncomputable def primeUniformityCutoff (X : ℕ) : ℕ :=
  ⌊Real.exp (Real.log (X : ℝ) ^ (1 / 10 : ℝ))⌋₊

noncomputable def cyclicWeight (X p : ℕ) (w : ℤ → ℝ) (x : ZMod p) : ℂ :=
  if 1 ≤ x.val ∧ x.val ≤ X then (w (x.val : ℤ) : ℂ) else 0

theorem cyclicWeight_intCast {X p : ℕ} (hXp : X < p) (w : ℤ → ℝ) {n : ℤ}
    (hn : 1 ≤ n) (hnX : n ≤ (X : ℤ)) :
    cyclicWeight X p w (n : ZMod p) = (w n : ℂ) := by
  letI : NeZero p := ⟨(Nat.zero_lt_of_lt hXp).ne'⟩
  have hX : (X : ℤ) < (p : ℤ) := by exact_mod_cast hXp
  have hv : ((n : ZMod p).val : ℤ) = n := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (hnX.trans_lt hX)]
  have hlo : 1 ≤ (n : ZMod p).val := by
    exact_mod_cast (show (1 : ℤ) ≤ ((n : ZMod p).val : ℤ) by rw [hv]; exact hn)
  have hhi : (n : ZMod p).val ≤ X := by
    exact_mod_cast (show ((n : ZMod p).val : ℤ) ≤ (X : ℤ) by rw [hv]; exact hnX)
  have hs : 1 ≤ (n : ZMod p).val ∧ (n : ZMod p).val ≤ X := ⟨hlo, hhi⟩
  simp only [cyclicWeight, if_pos hs, hv]

theorem norm_cyclicWeight_le {X p : ℕ} {w : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ n : ℤ, 1 ≤ n → n ≤ (X : ℤ) → |w n| ≤ B) (x : ZMod p) :
    ‖cyclicWeight X p w x‖ ≤ B := by
  unfold cyclicWeight
  split
  · rename_i hx
    simpa using hw (x.val : ℤ) (by exact_mod_cast hx.1) (by exact_mod_cast hx.2)
  · simpa only [norm_zero] using hB

noncomputable def primeCramerDifference (X p : ℕ) : ZMod p → ℂ :=
  cyclicWeight X p (fun n => primeWeight n - cramerWeight (primeUniformityCutoff X) n)

theorem primeCramerDifference_intCast {X p : ℕ} (hXp : X < p) {n : ℤ}
    (hn : 1 ≤ n) (hnX : n ≤ (X : ℤ)) :
    primeCramerDifference X p (n : ZMod p) =
      ((primeWeight n - cramerWeight (primeUniformityCutoff X) n : ℝ) : ℂ) :=
  cyclicWeight_intCast hXp _ hn hnX

end PrimeUniformity

end
