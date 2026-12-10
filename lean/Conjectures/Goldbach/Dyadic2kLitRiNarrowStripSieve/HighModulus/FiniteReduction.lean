import Mathlib

noncomputable section

namespace Goldbach.Dyadic2k.HighModulus

def oddInterval (lower upper : ℕ) : Finset ℕ :=
  (Finset.Ioc lower upper).filter Odd

def weightedError (moduli : Finset ℕ) (c error : ℕ → ℝ) : ℝ :=
  moduli.sum (fun r => c r * error r)

def divisorConvolution (α β : ℕ → ℝ) (r : ℕ) : ℝ :=
  r.divisors.sum (fun d => α d * β (r / d))

def oddPart (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Odd n then f n else 0

theorem divisorConvolution_oddPart {r : ℕ} (hr : Odd r) (α β : ℕ → ℝ) :
    divisorConvolution (oddPart α) (oddPart β) r = divisorConvolution α β r := by
  unfold divisorConvolution
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ r := Nat.dvd_of_mem_divisors hd
  have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdvd
  have hodd : Odd (d * (r / d)) := by rwa [hmul]
  obtain ⟨hodd_d, hodd_q⟩ := Nat.odd_mul.mp hodd
  simp only [oddPart, ite_eq_left hodd_d, ite_eq_left hodd_q]

theorem weightedError_convolution_pairs (T D : ℕ) (α β error : ℕ → ℝ) :
    weightedError (oddInterval T D) (divisorConvolution α β) error =
      (((Finset.Ioc 0 D).product (Finset.Ioc 0 D)).filter
        (fun p => p.1 * p.2 ∈ oddInterval T D)).sum
        (fun p => α p.1 * β p.2 * error (p.1 * p.2)) := by
  simp_rw [weightedError, divisorConvolution, Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => (p.2, p.1 / p.2))
    (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, d⟩ hp
    obtain ⟨hr, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hTr, hrD⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hprod : d * (r / d) = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hpos : 0 < d * (r / d) := by
      rw [hprod]
      exact Nat.zero_lt_of_lt hTr
    have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
    have hqpos : 0 < r / d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
    have hprodD : d * (r / d) ≤ D := by rwa [hprod]
    have hdD := (Nat.le_mul_of_pos_right d hqpos).trans hprodD
    have hqD := (Nat.le_mul_of_pos_left (r / d) hdpos).trans hprodD
    have hmem : d * (r / d) ∈ oddInterval T D := by rwa [hprod]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hdpos, hdD⟩, Finset.mem_Ioc.mpr ⟨hqpos, hqD⟩⟩, hmem⟩
  · rintro ⟨d, q⟩ hp
    have hprod := (Finset.mem_filter.mp hp).2
    have hpos : 0 < d * q := Nat.zero_lt_of_lt
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hprod).1).1
    exact Finset.mem_sigma.mpr ⟨hprod, Nat.mem_divisors.mpr ⟨dvd_mul_right d q, hpos.ne'⟩⟩
  · rintro ⟨r, d⟩ hp
    exact congrArg (fun n : ℕ => (⟨n, d⟩ : Σ _ : ℕ, ℕ))
      (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2))
  · rintro ⟨d, q⟩ hp
    have hd : 0 < d := (Finset.mem_Ioc.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    exact congrArg (fun q' : ℕ => (d, q')) (Nat.mul_div_cancel_left q hd)
  · rintro ⟨r, d⟩ hp
    simp only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)]

theorem weightedError_high_add_low (T D : ℕ) (c error : ℕ → ℝ) :
    weightedError (oddInterval T D) c error +
      weightedError (oddInterval 0 (min T D)) c error =
    weightedError (oddInterval 0 D) c error := by
  have high : (oddInterval 0 D).filter (fun r => T < r) = oddInterval T D := by
    ext r
    simp only [oddInterval, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hrD⟩, hodd⟩, hTr⟩
      exact ⟨⟨hTr, hrD⟩, hodd⟩
    · rintro ⟨⟨hTr, hrD⟩, hodd⟩
      exact ⟨⟨⟨Nat.zero_lt_of_lt hTr, hrD⟩, hodd⟩, hTr⟩
  have low : (oddInterval 0 D).filter (fun r => ¬ T < r) =
      oddInterval 0 (min T D) := by
    ext r
    simp only [oddInterval, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨⟨hr0, hrD⟩, hodd⟩, hTr⟩
      exact ⟨⟨hr0, le_of_not_gt hTr, hrD⟩, hodd⟩
    · rintro ⟨⟨hr0, hrT, hrD⟩, hodd⟩
      exact ⟨⟨⟨hr0, hrD⟩, hodd⟩, not_lt_of_ge hrT⟩
  unfold weightedError
  rw [← high, ← low, Finset.sum_filter_add_sum_filter_not]

theorem abs_weightedError_high_le (T D : ℕ) (c error : ℕ → ℝ) :
    |weightedError (oddInterval T D) c error| ≤
      |weightedError (oddInterval 0 D) c error| +
        |weightedError (oddInterval 0 (min T D)) c error| := by
  rw [eq_sub_of_add_eq (weightedError_high_add_low T D c error)]
  exact abs_sub _ _

theorem weightedError_factorization {moduli : Finset ℕ} {c error : ℕ → ℝ}
    {N : ℕ} {b : Fin N → ℝ} {α β : Fin N → ℕ → ℝ}
    (h : ∀ r ∈ moduli, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    weightedError moduli c error =
      ∑ i, b i * weightedError moduli (divisorConvolution (α i) (β i)) error := by
  unfold weightedError
  calc
    _ = ∑ r ∈ moduli, ∑ i, b i * (divisorConvolution (α i) (β i) r * error r) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [h r hr, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc]
    _ = ∑ i, ∑ r ∈ moduli, b i * (divisorConvolution (α i) (β i) r * error r) :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

theorem abs_weightedError_le_of_factorization {moduli : Finset ℕ} {c error : ℕ → ℝ}
    {N : ℕ} {b : Fin N → ℝ} {α β : Fin N → ℕ → ℝ} {budget bound : ℝ}
    (h : ∀ r ∈ moduli, c r = ∑ i, b i * divisorConvolution (α i) (β i) r)
    (hb : ∑ i, |b i| ≤ budget) (hbound : 0 ≤ bound)
    (hbilinear : ∀ i, |weightedError moduli (divisorConvolution (α i) (β i)) error| ≤ bound) :
    |weightedError moduli c error| ≤ budget * bound := by
  rw [weightedError_factorization h]
  calc
    _ ≤ ∑ i, |b i * weightedError moduli (divisorConvolution (α i) (β i)) error| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |b i| * bound := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbilinear i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hb hbound

theorem weightedError_error_partition {ι : Type*} [Fintype ι] {moduli : Finset ℕ}
    {c error : ℕ → ℝ} {piece : ι → ℕ → ℝ}
    (hsplit : ∀ r ∈ moduli, error r = ∑ j, piece j r) :
    weightedError moduli c error = ∑ j, weightedError moduli c (piece j) := by
  unfold weightedError
  calc
    _ = ∑ r ∈ moduli, ∑ j, c r * piece j r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hsplit r hr, Finset.mul_sum]
    _ = _ := Finset.sum_comm

theorem abs_weightedError_le_of_piece_bounds {ι : Type*} [Fintype ι] {moduli : Finset ℕ}
    {c error : ℕ → ℝ} {piece : ι → ℕ → ℝ} {bound : ι → ℝ}
    (hsplit : ∀ r ∈ moduli, error r = ∑ j, piece j r)
    (hbound : ∀ j, |weightedError moduli c (piece j)| ≤ bound j) :
    |weightedError moduli c error| ≤ ∑ j, bound j := by
  rw [weightedError_error_partition hsplit]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hbound j))

def DirichletGRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def highModuli (k : ℕ) : Finset ℕ :=
  let H : ℕ := 2 ^ k
  oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊

def progressionError (H r : ℕ) : ℝ :=
  ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum
    (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ)

theorem progressionError_doubled_modulus {H r : ℕ} (hH : Even H) (hr : Odd r) :
    progressionError H r =
      ((Finset.range (H + 1)).filter (fun n => n % (2 * r) = (H + r) % (2 * r))).sum
        (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / ((2 * r).totient : ℝ) := by
  have hshift : H ≡ H + r [MOD r] := Nat.add_modEq_right.symm
  have ha : Odd (H + r) := hH.add_odd hr
  have hclasses (n : ℕ) : Odd n ∧ n % r = H % r ↔ n ≡ H + r [MOD 2 * r] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hr.coprime_two_left]
    constructor
    · rintro ⟨hn, hmod⟩
      refine ⟨?_, (show n ≡ H [MOD r] from hmod).trans hshift⟩
      unfold Nat.ModEq
      rw [Nat.odd_iff.mp hn, Nat.odd_iff.mp ha]
    · rintro ⟨hn, hmod⟩
      have hnmod : n % 2 = (H + r) % 2 := hn
      exact ⟨Nat.odd_iff.mpr (hnmod.trans (Nat.odd_iff.mp ha)), hmod.trans hshift.symm⟩
  have hsupport :
      (Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r) =
        (Finset.range (H + 1)).filter (fun n => n % (2 * r) = (H + r) % (2 * r)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hnH⟩, h⟩
      exact ⟨hnH.trans (Nat.lt_succ_self H), (hclasses n).mp h⟩
    · rintro ⟨hnH, h⟩
      have hclass := (hclasses n).mpr h
      have hnodd := Nat.odd_iff.mp hclass.1
      have hHeven := Nat.even_iff.mp hH
      have hnpos : 1 ≤ n := by omega
      have hnlt : n < H := by omega
      exact ⟨⟨hnpos, hnlt⟩, hclass⟩
  simp only [progressionError, hsupport, Nat.totient_two_mul_of_odd hr]

theorem coprime_doubled_modulus {H r : ℕ} (hH : Even H) (hr : Odd r) (hc : H.Coprime r) :
    (H + r).Coprime (2 * r) := by
  rw [Nat.coprime_mul_iff_right]
  exact ⟨(hH.add_odd hr).coprime_two_right, Nat.coprime_add_self_left.mpr hc⟩

theorem weightedError_progression_switch (H : ℕ) (moduli : Finset ℕ) (c : ℕ → ℝ) :
    weightedError moduli c (progressionError H) =
      ((Finset.Ico 1 H).filter Odd).sum (fun n => ArithmeticFunction.vonMangoldt n *
        (moduli.filter (fun r => r ∣ H - n)).sum c) -
      moduli.sum (fun r => c r * ((H : ℝ) / (Nat.totient r : ℝ))) := by
  have select (r : ℕ) :
      (Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r) =
        ((Finset.Ico 1 H).filter Odd).filter (fun n => r ∣ H - n) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hodd, hmod⟩
      exact ⟨⟨hn, hodd⟩, Nat.ModEq.dvd' hmod⟩
    · rintro ⟨⟨hn, hodd⟩, hdvd⟩
      exact ⟨hn, hodd, Nat.modEq_of_dvd' (Finset.mem_Ico.mp hn).2.le hdvd⟩
  simp_rw [weightedError, progressionError, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [select, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : Odd n
  · simp only [ite_eq_left hn]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r ∣ H - n <;> simp [hr, mul_comm]
  · simp [hn]

def scale (k : ℕ) : ℝ :=
  let H : ℕ := 2 ^ k
  (H : ℝ) / Real.log (H : ℝ)

def FactorPair (J k : ℕ) (x : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ x⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β n = 0))

def HasRequiredSplittings (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
      (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
      (∀ (i : Fin N) (n : ℕ),
        (⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
        (⌊((2 ^ k : ℕ) : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

theorem abs_highError_le_of_piece_estimates {ι : Type*} [Fintype ι] {J k : ℕ}
    {c : ℕ → ℝ} {piece : ι → ℕ → ℝ} {bound : ι → ℝ}
    (hc : HasRequiredSplittings J k c)
    (hsplit : ∀ r ∈ highModuli k, progressionError (2 ^ k) r = ∑ j, piece j r)
    (hbound : ∀ j, 0 ≤ bound j)
    (hbilinear : ∀ j, ∃ x : ℝ, 332 / 1000 ≤ x ∧ x ≤ 14 / 25 ∧
      ∀ α β : ℕ → ℝ, FactorPair J k x α β →
        |weightedError (highModuli k) (divisorConvolution α β) (piece j)| ≤ bound j) :
    |weightedError (highModuli k) c (progressionError (2 ^ k))| ≤
      (1 + (k : ℝ)) ^ J * ∑ j, bound j := by
  rw [Finset.mul_sum]
  apply abs_weightedError_le_of_piece_bounds hsplit
  intro j
  obtain ⟨x, hx₁, hx₂, hestimate⟩ := hbilinear j
  obtain ⟨N, b, α, β, hb, hcoeff, hsupport, hconv⟩ := hc x hx₁ hx₂
  apply abs_weightedError_le_of_factorization hconv hb (hbound j)
  intro i
  exact hestimate (α i) (β i) ⟨hcoeff i, hsupport i⟩

/-- The remaining analytic input allows the modulus cut to depend on the error component. -/
def HighModulusPieceEstimates : Prop :=
    DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
      ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        ∃ (m : ℕ) (piece : Fin m → ℕ → ℝ) (bound : Fin m → ℝ),
          (∀ r ∈ highModuli k, progressionError (2 ^ k) r = ∑ j, piece j r) ∧
          (∀ j, 0 ≤ bound j) ∧
          (∀ j, ∃ x : ℝ, 332 / 1000 ≤ x ∧ x ≤ 14 / 25 ∧
            ∀ α β : ℕ → ℝ, FactorPair J k x α β →
              |weightedError (highModuli k) (divisorConvolution α β) (piece j)| ≤ bound j) ∧
          ((1 + (k : ℝ)) ^ J * ∑ j, bound j) ≤ ε * scale k

theorem highModulusClosure_of_piece_estimates (hanalytic : HighModulusPieceEstimates) :
    DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
      ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
        ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
          HasRequiredSplittings J k c) →
        |weightedError (highModuli k) c (progressionError (2 ^ k))| ≤ ε * scale k := by
  intro hgrh J ε hε
  obtain ⟨K, hK, htail⟩ := hanalytic hgrh J ε hε
  refine ⟨K, hK, ?_⟩
  intro k hk c hc
  obtain ⟨m, piece, bound, hsplit, hbound, hbilinear, hbudget⟩ := htail k hk
  exact (abs_highError_le_of_piece_estimates hc.2 hsplit hbound hbilinear).trans hbudget

theorem frozenHighModulusClosure_of_piece_estimates (hanalytic : HighModulusPieceEstimates) :
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
      let H : ℕ := 2 ^ k
      let scale : ℝ := (H : ℝ) / Real.log (H : ℝ)
      let D : ℕ := ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊
      let T : ℕ := ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊
      let progErr := fun r : ℕ =>
        ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum
          (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ)
      let highErr : ℝ := ((Finset.Ioc T D).filter (fun r => Odd r)).sum (fun r => c r * progErr r)
      ((∀ r : ℕ, T < r → r ≤ D → Odd r → |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        (∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 →
          ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
            Finset.univ.sum (fun i => |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
            (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
              |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
            (∀ (i : Fin N) (n : ℕ), (⌊(H : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
              (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
            ∀ r : ℕ, T < r → r ≤ D → Odd r →
              c r = Finset.univ.sum (fun i => b i * r.divisors.sum (fun d => α i d * β i (r / d))))) →
      |highErr| ≤ ε * scale := by
  simpa only [DirichletGRH, highModuli, oddInterval, HasRequiredSplittings,
    divisorConvolution, weightedError, progressionError, scale, Finset.mem_filter, Finset.mem_Ioc,
    and_imp] using highModulusClosure_of_piece_estimates hanalytic

end Goldbach.Dyadic2k.HighModulus
