import Mathlib
namespace GBNZ
noncomputable section
open Finset Filter
open scoped Classical Topology
def E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
def B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
def B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
def W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
def μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
def A := fun n : ℕ => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
def I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
abbrev Atom := Σ _ : ℕ, Σ _ : ℕ, ℕ
def weight := fun (f : ℕ → ℕ → ℝ) (a : Atom) => ((-μ a.2.2 * f a.2.1 (a.1 / a.2.1) : ℝ) : ℂ)
def selected := fun (n : ℕ) (r t : Atom) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
abbrev AF := ArithmeticFunction
def M := (ArithmeticFunction.moebius : AF ℝ)
def mangoldt : AF ℝ := ArithmeticFunction.vonMangoldt
def zeta : AF ℝ := (ArithmeticFunction.zeta : AF ℝ)
def trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
def cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
def D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
def R := fun (n a k : ℕ) =>
      (show AF ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
abbrev choose := fun {α : Type} (P : Prop) (x y : α) => @ite α P (Classical.propDecidable P) x y
def G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n, ∑ t ∈ A n,
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (weight u r *
            weight v t * I n ((r.1 : ℤ) + t.1 - n)) 0
def F := fun n : ℕ => G n (R n) (R n)
def Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
def goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
def marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
def mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show AF ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
def goodMark := fun n r a k : ℕ =>
      choose (goodPhysical n (a * k)) (mark n r a k) 0
def offMark := fun n r s a k : ℕ =>
      choose (¬s ∣ a * k) (goodMark n r a k) 0
def near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
def pairWeight := fun (n : ℕ) (a b : Atom) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          choose (near n r s) 0
            (weight (offMark n r s) a *
              weight (offMark n s r) b)) 0
def physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n).filter (fun a => a.1 = x),
        ∑ b ∈ (A n).filter (fun b => b.1 = y), pairWeight n a b
def floorLow := fun n : ℕ => ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
def floorEdge := fun n : ℕ => ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
def lowPhysical := fun n x y : ℕ =>
      let level := (floorLow n)
      x ≤ level ∨ y ≤ level
def endpoint := fun n m : ℕ =>
      let level := floorEdge n
      m ≤ level ∨ 2 * n - level ≤ m
def exceptional := fun X : ℕ =>
      (@Finset.filter ℕ Even Nat.instDecidablePredEven (Finset.Icc X (2 * X))).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
def twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
def logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
def logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
def close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
def largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
def interiorCut := fun n x y : ℕ =>
      ¬close n (B₁ n) (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
def widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n (floorLow n) (x + y)
def gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
def logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
def totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        choose (P x y) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
def goodRest := fun n a j : ℕ =>
      choose (goodPhysical n (a * j)) (R n a j) 0
def independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n, ∑ b ∈ A n,
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
          (weight (goodRest n) a *
            weight (goodRest n) b * I n ((a.1 : ℤ) + b.1 - n)) 0
def independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
def small := fun P : ℝ → ℕ → Prop =>
      ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k → n ∈ exceptional (2 ^ k) → P e n
def exactTask : Prop :=
      small fun e n =>
        ‖choose (twicePrime n)
            (totalValue n (fun x y => logInteriorCut n x y ∧ x + y = n)) 0‖ ≤ e * (n : ℝ)
def nonzeroTask := small fun e n => ‖choose (twicePrime n) (independent n) 0‖ ≤ e * (n : ℝ)
def otherTask : Prop :=
      small fun e n =>
        ‖choose (twicePrime n) 0
            (totalValue n (logInteriorCut n))‖ ≤ e * (n : ℝ)
def parentTask : Prop :=
      small fun e n =>
        ‖totalValue n (interiorCut n)‖ ≤ e * (n : ℝ)

def T (x : ℕ) : ℝ := x.divisors.card
lemma tn (x : ℕ) : 0 ≤ T x := Nat.cast_nonneg _
lemma lone (n : ℕ) : 1 ≤ logBudget n := by
  unfold logBudget
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
lemma lp (n : ℕ) : 0 < logBudget n := zero_lt_one.trans_le (lone _)
-- Divisor estimates adapted from skayla, B22BalancedShortFactorResidual, c16c29f20
-- Divisor bound from the verified ChenSparseCubicTargets module. The original proof
-- is Taskaff37cc2582121318628cf4b by racerace (7a2ea728, Apache-2.0).
private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr

-- Moment argument adapted from ranko-sama, PrimeIndexedBilateralCommonAnchor, 618b2ac91
theorem divisor_mul (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have h : (a*b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro n hn
    obtain ⟨hd,hab⟩ := Nat.mem_divisors.mp hn
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha⟩,
      Nat.mem_divisors.mpr ⟨hv,hb⟩⟩, rfl⟩
  exact (card_le_card h).trans (card_image_le.trans_eq (card_product ..))

noncomputable def divisorMoment (Y r : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, (n.divisors.card : ℝ)^r / (n : ℝ)

theorem divisorMoment_nonneg (Y r : ℕ) : 0 ≤ divisorMoment Y r :=
  sum_nonneg fun _ _ => by positivity

theorem divisorMoment_step (Y r : ℕ) :
    divisorMoment Y (r+1) ≤ divisorMoment Y r ^ 2 := by
  let f (n : ℕ) := (n.divisors.card : ℝ)^r / (n : ℝ)
  let g (p : ℕ × ℕ) := f (p.1 * p.2)
  have he (n : ℕ) : (n.divisors.card : ℝ)^(r+1) / n =
      ∑ p ∈ n.divisorsAntidiagonal, g p := by
    rw [sum_congr rfl (g := fun _ => f n) (by
      intro p hp
      exact congrArg f (Nat.mem_divisorsAntidiagonal.mp hp).1),
      Nat.sum_divisorsAntidiagonal (fun _ _ => f n), sum_const, nsmul_eq_mul]
    unfold f
    rw [pow_succ]
    ring
  have hd : (↑(Icc 1 Y) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ m _ hne
    refine disjoint_left.mpr ?_
    intro p hp hp'
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hp').1)
  have hsub : (Icc 1 Y).biUnion Nat.divisorsAntidiagonal ⊆ (Icc 1 Y ×ˢ Icc 1 Y) := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    obtain ⟨ha,hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1] at h2
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha,
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb)).trans h2⟩,
        mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hb,
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)).trans h2⟩⟩
  have hg (p : ℕ × ℕ) : g p ≤ f p.1 * f p.2 := by
    unfold g f
    rw [div_mul_div_comm, Nat.cast_mul, ← mul_pow, ← Nat.cast_mul p.1.divisors.card p.2.divisors.card]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (divisor_mul p.1 p.2)) r) (by positivity)
  change (∑ n ∈ Icc 1 Y, (n.divisors.card : ℝ)^(r+1) / n) ≤ (∑ n ∈ Icc 1 Y, f n) ^ 2
  simp_rw [he]
  rw [← sum_biUnion hd]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by unfold g f; positivity)).trans ?_
  refine (sum_le_sum fun p _ => hg p).trans_eq ?_
  rw [sum_product, sq]
  simp_rw [← mul_sum, ← sum_mul]

theorem divisor_moment (Y r : ℕ) :
    divisorMoment Y r ≤ (1 + Real.log Y)^(2^r : ℕ) := by
  induction r with
  | zero =>
    have h := harmonic_le_one_add_log Y
    rw [harmonic_eq_sum_Icc] at h
    simpa only [divisorMoment, pow_zero, pow_one, one_div, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using h
  | succ r ih =>
    rw [pow_succ, pow_mul]
    exact (divisorMoment_step Y r).trans
      (pow_le_pow_left₀ (divisorMoment_nonneg Y r) ih 2)

end
end GBNZ
