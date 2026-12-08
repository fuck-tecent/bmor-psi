import Mathlib

namespace LiLiuWindowPrimePowerMassBoundAux

open ArithmeticFunction

def PP (N : ℕ) : Finset ℕ :=
  ((Finset.Icc 2 (Nat.log 2 N)) ×ˢ (Finset.range (Nat.sqrt N + 1))).image (fun x => x.2 ^ x.1)

lemma card_PP (N : ℕ) : (PP N).card ≤ Nat.log 2 N * (Nat.sqrt N + 1) := by
  unfold PP
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
  gcongr; omega

lemma mem_PP {N m : ℕ} (hmN : m < N) (hΛ : Λ m ≠ 0) (hnp : ¬ m.Prime) : m ∈ PP N := by
  rw [Ne, vonMangoldt_eq_zero_iff, not_not, isPrimePow_nat_iff] at hΛ
  obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst this; exact hnp (by simpa using hp)
  unfold PP
  rw [Finset.mem_image]
  refine ⟨(k, p), ?_, rfl⟩
  have hp2 := hp.two_le
  have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
  have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  refine ⟨⟨hk2, Nat.le_log_of_pow_le (by norm_num) (by omega)⟩, ?_⟩
  have : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
  omega

lemma sum_bound (N : ℕ) (hN : 4 ≤ N) (f : ℝ → ℝ) (hf : ∀ u, f u ^ 2 ≤ 1) :
    let S := ∑ m ∈ (Finset.Ico 1 N).filter (fun m =>
        Nat.Coprime m N ∧ ¬ (m.Prime ∧ (N - m).Prime)),
        Λ m * Λ (N - m) * f ((m : ℝ) / N) ^ 2
    0 ≤ S ∧ S ≤ 2 * ((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ) * Real.log N ^ 2 := by
  intro S
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hΛle : ∀ m, m ≤ N → Λ m ≤ Real.log N := fun m hm =>
    vonMangoldt_le_log.trans (by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp [hlogN]
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hm))
  constructor
  · apply Finset.sum_nonneg; intro m _
    have := @vonMangoldt_nonneg m; have := @vonMangoldt_nonneg (N - m)
    positivity
  · set g : ℕ → ℝ := fun m => Real.log N ^ 2 *
      ((if m ∈ PP N then 1 else 0) + (if N - m ∈ PP N then 1 else 0)) with hg
    have hterm : ∀ m ∈ (Finset.Ico 1 N).filter (fun m =>
        Nat.Coprime m N ∧ ¬ (m.Prime ∧ (N - m).Prime)),
        Λ m * Λ (N - m) * f ((m : ℝ) / N) ^ 2 ≤ g m := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      obtain ⟨⟨hm1, hmN⟩, _, hnp⟩ := hm
      have a0 := @vonMangoldt_nonneg m
      have b0 := @vonMangoldt_nonneg (N - m)
      have a1 := hΛle m hmN.le
      have b1 := hΛle (N - m) (Nat.sub_le N m)
      have f1 := hf ((m : ℝ) / N)
      have f0 : 0 ≤ f ((m : ℝ) / N) ^ 2 := sq_nonneg _
      by_cases ha : Λ m = 0
      · rw [ha]; simp only [zero_mul, hg]; positivity
      by_cases hb : Λ (N - m) = 0
      · rw [hb]; simp only [mul_zero, zero_mul, hg]; positivity
      have hone : 1 ≤ (if m ∈ PP N then (1 : ℝ) else 0) + (if N - m ∈ PP N then 1 else 0) := by
        rcases not_and_or.mp hnp with h | h
        · rw [if_pos (mem_PP hmN ha h)]
          split_ifs <;> norm_num
        · rw [if_pos (mem_PP (by omega) hb h)]
          split_ifs <;> norm_num
      have hab : Λ m * Λ (N - m) ≤ Real.log N ^ 2 := by
        rw [sq]; exact mul_le_mul a1 b1 b0 hlogN
      calc Λ m * Λ (N - m) * f ((m : ℝ) / N) ^ 2 ≤ Real.log N ^ 2 * 1 :=
            mul_le_mul hab f1 f0 (sq_nonneg _)
        _ ≤ g m := by
            simp only [hg]; exact mul_le_mul_of_nonneg_left hone (sq_nonneg _)
    have hg0 : ∀ m, 0 ≤ g m := fun m => by simp only [hg]; positivity
    have hc1 : ((Finset.Ico 1 N).filter (fun m => m ∈ PP N)).card ≤ (PP N).card :=
      Finset.card_le_card (fun m hm => (Finset.mem_filter.mp hm).2)
    have hc2 : ((Finset.Ico 1 N).filter (fun m => N - m ∈ PP N)).card ≤ (PP N).card := by
      apply Finset.card_le_card_of_injOn (fun m => N - m)
      · intro m hm; exact (Finset.mem_filter.mp hm).2
      · intro x hx y hy hxy
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).2
        simp only at hxy; omega
    have hcp := card_PP N
    calc S ≤ ∑ m ∈ (Finset.Ico 1 N).filter (fun m =>
        Nat.Coprime m N ∧ ¬ (m.Prime ∧ (N - m).Prime)), g m := Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.Ico 1 N, g m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ => hg0 m)
      _ = Real.log N ^ 2 * ((((Finset.Ico 1 N).filter (fun m => m ∈ PP N)).card : ℝ) +
            (((Finset.Ico 1 N).filter (fun m => N - m ∈ PP N)).card : ℝ)) := by
          simp only [hg, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole]
      _ ≤ Real.log N ^ 2 * (((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ) +
            ((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ)) := by
          gcongr
          · exact_mod_cast hc1.trans hcp
          · exact_mod_cast hc2.trans hcp
      _ = _ := by ring

end LiLiuWindowPrimePowerMassBoundAux

open LiLiuWindowPrimePowerMassBoundAux in

theorem Conjectures.Goldbach.LiLiuWindowPrimePowerMassBound : (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let spectrum : (N : ℕ) → [NeZero N] → (HilbertBasis ℕ ℂ (H N)) → (ℕ → ℝ) → Prop :=
      fun N _ basis mu => ∃ T : H N →L[ℂ] H N,
        realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
          Summable (fun j => mu j ^ 2) ∧
          (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j)
    let D : (ℝ → ℝ) → ℝ → ℝ := fun f u => f u / 2 - u * deriv f u
    let riesz : (N : ℕ) → (ℝ → ℝ) → H N → Prop := fun N f v =>
      Filter.EventuallyEq (MeasureTheory.ae (measure N)) (fun τ : ℝ => v τ)
        (fun τ : ℝ =>
          let u := Real.exp (-τ) / N
          (↑(Real.sqrt u * D f u / (Real.sqrt (2 * Real.pi) * hardyWeight N τ)) : ℂ))
    let spectralSum : (N : ℕ) → HilbertBasis ℕ ℂ (H N) → (ℕ → ℝ) →
        H N → (ℝ → ℝ) → ℝ → Prop :=
      fun N basis mu v g z => HasSum (fun j => g (mu j) * ‖inner ℂ (basis j) v‖ ^ 2) z
    let ramp : ℝ → ℝ := fun u => if 0 < u then Real.exp (-1 / u) else 0
    let step : ℝ → ℝ := fun u => ramp u / (ramp u + ramp (1 - u))
    let cutoff : ℕ → ℝ → ℝ := fun j u =>
      let a : ℝ := 1 / ((j : ℝ) + 1)
      let b : ℝ := 1 / (j : ℝ)
      step ((u - a) / (b - a)) * step ((1 - u - a) / (b - a))
    let highPowerMass : ℕ → (ℝ → ℝ) → ℝ := fun N f =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m =>
        Nat.Coprime m N ∧ ¬ (m.Prime ∧ (N - m).Prime)),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
          f ((m : ℝ) / N) ^ 2) / N

    ∀ j : ℕ, 3 ≤ j → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      0 ≤ highPowerMass N (cutoff j) ∧
      highPowerMass N (cutoff j) ≤ C * (Real.log N)^3 / Real.sqrt N) := by
  intro alpha beta strip hardyWeight measure H evalIntegrand eval twin sigma localGRH diagonal
    euler gammaRatio logDeriv kernel realizes spectrum D riesz spectralSum ramp step cutoff
    highPowerMass j _
  have hramp : ∀ u, 0 ≤ ramp u := by
    intro u; simp only [ramp]; split_ifs <;> positivity
  have hstep : ∀ u, 0 ≤ step u ∧ step u ≤ 1 := by
    intro u
    simp only [step]
    have h1 := hramp u; have h2 := hramp (1 - u)
    exact ⟨div_nonneg h1 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have hcut : ∀ u, cutoff j u ^ 2 ≤ 1 := by
    intro u
    simp only [cutoff]
    obtain ⟨a0, a1⟩ := hstep ((u - 1 / ((j : ℝ) + 1)) / (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)))
    obtain ⟨b0, b1⟩ := hstep ((1 - u - 1 / ((j : ℝ) + 1)) / (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)))
    have : 0 ≤ step ((u - 1 / ((j : ℝ) + 1)) / (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) *
        step ((1 - u - 1 / ((j : ℝ) + 1)) / (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) := mul_nonneg a0 b0
    have : step ((u - 1 / ((j : ℝ) + 1)) / (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) *
        step ((1 - u - 1 / ((j : ℝ) + 1)) / (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) ≤ 1 :=
      mul_le_one₀ a1 b0 b1
    nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 / Real.log 2, by positivity, ?_⟩
  intro N hN
  obtain ⟨h0, h1⟩ := sum_bound N hN (cutoff j) hcut
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  simp only [highPowerMass]
  refine ⟨div_nonneg h0 hNpos.le, ?_⟩
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsq1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
  have hL : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hL' : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact hL
  have hs : ((Nat.sqrt N : ℕ) : ℝ) + 1 ≤ 2 * Real.sqrt N := by
    have := Real.nat_sqrt_le_real_sqrt (a := N); linarith
  have hS : (∑ m ∈ (Finset.Ico 1 N).filter (fun m =>
        Nat.Coprime m N ∧ ¬ (m.Prime ∧ (N - m).Prime)),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
          cutoff j ((m : ℝ) / N) ^ 2) ≤ 4 / Real.log 2 * Real.log N ^ 3 * Real.sqrt N := by
    refine h1.trans ?_
    push_cast
    have e1 : (Nat.log 2 N : ℝ) * (((Nat.sqrt N : ℕ) : ℝ) + 1) ≤
        (Real.log N / Real.log 2) * (2 * Real.sqrt N) := by
      apply mul_le_mul hL' hs (by positivity) (by positivity)
    calc 2 * ((Nat.log 2 N : ℝ) * (((Nat.sqrt N : ℕ) : ℝ) + 1)) * Real.log N ^ 2
        ≤ 2 * ((Real.log N / Real.log 2) * (2 * Real.sqrt N)) * Real.log N ^ 2 := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ hNpos]
  have hNsq : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hNpos.le).symm
  have key : ∀ X : ℝ, X * Real.sqrt N = X / Real.sqrt N * N := by
    intro X; rw [div_mul_eq_mul_div, eq_div_iff hsq.ne', mul_assoc, Real.mul_self_sqrt hNpos.le]
  calc _ ≤ 4 / Real.log 2 * Real.log N ^ 3 * Real.sqrt N := hS
    _ = 4 / Real.log 2 * Real.log N ^ 3 / Real.sqrt N * N := by
        exact key _
