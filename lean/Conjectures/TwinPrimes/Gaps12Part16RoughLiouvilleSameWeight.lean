import Mathlib

namespace RoughGap

lemma omega_cases (m : ℕ) (hm : 1 < m) (hl : ∀ l : ℕ, l.Prime → l ∣ m → m < l^3) :
    (-1 : ℝ)^(m.primeFactorsList.length) = if m.Prime then -1 else 1 := by
  have hlen_le : m.primeFactorsList.length ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have hlp : (m.minFac).Prime := Nat.minFac_prime (by omega)
    have hlt := hl m.minFac hlp (Nat.minFac_dvd m)
    have hge : ∀ x ∈ m.primeFactorsList, m.minFac ≤ x := by
      intro x hx
      exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hx).two_le
        (Nat.dvd_of_mem_primeFactorsList hx)
    have h1 : m.minFac ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
      List.pow_length_le_prod _ _ hge
    rw [Nat.prod_primeFactorsList (by omega)] at h1
    have h2 : m.minFac ^ 3 ≤ m.minFac ^ m.primeFactorsList.length :=
      Nat.pow_le_pow_right hlp.pos hcon
    exact absurd (lt_of_lt_of_le hlt (h2.trans h1)) (lt_irrefl _)
  by_cases hp : m.Prime
  · simp only [hp, ↓reduceIte]
    rw [Nat.primeFactorsList_prime hp]
    norm_num
  · simp only [hp, ↓reduceIte]
    have hne1 : m.primeFactorsList.length ≠ 1 := by
      intro h1
      apply hp
      rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime, ArithmeticFunction.cardFactors_apply]
      exact h1
    have hpos : 1 ≤ m.primeFactorsList.length := by
      have hmem : m.minFac ∈ m.primeFactorsList :=
        (Nat.mem_primeFactorsList (by omega)).2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m⟩
      exact List.length_pos_of_mem hmem
    have h2 : m.primeFactorsList.length = 2 := by omega
    rw [h2]
    norm_num

end RoughGap

open RoughGap in
theorem Conjectures.TwinPrimes.Gaps12Part16RoughLiouvilleSameWeight : (
by
  classical
  exact
    ∀ (H : Finset ℕ) (D : ℕ),
      ((H={0,2,6,8,12} ∧ D=12) ∨ (H={0,4,6,10,12,16} ∧ D=16)) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧ 4 ≤ X ∧ ∃ w : ℕ → ℝ,
        let I := Finset.Ioc X (2*X)
        let R := fun n => H.filter (fun h => ∀ l : ℕ, l.Prime → l ∣ n+h → 2*X+D < l^3)
        let T := fun n => ∑ h ∈ R n, (-1 : ℝ)^((n+h).primeFactorsList.length)
        (∀ n ∈ I, 0 ≤ w n) ∧
        (2+δ)*(∑ n ∈ I, w n) < ∑ n ∈ I, w n*((R n).card : ℝ) ∧
        (∑ n ∈ I, w n*T n) ≤ δ*(∑ n ∈ I, w n)) →
      ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p+D ∧
        ∀ z : ℕ, p < z → z < q → ¬ z.Prime
) := by
  classical
  intro H D hHD hyp B
  have hHD' : ∀ h ∈ H, h ≤ D := by
    rcases hHD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro h hh <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh <;> omega
  obtain ⟨δ, hδ, hX⟩ := hyp
  obtain ⟨X, hBX, hX4, w, hw⟩ := hX B
  dsimp only at hw
  obtain ⟨hw0, hcard, hT⟩ := hw
  let Rn : ℕ → Finset ℕ := fun n => H.filter (fun h => ∀ l : ℕ, l.Prime → l ∣ n+h → 2*X+D < l^3)
  let P : ℕ → ℕ := fun n => ((Rn n).filter (fun h => (n+h).Prime)).card
  have hTn : ∀ n ∈ Finset.Ioc X (2*X),
      (∑ h ∈ Rn n, (-1 : ℝ)^((n+h).primeFactorsList.length))
        = ((Rn n).card : ℝ) - 2 * (P n : ℝ) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.sum_congr rfl (fun h hh => omega_cases (n+h) (by omega) (by
      intro l hl hld
      have hh' := Finset.mem_filter.mp hh
      have := hh'.2 l hl hld
      have := hHD' h hh'.1
      omega))]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hc := Finset.card_filter_add_card_filter_not (s := Rn n) (fun h => (n+h).Prime)
    simp only [nsmul_eq_mul, mul_neg, mul_one]
    have hc' : (((Rn n).filter (fun h => (n+h).Prime)).card : ℝ)
        + (((Rn n).filter (fun h => ¬ (n+h).Prime)).card : ℝ) = ((Rn n).card : ℝ) := by
      exact_mod_cast hc
    show _ = _ - 2 * (((Rn n).filter (fun h => (n+h).Prime)).card : ℝ)
    linarith
  have hT2 : (∑ n ∈ Finset.Ioc X (2*X), w n * (((Rn n).card : ℝ) - 2 * (P n : ℝ)))
      ≤ δ * ∑ n ∈ Finset.Ioc X (2*X), w n := by
    calc _ = ∑ n ∈ Finset.Ioc X (2*X),
          w n * (∑ h ∈ Rn n, (-1 : ℝ)^((n+h).primeFactorsList.length)) :=
          Finset.sum_congr rfl (fun n hn => by rw [hTn n hn])
      _ ≤ _ := hT
  have hexp : (∑ n ∈ Finset.Ioc X (2*X), w n * (((Rn n).card : ℝ) - 2 * (P n : ℝ)))
      = (∑ n ∈ Finset.Ioc X (2*X), w n * ((Rn n).card : ℝ))
        - 2 * ∑ n ∈ Finset.Ioc X (2*X), w n * (P n : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hcard' : (2+δ)*(∑ n ∈ Finset.Ioc X (2*X), w n)
      < ∑ n ∈ Finset.Ioc X (2*X), w n*((Rn n).card : ℝ) := hcard
  have hQ : ∑ n ∈ Finset.Ioc X (2*X), w n < ∑ n ∈ Finset.Ioc X (2*X), w n * (P n : ℝ) := by
    linarith
  have hex : ∃ n ∈ Finset.Ioc X (2*X), 2 ≤ P n := by
    by_contra hne
    push Not at hne
    have hle : ∑ n ∈ Finset.Ioc X (2*X), w n * (P n : ℝ) ≤ ∑ n ∈ Finset.Ioc X (2*X), w n := by
      apply Finset.sum_le_sum
      intro n hn
      have h1 : (P n : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (hne n hn)
      have h0 : 0 ≤ w n := hw0 n hn
      nlinarith
    linarith
  obtain ⟨n, hnI, hPn⟩ := hex
  rw [Finset.mem_Ioc] at hnI
  have final : ∀ a b, a ∈ H → b ∈ H → a < b → (n+a).Prime → (n+b).Prime →
      ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p+D ∧
        ∀ z : ℕ, p < z → z < q → ¬ z.Prime := by
    intro a b haH hbH hab hpa hpb
    have hexq : ∃ m, n + a < m ∧ m.Prime := ⟨n+b, by omega, hpb⟩
    have hmin : Nat.find hexq ≤ n + b := Nat.find_min' hexq ⟨by omega, hpb⟩
    have hbD := hHD' b hbH
    refine ⟨n+a, Nat.find hexq, by omega, (Nat.find_spec hexq).1, hpa,
      (Nat.find_spec hexq).2, by omega, ?_⟩
    intro z hz1 hz2 hzp
    exact Nat.find_min hexq hz2 ⟨hz1, hzp⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hPn
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have haH := (Finset.mem_filter.mp ha'.1).1
  have hbH := (Finset.mem_filter.mp hb'.1).1
  rcases lt_or_gt_of_ne hab with h | h
  · exact final a b haH hbH h ha'.2 hb'.2
  · exact final b a hbH haH h hb'.2 ha'.2
