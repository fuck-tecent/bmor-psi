import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionSimplify

open scoped BigOperators
open Real

namespace Conjectures.Goldbach.Maynard11over21

section PropSmallDivisorExp


















lemma gcd_mul_right_le (x a b : ℕ) : Nat.gcd x (a * b) ≤ Nat.gcd x a * Nat.gcd x b := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, Nat.gcd_zero_right]
    exact Nat.le_mul_of_pos_right x (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hx))
  by_cases hb : b = 0
  · subst hb; simp only [mul_zero, Nat.gcd_zero_right]
    exact Nat.le_mul_of_pos_left x (Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hx))
  set g := Nat.gcd x (a * b)
  set g₁ := Nat.gcd g a
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left _ hg_pos
  have hg₁_dvd_g : g₁ ∣ g := Nat.gcd_dvd_left g a
  have hg₁_dvd_a : g₁ ∣ a := Nat.gcd_dvd_right g a
  set g₂ := g / g₁
  set a' := a / g₁
  have hg_eq : g₁ * g₂ = g := Nat.mul_div_cancel' hg₁_dvd_g
  have ha_eq : g₁ * a' = a := Nat.mul_div_cancel' hg₁_dvd_a
  have hcop : Nat.Coprime g₂ a' := by
    have h1 := Nat.coprime_div_gcd_div_gcd hg₁_pos
    simpa [g₂, a', g₁] using h1
  have hg₂_dvd_b : g₂ ∣ b := by
    have h1 : g₁ * g₂ ∣ g₁ * (a' * b) := by
      rw [hg_eq, ← mul_assoc, ha_eq]; exact Nat.gcd_dvd_right x (a * b)
    have h2 : g₂ ∣ a' * b := (Nat.mul_dvd_mul_iff_left hg₁_pos).mp h1
    exact hcop.dvd_of_dvd_mul_left h2
  have hg₁_le : g₁ ≤ Nat.gcd x a := by
    have hdvd : g₁ ∣ Nat.gcd x a :=
      Nat.dvd_gcd (hg₁_dvd_g.trans (Nat.gcd_dvd_left x (a * b))) hg₁_dvd_a
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)) hdvd
  have hg₂_le : g₂ ≤ Nat.gcd x b := by
    have hg₂_dvd_g : g₂ ∣ g := ⟨g₁, by rw [mul_comm, hg_eq]⟩
    have hdvd : g₂ ∣ Nat.gcd x b :=
      Nat.dvd_gcd (hg₂_dvd_g.trans (Nat.gcd_dvd_left x (a * b))) hg₂_dvd_b
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)) hdvd
  calc g = g₁ * g₂ := hg_eq.symm
    _ ≤ Nat.gcd x a * Nat.gcd x b := Nat.mul_le_mul hg₁_le hg₂_le


lemma gcd_mul_left_le (a b m : ℕ) : Nat.gcd (a * b) m ≤ Nat.gcd a m * Nat.gcd b m := by
  rw [Nat.gcd_comm (a * b) m, Nat.gcd_comm a m, Nat.gcd_comm b m]
  exact gcd_mul_right_le m a b


lemma card_multiples_Icc_le (X d : ℕ) (_hd : 1 ≤ d) :
    ((Finset.Icc 1 X).filter (fun k => d ∣ k)).card ≤ X / d := by
  have h1 : ((Finset.Icc 1 X).filter (fun k => d ∣ k)).card ≤ (Finset.Icc 1 (X / d)).card := by
    refine Finset.card_le_card_of_injOn (fun k => k / d) ?_ ?_
    · intro k hk
      obtain ⟨hkI, hdvd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkX⟩ := Finset.mem_Icc.mp hkI
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hkX⟩
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
      by_contra h0; push Not at h0
      have : k / d = 0 := Nat.lt_one_iff.mp h0
      rw [this, mul_zero] at hmul; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2
      rw [← h1, ← h2, heq]
  simpa using h1


lemma sum_Icc_gcd_le (X m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 X, (Nat.gcd k m : ℝ) ≤ (X : ℝ) * (m.divisors.card : ℝ) := by
  have hgroup : ∑ k ∈ Finset.Icc 1 X, (Nat.gcd k m : ℝ) ≤
      ∑ d ∈ m.divisors, (d : ℝ) * (((Finset.Icc 1 X).filter (fun k => d ∣ k)).card : ℝ) := by
    have hrhs : ∑ d ∈ m.divisors, (d : ℝ) * (((Finset.Icc 1 X).filter (fun k => d ∣ k)).card : ℝ) =
        ∑ k ∈ Finset.Icc 1 X, ∑ d ∈ m.divisors, if d ∣ k then (d : ℝ) else 0 := by
      have h1 : ∀ d ∈ m.divisors,
          (d : ℝ) * (((Finset.Icc 1 X).filter (fun k => d ∣ k)).card : ℝ) =
          ∑ k ∈ Finset.Icc 1 X, if d ∣ k then (d : ℝ) else 0 := by
        intro d _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hrhs]
    refine Finset.sum_le_sum fun k _ => ?_
    have hg_mem : Nat.gcd k m ∈ m.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k m, by omega⟩
    have hg_dvd : Nat.gcd k m ∣ k := Nat.gcd_dvd_left k m
    have hsingle := Finset.single_le_sum (f := fun d => if d ∣ k then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hg_mem
    rwa [ite_eq_left hg_dvd] at hsingle
  refine hgroup.trans ?_
  have hper : ∀ d ∈ m.divisors,
      (d : ℝ) * (((Finset.Icc 1 X).filter (fun k => d ∣ k)).card : ℝ) ≤ (X : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    have hcard : (((Finset.Icc 1 X).filter (fun k => d ∣ k)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) := by
      exact_mod_cast card_multiples_Icc_le X d hd1
    have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
    calc (d : ℝ) * (((Finset.Icc 1 X).filter (fun k => d ∣ k)).card : ℝ)
        ≤ (d : ℝ) * ((X : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (hcard.trans hdiv) (Nat.cast_nonneg _)
      _ = (X : ℝ) := mul_div_cancel₀ _ (by positivity)
  calc ∑ d ∈ m.divisors, (d : ℝ) * (((Finset.Icc 1 X).filter (fun k => d ∣ k)).card : ℝ)
      ≤ ∑ _d ∈ m.divisors, (X : ℝ) := Finset.sum_le_sum hper
    _ = (X : ℝ) * (m.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]


lemma sum_dyadicIoc_gcd_le {Y : ℝ} (hY : 0 ≤ Y) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ dyadicIoc Y, (Nat.gcd k m : ℝ) ≤ 2 * Y * (m.divisors.card : ℝ) := by
  have hsub : dyadicIoc Y ⊆ Finset.Icc 1 ⌊2 * Y⌋₊ := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans ?_
  refine (sum_Icc_gcd_le ⌊2 * Y⌋₊ m hm).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)


lemma sum_inv_Icc_le_one_add_log (X : ℕ) (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (X : ℝ) := by
  induction X with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    have hn1 : 1 ≤ n := by omega
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hih := ih hn1
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have h1 : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      have hneg : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      linarith
    linarith


lemma sum_Icc_sq_gcd_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, ∑ m' ∈ Finset.Icc 1 X, (Nat.gcd m m' : ℝ) ≤
      (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) := by
  have hgroup : ∑ m ∈ Finset.Icc 1 X, ∑ m' ∈ Finset.Icc 1 X, (Nat.gcd m m' : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 X, (d : ℝ) * (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ^ 2 := by
    have hrhs : ∑ d ∈ Finset.Icc 1 X, (d : ℝ) * (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ^ 2 =
        ∑ m ∈ Finset.Icc 1 X, ∑ m' ∈ Finset.Icc 1 X,
          ∑ d ∈ Finset.Icc 1 X, if d ∣ m ∧ d ∣ m' then (d : ℝ) else 0 := by
      have h1 : ∀ d ∈ Finset.Icc 1 X,
          (d : ℝ) * (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ^ 2 =
          ∑ m ∈ Finset.Icc 1 X, ∑ m' ∈ Finset.Icc 1 X, if d ∣ m ∧ d ∣ m' then (d : ℝ) else 0 := by
        intro d _
        have hsq : (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ^ 2 =
            ∑ m ∈ Finset.Icc 1 X, ∑ m' ∈ Finset.Icc 1 X, if d ∣ m ∧ d ∣ m' then (1 : ℝ) else 0 := by
          have h1c : (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) =
              ∑ m ∈ Finset.Icc 1 X, if d ∣ m then (1 : ℝ) else 0 := by
            rw [Finset.card_filter, Nat.cast_sum]
            apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp
          rw [sq, h1c, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m' _
          by_cases hm : d ∣ m <;> by_cases hm' : d ∣ m' <;>
            simp only [hm, hm', and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
        rw [hsq, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m' _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun m' hm' => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmX := (Finset.mem_Icc.mp hm).2
    have hg_mem : Nat.gcd m m' ∈ Finset.Icc 1 X :=
      Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (by omega),
        (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m m')).trans hmX⟩
    have hsingle := Finset.single_le_sum (f := fun d => if d ∣ m ∧ d ∣ m' then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hg_mem
    rwa [ite_eq_left ⟨Nat.gcd_dvd_left m m', Nat.gcd_dvd_right m m'⟩] at hsingle
  refine hgroup.trans ?_
  have hper : ∀ d ∈ Finset.Icc 1 X,
      (d : ℝ) * (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ^ 2 ≤
        (X : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hcard : (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) :=
      (Nat.cast_le.mpr (card_multiples_Icc_le X d hd1)).trans Nat.cast_div_le
    have hsq : (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ^ 2 ≤ ((X : ℝ) / (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    calc (d : ℝ) * (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ^ 2
        ≤ (d : ℝ) * ((X : ℝ) / (d : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = (X : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ)) := by field_simp [(by positivity : (d : ℝ) ≠ 0)]
  calc ∑ d ∈ Finset.Icc 1 X, (d : ℝ) * (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ^ 2
      ≤ ∑ d ∈ Finset.Icc 1 X, (X : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hper
    _ = (X : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log X hX) (sq_nonneg _)



lemma sum_ap_diff_gcd_le {N : ℝ} (hN : 0 ≤ N) {d v n₁ : ℕ}
    (_hd : 1 ≤ d) (hv : 1 ≤ v) (hcop : Nat.Coprime d v) (hn₁ : n₁ ∈ dyadicIoc N) :
    ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂),
      (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) ≤
      (4 * N / (d : ℝ)) * (v.divisors.card : ℝ) := by
  set S : Finset ℕ := (dyadicIoc N).filter (fun n₂ : ℕ => (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂)
  set Spos := S.filter (fun n₂ => n₁ < n₂)
  set Sneg := S.filter (fun n₂ => n₂ < n₁)
  have hn₁_le : n₁ ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hn₁).2
  have hpart : S = Spos ∪ Sneg := by
    ext n₂
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, S]
    constructor
    · intro ⟨hdy, hdvd, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨⟨hdy, hdvd, hne⟩, hlt⟩
      · right; exact ⟨⟨hdy, hdvd, hne⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]; intro n₂ h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hhalf : ∀ (T : Finset ℕ), T ⊆ S →
      (∀ n₂ ∈ T, ∀ n₂' ∈ T, ((n₁ : ℤ) - (n₂ : ℤ)).natAbs = ((n₁ : ℤ) - (n₂' : ℤ)).natAbs → n₂ = n₂') →
      ∑ n₂ ∈ T, (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) ≤
        (2 * N / (d : ℝ)) * (v.divisors.card : ℝ) := by
    intro T hT hinj
    let f : ℕ → ℕ := fun n₂ => ((n₁ : ℤ) - (n₂ : ℤ)).natAbs / d
    have hf_maps : ∀ n₂ ∈ T, f n₂ ∈ Finset.Icc 1 (⌊2 * N⌋₊ / d) := by
      intro n₂ hn₂
      obtain ⟨hdy, hdvd, hne⟩ := Finset.mem_filter.mp (hT hn₂)
      have hdvd_nat : d ∣ ((n₁ : ℤ) - (n₂ : ℤ)).natAbs := by
        simpa [Int.natCast_dvd] using hdvd
      have hmul : d * f n₂ = ((n₁ : ℤ) - (n₂ : ℤ)).natAbs := Nat.mul_div_cancel' hdvd_nat
      have hf1 : 1 ≤ f n₂ := by
        by_contra h0; push Not at h0
        have : f n₂ = 0 := Nat.lt_one_iff.mp h0
        rw [this, mul_zero] at hmul; omega
      have hle_diff : ((n₁ : ℤ) - (n₂ : ℤ)).natAbs ≤ ⌊2 * N⌋₊ := by
        have hhi2 := (Finset.mem_Ioc.mp hdy).2
        omega
      exact Finset.mem_Icc.mpr ⟨hf1, Nat.div_le_div_right hle_diff⟩
    have hf_inj : Set.InjOn f T := by
      intro a ha b hb heq
      have hda : d ∣ ((n₁ : ℤ) - (a : ℤ)).natAbs := by
        simpa [Int.natCast_dvd] using (Finset.mem_filter.mp (hT ha)).2.1
      have hdb : d ∣ ((n₁ : ℤ) - (b : ℤ)).natAbs := by
        simpa [Int.natCast_dvd] using (Finset.mem_filter.mp (hT hb)).2.1
      have hab : ((n₁ : ℤ) - (a : ℤ)).natAbs = ((n₁ : ℤ) - (b : ℤ)).natAbs := by
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb]
        exact congrArg (d * ·) heq
      exact hinj a ha b hb hab
    have hrew : ∑ n₂ ∈ T, (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) =
        ∑ n₂ ∈ T, (Nat.gcd (f n₂) v : ℝ) := by
      apply Finset.sum_congr rfl; intro n₂ hn₂
      have hdvd_nat : d ∣ ((n₁ : ℤ) - (n₂ : ℤ)).natAbs := by
        simpa [Int.natCast_dvd] using (Finset.mem_filter.mp (hT hn₂)).2.1
      have hmul : ((n₁ : ℤ) - (n₂ : ℤ)).natAbs = d * f n₂ := (Nat.mul_div_cancel' hdvd_nat).symm
      rw [hmul, hcop.gcd_mul_left_cancel]
    rw [hrew, ← Finset.sum_image (f := fun k : ℕ => (Nat.gcd k v : ℝ)) hf_inj]
    have hsub : T.image f ⊆ Finset.Icc 1 (⌊2 * N⌋₊ / d) := by
      intro k hk
      obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.mp hk
      exact hf_maps n₂ hn₂
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans ?_
    refine (sum_Icc_gcd_le (⌊2 * N⌋₊ / d) v hv).trans ?_
    have hdiv : ((⌊2 * N⌋₊ / d : ℕ) : ℝ) ≤ 2 * N / (d : ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
  rw [hpart, Finset.sum_union hdisj]
  have h1 := hhalf Spos (Finset.filter_subset _ _) (fun a ha b hb heq => by
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  have h2 := hhalf Sneg (Finset.filter_subset _ _) (fun a ha b hb heq => by
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  exact (add_le_add h1 h2).trans_eq (by ring)




lemma sum_dyadic_prod_gcd_le {V N T_div : ℝ} (hV : (1 : ℝ) / 2 ≤ V) (hN : 1 ≤ N)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ ⌊2 * V⌋₊ * ⌊2 * N⌋₊ → (m.divisors.card : ℝ) ≤ T_div) :
    ∑ v ∈ dyadicIoc V, ∑ n₁ ∈ dyadicIoc N, ∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N,
      (Nat.gcd (v * n₁) (v' * n₁') : ℝ) ≤
      (4 * V * N) ^ 2 * (1 + Real.log (4 * V * N)) * T_div ^ 2 := by
  set A := ⌊2 * V⌋₊
  set B := ⌊2 * N⌋₊
  set M := A * B
  have hA1 : 1 ≤ A := Nat.le_floor (by norm_num; linarith)
  have hB1 : 1 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hM1 : 1 ≤ M := Nat.mul_pos hA1 hB1
  have hT_nn : 0 ≤ T_div := (Nat.cast_nonneg _).trans (hT 1 le_rfl hM1)
  have hM_le : (M : ℝ) ≤ 4 * V * N := by
    dsimp only [M, A, B]; push_cast
    have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * V)
    have h2 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * N)
    calc (⌊2 * V⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) ≤ (2 * V) * (2 * N) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 4 * V * N := by ring
  let rep : ℕ → ℕ := fun m => ((dyadicIoc V ×ˢ dyadicIoc N).filter (fun p => p.1 * p.2 = m)).card
  have hrep_le : ∀ m ∈ Finset.Icc 1 M, (rep m : ℝ) ≤ T_div := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmM := (Finset.mem_Icc.mp hm).2
    have hcard : rep m ≤ m.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
      · intro p hp
        obtain ⟨hdy, hmul⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 0 < p₁.1 := by
          have := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1; omega
        have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [h1, ← h2, heq])
        exact Prod.ext heq hsnd
    exact (Nat.cast_le.mpr hcard).trans (hT m hm1 hmM)
  have hrew : ∑ v ∈ dyadicIoc V, ∑ n₁ ∈ dyadicIoc N, ∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N,
        (Nat.gcd (v * n₁) (v' * n₁') : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, (rep m : ℝ) * (rep m' : ℝ) * (Nat.gcd m m' : ℝ) := by
    have hprod : ∀ f : ℕ × ℕ → ℝ,
        (∑ p ∈ dyadicIoc V ×ˢ dyadicIoc N, f p) =
        ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ (dyadicIoc V ×ˢ dyadicIoc N).filter (fun p => p.1 * p.2 = m), f p := by
      intro f
      have hmaps : ∀ p ∈ dyadicIoc V ×ˢ dyadicIoc N, p.1 * p.2 ∈ Finset.Icc 1 M := fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        have hp1 : 1 ≤ p.1 := by have := (Finset.mem_Ioc.mp h1).1; omega
        have hp2 : 1 ≤ p.2 := by have := (Finset.mem_Ioc.mp h2).1; omega
        exact Finset.mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul (Finset.mem_Ioc.mp h1).2 (Finset.mem_Ioc.mp h2).2⟩
      exact (Finset.sum_fiberwise_of_maps_to hmaps f).symm
    have h1 : (∑ v ∈ dyadicIoc V, ∑ n₁ ∈ dyadicIoc N, ∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N,
          (Nat.gcd (v * n₁) (v' * n₁') : ℝ)) =
        ∑ p ∈ dyadicIoc V ×ˢ dyadicIoc N, ∑ q ∈ dyadicIoc V ×ˢ dyadicIoc N,
          (Nat.gcd (p.1 * p.2) (q.1 * q.2) : ℝ) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro n₁ _
      exact (Finset.sum_product (dyadicIoc V) (dyadicIoc N)
        (fun q => (Nat.gcd (v * n₁) (q.1 * q.2) : ℝ))).symm
    rw [h1, hprod]
    apply Finset.sum_congr rfl; intro m _
    have h2 : ∀ p ∈ (dyadicIoc V ×ˢ dyadicIoc N).filter (fun p => p.1 * p.2 = m),
        (∑ q ∈ dyadicIoc V ×ˢ dyadicIoc N, (Nat.gcd (p.1 * p.2) (q.1 * q.2) : ℝ)) =
        ∑ m' ∈ Finset.Icc 1 M, (rep m' : ℝ) * (Nat.gcd m m' : ℝ) := by
      intro p hp
      have hpm : p.1 * p.2 = m := (Finset.mem_filter.mp hp).2
      rw [hpm, hprod]
      apply Finset.sum_congr rfl; intro m' _
      have hconst : ∑ q ∈ (dyadicIoc V ×ˢ dyadicIoc N).filter (fun q => q.1 * q.2 = m'),
            (Nat.gcd m (q.1 * q.2) : ℝ) =
          ∑ _q ∈ (dyadicIoc V ×ˢ dyadicIoc N).filter (fun q => q.1 * q.2 = m'),
            (Nat.gcd m m' : ℝ) :=
        Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m' _; ring
  rw [hrew]
  have hle : ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M,
        (rep m : ℝ) * (rep m' : ℝ) * (Nat.gcd m m' : ℝ) ≤
      T_div ^ 2 * ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, (Nat.gcd m m' : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m' hm' => ?_
    have hrr : (rep m : ℝ) * (rep m' : ℝ) ≤ T_div ^ 2 := by
      rw [sq]; exact mul_le_mul (hrep_le m hm) (hrep_le m' hm') (Nat.cast_nonneg _) hT_nn
    exact mul_le_mul_of_nonneg_right hrr (Nat.cast_nonneg _)
  refine hle.trans ?_
  have hsq := sum_Icc_sq_gcd_le M hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog_le : 1 + Real.log (M : ℝ) ≤ 1 + Real.log (4 * V * N) := by
    linarith [Real.log_le_log hM_pos hM_le]
  have hsq_le : (M : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ≤ (4 * V * N) ^ 2 * (1 + Real.log (4 * V * N)) :=
    mul_le_mul (pow_le_pow_left₀ hM_pos.le hM_le 2) hlog_le
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1); linarith) (by positivity)
  calc T_div ^ 2 * ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, (Nat.gcd m m' : ℝ)
      ≤ T_div ^ 2 * ((M : ℝ) ^ 2 * (1 + Real.log (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ ≤ T_div ^ 2 * ((4 * V * N) ^ 2 * (1 + Real.log (4 * V * N))) :=
        mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    _ = (4 * V * N) ^ 2 * (1 + Real.log (4 * V * N)) * T_div ^ 2 := by ring





lemma phase_diff_small_divisor
    {d u v v' n₁ n₁' n₂ n₂' s : ℕ} {a' : ℤ} {h h' : ℕ}
    (_hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (hn₁ : 1 ≤ n₁) (hn₁' : 1 ≤ n₁') (hn₂ : 1 ≤ n₂) (hn₂' : 1 ≤ n₂')
    (hcop_dn2 : Nat.Coprime (d * n₂) (u * v * n₁))
    (hcop_dn2' : Nat.Coprime (d * n₂') (u * v' * n₁'))
    (hcop_s : Nat.Coprime s (u * v * v' * n₁ * n₁')) :
    let D_mod : ℕ := u * v * v' * n₁ * n₁'
    let inv₁ : ℕ := (((d * n₂ : ℕ) : ZMod (u * v * n₁))⁻¹).val
    let inv₂ : ℕ := (((d * n₂' : ℕ) : ZMod (u * v' * n₁'))⁻¹).val
    let b₁ : ℤ := a' * (h : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) * (inv₁ : ℤ)
    let b₂ : ℤ := a' * (h' : ℤ) * ((n₁' : ℤ) - (n₂' : ℤ)) * (inv₂ : ℤ)
    let c_int : ℤ := b₁ * ((v' * n₁' : ℕ) : ℤ) - b₂ * ((v * n₁ : ℕ) : ℤ)
    SwitchSqrt.eC (
      ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
        ((((d * n₂ * s : ℕ) : ZMod (n₁ * (u * v)))⁻¹).val : ℝ)) / ((n₁ * (u * v) : ℕ) : ℝ)) *
    starRingEnd ℂ (SwitchSqrt.eC (
      ((a' : ℝ) * (h' : ℝ) * (((n₁' : ℤ) - (n₂' : ℤ) : ℤ) : ℝ) *
        ((((d * n₂' * s : ℕ) : ZMod (n₁' * (u * v')))⁻¹).val : ℝ)) / ((n₁' * (u * v') : ℕ) : ℝ))) =
    SwitchSqrt.eC (((c_int : ℝ) * ((((s : ZMod D_mod)⁻¹).val : ℕ) : ℝ)) / (D_mod : ℝ)) := by
  dsimp only
  set D_mod : ℕ := u * v * v' * n₁ * n₁'
  have hD_pos : 1 ≤ D_mod := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu hv) hv') hn₁) hn₁'
  have h1_pos : 1 ≤ u * v * n₁ := Nat.mul_pos (Nat.mul_pos hu hv) hn₁
  have h2_pos : 1 ≤ u * v' * n₁' := Nat.mul_pos (Nat.mul_pos hu hv') hn₁'
  have : NeZero D_mod := ⟨by omega⟩
  have : NeZero (u * v * n₁) := ⟨by omega⟩
  have : NeZero (u * v' * n₁') := ⟨by omega⟩
  have : NeZero (n₁ * (u * v)) := ⟨(Nat.mul_pos hn₁ (Nat.mul_pos hu hv)).ne'⟩
  have : NeZero (n₁' * (u * v')) := ⟨(Nat.mul_pos hn₁' (Nat.mul_pos hu hv')).ne'⟩
  set t : ℕ := ((s : ZMod D_mod)⁻¹).val

  have hfactor : ∀ (w m n : ℕ) (h0 : ℕ),
      1 ≤ w → 1 ≤ m → 1 ≤ n →
      Nat.Coprime (d * n) (u * w * m) → (u * w * m) ∣ D_mod →
      SwitchSqrt.eC (
        ((a' : ℝ) * (h0 : ℝ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) *
          ((((d * n * s : ℕ) : ZMod (m * (u * w)))⁻¹).val : ℝ)) / ((m * (u * w) : ℕ) : ℝ)) =
      SwitchSqrt.eC (
        (((a' * (h0 : ℤ) * ((m : ℤ) - (n : ℤ)) *
          ((((d * n : ℕ) : ZMod (u * w * m))⁻¹).val : ℤ) : ℤ) : ℝ) * (t : ℝ)) / ((u * w * m : ℕ) : ℝ)) := by
    intro w m n h0 hw hm hn hcop_dn hdvdM
    have hM_pos : 1 ≤ u * w * m := Nat.mul_pos (Nat.mul_pos hu hw) hm
    have : NeZero (u * w * m) := ⟨by omega⟩
    have : NeZero (m * (u * w)) := ⟨(Nat.mul_pos hm (Nat.mul_pos hu hw)).ne'⟩
    have hM_eq : m * (u * w) = u * w * m := by ring
    have hcop_sM : Nat.Coprime s (u * w * m) := hcop_s.coprime_dvd_right hdvdM
    set inv_dn : ℕ := (((d * n : ℕ) : ZMod (u * w * m))⁻¹).val
    set inv_all : ℕ := (((d * n * s : ℕ) : ZMod (u * w * m))⁻¹).val
    have hval_eq : ((((d * n * s : ℕ) : ZMod (m * (u * w)))⁻¹).val : ℝ) = (inv_all : ℝ) := by
      have haux : ∀ {M₁ M₂ : ℕ}, M₁ = M₂ →
          ((((d * n * s : ℕ) : ZMod M₁)⁻¹).val : ℝ) = ((((d * n * s : ℕ) : ZMod M₂)⁻¹).val : ℝ) := by
        rintro M₁ _ rfl; rfl
      exact haux hM_eq
    rw [hval_eq, hM_eq]

    have ht_mod : (s : ZMod (u * w * m)) * (t : ZMod (u * w * m)) = 1 := by
      have hunitD : IsUnit (s : ZMod D_mod) := (ZMod.isUnit_iff_coprime s D_mod).mpr hcop_s
      have hstD : ((s * t : ℕ) : ZMod D_mod) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hunitD
      have hdvdD : (D_mod : ℤ) ∣ ((s * t : ℕ) : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, hstD, sub_self]
      have hdvdM' : ((u * w * m : ℕ) : ℤ) ∣ ((s * t : ℕ) : ℤ) - 1 :=
        (Int.natCast_dvd_natCast.mpr hdvdM).trans hdvdD
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdM'
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_mul] at hz
      exact sub_eq_zero.mp hz
    have hdn_mod : ((d * n : ℕ) : ZMod (u * w * m)) * (inv_dn : ZMod (u * w * m)) = 1 := by
      have hunit : IsUnit ((d * n : ℕ) : ZMod (u * w * m)) :=
        (ZMod.isUnit_iff_coprime (d * n) (u * w * m)).mpr hcop_dn
      rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hunit
    have hall_mod : ((d * n * s : ℕ) : ZMod (u * w * m)) * (inv_all : ZMod (u * w * m)) = 1 := by
      have hcop_all : Nat.Coprime (d * n * s) (u * w * m) := hcop_dn.mul_left hcop_sM
      have hunit : IsUnit ((d * n * s : ℕ) : ZMod (u * w * m)) :=
        (ZMod.isUnit_iff_coprime (d * n * s) (u * w * m)).mpr hcop_all
      rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hunit
    have hprod_one : ((d * n * s : ℕ) : ZMod (u * w * m)) * ((inv_dn * t : ℕ) : ZMod (u * w * m)) = 1 := by
      calc ((d * n * s : ℕ) : ZMod (u * w * m)) * ((inv_dn * t : ℕ) : ZMod (u * w * m))
          = (((d * n : ℕ) : ZMod (u * w * m)) * (inv_dn : ZMod (u * w * m))) *
              ((s : ZMod (u * w * m)) * (t : ZMod (u * w * m))) := by push_cast; ring
        _ = 1 * 1 := by rw [hdn_mod, ht_mod]
        _ = 1 := one_mul 1
    have hunit_all : IsUnit ((d * n * s : ℕ) : ZMod (u * w * m)) :=
      (ZMod.isUnit_iff_coprime (d * n * s) (u * w * m)).mpr (hcop_dn.mul_left hcop_sM)
    have hcong : (inv_all : ZMod (u * w * m)) = ((inv_dn * t : ℕ) : ZMod (u * w * m)) :=
      hunit_all.mul_left_cancel (hall_mod.trans hprod_one.symm)
    have hdvd : ((u * w * m : ℕ) : ℤ) ∣
        a' * (h0 : ℤ) * ((m : ℤ) - (n : ℤ)) * (inv_all : ℤ) -
        a' * (h0 : ℤ) * ((m : ℤ) - (n : ℤ)) * (inv_dn : ℤ) * (t : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hfac : a' * (h0 : ℤ) * ((m : ℤ) - (n : ℤ)) * (inv_all : ℤ) -
          a' * (h0 : ℤ) * ((m : ℤ) - (n : ℤ)) * (inv_dn : ℤ) * (t : ℤ) =
          a' * (h0 : ℤ) * ((m : ℤ) - (n : ℤ)) * ((inv_all : ℤ) - ((inv_dn * t : ℕ) : ℤ)) := by
        push_cast; ring
      rw [hfac, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcong, sub_self, mul_zero]
    obtain ⟨k, hk⟩ := hdvd
    refine SwitchSqrt.eC_eq_of_int_sub (k := k) ?_
    have hden_ne : ((u * w * m : ℕ) : ℝ) ≠ 0 := by positivity
    have hkR : (a' : ℝ) * (h0 : ℝ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (inv_all : ℝ) -
        (((a' * (h0 : ℤ) * ((m : ℤ) - (n : ℤ)) * (inv_dn : ℤ) : ℤ) : ℝ) * (t : ℝ)) =
        ((u * w * m : ℕ) : ℝ) * (k : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hk
      push_cast at this ⊢; linarith
    rw [← sub_div, hkR, mul_div_cancel_left₀ _ hden_ne]
  have hdvd1 : (u * v * n₁) ∣ D_mod := ⟨v' * n₁', by dsimp only [D_mod]; ring⟩
  have hdvd2 : (u * v' * n₁') ∣ D_mod := ⟨v * n₁, by dsimp only [D_mod]; ring⟩
  rw [hfactor v n₁ n₂ h hv hn₁ hn₂ hcop_dn2 hdvd1, hfactor v' n₁' n₂' h' hv' hn₁' hn₂' hcop_dn2' hdvd2]
  have hconj_eC : ∀ θ : ℝ, starRingEnd ℂ (SwitchSqrt.eC θ) = SwitchSqrt.eC (-θ) := fun θ => by
    unfold SwitchSqrt.eC
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  rw [hconj_eC, ← SwitchSqrt.eC_add]
  congr 1
  have hu0 : (u : ℝ) ≠ 0 := by positivity
  have hv0 : (v : ℝ) ≠ 0 := by positivity
  have hv'0 : (v' : ℝ) ≠ 0 := by positivity
  have hn₁0 : (n₁ : ℝ) ≠ 0 := by positivity
  have hn₁'0 : (n₁' : ℝ) ≠ 0 := by positivity
  dsimp only [D_mod]
  push_cast
  field_simp [hu0, hv0, hv'0, hn₁0, hn₁'0]
  ring


lemma gcd_c_int_le
    {d u v v' n₁ n₁' n₂ n₂' : ℕ} {a' : ℤ} {h h' : ℕ}
    (_hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (hn₁ : 1 ≤ n₁) (hn₁' : 1 ≤ n₁') (_hn₂ : 1 ≤ n₂) (_hn₂' : 1 ≤ n₂')
    (hcop_dn2 : Nat.Coprime (d * n₂) (u * v * n₁))
    (hcop_dn2' : Nat.Coprime (d * n₂') (u * v' * n₁')) :
    let D_mod : ℕ := u * v * v' * n₁ * n₁'
    let inv₁ : ℕ := (((d * n₂ : ℕ) : ZMod (u * v * n₁))⁻¹).val
    let inv₂ : ℕ := (((d * n₂' : ℕ) : ZMod (u * v' * n₁'))⁻¹).val
    let b₁ : ℤ := a' * (h : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) * (inv₁ : ℤ)
    let b₂ : ℤ := a' * (h' : ℤ) * ((n₁' : ℤ) - (n₂' : ℤ)) * (inv₂ : ℤ)
    let c_int : ℤ := b₁ * ((v' * n₁' : ℕ) : ℤ) - b₂ * ((v * n₁ : ℕ) : ℤ)
    let C_u : ℤ := a' * ((h : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) * (n₂' : ℤ) * (v' : ℤ) * (n₁' : ℤ) -
        (h' : ℤ) * ((n₁' : ℤ) - (n₂' : ℤ)) * (n₂ : ℤ) * (v : ℤ) * (n₁ : ℤ))
    Nat.gcd c_int.natAbs D_mod ≤
      Nat.gcd C_u.natAbs u *
      Nat.gcd (a'.natAbs * h * ((n₁ : ℤ) - (n₂ : ℤ)).natAbs * (v' * n₁')) (v * n₁) *
      Nat.gcd (a'.natAbs * h' * ((n₁' : ℤ) - (n₂' : ℤ)).natAbs * (v * n₁)) (v' * n₁') := by
  dsimp only
  have : NeZero (u * v * n₁) := ⟨(Nat.mul_pos (Nat.mul_pos hu hv) hn₁).ne'⟩
  have : NeZero (u * v' * n₁') := ⟨(Nat.mul_pos (Nat.mul_pos hu hv') hn₁').ne'⟩
  set inv₁ : ℕ := (((d * n₂ : ℕ) : ZMod (u * v * n₁))⁻¹).val
  set inv₂ : ℕ := (((d * n₂' : ℕ) : ZMod (u * v' * n₁'))⁻¹).val
  set b₁ : ℤ := a' * (h : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) * (inv₁ : ℤ)
  set b₂ : ℤ := a' * (h' : ℤ) * ((n₁' : ℤ) - (n₂' : ℤ)) * (inv₂ : ℤ)
  set c_int : ℤ := b₁ * ((v' * n₁' : ℕ) : ℤ) - b₂ * ((v * n₁ : ℕ) : ℤ)
  set C_u : ℤ := a' * ((h : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) * (n₂' : ℤ) * (v' : ℤ) * (n₁' : ℤ) -
      (h' : ℤ) * ((n₁' : ℤ) - (n₂' : ℤ)) * (n₂ : ℤ) * (v : ℤ) * (n₁ : ℤ))

  have hD_eq : u * v * v' * n₁ * n₁' = u * (v * n₁) * (v' * n₁') := by ring
  rw [hD_eq]
  have hsplit : Nat.gcd c_int.natAbs (u * (v * n₁) * (v' * n₁')) ≤
      Nat.gcd c_int.natAbs u * Nat.gcd c_int.natAbs (v * n₁) * Nat.gcd c_int.natAbs (v' * n₁') :=
    (gcd_mul_right_le _ (u * (v * n₁)) (v' * n₁')).trans
      (Nat.mul_le_mul_right _ (gcd_mul_right_le _ u (v * n₁)))

  have hgcd_mod : ∀ (x y : ℤ) (M : ℕ), (M : ℤ) ∣ x - y → Nat.gcd x.natAbs M = Nat.gcd y.natAbs M := by
    intro x y M hdvd
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have h1 : (Nat.gcd x.natAbs M : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have h2 : (Nat.gcd x.natAbs M : ℤ) ∣ x - y := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hdvd
      have h3 : (Nat.gcd x.natAbs M : ℤ) ∣ y := by
        have hy : y = x - (x - y) := by ring
        rw [hy]; exact dvd_sub h1 h2
      exact Int.natCast_dvd.mp h3
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have h1 : (Nat.gcd y.natAbs M : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have h2 : (Nat.gcd y.natAbs M : ℤ) ∣ x - y := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hdvd
      have h3 : (Nat.gcd y.natAbs M : ℤ) ∣ x := by
        have hx : x = y + (x - y) := by ring
        rw [hx]; exact dvd_add h1 h2
      exact Int.natCast_dvd.mp h3

  have hinv1_mod : ((u * v * n₁ : ℕ) : ℤ) ∣ ((d * n₂ : ℕ) : ℤ) * (inv₁ : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hunit : IsUnit ((d * n₂ : ℕ) : ZMod (u * v * n₁)) :=
      (ZMod.isUnit_iff_coprime (d * n₂) (u * v * n₁)).mpr hcop_dn2
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit, sub_self]
  have hinv2_mod : ((u * v' * n₁' : ℕ) : ℤ) ∣ ((d * n₂' : ℕ) : ℤ) * (inv₂ : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hunit : IsUnit ((d * n₂' : ℕ) : ZMod (u * v' * n₁')) :=
      (ZMod.isUnit_iff_coprime (d * n₂') (u * v' * n₁')).mpr hcop_dn2'
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit, sub_self]
  have hinv1_cop : Nat.Coprime inv₁ (u * v * n₁) := by
    obtain ⟨k, hk⟩ := hinv1_mod
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : (Nat.gcd inv₁ (u * v * n₁) : ℤ) ∣ 1 := by
      have h1 : (Nat.gcd inv₁ (u * v * n₁) : ℤ) ∣ (inv₁ : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have h2 : (Nat.gcd inv₁ (u * v * n₁) : ℤ) ∣ ((u * v * n₁ : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have heq : (1 : ℤ) = ((d * n₂ : ℕ) : ℤ) * (inv₁ : ℤ) - ((u * v * n₁ : ℕ) : ℤ) * k := by linarith
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left h2 _)
    have hnat : Nat.gcd inv₁ (u * v * n₁) ∣ 1 := Int.natCast_dvd_natCast.mp hdvd1
    exact Nat.dvd_one.mp hnat
  have hinv2_cop : Nat.Coprime inv₂ (u * v' * n₁') := by
    obtain ⟨k, hk⟩ := hinv2_mod
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : (Nat.gcd inv₂ (u * v' * n₁') : ℤ) ∣ 1 := by
      have h1 : (Nat.gcd inv₂ (u * v' * n₁') : ℤ) ∣ (inv₂ : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have h2 : (Nat.gcd inv₂ (u * v' * n₁') : ℤ) ∣ ((u * v' * n₁' : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have heq : (1 : ℤ) = ((d * n₂' : ℕ) : ℤ) * (inv₂ : ℤ) - ((u * v' * n₁' : ℕ) : ℤ) * k := by linarith
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left h2 _)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd1)

  have hg0 : Nat.gcd c_int.natAbs u = Nat.gcd C_u.natAbs u := by
    have hcop_u : Nat.Coprime (d * n₂ * n₂') u := by
      have h1 : Nat.Coprime (d * n₂) u := hcop_dn2.coprime_dvd_right ⟨v * n₁, by ring⟩
      have h2 : Nat.Coprime n₂' u :=
        (hcop_dn2'.coprime_dvd_left (dvd_mul_left n₂' d)).coprime_dvd_right ⟨v' * n₁', by ring⟩
      exact h1.mul_left h2
    have hmul_cancel : Nat.gcd ((d * n₂ * n₂' : ℕ) * c_int.natAbs) u = Nat.gcd c_int.natAbs u :=
      hcop_u.gcd_mul_left_cancel c_int.natAbs
    rw [← hmul_cancel]
    have hcast_abs : (d * n₂ * n₂' : ℕ) * c_int.natAbs = (((d * n₂ * n₂' : ℕ) : ℤ) * c_int).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [hcast_abs]
    apply hgcd_mod
    have h1u : (u : ℤ) ∣ ((d * n₂ : ℕ) : ℤ) * (inv₁ : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.mpr ⟨v * n₁, by ring⟩).trans hinv1_mod
    have h2u : (u : ℤ) ∣ ((d * n₂' : ℕ) : ℤ) * (inv₂ : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.mpr ⟨v' * n₁', by ring⟩).trans hinv2_mod
    obtain ⟨k₁, hk₁⟩ := h1u
    obtain ⟨k₂, hk₂⟩ := h2u
    refine ⟨a' * (h : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) * (n₂' : ℤ) * ((v' * n₁' : ℕ) : ℤ) * k₁ -
        a' * (h' : ℤ) * ((n₁' : ℤ) - (n₂' : ℤ)) * (n₂ : ℤ) * ((v * n₁ : ℕ) : ℤ) * k₂, ?_⟩
    dsimp only [c_int, b₁, b₂, C_u]
    push_cast at hk₁ hk₂ ⊢
    linear_combination
      (a' * (h : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) * (n₂' : ℤ) * ((v' : ℤ) * (n₁' : ℤ))) * hk₁ -
      (a' * (h' : ℤ) * ((n₁' : ℤ) - (n₂' : ℤ)) * (n₂ : ℤ) * ((v : ℤ) * (n₁ : ℤ))) * hk₂

  have hg1 : Nat.gcd c_int.natAbs (v * n₁) =
      Nat.gcd (a'.natAbs * h * ((n₁ : ℤ) - (n₂ : ℤ)).natAbs * (v' * n₁')) (v * n₁) := by
    have hmod1 : ((v * n₁ : ℕ) : ℤ) ∣ c_int - b₁ * ((v' * n₁' : ℕ) : ℤ) :=
      ⟨-b₂, by dsimp only [c_int]; ring⟩
    rw [hgcd_mod _ _ _ hmod1]
    have hcop_inv1 : Nat.Coprime inv₁ (v * n₁) := hinv1_cop.coprime_dvd_right ⟨u, by ring⟩
    have habs : (b₁ * ((v' * n₁' : ℕ) : ℤ)).natAbs =
        inv₁ * (a'.natAbs * h * ((n₁ : ℤ) - (n₂ : ℤ)).natAbs * (v' * n₁')) := by
      dsimp only [b₁]
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      ring
    rw [habs, hcop_inv1.gcd_mul_left_cancel]

  have hg2 : Nat.gcd c_int.natAbs (v' * n₁') =
      Nat.gcd (a'.natAbs * h' * ((n₁' : ℤ) - (n₂' : ℤ)).natAbs * (v * n₁)) (v' * n₁') := by
    have hmod2 : ((v' * n₁' : ℕ) : ℤ) ∣ c_int - (-(b₂ * ((v * n₁ : ℕ) : ℤ))) :=
      ⟨b₁, by dsimp only [c_int]; ring⟩
    rw [hgcd_mod _ _ _ hmod2]
    have hcop_inv2 : Nat.Coprime inv₂ (v' * n₁') := hinv2_cop.coprime_dvd_right ⟨u, by ring⟩
    have habs : (-(b₂ * ((v * n₁ : ℕ) : ℤ))).natAbs =
        inv₂ * (a'.natAbs * h' * ((n₁' : ℤ) - (n₂' : ℤ)).natAbs * (v * n₁)) := by
      dsimp only [b₂]
      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      ring
    rw [habs, hcop_inv2.gcd_mul_left_cancel]
  rw [hg0, hg1, hg2] at hsplit
  exact hsplit





private lemma small_divisor_diag_fiber
    {V N T_div : ℝ} {d H₂ : ℕ}
    (hV : (1 : ℝ) / 2 ≤ V) (hN : 1 ≤ N) (hT_nn : 0 ≤ T_div)
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (8 * V * N ^ 2) (2 * N * (H₂ : ℝ)) →
      (m.divisors.card : ℝ) ≤ T_div)
    (p : (ℕ × ℕ) × (ℕ × ℕ))
    (hp : p ∈ ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
      (fun p => Nat.Coprime p.1.2 p.2.1 ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)) :
    let Pset := ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
      (fun p => Nat.Coprime p.1.2 p.2.1 ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)
    ((Pset.filter (fun q =>
      (p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) =
      (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ))).card : ℝ) ≤
    16 * (Nat.gcd (p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.2 * p.2.1 * p.1.1) : ℝ) * T_div ^ 3 := by
  dsimp only
  set Pset := ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
    (fun p => Nat.Coprime p.1.2 p.2.1 ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)
  have hV_pos : 0 < V := by linarith only [hV]
  have hN_pos : 0 < N := by linarith only [hN]
  obtain ⟨hp_box, _, _, hp_ne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_box
  obtain ⟨hv_dy, hn₁_dy⟩ := Finset.mem_product.mp hp1
  obtain ⟨hn₂_dy, hh_I⟩ := Finset.mem_product.mp hp2
  have hv_gt : V < (p.1.1 : ℝ) := by
    have h1 : (⌊V⌋₊ : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hv_dy).1
    linarith [Nat.lt_floor_add_one V]
  have hn₁_gt : N < (p.1.2 : ℝ) := by
    have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (p.1.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁_dy).1
    linarith [Nat.lt_floor_add_one N]
  have hn₂_gt : N < (p.2.1 : ℝ) := by
    have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂_dy).1
    linarith [Nat.lt_floor_add_one N]
  have hv1 : 1 ≤ p.1.1 := by have := (Finset.mem_Ioc.mp hv_dy).1; omega
  have hn₁1 : 1 ≤ p.1.2 := by have := (Finset.mem_Ioc.mp hn₁_dy).1; omega
  have hn₂1 : 1 ≤ p.2.1 := by have := (Finset.mem_Ioc.mp hn₂_dy).1; omega
  have hh1 : 1 ≤ p.2.2 := (Finset.mem_Icc.mp hh_I).1
  set A : ℕ := p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs
  set B : ℕ := p.1.2 * p.2.1 * p.1.1
  set g : ℕ := Nat.gcd A B
  set p₀ : ℕ := A / g
  set q₀ : ℕ := B / g
  have hA_pos : 0 < A := Nat.mul_pos (by omega) (by omega)
  have hB_pos : 0 < B := by positivity
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hA_pos
  have hp₀_eq : g * p₀ = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hq₀_eq : g * q₀ = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have hp₀_pos : 0 < p₀ := by
    by_contra h0; push Not at h0; have : p₀ = 0 := Nat.le_zero.mp h0; rw [this, mul_zero] at hp₀_eq; omega
  have hq₀_pos : 0 < q₀ := by
    by_contra h0; push Not at h0; have : q₀ = 0 := Nat.le_zero.mp h0; rw [this, mul_zero] at hq₀_eq; omega
  have hcop_pq : Nat.Coprime p₀ q₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hB_gt : V * N ^ 2 < (B : ℝ) := by
    dsimp only [B]; push_cast
    have h1 : N * N < (p.1.2 : ℝ) * (p.2.1 : ℝ) := mul_lt_mul'' hn₁_gt hn₂_gt hN_pos.le hN_pos.le
    have h2 : (N * N) * V < ((p.1.2 : ℝ) * (p.2.1 : ℝ)) * (p.1.1 : ℝ) :=
      mul_lt_mul'' h1 hv_gt (by positivity) hV_pos.le
    linarith


  set Fib := Pset.filter (fun q =>
    (p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) =
    (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ))
  have ht_prop : ∀ q ∈ Fib,
      ∃ t : ℕ, t ∈ Finset.Icc 1 (8 * g) ∧
        q.1.2 * q.2.1 * q.1.1 = t * q₀ ∧
        q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs = t * p₀ := by
    intro q hq
    obtain ⟨hqP, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_box, _, _, hq_ne⟩ := Finset.mem_filter.mp hqP
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_box
    obtain ⟨hqv_dy, hqn₁_dy⟩ := Finset.mem_product.mp hq1
    obtain ⟨hqn₂_dy, hqh_I⟩ := Finset.mem_product.mp hq2
    have hqB_pos : 0 < q.1.2 * q.2.1 * q.1.1 := by
      have h1 : 1 ≤ q.1.1 := by have := (Finset.mem_Ioc.mp hqv_dy).1; omega
      have h2 : 1 ≤ q.1.2 := by have := (Finset.mem_Ioc.mp hqn₁_dy).1; omega
      have h3 : 1 ≤ q.2.1 := by have := (Finset.mem_Ioc.mp hqn₂_dy).1; omega
      positivity
    have habs_eq : A * (q.1.2 * q.2.1 * q.1.1) = (q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs) * B := by
      have h1 := congrArg Int.natAbs heq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
      dsimp only [A, B]; linarith
    have hred : p₀ * (q.1.2 * q.2.1 * q.1.1) = q₀ * (q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs) := by
      have h1 : g * (p₀ * (q.1.2 * q.2.1 * q.1.1)) =
          g * (q₀ * (q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs)) := by
        calc g * (p₀ * (q.1.2 * q.2.1 * q.1.1))
            = (g * p₀) * (q.1.2 * q.2.1 * q.1.1) := by ring
          _ = A * (q.1.2 * q.2.1 * q.1.1) := by rw [hp₀_eq]
          _ = (q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs) * B := habs_eq
          _ = (q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs) * (g * q₀) := by rw [hq₀_eq]
          _ = g * (q₀ * (q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hq₀_dvd : q₀ ∣ q.1.2 * q.2.1 * q.1.1 :=
      hcop_pq.symm.dvd_of_dvd_mul_left ⟨q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs, hred⟩
    set t : ℕ := (q.1.2 * q.2.1 * q.1.1) / q₀
    have ht_mul : t * q₀ = q.1.2 * q.2.1 * q.1.1 := by rw [mul_comm]; exact Nat.mul_div_cancel' hq₀_dvd
    have ht1 : 1 ≤ t := by
      by_contra h0; push Not at h0; have : t = 0 := Nat.lt_one_iff.mp h0; rw [this, zero_mul] at ht_mul; omega
    have ht_p₀ : q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs = t * p₀ := by
      have h1 : q₀ * (q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs) = q₀ * (t * p₀) := by
        rw [← hred, ← ht_mul]; ring
      exact Nat.eq_of_mul_eq_mul_left hq₀_pos h1
    have ht_le : t ≤ 8 * g := by
      have hqB_le : ((q.1.2 * q.2.1 * q.1.1 : ℕ) : ℝ) ≤ 8 * V * N ^ 2 := by
        push_cast
        have hv_le : (q.1.1 : ℝ) ≤ 2 * V :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqv_dy).2).trans (Nat.floor_le (by positivity))
        have hn₁_le : (q.1.2 : ℝ) ≤ 2 * N :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqn₁_dy).2).trans (Nat.floor_le (by positivity))
        have hn₂_le : (q.2.1 : ℝ) ≤ 2 * N :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqn₂_dy).2).trans (Nat.floor_le (by positivity))
        have h12 := mul_le_mul hn₁_le hn₂_le (Nat.cast_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hv_le (Nat.cast_nonneg _) (by positivity)
        linarith
      have hlt : (t : ℝ) * (q₀ : ℝ) < 8 * (g : ℝ) * (q₀ : ℝ) := by
        have hL : (t : ℝ) * (q₀ : ℝ) = ((q.1.2 * q.2.1 * q.1.1 : ℕ) : ℝ) := by
          rw [← ht_mul]; push_cast; ring
        have hR : (g : ℝ) * (q₀ : ℝ) = (B : ℝ) := by rw [← hq₀_eq]; push_cast; ring
        calc (t : ℝ) * (q₀ : ℝ) = ((q.1.2 * q.2.1 * q.1.1 : ℕ) : ℝ) := hL
          _ ≤ 8 * (V * N ^ 2) := by linarith
          _ < 8 * (B : ℝ) := by linarith
          _ = 8 * ((g : ℝ) * (q₀ : ℝ)) := by rw [hR]
          _ = 8 * (g : ℝ) * (q₀ : ℝ) := by ring
      have hlt' : (t : ℝ) < (8 * g : ℝ) := by
        have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by positivity
        nlinarith
      exact_mod_cast hlt'.le
    exact ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, ht_mul.symm, ht_p₀⟩

  have hFib_card : (Fib.card : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 (8 * g),
        ((Fib.filter (fun q => q.1.2 * q.2.1 * q.1.1 = t * q₀ ∧
          q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs = t * p₀)).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card (show Fib ⊆ (Finset.Icc 1 (8 * g)).biUnion (fun t =>
      Fib.filter (fun q => q.1.2 * q.2.1 * q.1.1 = t * q₀ ∧
        q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs = t * p₀)) from fun q hq => by
      obtain ⟨t, ht, h1, h2⟩ := ht_prop q hq
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hq, h1, h2⟩⟩)).trans
      Finset.card_biUnion_le
  refine hFib_card.trans ?_
  have hper_t : ∀ t ∈ Finset.Icc 1 (8 * g),
      ((Fib.filter (fun q => q.1.2 * q.2.1 * q.1.1 = t * q₀ ∧
        q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs = t * p₀)).card : ℝ) ≤ 2 * T_div ^ 3 := by
    intro t ht
    set Ft := Fib.filter (fun q => q.1.2 * q.2.1 * q.1.1 = t * q₀ ∧
      q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs = t * p₀)
    by_cases hne : Ft.Nonempty
    · obtain ⟨q₀', hq₀'⟩ := hne
      obtain ⟨hq₀'Fib, hq₀'B, hq₀'A⟩ := Finset.mem_filter.mp hq₀'
      obtain ⟨hq₀'P, _⟩ := Finset.mem_filter.mp hq₀'Fib
      obtain ⟨hq₀'box, _, _, hq₀'ne⟩ := Finset.mem_filter.mp hq₀'P
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq₀'box
      obtain ⟨hqv, hqn₁⟩ := Finset.mem_product.mp hq1
      obtain ⟨hqn₂, hqh⟩ := Finset.mem_product.mp hq2

      have htq_pos : 1 ≤ t * q₀ := by have := (Finset.mem_Icc.mp ht).1; nlinarith
      have htp_pos : 1 ≤ t * p₀ := by have := (Finset.mem_Icc.mp ht).1; nlinarith
      have htq_le : ((t * q₀ : ℕ) : ℝ) ≤ max (8 * V * N ^ 2) (2 * N * (H₂ : ℝ)) := by
        rw [← hq₀'B]
        refine le_trans ?_ (le_max_left _ _)
        push_cast
        have hv_le : (q₀'.1.1 : ℝ) ≤ 2 * V :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqv).2).trans (Nat.floor_le (by positivity))
        have hn₁_le : (q₀'.1.2 : ℝ) ≤ 2 * N :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqn₁).2).trans (Nat.floor_le (by positivity))
        have hn₂_le : (q₀'.2.1 : ℝ) ≤ 2 * N :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqn₂).2).trans (Nat.floor_le (by positivity))
        have h12 := mul_le_mul hn₁_le hn₂_le (Nat.cast_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hv_le (Nat.cast_nonneg _) (by positivity)
        linarith
      have htp_le : ((t * p₀ : ℕ) : ℝ) ≤ max (8 * V * N ^ 2) (2 * N * (H₂ : ℝ)) := by
        rw [← hq₀'A]
        refine le_trans ?_ (le_max_right _ _)
        push_cast
        have hh_le : (q₀'.2.2 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hqh).2
        have hdiff_le : (((q₀'.1.2 : ℤ) - (q₀'.2.1 : ℤ)).natAbs : ℝ) ≤ 2 * N := by
          have h1 := (Finset.mem_Ioc.mp hqn₁).2
          have h2 := (Finset.mem_Ioc.mp hqn₂).2
          have hnat : ((q₀'.1.2 : ℤ) - (q₀'.2.1 : ℤ)).natAbs ≤ ⌊2 * N⌋₊ := by omega
          exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
        have hm := mul_le_mul hh_le hdiff_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith

      have hcard_le : Ft.card ≤
          ((t * q₀).divisors ×ˢ (t * q₀).divisors ×ˢ (t * p₀).divisors).card := by
        refine Finset.card_le_card_of_injOn (fun q => (q.1.2, q.2.1, q.2.2)) ?_ ?_
        · intro q hq
          obtain ⟨_, hB_eq, hA_eq⟩ := Finset.mem_filter.mp hq
          refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q.2.1 * q.1.1, by rw [← hB_eq]; ring⟩, by omega⟩,
            Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q.1.2 * q.1.1, by rw [← hB_eq]; ring⟩, by omega⟩,
              Nat.mem_divisors.mpr ⟨⟨((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs, hA_eq.symm⟩, by omega⟩⟩⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          simp only [Prod.mk.injEq] at heq
          have hB1 := (Finset.mem_filter.mp hq₁).2.1
          have hB2 := (Finset.mem_filter.mp hq₂).2.1
          have hpos12 : 0 < q₁.1.2 * q₁.2.1 := by
            have hq1P := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1
            have hbox := (Finset.mem_filter.mp hq1P).1
            have h1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hbox).1).2).1
            have h2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).1).1
            exact Nat.mul_pos (by omega) (by omega)
          have hv_eq : q₁.1.1 = q₂.1.1 :=
            Nat.eq_of_mul_eq_mul_left hpos12 (by rw [hB1, ← hB2, heq.1, heq.2.1])
          exact Prod.ext (Prod.ext hv_eq heq.1) (Prod.ext heq.2.1 heq.2.2)
      have hτ1 : ((t * q₀).divisors.card : ℝ) ≤ T_div := hT (t * q₀) htq_pos htq_le
      have hτ2 : ((t * p₀).divisors.card : ℝ) ≤ T_div := hT (t * p₀) htp_pos htp_le
      have hcardR : (Ft.card : ℝ) ≤
          ((t * q₀).divisors.card : ℝ) * (((t * q₀).divisors.card : ℝ) * ((t * p₀).divisors.card : ℝ)) := by
        have h1 := Nat.cast_le (α := ℝ).mpr hcard_le
        rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul] at h1
        exact h1
      have h1 : (Ft.card : ℝ) ≤ T_div ^ 3 := by
        refine hcardR.trans ?_
        have h23 := mul_le_mul hτ1 hτ2 (Nat.cast_nonneg _) hT_nn
        have h123 := mul_le_mul hτ1 h23 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hT_nn
        exact h123.trans_eq (by ring)
      have hnn3 : 0 ≤ T_div ^ 3 := pow_nonneg hT_nn 3
      linarith only [h1, hnn3]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  calc ∑ t ∈ Finset.Icc 1 (8 * g), _
      ≤ ∑ _t ∈ Finset.Icc 1 (8 * g), (2 * T_div ^ 3) := Finset.sum_le_sum hper_t
    _ = ((Finset.Icc 1 (8 * g)).card : ℝ) * (2 * T_div ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 16 * (g : ℝ) * T_div ^ 3 := by simp; ring

lemma small_divisor_diag_count
    {V N T_div : ℝ} {d H₂ : ℕ}
    (hV : (1 : ℝ) / 2 ≤ V) (hN : 1 ≤ N) (hd : 1 ≤ d) (hH₂ : 1 ≤ H₂)
    (hT_nn : 0 ≤ T_div)
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (8 * V * N ^ 2) (2 * N * (H₂ : ℝ)) →
      (m.divisors.card : ℝ) ≤ T_div) :
    let Pset := ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
      (fun p => Nat.Coprime p.1.2 p.2.1 ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)
    (((Pset ×ˢ Pset).filter (fun pq =>
        (pq.1.2.2 : ℤ) * ((pq.1.1.2 : ℤ) - (pq.1.2.1 : ℤ)) * (pq.2.2.1 : ℤ) * (pq.2.1.1 : ℤ) * (pq.2.1.2 : ℤ) =
        (pq.2.2.2 : ℤ) * ((pq.2.1.2 : ℤ) - (pq.2.2.1 : ℤ)) * (pq.1.2.1 : ℤ) * (pq.1.1.1 : ℤ) * (pq.1.1.2 : ℤ))).card : ℝ) ≤
      128 * V * N * (2 * N / (d : ℝ) + 1) * (H₂ : ℝ) * T_div ^ 5 := by
  dsimp only
  set Pset := ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
    (fun p => Nat.Coprime p.1.2 p.2.1 ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)
  have hV_pos : 0 < V := by linarith only [hV]
  have hN_pos : 0 < N := by linarith only [hN]
  have hcard_split : (((Pset ×ˢ Pset).filter (fun pq =>
        (pq.1.2.2 : ℤ) * ((pq.1.1.2 : ℤ) - (pq.1.2.1 : ℤ)) * (pq.2.2.1 : ℤ) * (pq.2.1.1 : ℤ) * (pq.2.1.2 : ℤ) =
        (pq.2.2.2 : ℤ) * ((pq.2.1.2 : ℤ) - (pq.2.2.1 : ℤ)) * (pq.1.2.1 : ℤ) * (pq.1.1.1 : ℤ) * (pq.1.1.2 : ℤ))).card : ℝ) =
      ∑ p ∈ Pset, ((Pset.filter (fun q =>
        (p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) =
        (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ))).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.card_filter]
  rw [hcard_split]
  refine (Finset.sum_le_sum fun p hp => small_divisor_diag_fiber hV hN hT_nn hT p hp).trans ?_



  have hpull : ∑ p ∈ Pset, 16 * (Nat.gcd (p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.2 * p.2.1 * p.1.1) : ℝ) * T_div ^ 3 ≤
      16 * T_div ^ 3 * ∑ n₁ ∈ dyadicIoc N,
        ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂),
          ∑ v ∈ dyadicIoc V, (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) *
            ∑ h ∈ Finset.Icc 1 H₂, (Nat.gcd h (n₁ * n₂ * v) : ℝ) := by
    rw [Finset.mul_sum]
    have hsplit_P : ∑ p ∈ Pset,
          16 * (Nat.gcd (p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.2 * p.2.1 * p.1.1) : ℝ) * T_div ^ 3 ≤
        ∑ p ∈ (dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂),
          if Nat.Coprime p.1.2 p.2.1 ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1 then
            (16 * T_div ^ 3) * ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
              (Nat.gcd p.2.2 (p.1.2 * p.2.1 * p.1.1) : ℝ)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum fun p hp => ?_
      have hcop12 : Nat.Coprime p.1.2 p.2.1 := (Finset.mem_filter.mp hp).2.1
      have hcop_diff : Nat.Coprime ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs (p.1.2 * p.2.1) := by
        rw [Nat.coprime_mul_iff_right]
        have hc1 : Nat.Coprime ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.2 := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hd : Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.2 ∣ Nat.gcd p.1.2 p.2.1 := by
            refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
            have h1 : (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.2 : ℤ) ∣ (p.1.2 : ℤ) - (p.2.1 : ℤ) :=
              Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
            have h2 : (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.2 : ℤ) ∣ (p.1.2 : ℤ) :=
              Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
            have hsub : (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.2 : ℤ) ∣
                (p.1.2 : ℤ) - ((p.1.2 : ℤ) - (p.2.1 : ℤ)) := dvd_sub h2 h1
            exact Int.natCast_dvd_natCast.mp (by simpa only [sub_sub_cancel] using hsub)
          rw [hcop12.gcd_eq_one] at hd; exact Nat.dvd_one.mp hd
        have hc2 : Nat.Coprime ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.2.1 := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hd : Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.2.1 ∣ Nat.gcd p.1.2 p.2.1 := by
            refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have h1 : (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.2.1 : ℤ) ∣ (p.1.2 : ℤ) - (p.2.1 : ℤ) :=
              Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
            have h2 : (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.2.1 : ℤ) ∣ (p.2.1 : ℤ) :=
              Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
            have hadd : (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.2.1 : ℤ) ∣
                ((p.1.2 : ℤ) - (p.2.1 : ℤ)) + (p.2.1 : ℤ) := dvd_add h1 h2
            exact Int.natCast_dvd_natCast.mp (by simpa only [sub_add_cancel] using hadd)
          rw [hcop12.gcd_eq_one] at hd; exact Nat.dvd_one.mp hd
        exact ⟨hc1, hc2⟩
      have hgcd_le : Nat.gcd (p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.2 * p.2.1 * p.1.1) ≤
          Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 * Nat.gcd p.2.2 (p.1.2 * p.2.1 * p.1.1) := by
        calc Nat.gcd (p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.2 * p.2.1 * p.1.1)
            ≤ Nat.gcd p.2.2 (p.1.2 * p.2.1 * p.1.1) *
                Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs (p.1.2 * p.2.1 * p.1.1) := gcd_mul_left_le _ _ _
          _ = Nat.gcd p.2.2 (p.1.2 * p.2.1 * p.1.1) * Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 := by
              rw [hcop_diff.symm.gcd_mul_left_cancel_right]
          _ = _ := mul_comm _ _
      have hgcdR : (Nat.gcd (p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.2 * p.2.1 * p.1.1) : ℝ) ≤
          (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.2 * p.2.1 * p.1.1) : ℝ) := by
        exact_mod_cast hgcd_le
      calc 16 * (Nat.gcd (p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.2 * p.2.1 * p.1.1) : ℝ) * T_div ^ 3
          = (16 * T_div ^ 3) * (Nat.gcd (p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.2 * p.2.1 * p.1.1) : ℝ) := by ring
        _ ≤ (16 * T_div ^ 3) * ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
              (Nat.gcd p.2.2 (p.1.2 * p.2.1 * p.1.1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hgcdR (by positivity)
    refine hsplit_P.trans_eq ?_
    rw [Finset.sum_product, Finset.sum_product]
    conv_lhs => arg 2; ext v; arg 2; ext n₁; rw [Finset.sum_product]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n₂ _
    by_cases hc : Nat.Coprime n₁ n₂ ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂
    · rw [ite_eq_left hc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h _
      rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      apply Finset.sum_eq_zero; intro v _
      apply Finset.sum_eq_zero; intro h _
      exact ite_eq_right hc
  refine hpull.trans ?_
  have hinner_bd : ∀ n₁ ∈ dyadicIoc N,
      ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂),
        ∑ v ∈ dyadicIoc V, (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) *
          ∑ h ∈ Finset.Icc 1 H₂, (Nat.gcd h (n₁ * n₂ * v) : ℝ) ≤
      2 * V * (H₂ : ℝ) * (2 * N / (d : ℝ) + 1) * T_div ^ 2 := by
    intro n₁ hn₁
    have hn₁1 : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp hn₁).1; omega
    have hn₁_le : (n₁ : ℝ) ≤ 2 * N :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₁).2).trans (Nat.floor_le (by positivity))
    have hper_n2 : ∀ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂),
        ∑ v ∈ dyadicIoc V, (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) *
          ∑ h ∈ Finset.Icc 1 H₂, (Nat.gcd h (n₁ * n₂ * v) : ℝ) ≤
        2 * V * (H₂ : ℝ) * T_div ^ 2 := by
      intro n₂ hn₂
      obtain ⟨hn₂_dy, _, _, hne⟩ := Finset.mem_filter.mp hn₂
      have hn₂1 : 1 ≤ n₂ := by have := (Finset.mem_Ioc.mp hn₂_dy).1; omega
      have hn₂_le : (n₂ : ℝ) ≤ 2 * N :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₂_dy).2).trans (Nat.floor_le (by positivity))
      have hdiff_pos : 1 ≤ ((n₁ : ℤ) - (n₂ : ℤ)).natAbs := by omega
      have hdiff_le : (((n₁ : ℤ) - (n₂ : ℤ)).natAbs : ℝ) ≤ max (8 * V * N ^ 2) (2 * N * (H₂ : ℝ)) := by
        refine le_trans ?_ (le_max_right _ _)
        have h1 : ((n₁ : ℤ) - (n₂ : ℤ)).natAbs ≤ ⌊2 * N⌋₊ := by
          have := (Finset.mem_Ioc.mp hn₁).2; have := (Finset.mem_Ioc.mp hn₂_dy).2; omega
        have h2 : (((n₁ : ℤ) - (n₂ : ℤ)).natAbs : ℝ) ≤ 2 * N :=
          (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
        have hH1 : (1 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hH₂
        nlinarith
      have hper_v : ∀ v ∈ dyadicIoc V,
          (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) *
            ∑ h ∈ Finset.Icc 1 H₂, (Nat.gcd h (n₁ * n₂ * v) : ℝ) ≤
          (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) * ((H₂ : ℝ) * T_div) := by
        intro v hv
        have hv1 : 1 ≤ v := by have := (Finset.mem_Ioc.mp hv).1; omega
        have hv_le : (v : ℝ) ≤ 2 * V :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hv).2).trans (Nat.floor_le (by positivity))
        have hprod_le : ((n₁ * n₂ * v : ℕ) : ℝ) ≤ max (8 * V * N ^ 2) (2 * N * (H₂ : ℝ)) := by
          refine le_trans ?_ (le_max_left _ _)
          push_cast
          have h12 := mul_le_mul hn₁_le hn₂_le (Nat.cast_nonneg _) (by positivity)
          have h123 := mul_le_mul h12 hv_le (Nat.cast_nonneg _) (by positivity)
          linarith
        have hprod_pos : 1 ≤ n₁ * n₂ * v := Nat.mul_pos (Nat.mul_pos hn₁1 hn₂1) hv1
        have hτ := hT (n₁ * n₂ * v) hprod_pos hprod_le
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact (sum_Icc_gcd_le H₂ (n₁ * n₂ * v) hprod_pos).trans
          (mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _))
      refine (Finset.sum_le_sum hper_v).trans ?_
      rw [← Finset.sum_mul]
      have hsum_v : ∑ v ∈ dyadicIoc V, (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) ≤ 2 * V * T_div := by
        have hrew : ∑ v ∈ dyadicIoc V, (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ) =
            ∑ v ∈ dyadicIoc V, (Nat.gcd v ((n₁ : ℤ) - (n₂ : ℤ)).natAbs : ℝ) :=
          Finset.sum_congr rfl fun v _ => by rw [Nat.gcd_comm]
        rw [hrew]
        exact (sum_dyadicIoc_gcd_le hV_pos.le hdiff_pos).trans
          (mul_le_mul_of_nonneg_left (hT _ hdiff_pos hdiff_le) (by positivity))
      calc (∑ v ∈ dyadicIoc V, (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ)) * ((H₂ : ℝ) * T_div)
          ≤ (2 * V * T_div) * ((H₂ : ℝ) * T_div) := mul_le_mul_of_nonneg_right hsum_v (by positivity)
        _ = 2 * V * (H₂ : ℝ) * T_div ^ 2 := by ring
    have hcard_n2 : (((dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂)).card : ℝ) ≤
        2 * N / (d : ℝ) + 1 := by
      have hsub : (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂) ⊆
          (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n₂ => (d : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))) := by
        intro n₂ hn₂
        obtain ⟨hdy, _, hdvd, _⟩ := Finset.mem_filter.mp hn₂
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hdy
        obtain ⟨t, ht⟩ := hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, ⟨-t, by linarith⟩⟩
      have h1 : (((dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂)).card : ℝ) ≤
          ((⌊2 * N⌋₊ / d : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (disp_card_ap_Icc_le ⌊2 * N⌋₊ d hd (n₁ : ℤ))
      have h2 : ((⌊2 * N⌋₊ / d : ℕ) : ℝ) ≤ 2 * N / (d : ℝ) :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))
      linarith
    calc ∑ n₂ ∈ _, _
        ≤ ∑ _n₂ ∈ _, (2 * V * (H₂ : ℝ) * T_div ^ 2) := Finset.sum_le_sum hper_n2
      _ = (_ : ℝ) * (2 * V * (H₂ : ℝ) * T_div ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * N / (d : ℝ) + 1) * (2 * V * (H₂ : ℝ) * T_div ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_n2 (by positivity)
      _ = 2 * V * (H₂ : ℝ) * (2 * N / (d : ℝ) + 1) * T_div ^ 2 := by ring
  have hcard_N : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
    unfold dyadicIoc; rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  calc 16 * T_div ^ 3 * ∑ n₁ ∈ dyadicIoc N, _
      ≤ 16 * T_div ^ 3 * ∑ _n₁ ∈ dyadicIoc N, (2 * V * (H₂ : ℝ) * (2 * N / (d : ℝ) + 1) * T_div ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_bd) (by positivity)
    _ = 16 * T_div ^ 3 * (((dyadicIoc N).card : ℝ) * (2 * V * (H₂ : ℝ) * (2 * N / (d : ℝ) + 1) * T_div ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * T_div ^ 3 * ((2 * N) * (2 * V * (H₂ : ℝ) * (2 * N / (d : ℝ) + 1) * T_div ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_N (by positivity)) (by positivity)
    _ ≤ 128 * V * N * (2 * N / (d : ℝ) + 1) * (H₂ : ℝ) * T_div ^ 5 := by
        have hnn : 0 ≤ V * N * (2 * N / (d : ℝ) + 1) * (H₂ : ℝ) * T_div ^ 5 := by positivity
        linarith




end PropSmallDivisorExp
end Conjectures.Goldbach.Maynard11over21
