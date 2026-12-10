import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs

/-!
# The norm of the endpoint vector (first half of (I.10.5))

`Σ_g Σ_{u ∈ states of g} |f_D(u)|² ≤ A² B² · #I_M · #I_N · #C`, where `I_M` are the rough `m` in
`(a, b]`, `I_N` the `n ∈ (c₂, d₂]` with `β n ≠ 0`, and `C` the products `c ≤ 8 D Y` of `J + 1`
marks with `c b ≥ D Y M₁`: a state with `f_D ≠ 0` is determined by `(c, m, n)`, its position
being `(c m, n)`, and its fibre by the position, which is prime to `N`.
-/

namespace KcShiftTII
namespace C2Red

open Finset Classical

lemma mem_stateSet_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    {u : (ℕ × ℕ) × ℕ} :
    u ∈ stateSet x N k lam J D Y M₁ M₂ g ↔
      u.1 ∈ (boxD D Y M₁ M₂).filter (inFiber N g) ∧ u.2 ∈ u.1.1.divisors ∧
        u.2 ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) u.2 := by
  classical
  unfold stateSet
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, hv, c, hc, rfl⟩; exact ⟨hv, hc.1, hc.2⟩
  · rintro ⟨hv, hc1, hc2⟩; exact ⟨u.1, hv, u.2, ⟨hc1, hc2⟩, rfl⟩

theorem normSq_fD_le {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ a b c₂ d₂ : ℕ}
    {α β : ℕ → ℂ} {A B : ℝ} (hN : N ≠ 0) (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ n, ‖β n‖ ≤ B)
    (hcop : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, fD x ζ a b c₂ d₂ α β u ≠ 0 →
      Nat.Coprime u.1.1 N.natAbs) :
    (∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g,
        ‖fD x ζ a b c₂ d₂ α β u‖ ^ 2) ≤
      A ^ 2 * B ^ 2 *
        ((((Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))).card
          : ℕ) : ℝ) *
        ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) *
        ((((Finset.Icc 1 (8 * D * Y)).filter (fun c => isProdCard x N k lam (J + 1) c ∧
          D * Y * M₁ ≤ c * b)).card : ℕ) : ℝ) := by
  classical
  set f := fD x ζ a b c₂ d₂ α β
  set S := fun g => stateSet x N k lam J D Y M₁ M₂ g
  set Im := (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
  set In := (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)
  set Cs := (Finset.Icc 1 (8 * D * Y)).filter (fun c => isProdCard x N k lam (J + 1) c ∧
    D * Y * M₁ ≤ c * b)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hα 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hβ 0)
  set Act := (Finset.range N.natAbs).sigma (fun g => (S g).filter (fun u => f u ≠ 0))
  have hfval : ∀ u, f u ≠ 0 → (u.1.1 / u.2) ∈ Im ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ ∧
      f u = α (u.1.1 / u.2) * β u.1.2 := by
    intro u hu
    simp only [f, fD] at hu ⊢
    split_ifs at hu ⊢ with hc
    · exact ⟨hc.1, hc.2, rfl⟩
    · exact absurd rfl hu
  have hsum : (∑ g ∈ Finset.range N.natAbs, ∑ u ∈ S g, ‖f u‖ ^ 2) =
      ∑ p ∈ Act, ‖f p.2‖ ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs with h
    · rfl
    · push Not at h; rw [h, norm_zero]; ring
  have hle : ∀ p ∈ Act, ‖f p.2‖ ^ 2 ≤ A ^ 2 * B ^ 2 := by
    intro p hp
    have hp2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    obtain ⟨_, _, he⟩ := hfval p.2 hp2
    rw [he, norm_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hα _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hβ _) 2) (by positivity) (by positivity)
  have hmap : ∀ p ∈ Act, (p.2.2, p.2.1.1 / p.2.2, p.2.1.2) ∈ Cs ×ˢ Im ×ˢ In := by
    intro p hp
    obtain ⟨hg, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨huS, hne⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hm, hn, he⟩ := hfval p.2 hne
    obtain ⟨hv, hdiv, hc8, hpc⟩ := mem_stateSet_iff.mp huS
    have hbox := (Finset.mem_filter.mp hv).1
    unfold boxD at hbox
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hbox
    have hcpos : 0 < p.2.2 := Nat.pos_of_mem_divisors hdiv
    have hdvd : p.2.2 ∣ p.2.1.1 := Nat.dvd_of_mem_divisors hdiv
    have hmb : p.2.1.1 / p.2.2 ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨hm, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcpos, hc8⟩, hpc, ?_⟩
      calc D * Y * M₁ ≤ p.2.1.1 := hbox.1.1
        _ = p.2.2 * (p.2.1.1 / p.2.2) := (Nat.mul_div_cancel' hdvd).symm
        _ ≤ p.2.2 * b := Nat.mul_le_mul_left _ hmb
    · refine Finset.mem_filter.mpr ⟨hn, ?_⟩
      intro h0; apply hne; rw [he, h0, mul_zero]
  have hinj : Set.InjOn (fun p : (_ : ℕ) × ((ℕ × ℕ) × ℕ) => (p.2.2, p.2.1.1 / p.2.2, p.2.1.2))
      (Act : Set ((_ : ℕ) × ((ℕ × ℕ) × ℕ))) := by
    intro p hp q hq hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hc, hm, hn⟩ := hpq
    obtain ⟨hgp, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hgq, hq2⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hpS, hpne⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hqS, hqne⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hvp, hdp, _, _⟩ := mem_stateSet_iff.mp hpS
    obtain ⟨hvq, hdq, _, _⟩ := mem_stateSet_iff.mp hqS
    have hx : p.2.1.1 = q.2.1.1 := by
      calc p.2.1.1 = p.2.2 * (p.2.1.1 / p.2.2) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdp)).symm
        _ = q.2.2 * (q.2.1.1 / q.2.2) := by rw [hm, hc]
        _ = q.2.1.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdq)
    have hu : p.2 = q.2 := Prod.ext (Prod.ext hx hn) hc
    have hcp := hcop p.1 p.2 hpS hpne
    have hfp := (Finset.mem_filter.mp hvp).2.1
    have hfq := (Finset.mem_filter.mp hvq).2.1
    rw [hu] at hfp
    have hd : N ∣ ((q.1 : ℤ) - (p.1 : ℤ)) * (q.2.1.1 : ℤ) := by
      have := dvd_sub hfp hfq
      have e : ((q.2.1.2 : ℤ) - (p.1 : ℤ) * (q.2.1.1 : ℤ)) -
          ((q.2.1.2 : ℤ) - (q.1 : ℤ) * (q.2.1.1 : ℤ)) = ((q.1 : ℤ) - (p.1 : ℤ)) * (q.2.1.1 : ℤ) := by
        ring
      rwa [e] at this
    have hcop' : IsCoprime N (q.2.1.1 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      rw [hu] at hcp
      simpa [Int.gcd, Int.natAbs_natCast] using hcp
    have hd2 : N ∣ (q.1 : ℤ) - (p.1 : ℤ) := hcop'.dvd_of_dvd_mul_right hd
    have hlp := Finset.mem_range.mp hgp
    have hlq := Finset.mem_range.mp hgq
    have hg : p.1 = q.1 := by
      obtain ⟨t, ht⟩ := hd2
      have hNa : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
      have hlt : |(q.1 : ℤ) - (p.1 : ℤ)| < |N| := by
        rw [← hNa, abs_lt]; constructor <;> omega
      rw [ht, abs_mul] at hlt
      have ht0 : t = 0 := by
        by_contra h0
        have : 1 ≤ |t| := Int.one_le_abs h0
        have hN0 : 0 < |N| := abs_pos.mpr hN
        nlinarith
      rw [ht0, mul_zero, sub_eq_zero] at ht
      exact_mod_cast ht.symm
    exact Sigma.ext hg (heq_of_eq hu)
  rw [hsum]
  calc ∑ p ∈ Act, ‖f p.2‖ ^ 2 ≤ ∑ _p ∈ Act, A ^ 2 * B ^ 2 := Finset.sum_le_sum hle
    _ = (Act.card : ℝ) * (A ^ 2 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Cs ×ˢ Im ×ˢ In).card : ℝ) * (A ^ 2 * B ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := Finset.card_le_card_of_injOn _ hmap hinj
        exact_mod_cast this
    _ = _ := by
        rw [Finset.card_product, Finset.card_product]; push_cast; ring

end C2Red
end KcShiftTII
