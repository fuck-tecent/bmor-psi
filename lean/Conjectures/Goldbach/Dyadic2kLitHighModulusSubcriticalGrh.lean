import Conjectures.Goldbach.GrhProgressionError
import Mathlib

namespace SubcriticalHighModulus

section
namespace Dyadic2k
open scoped Classical
def height (k : ℕ) : ℕ := 2 ^ k
def DirichletGRHProp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

noncomputable def scale (k : ℕ) : ℝ := height k / Real.log (height k)

noncomputable def level (k : ℕ) (x : ℝ) : ℕ := ⌊(height k : ℝ) ^ x⌋₊

noncomputable def progressionError (k r : ℕ) : ℝ :=
  ((Finset.Ico 1 (height k)).filter (fun n => Odd n ∧ n % r = height k % r)).sum
    (fun n => ArithmeticFunction.vonMangoldt n) - height k / (Nat.totient r : ℝ)

end Dyadic2k
end

section
namespace Task3HB

private lemma succ_le_mul_pow {a : ℝ} (ha : 1 < a) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) * a ^ e := by
  have ht : 0 < a - 1 := by linarith
  have h1 : 1 + (e : ℝ) * (a - 1) ≤ a ^ e := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a - 1) e
    simpa [add_sub_cancel] using this
  have hC1 : 1 ≤ max 1 (1 / (a - 1)) := le_max_left _ _
  have hCt : 1 ≤ max 1 (1 / (a - 1)) * (a - 1) :=
    (div_le_iff₀ ht).mp (le_max_right _ _)
  have he : (e : ℝ) ≤ max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
    have := mul_le_mul_of_nonneg_right hCt (Nat.cast_nonneg e)
    linarith
  calc (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) + max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
        linarith
    _ = max 1 (1 / (a - 1)) * (1 + (e : ℝ) * (a - 1)) := by ring
    _ ≤ max 1 (1 / (a - 1)) * a ^ e :=
        mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one hC1)

private lemma succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  calc (e + 1 : ℝ) = 1 + (e : ℝ) * 1 := by ring
    _ ≤ (1 + 1 : ℝ) ^ e := one_add_mul_le_pow (by norm_num) e
    _ = (2 : ℝ) ^ e := by norm_num

theorem divisor_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  intro ε hε
  classical
  have ha : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hC0ex : ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ e : ℕ, (e + 1 : ℝ) ≤ C0 * ((2 : ℝ) ^ ε) ^ e :=
    ⟨max 1 (1 / ((2 : ℝ) ^ ε - 1)), le_max_left _ _, fun e => succ_le_mul_pow ha e⟩
  obtain ⟨C0, hC0, hC0e⟩ := hC0ex
  set P : ℕ := ⌈(2 : ℝ) ^ (ε⁻¹)⌉₊
  refine ⟨C0 ^ P, pow_pos (lt_of_lt_of_le zero_lt_one hC0) P, ?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.divisors_zero, Real.zero_rpow hε.ne']
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn
  have hper : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpa : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hε.le
    by_cases h : (p : ℝ) ^ ε < 2
    · simp only [h, ↓reduceIte]
      have h1 := hC0e (n.factorization p)
      have h2 : ((2 : ℝ) ^ ε) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (le_trans zero_le_one ha.le) hpa _
      simpa using h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hC0))
    · simp only [h, ↓reduceIte, one_mul]
      have h2 : (2 : ℝ) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) _
      simpa using (succ_le_two_pow (n.factorization p)).trans h2
  have h1 : (n.divisors.card : ℝ) ≤
      ∏ p ∈ n.primeFactors,
        ((if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) := by
    rw [hcard]
    exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) hper
  have h2 : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then C0 else 1) ≤ C0 ^ P := by
    rw [← Finset.prod_filter, Finset.prod_const]
    refine pow_le_pow_right₀ hC0 ?_
    have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.range P := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hlt : (p : ℝ) < (2 : ℝ) ^ (ε⁻¹) :=
        (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 2) hε).mpr hp.2
      exact Nat.lt_ceil.mpr hlt
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range P))
  have h3 : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p = (n : ℝ) ^ ε := by
    have hcongr : ∀ p ∈ n.primeFactors,
        ((p : ℝ) ^ ε) ^ n.factorization p = ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro p hp
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) (n.factorization p),
        ← Real.rpow_mul hp0 ε (n.factorization p : ℝ),
        ← Real.rpow_natCast (p : ℝ) (n.factorization p),
        ← Real.rpow_mul hp0 (n.factorization p : ℝ) ε, mul_comm]
    rw [Finset.prod_congr rfl hcongr, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    have hnprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn
    rw [hnprod]
  rw [Finset.prod_mul_distrib, h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right h2 ?_)
  exact Real.rpow_nonneg (Nat.cast_nonneg n) ε

end Task3HB
end

section
namespace Task3Disp

open Finset

noncomputable section

theorem tau_power_cap (J : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H n : ℕ, 0 < H → n ≤ H →
      (n.divisors.card : ℝ) ^ J ≤ C * (H : ℝ) ^ η := by
  let e := η / (J + 1 : ℝ)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A, hA, hτ⟩ := Task3HB.divisor_bound e he
  refine ⟨A ^ J, pow_pos hA _, fun H n hH hn => ?_⟩
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (n : ℝ) ≤ H := by exact_mod_cast hn
  have hτ' := (hτ n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg n) hn' he.le) hA.le)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ' J).trans
  rw [mul_pow, ← Real.rpow_natCast ((H : ℝ)^e), ← Real.rpow_mul (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA.le _)
  apply Real.rpow_le_rpow_of_exponent_le hH'

  unfold e
  have hJ : (0 : ℝ) < J + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hJ]
  nlinarith only [hη]

end
end Task3Disp
end

section
namespace Task3Subcritical

open Finset Dyadic2k

theorem odd_progression_interval (H r : ℕ) (hH : Even H) (hr : Odd r) :
    (Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r) =
    (range (H+1)).filter (fun n => n % (2*r) = (H+r) % (2*r)) := by
  have ho : Odd (H+r) := hH.add_odd hr
  have e₁ : (H+r) ≡ 1 [MOD 2] := Nat.odd_iff.mp ho
  have e₂ : (H+r) ≡ H [MOD r] := Nat.add_mod_right _ _
  have he (n : ℕ) : n ≡ (H+r) [MOD 2*r] ↔ Odd n ∧ n ≡ H [MOD r] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hr.coprime_two_left]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨Nat.odd_iff.mpr (h₁.trans e₁), h₂.trans e₂⟩,
      fun ⟨h₁,h₂⟩ => ⟨(show n ≡ 1 [MOD 2] from Nat.odd_iff.mp h₁).trans e₁.symm,
        h₂.trans e₂.symm⟩⟩
  ext n
  simp only [mem_filter, mem_Ico, mem_range]
  change (1 ≤ n ∧ n < H) ∧ Odd n ∧ n ≡ H [MOD r] ↔ n < H+1 ∧ n ≡ H+r [MOD 2*r]
  rw [he]
  constructor
  · exact fun h => ⟨by omega, h.2⟩
  · rintro ⟨h,hn,heq⟩
    have hzero : n ≠ 0 := fun h0 => by simp [h0] at hn
    have hne : n ≠ H := fun h' => (Nat.not_even_iff_odd.mpr hn) (h' ▸ hH)
    exact ⟨⟨by omega, by omega⟩, hn, heq⟩

theorem pointwise_of_grh (hgrh : DirichletGRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ, Odd r → r ≤ height k →
      |progressionError k r| ≤ C * Real.sqrt (height k) * (Real.log (height k))^2 := by
  obtain ⟨A,hA,h⟩ := Conjectures.Goldbach.GrhProgressionError hgrh
  refine ⟨16*A, by positivity, fun k hk r hr hrH => ?_⟩
  let H := height k
  have hH : 2 ≤ H := Nat.one_lt_pow (by omega) (by decide)
  have hev : Even H := by simp [H, height, Nat.even_pow, show k ≠ 0 by omega]
  have hodd := hev.add_odd hr
  have he : H+r ≡ H [MOD r] := Nat.add_mod_right _ _
  have hcop : H.Coprime r := hr.coprime_two_left.pow_left k
  have hclass : (H+r).Coprime (2*r) :=
    Nat.coprime_mul_iff_right.mpr ⟨hodd.coprime_two_right, he.gcd_eq.trans hcop⟩
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have row := h (2*r) (H+r) H (by positivity) hclass hH
  rw [← odd_progression_interval H r hev hr, Nat.totient_two_mul_of_odd hr] at row
  change |progressionError k r| ≤ _ at row
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hrH' : (r : ℝ) ≤ H := by exact_mod_cast hrH
  have hlog : Real.log (2*((2*r:ℕ):ℝ)*H) ≤ 4 * Real.log H := by
    have hp : Real.log ((H : ℝ)^4) = 4 * Real.log H := by rw [Real.log_pow]; norm_num
    rw [← hp]
    apply Real.log_le_log (by positivity)
    push_cast
    calc
      _ ≤ (H : ℝ) * (H * H) * H := by gcongr
      _ = _ := by ring
  have hlog0 : 0 ≤ Real.log (2*((2*r:ℕ):ℝ)*H) := by
    apply Real.log_nonneg
    push_cast
    nlinarith only [hH2, hr1, mul_le_mul hr1 hH2 (by norm_num) (Nat.cast_nonneg r)]
  apply row.trans
  calc
    _ ≤ A * Real.sqrt H * (4 * Real.log H)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog _) (by positivity)
    _ = _ := by dsimp [H]; ring

theorem small_on_short_moduli (hgrh : DirichletGRHProp) (σ : ℝ) (hσ : σ < 1/2)
    (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k ≥ K, ∀ (R : Finset ℕ) (c : ℕ → ℝ),
      (∀ r ∈ R, Odd r ∧ r ≤ level k σ ∧ |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ)^J) →
      |∑ r ∈ R, c r * progressionError k r| ≤ ε * scale k := by
  let η : ℝ := (1/2-σ)/2
  have hη : 0 < η := by dsimp [η]; linarith only [hσ]
  obtain ⟨A,hA,hrow⟩ := pointwise_of_grh hgrh
  obtain ⟨B,hB,hτ⟩ := Task3Disp.tau_power_cap J η hη
  let C : ℝ := (J+1 : ℝ)*B*A
  have hC : 0 < C := by unfold C; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3:ℝ) hη).bound (div_pos hε hC)
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall)
  refine ⟨max b 64, le_max_right _ _, fun k hk R c hc => ?_⟩
  let H := height k
  have hk64 := (le_max_right b 64).trans hk
  have hk1 : 1 ≤ k := by omega
  have hH : 2 ≤ H := Nat.one_lt_pow (by omega) (by decide)
  have hh : 1 < (H : ℝ) := by exact_mod_cast hH
  have hh0 : (0 : ℝ) < H := zero_lt_one.trans hh
  have hlog := Real.log_pos hh
  have hlog3 := hb H ((le_max_left b 64).trans (hk.trans k.lt_two_pow_self.le))
  change ‖Real.log (H : ℝ) ^ (3:ℝ)‖ ≤ ε / C * ‖(H : ℝ)^η‖ at hlog3
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at hlog3
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog.le _),
    abs_of_nonneg (Real.rpow_nonneg hh0.le _)] at hlog3
  have hf : (level k σ : ℝ) ≤ (H : ℝ)^σ := Nat.floor_le (Real.rpow_nonneg hh0.le _)
  have hcap : level k σ ≤ H := by
    exact_mod_cast hf.trans ((Real.rpow_le_rpow_of_exponent_le hh.le (by linarith : σ ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hcard : (R.card : ℝ) ≤ (H : ℝ)^σ := by
    have hs : R ⊆ Icc 1 (level k σ) := by
      intro r hr
      obtain ⟨ho, hq, _⟩ := hc r hr
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at ho), hq⟩
    have hcard' := card_le_card hs
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard'
    exact (show (R.card : ℝ) ≤ level k σ by exact_mod_cast hcard').trans hf
  have hentry (r : ℕ) (hr : r ∈ R) :
      |c r * progressionError k r| ≤
      ((J+1 : ℝ) * (B*(H : ℝ)^η)) * (A * (H : ℝ)^(1/2 : ℝ) * Real.log H ^ 2) := by
    obtain ⟨ho,hr',hw⟩ := hc r hr
    have hqH := hr'.trans hcap
    rw [abs_mul, ← Real.sqrt_eq_rpow]
    exact mul_le_mul (hw.trans <| mul_le_mul_of_nonneg_left
      (hτ H r (by omega) hqH) (by positivity)) (hrow k hk1 r ho hqH) (abs_nonneg _) (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ R, (((J+1 : ℝ) * (B*(H : ℝ)^η)) *
        (A * (H : ℝ)^(1/2 : ℝ) * Real.log H ^ 2)) := sum_le_sum hentry
    _ ≤ (H : ℝ)^σ * (((J+1 : ℝ) * (B*(H : ℝ)^η)) *
        (A * (H : ℝ)^(1/2 : ℝ) * Real.log H ^ 2)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * (H : ℝ)^(1-η) * Real.log H ^ 2 := by
      rw [show 1-η = σ + η + 1/2 by dsimp [η]; ring, Real.rpow_add hh0, Real.rpow_add hh0]
      dsimp [C]
      ring
    _ ≤ _ := by
      change _ ≤ ε * ((H : ℝ) / Real.log H)
      rw [← mul_div_assoc, le_div_iff₀ hlog]
      calc
        _ = (C * (H : ℝ)^(1-η)) * Real.log H ^ 3 := by ring
        _ ≤ (C * (H : ℝ)^(1-η)) * (ε/C * (H : ℝ)^η) :=
          mul_le_mul_of_nonneg_left hlog3 (by positivity)
        _ = ε * ((H : ℝ)^(1-η) * (H : ℝ)^η) := by field_simp
        _ = _ := by rw [← Real.rpow_add hh0, sub_add_cancel, Real.rpow_one]

end Task3Subcritical
end

end SubcriticalHighModulus

open SubcriticalHighModulus in
theorem Conjectures.Goldbach.Dyadic2kLitHighModulusSubcriticalGrh : ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ σ : ℝ, 499/1000 ≤ σ → σ < 1/2 → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧ ∀ k ≥ K, ∀ c : ℕ → ℝ, let H : ℕ := 2^k; let R := (Finset.Ioc (⌊(H:ℝ)^(499/1000:ℝ)⌋₊ : ℕ) ⌊(H:ℝ)^σ⌋₊).filter Odd; let err := fun r : ℕ => ((Finset.Ico 1 H).filter (fun n => Odd n ∧ Nat.mod n r = Nat.mod H r)).sum (fun n => ArithmeticFunction.vonMangoldt n) - (H:ℝ)/(r.totient:ℝ); (∀ r ∈ R, |c r| ≤ (J+1:ℝ)*(r.divisors.card:ℝ)^J) → |R.sum (fun r => c r * err r)| ≤ ε*((H:ℝ)/Real.log H)) := by
  intro grh σ _ hσ J ε hε
  obtain ⟨K,h64,hK⟩ := Task3Subcritical.small_on_short_moduli grh σ hσ J ε hε
  refine ⟨K,h64,?_⟩
  intro k hk c H R err hc
  apply hK k hk R c
  intro r hr
  obtain ⟨hI,ho⟩ := Finset.mem_filter.mp hr
  exact ⟨ho,(Finset.mem_Ioc.mp hI).2,hc r hr⟩
