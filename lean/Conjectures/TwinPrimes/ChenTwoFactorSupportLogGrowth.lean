import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

open Filter
open Finset

private theorem chenAsymp :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ k : ℕ,
      (X : ℝ)/(500*(Real.log (X : ℝ))^2) ≤ (k : ℝ)^2 →
        (1/1000 : ℝ)*Real.sqrt (X : ℝ) ≤ (k : ℝ)/2 * Real.log ((k : ℝ)/2) := by
  have he := (isLittleO_log_rpow_atTop (r := (1/4 : ℝ)) (by norm_num)).def
    (show 0 < (1/48 : ℝ) by norm_num)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually he)
  refine ⟨max 4 X₁, le_max_left _ _, ?_⟩
  intro X hX k hcard
  have h4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hbig : X₁ ≤ X := (le_max_right _ _).trans hX
  have hXr : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  let L := Real.log (X : ℝ)
  let Q := (X : ℝ)^(1/4 : ℝ)
  have hL : 0 < L := Real.log_pos hXr
  have hQ : 0 < Q := Real.rpow_pos_of_pos (by positivity) _
  have hsmall : L ≤ (1/48:ℝ)*Q := by
    simpa only [L, Q, Real.norm_of_nonneg hL.le, Real.norm_of_nonneg hQ.le] using hX₁ X hbig
  have hQQ : Q^2 = Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_eq_rpow, show Q^2 = Q^(2 : ℝ) by simp, ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  have hx : (X : ℝ) ≤ (k : ℝ)^2 * (500 * L^2) :=
    (div_le_iff₀ (by positivity : 0 < 500 * L^2)).mp hcard
  have hscale : Real.sqrt (X : ℝ) ≤ 24 * (k : ℝ) * L := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [hx, sq_nonneg ((k : ℝ)*L)]
  have hhalf : Q ≤ (k : ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 24 * (k : ℝ) by positivity)
    rw [← hQQ] at hscale
    apply (mul_le_mul_iff_left₀ hQ).mp
    nlinarith only [hscale,h]
  have hlog := Real.log_le_log hQ hhalf
  change Real.log ((X : ℝ)^(1/4:ℝ)) ≤ _ at hlog
  rw [Real.log_rpow (lt_trans zero_lt_one hXr)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k : ℝ)/2 by positivity)
  change (k : ℝ)/2 * ((1/4 : ℝ) * L) ≤ _ at hmul
  nlinarith only [hscale, hmul, Real.sqrt_nonneg (X : ℝ)]

private theorem chenSupportCount (A : Finset ℕ) {M : ℕ} (hM : 0 < M)
    (hlen : ∀ p ∈ A, (p+2).primeFactorsList.length = 2)
    (hs : ∀ p ∈ A, ∀ q ∈ (p+2).primeFactors, q ∣ M) :
    A.card ≤ M.primeFactors.card ^ 2 := by
  let pairs := M.primeFactors.product M.primeFactors
  have hsub : A ⊆ pairs.image (fun t : ℕ × ℕ => t.1*t.2-2) := by
    intro p hp
    obtain ⟨u,v,huv⟩ := List.length_eq_two.mp (hlen p hp)
    have hmem (q : ℕ) (hq : q ∈ [u,v]) : q ∈ M.primeFactors := by
      have hqp : q ∈ (p+2).primeFactorsList := huv ▸ hq
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hqp,
        hs p hp q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hqp), hM.ne'⟩
    have hprod : u*v = p+2 := by simpa [huv] using Nat.prod_primeFactorsList (n := p+2) (by omega)
    exact Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hmem u (by simp), hmem v (by simp)⟩,
      by simp [hprod]⟩
  calc
    A.card ≤ _ := Finset.card_le_card hsub
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs, sq]

private theorem chenLogProduct {M : ℕ} (hM : 0 < M) :
    ((M.primeFactors.card : ℝ) / 2) * Real.log ((M.primeFactors.card : ℝ) / 2) ≤
      Real.log (M : ℝ) := by
  classical
  let k := M.primeFactors.card
  change (k:ℝ)/2 * Real.log ((k:ℝ)/2) ≤ _
  by_cases hk : 2 ≤ k
  · let s := M.primeFactors.filter (fun p => p ≤ k/2)
    let b := M.primeFactors.filter (fun p => ¬p ≤ k/2)
    have hsmall : s.card ≤ k/2 := by
      have hs : s ⊆ Icc 1 (k/2) := by
        intro p hp
        obtain ⟨hp, hl⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, hl⟩
      simpa using card_le_card hs
    have htotal : s.card + b.card = k := card_filter_add_card_filter_not ..
    have hb : (k:ℝ)/2 ≤ b.card := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : k ≤ b.card * 2)
    have hkpos : 0 < (k:ℝ)/2 := by positivity
    have hlog : 0 ≤ Real.log ((k:ℝ)/2) :=
      Real.log_nonneg ((one_le_div (by norm_num)).mpr (by exact_mod_cast hk))
    have hdvd : (∏ p ∈ b, p) ∣ M :=
      (prod_dvd_prod_of_subset b M.primeFactors id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd M)
    have hpow : ((k:ℝ)/2)^b.card ≤ M := calc
      _ = ∏ _p ∈ b, ((k:ℝ)/2) := by rw [prod_const]
      _ ≤ ∏ p ∈ b, (p:ℝ) := by
        apply prod_le_prod₀ (fun _ _ => hkpos.le)
        intro p hp
        have hp' := (mem_filter.mp hp).2
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast (by omega : k ≤ p*2)
      _ ≤ (M:ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hM hdvd
    have h := Real.log_le_log (pow_pos hkpos b.card) hpow
    rw [Real.log_pow] at h
    exact (mul_le_mul_of_nonneg_right hb hlog).trans h
  · have hk1 : k ≤ 1 := by omega
    have h : (k:ℝ) ≤ 1 := by exact_mod_cast hk1
    have hlog := Real.log_nonpos (show (0:ℝ) ≤ k/2 by positivity)
      (show (k:ℝ)/2 ≤ 1 by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog).trans
      (Real.log_nonneg (by exact_mod_cast hM))

theorem Conjectures.TwinPrimes.ChenTwoFactorSupportLogGrowth : (by
  classical
  exact
    let W := fun X : ℕ => (Finset.range (X+1)).filter (fun p =>
          p.Prime ∧ Squarefree (p+2) ∧ (p+2).primeFactorsList.length=2)
    (∃ X₁ : ℕ, ∀ X≥X₁, (X : ℝ)/(500*(Real.log (X : ℝ))^2) ≤ ((W X).card : ℝ)) →
        ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, 4≤X₀ ∧ ∀ X≥X₀, ∀ M : ℕ, 0<M →
          (∀ p ∈ W X, ∀ q ∈ (p+2).primeFactors, q ∣ M) →
          c*Real.sqrt (X : ℝ) ≤ Real.log (M : ℝ)) := by
  classical
  intro W hw
  obtain ⟨x₁, hcount⟩ := hw
  obtain ⟨x₂, h₄, hasymp⟩ := chenAsymp
  refine ⟨1/1000, by norm_num, max x₁ x₂, h₄.trans (le_max_right ..), ?_⟩
  intro X hX M hM hs
  have hl (p : ℕ) (hp : p ∈ W X) : (p+2).primeFactorsList.length = 2 :=
    (Finset.mem_filter.mp hp).2.2.2
  have hc := chenSupportCount (W X) hM hl hs
  have hc' : ((W X).card : ℝ) ≤ (M.primeFactors.card : ℝ)^2 := by exact_mod_cast hc
  exact (hasymp X ((le_max_right ..).trans hX) M.primeFactors.card
    ((hcount X ((le_max_left ..).trans hX)).trans hc')).trans (chenLogProduct hM)
