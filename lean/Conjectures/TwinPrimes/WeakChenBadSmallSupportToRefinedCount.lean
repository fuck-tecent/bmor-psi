import Mathlib

/-!
# Polynomial support for smaller bad factors preserves half of a Chen lower bound

For fixed integers `0 < s < t` and reals `c, A > 0`, there is a threshold `X₀ ≥ 3` such that
for every `X ≥ X₀`, if the Chen count on `X/2 < p + 2 ≤ X` is at least `c * X / (log X)^2`
and some `0 < M ≤ X^A` is divisible by the smaller prime factor `r` of every strict bad
factorization `p + 2 = r * q` with `q^s < r^t`, then at least `(c / 2) * X / (log X)^2`
candidates satisfy `r^t ≤ q^s`.
-/

noncomputable section

namespace Conjectures.TwinPrimes.WeakChenBadSmallSupportToRefinedCount_aux

private lemma fiber_card_le_div {X r : ℕ} (hr : 0 < r) {F : Finset ℕ}
    (hF : ∀ p ∈ F, ∃ q : ℕ, 1 ≤ q ∧ p + 2 = r * q ∧ r * q ≤ X) :
    F.card ≤ X / r := by
  have hmap : Set.MapsTo (fun p : ℕ => (p + 2) / r) (↑F : Set ℕ) (↑(Finset.Icc 1 (X / r)) : Set ℕ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_Icc]
    obtain ⟨q, hq1, hpq, hrqX⟩ := hF p (Finset.mem_coe.mp hp)
    have hdiv : (p + 2) / r = q := by rw [hpq, Nat.mul_div_cancel_left q hr]
    rw [hdiv]
    exact ⟨hq1, (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using hrqX)⟩
  have hinj : Set.InjOn (fun p : ℕ => (p + 2) / r) (↑F : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨q₁, _, hpq₁, _⟩ := hF p₁ (Finset.mem_coe.mp hp₁)
    obtain ⟨q₂, _, hpq₂, _⟩ := hF p₂ (Finset.mem_coe.mp hp₂)
    have hq₁ : (p₁ + 2) / r = q₁ := by rw [hpq₁, Nat.mul_div_cancel_left q₁ hr]
    have hq₂ : (p₂ + 2) / r = q₂ := by rw [hpq₂, Nat.mul_div_cancel_left q₂ hr]
    have hqq : q₁ = q₂ := by dsimp only at heq; rw [← hq₁, ← hq₂, heq]
    have hp12 : p₁ + 2 = p₂ + 2 := by rw [hpq₁, hpq₂, hqq]
    omega
  calc
    F.card ≤ (Finset.Icc 1 (X / r)).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = X / r := by simp

private lemma primeFactors_card_le_log {M X : ℕ} {A : ℝ}
    (hM : 0 < M) (hX : 3 ≤ X) (hA : 0 < A) (hMA : (M : ℝ) ≤ (X : ℝ) ^ A) :
    (M.primeFactors.card : ℝ) ≤ (A / Real.log 2) * Real.log (X : ℝ) := by
  have h2pow : 2 ^ M.primeFactors.card ≤ M := by
    calc
      2 ^ M.primeFactors.card = ∏ _p ∈ M.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ M.primeFactors, p := by
        refine Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ M := Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
  have h2powR : (2 : ℝ) ^ M.primeFactors.card ≤ (X : ℝ) ^ A := by
    have h1 : ((2 ^ M.primeFactors.card : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2pow
    exact (by simpa using h1 : (2 : ℝ) ^ M.primeFactors.card ≤ (M : ℝ)).trans hMA
  have hlog := Real.log_le_log (by positivity) h2powR
  rw [Real.log_pow, Real.log_rpow (by positivity : (0 : ℝ) < (X : ℝ))] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

private lemma r_lower_bound {X s t r q : ℕ}
    (hs : 0 < s) (ht : s < t) (hX : 3 ≤ X) (hr : 2 ≤ r)
    (hXr : X < 2 * (r * q)) (hqt : q ^ s < r ^ t) :
    ((X : ℝ) / 2) ^ ((s : ℝ) / ((s + t : ℕ) : ℝ)) ≤ (r : ℝ) := by
  have hrq_pow : (r * q) ^ s < r ^ (s + t) := by
    calc
      (r * q) ^ s = r ^ s * q ^ s := mul_pow r q s
      _ < r ^ s * r ^ t := Nat.mul_lt_mul_of_pos_left hqt (by positivity)
      _ = r ^ (s + t) := (pow_add r s t).symm
  have hX2_lt : (X : ℝ) / 2 < ((r * q : ℕ) : ℝ) := by
    have h1 : (X : ℝ) < 2 * ((r * q : ℕ) : ℝ) := by exact_mod_cast hXr
    linarith
  have hX2_pos : (0 : ℝ) < (X : ℝ) / 2 := by positivity
  have hpowR : ((X : ℝ) / 2) ^ (s : ℝ) ≤ (r : ℝ) ^ ((s + t : ℕ) : ℝ) := by
    have h1 : ((X : ℝ) / 2) ^ s ≤ ((r * q : ℕ) : ℝ) ^ s :=
      pow_le_pow_left₀ hX2_pos.le hX2_lt.le s
    have h2 : (((r * q) ^ s : ℕ) : ℝ) ≤ ((r ^ (s + t) : ℕ) : ℝ) := by exact_mod_cast hrq_pow.le
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact h1.trans (by simpa using h2)
  have hst_pos : (0 : ℝ) < ((s + t : ℕ) : ℝ) := by positivity
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hX2_pos.le _) hpowR
    (by positivity : (0 : ℝ) ≤ 1 / ((s + t : ℕ) : ℝ))
  rw [← Real.rpow_mul hX2_pos.le, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (r : ℝ))] at hroot
  have hst_ne : ((s + t : ℕ) : ℝ) ≠ 0 := hst_pos.ne'
  have hsimp1 : (s : ℝ) * (1 / ((s + t : ℕ) : ℝ)) = (s : ℝ) / ((s + t : ℕ) : ℝ) := by ring
  have hsimp2 : ((s + t : ℕ) : ℝ) * (1 / ((s + t : ℕ) : ℝ)) = 1 := by field_simp
  rw [hsimp1, hsimp2, Real.rpow_one] at hroot
  exact hroot

private lemma div_r_le {X s t r : ℕ}
    (hs : 0 < s) (ht : s < t) (hX : 3 ≤ X) (hr : 2 ≤ r)
    (hr_ge : ((X : ℝ) / 2) ^ ((s : ℝ) / ((s + t : ℕ) : ℝ)) ≤ (r : ℝ)) :
    ((X / r : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX2pos : (0 : ℝ) < (X : ℝ) / 2 := by positivity
  set α : ℝ := (s : ℝ) / ((s + t : ℕ) : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    have h1 : (s : ℝ) ≤ ((s + t : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right s t
    exact (div_le_one (by positivity : (0 : ℝ) < ((s + t : ℕ) : ℝ))).mpr h1
  have h1sub : 1 - α = (t : ℝ) / ((s + t : ℕ) : ℝ) := by
    have hst_ne : ((s + t : ℕ) : ℝ) ≠ 0 := by positivity
    have hst_eq : ((s + t : ℕ) : ℝ) = (s : ℝ) + (t : ℝ) := by push_cast; rfl
    dsimp [α]
    rw [hst_eq]
    have : (s : ℝ) + (t : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h2pow : (2 : ℝ) ^ α ≤ 2 := by
    calc
      (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le1
      _ = 2 := Real.rpow_one 2
  have hdiv_eq : (X : ℝ) / ((X : ℝ) / 2) ^ α = (2 : ℝ) ^ α * (X : ℝ) ^ (1 - α) := by
    rw [Real.div_rpow hXpos.le (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_div_eq_mul_div, mul_comm (X : ℝ) ((2 : ℝ) ^ α), mul_div_assoc]
    congr 1
    rw [Real.rpow_sub hXpos, Real.rpow_one]
  calc
    ((X / r : ℕ) : ℝ) ≤ (X : ℝ) / (r : ℝ) := Nat.cast_div_le
    _ ≤ (X : ℝ) / ((X : ℝ) / 2) ^ α :=
      div_le_div_of_nonneg_left hXpos.le (Real.rpow_pos_of_pos hX2pos α) hr_ge
    _ = (2 : ℝ) ^ α * (X : ℝ) ^ (1 - α) := hdiv_eq
    _ = (2 : ℝ) ^ α * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ)) := by rw [h1sub]
    _ ≤ 2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right h2pow (by positivity)

private lemma log_cube_le_rpow {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    (Real.log x) ^ 3 ≤ (1 / α) ^ 3 * x ^ (3 * α) := by
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hstep : Real.log x ≤ (1 / α) * x ^ α := by
    have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos α)
    have h2 : α * Real.log x ≤ x ^ α := by
      rw [← Real.log_rpow hxpos]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / α)
    have hαne : α ≠ 0 := hα.ne'
    have hlhs : (1 / α) * (α * Real.log x) = Real.log x := by field_simp
    rwa [hlhs] at h3
  calc
    (Real.log x) ^ 3 ≤ ((1 / α) * x ^ α) ^ 3 := pow_le_pow_left₀ hlog_nn hstep 3
    _ = (1 / α) ^ 3 * (x ^ α) ^ 3 := mul_pow _ _ 3
    _ = (1 / α) ^ 3 * x ^ (3 * α) := by
      congr 1
      rw [← Real.rpow_natCast (x ^ α) 3, ← Real.rpow_mul hxpos.le]
      ring_nf

private lemma exists_threshold {s t : ℕ} (hs : 0 < s) (ht : s < t)
    {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ((A / Real.log 2) * Real.log (X : ℝ)) *
          (2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ))) ≤
        (c / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  set δ : ℝ := (s : ℝ) / ((s + t : ℕ) : ℝ)
  have hδ_pos : 0 < δ := by positivity
  set α : ℝ := δ / 4
  have hα_pos : 0 < α := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := (4 * A / (c * Real.log 2)) * (1 / α) ^ 3
  have hK_pos : 0 < K := by positivity
  refine ⟨max 3 (⌈K ^ (4 / δ)⌉₊ + 1), le_max_left _ _, ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hXK_nat : ⌈K ^ (4 / δ)⌉₊ + 1 ≤ X := (le_max_right _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hKpow_le : K ^ (4 / δ) ≤ (X : ℝ) := by
    have h1 : K ^ (4 / δ) ≤ (⌈K ^ (4 / δ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K ^ (4 / δ)⌉₊ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : ⌈K ^ (4 / δ)⌉₊ ≤ X)
    exact h1.trans h2
  have hK_le : K ≤ (X : ℝ) ^ α := by
    have h1 := Real.rpow_le_rpow (by positivity) hKpow_le hα_pos.le
    rw [← Real.rpow_mul hK_pos.le] at h1
    have hδne : δ ≠ 0 := hδ_pos.ne'
    have hexp : (4 / δ) * α = 1 := by dsimp [α]; field_simp
    rw [hexp, Real.rpow_one] at h1
    exact h1
  have hlog3 := log_cube_le_rpow hα_pos hX1
  have hts_eq : (t : ℝ) / ((s + t : ℕ) : ℝ) = 1 - δ := by
    have hst_eq : ((s + t : ℕ) : ℝ) = (s : ℝ) + (t : ℝ) := by push_cast; rfl
    dsimp [δ]
    rw [hst_eq]
    have : (s : ℝ) + (t : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [le_div_iff₀ (pow_pos hlogX_pos 2)]
  have hXprod : (X : ℝ) ^ α * (X : ℝ) ^ (3 * α) * (X : ℝ) ^ (1 - δ) = (X : ℝ) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    have hexp : α + 3 * α + (1 - δ) = 1 := by dsimp [α]; ring
    rw [hexp, Real.rpow_one]
  have hcoeff : (2 * A / Real.log 2) * (1 / α) ^ 3 = (c / 2) * K := by
    dsimp [K]
    have hcne : c ≠ 0 := hc.ne'
    have hl2ne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp
    ring
  calc
    ((A / Real.log 2) * Real.log (X : ℝ)) *
        (2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ))) * (Real.log (X : ℝ)) ^ 2
        = (2 * A / Real.log 2) * (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (1 - δ) := by
          rw [hts_eq]; ring
    _ ≤ (2 * A / Real.log 2) * ((1 / α) ^ 3 * (X : ℝ) ^ (3 * α)) * (X : ℝ) ^ (1 - δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = ((c / 2) * K) * (X : ℝ) ^ (3 * α) * (X : ℝ) ^ (1 - δ) := by
          rw [← hcoeff]; ring
    _ ≤ ((c / 2) * (X : ℝ) ^ α) * (X : ℝ) ^ (3 * α) * (X : ℝ) ^ (1 - δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hK_le (by positivity)
    _ = (c / 2) * ((X : ℝ) ^ α * (X : ℝ) ^ (3 * α) * (X : ℝ) ^ (1 - δ)) := by ring
    _ = (c / 2) * (X : ℝ) := by rw [hXprod]

end Conjectures.TwinPrimes.WeakChenBadSmallSupportToRefinedCount_aux

theorem Conjectures.TwinPrimes.WeakChenBadSmallSupportToRefinedCount :
  (by
    classical
    exact
      ∀ s t : ℕ, 0 < s → s < t → ∀ c A : ℝ, 0 < c → 0 < A →
        ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
          let W := (Finset.range (X+1)).filter (fun p =>
            p.Prime ∧ X < 2*(p+2) ∧ p+2 ≤ X)
          let chen := W.filter (fun p => ∃ r q : ℕ,
            q.Prime ∧ (r=1 ∨ r.Prime) ∧ r ≤ q ∧ p+2=r*q)
          let good := W.filter (fun p => ∃ r q : ℕ,
            q.Prime ∧ (r=1 ∨ r.Prime) ∧ r ≤ q ∧ p+2=r*q ∧ r^t ≤ q^s)
          c*(X : ℝ)/(Real.log (X : ℝ))^2 ≤ (chen.card : ℝ) →
          (∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ (X : ℝ)^A ∧
            ∀ p ∈ W, ∀ r q : ℕ, r.Prime → q.Prime → r ≤ q →
              p+2=r*q → q^s < r^t → r ∣ M) →
          (c/2)*(X : ℝ)/(Real.log (X : ℝ))^2 ≤ (good.card : ℝ)) := by
  intro s t hs ht c A hc hA
  obtain ⟨X₀, hX₀3, hX₀⟩ :=
    Conjectures.TwinPrimes.WeakChenBadSmallSupportToRefinedCount_aux.exists_threshold hs ht hc hA
  refine ⟨X₀, hX₀3, ?_⟩
  intro X hX W chen good hchen hMex
  have hX3 : 3 ≤ X := le_trans hX₀3 hX
  obtain ⟨M, hMpos, hMA, hMdiv⟩ := hMex
  classical
  set bad := chen \ good
  have hgood_sub : good ⊆ chen := by
    intro p hp
    obtain ⟨hpW, r, q, hqP, hr1P, hrq, hpq, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpW, ⟨r, q, hqP, hr1P, hrq, hpq⟩⟩
  have hcard_split : good.card + bad.card = chen.card := by
    have hdiff : bad.card = chen.card - good.card := Finset.card_sdiff_of_subset hgood_sub
    have hle : good.card ≤ chen.card := Finset.card_le_card hgood_sub
    rw [hdiff, Nat.add_sub_of_le hle]
  set S : Finset ℕ := M.primeFactors.filter (fun r : ℕ =>
    ((X : ℝ) / 2) ^ ((s : ℝ) / ((s + t : ℕ) : ℝ)) ≤ (r : ℝ))
  let F : ℕ → Finset ℕ := fun r =>
    bad.filter (fun p => ∃ q : ℕ, 1 ≤ q ∧ p + 2 = r * q ∧ r * q ≤ X)
  have hbad_sub : bad ⊆ S.biUnion F := by
    intro p hp
    have hmem := Finset.mem_sdiff.mp hp
    have hp_chen := Finset.mem_filter.mp hmem.1
    have hpW : p ∈ W := hp_chen.1
    have hpW' := (Finset.mem_filter.mp hpW).2
    obtain ⟨r, q, hqP, hr1P, hrq, hpq⟩ := hp_chen.2
    have hrt_gt : q ^ s < r ^ t := by
      by_contra hle
      have hrt : r ^ t ≤ q ^ s := Nat.le_of_not_lt hle
      exact hmem.2 (Finset.mem_filter.mpr ⟨hpW, ⟨r, q, hqP, hr1P, hrq, hpq, hrt⟩⟩)
    have hrP : r.Prime := by
      rcases hr1P with rfl | hrP
      · exfalso
        have h1 : 1 ^ t ≤ q ^ s := by
          rw [one_pow]
          exact one_le_pow₀ hqP.one_lt.le
        exact not_lt_of_ge h1 hrt_gt
      · exact hrP
    have hrM : r ∣ M := hMdiv p hpW r q hrP hqP hrq hpq hrt_gt
    have hXr : X < 2 * (r * q) := by rw [← hpq]; exact hpW'.2.1
    have hrqX : r * q ≤ X := by rw [← hpq]; exact hpW'.2.2
    have hr_low :=
      Conjectures.TwinPrimes.WeakChenBadSmallSupportToRefinedCount_aux.r_lower_bound
        hs ht hX3 hrP.two_le hXr hrt_gt
    refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrP, hrM, hMpos.ne'⟩, hr_low⟩
    · exact Finset.mem_filter.mpr ⟨hp, ⟨q, hqP.one_lt.le, hpq, hrqX⟩⟩
  have hbad_nat : bad.card ≤ ∑ r ∈ S, (F r).card :=
    (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
  have hbad_real : (bad.card : ℝ) ≤
      (M.primeFactors.card : ℝ) * (2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ))) := by
    have hS_le : (S.card : ℝ) ≤ (M.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc
      (bad.card : ℝ) ≤ ((∑ r ∈ S, (F r).card : ℕ) : ℝ) := by exact_mod_cast hbad_nat
      _ = ∑ r ∈ S, ((F r).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ r ∈ S, (2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrMem := Finset.mem_filter.mp hr
        have hrP : r.Prime := (Nat.mem_primeFactors.mp hrMem.1).1
        have hFr : (F r).card ≤ X / r :=
          Conjectures.TwinPrimes.WeakChenBadSmallSupportToRefinedCount_aux.fiber_card_le_div
            hrP.pos (fun p hp => (Finset.mem_filter.mp hp).2)
        have hdiv :=
          Conjectures.TwinPrimes.WeakChenBadSmallSupportToRefinedCount_aux.div_r_le
            hs ht hX3 hrP.two_le hrMem.2
        exact le_trans (by exact_mod_cast hFr) hdiv
      _ = (S.card : ℝ) * (2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M.primeFactors.card : ℝ) * (2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hS_le (by positivity)
  have hMcard :=
    Conjectures.TwinPrimes.WeakChenBadSmallSupportToRefinedCount_aux.primeFactors_card_le_log
      hMpos hX3 hA hMA
  have hbad_small : (bad.card : ℝ) ≤ (c / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    calc
      (bad.card : ℝ) ≤ (M.primeFactors.card : ℝ) * (2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ))) :=
        hbad_real
      _ ≤ ((A / Real.log 2) * Real.log (X : ℝ)) * (2 * (X : ℝ) ^ ((t : ℝ) / ((s + t : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hMcard (by positivity)
      _ ≤ (c / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hX₀ X hX
  have hsplitR : (good.card : ℝ) + (bad.card : ℝ) = (chen.card : ℝ) := by
    exact_mod_cast hcard_split
  have hhalf : c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
      (c / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + (c / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    ring
  linarith
