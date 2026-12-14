import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagSetup
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagVZero
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagVNonzeroHelpers

open Finset BigOperators

namespace BettinChandee

open OffDiagVNonzero
-- Section 6: gcdInfty / gamma1 bounds and inner n2' Kloosterman sum bound

private lemma gcd_mul_div_le_div (m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Nat.gcd m (a * b) : ℝ) / ((a * b : ℕ) : ℝ) ≤ (Nat.gcd m b : ℝ) / (b : ℝ) := by
  have hdvd : Nat.gcd m (a * b) ∣ a * Nat.gcd m b := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) a) (Nat.gcd_dvd_right _ _)
  have hle : Nat.gcd m (a * b) ≤ a * Nat.gcd m b :=
    Nat.le_of_dvd (Nat.mul_pos ha (Nat.gcd_pos_of_pos_right _ hb)) hdvd
  have hleR : (Nat.gcd m (a * b) : ℝ) ≤ (a : ℝ) * (Nat.gcd m b : ℝ) := by exact_mod_cast hle
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hleR, show (0 : ℝ) < (b : ℝ) by positivity]

private lemma gcdInfty_k_gamma_bounds
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hN : 1 ≤ N) (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂₀ : n₂'₀ ∈ n2Set b N q₁ q₂ n₁')
    (hu₀ : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂'₀ c)
    (hu₀' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂'₀ c)
    (hcop_ll : Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂')) :
    let lt1 := ℓ₁ / q₁; let lt1' := ℓ₁' / q₁
    let γ := lt1 * lt1' * q₁ * p₁ * n₁'
    let k := b * q₁ * (p₂ / Nat.gcd p₂ q₂) * Nat.lcm d.natAbs d'.natAbs * η
    let h := Nat.gcd k γ; let h₁ := gcdInfty k γ; let γ₁ := γ / h₁
    1 ≤ k ∧ 1 ≤ γ ∧ 1 ≤ γ₁ ∧
    (∀ m : ℕ, (Nat.gcd m γ₁ : ℝ) / (γ₁ : ℝ) ≤ (Nat.gcd m n₁' : ℝ) / (n₁' : ℝ)) ∧
    ((h₁ : ℝ) / (h : ℝ)) * Real.sqrt (γ₁ : ℝ) ≤ 2 * (L : ℝ) * Real.sqrt N := by
  dsimp only
  set lt1 := ℓ₁ / q₁; set lt1' := ℓ₁' / q₁; set A_γ := lt1 * lt1' * q₁ * p₁
  set γ := A_γ * n₁'; set g₂ := Nat.gcd p₂ q₂
  set k := b * q₁ * (p₂ / g₂) * Nat.lcm d.natAbs d'.natAbs * η
  set h := Nat.gcd k γ; set h₁ := gcdInfty k γ; set γ₁ := γ / h₁
  obtain ⟨hp1_pos, hp2_pos, hq1_pos, _⟩ := quadSet_pos hA hpq
  dsimp only at hp1_pos hp2_pos hq1_pos
  have hn1_pos : 1 ≤ n₁' := dyadic_pos (mem_filter.mp hn₁).1
  obtain ⟨hℓ1, _, _, hp1, hq1, hp2, _, hcop_all, hcop12, hv₀⟩ := mem_innerSet_iff_nz.mp hu₀
  obtain ⟨hℓ1', _, _, hp1', hq1', _, _, hcop_all', _, hv₀'⟩ := mem_innerSet_iff_nz.mp hu₀'
  have hlt1_pos : 1 ≤ lt1 := Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hℓ1) hq1) hq1_pos
  have hlt1'_pos : 1 ≤ lt1' := Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hℓ1') hq1') hq1_pos
  have hAγ_pos : 1 ≤ A_γ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hlt1_pos hlt1'_pos) hq1_pos) hp1_pos
  have hγ_pos : 1 ≤ γ := Nat.mul_pos hAγ_pos hn1_pos
  have hp2g_pos : 1 ≤ p₂ / g₂ := Nat.div_pos (Nat.le_of_dvd hp2_pos (Nat.gcd_dvd_left p₂ q₂)) (Nat.gcd_pos_of_pos_left q₂ hp2_pos)
  have hlcm_pos : 1 ≤ Nat.lcm d.natAbs d'.natAbs :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Int.natAbs_ne_zero.mpr hv₀.1) (Int.natAbs_ne_zero.mpr hv₀'.1))
  have hk_pos : 1 ≤ k := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hq1_pos) hp2g_pos) hlcm_pos) hη
  have hh₁_pos : 1 ≤ h₁ := gcdInfty_pos hγ_pos
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd hγ_pos (gcdInfty_dvd k γ)) hh₁_pos
  have hqp := mem_filter.mp hpq
  have hp1_u : p₁ ∈ Lset ∪ {1} := (mem_product.mp hqp.1).1
  have hq1_u : q₁ ∈ Lset ∪ {1} := (mem_product.mp (mem_product.mp (mem_product.mp hqp.1).2).2).1
  obtain ⟨hm₀_cop, hd_cop⟩ := coprime_m_d_of_inner hn₂₀ hu₀
  obtain ⟨_, hd'_cop⟩ := coprime_m_d_of_inner hn₂₀ hu₀'
  have hn1_cop := (mem_filter.mp hn₁).2.2
  have hcop_k_n1' : Nat.Coprime k n₁' := by
    have h1 : Nat.Coprime b n₁' := (hn1_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm
    have h2 : Nat.Coprime q₁ n₁' := coprime_of_dvds hcop_all (hq1.trans (dvd_mul_right _ _)) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have h3 : Nat.Coprime (p₂ / g₂) n₁' := (hn1_cop.coprime_dvd_right (dvd_mul_left _ _)).symm.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have h4 : Nat.Coprime (Nat.lcm d.natAbs d'.natAbs) n₁' :=
      ((hd_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mul_left
        (hd'_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))).coprime_dvd_left
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have h5 : Nat.Coprime η n₁' := coprime_of_dvds hm₀_cop hv₀.2.2.2.2.1 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    exact (((h1.mul_left h2).mul_left h3).mul_left h4).mul_left h5
  have hh₁_eq : h₁ = gcdInfty k A_γ := by
    dsimp [h₁, γ]; rw [gcdInfty_mul hAγ_pos hn1_pos, gcdInfty_eq_one_of_coprime hn1_pos hcop_k_n1', mul_one]
  have hh_eq : h = Nat.gcd k A_γ := by
    dsimp [h, γ]; rw [Nat.gcd_comm, hcop_k_n1'.symm.gcd_mul_right_cancel A_γ, Nat.gcd_comm]
  have hγ₁_eq : γ₁ = (A_γ / h₁) * n₁' := by
    dsimp [γ₁, γ]; exact (Nat.div_mul_right_comm (hh₁_eq ▸ gcdInfty_dvd k A_γ) n₁').symm
  have hA1_pos : 1 ≤ A_γ / h₁ := Nat.div_pos (Nat.le_of_dvd hAγ_pos (hh₁_eq ▸ gcdInfty_dvd k A_γ)) hh₁_pos
  have hn1_leN : (n₁' : ℝ) ≤ N := by
    have h1 := dyadic_le (by positivity) (mem_filter.mp hn₁).1
    exact h1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hp1_pos hp2_pos))
  have hp1n1_leN : (p₁ : ℝ) * (n₁' : ℝ) ≤ N := by
    have h1 := dyadic_le (by positivity) (mem_filter.mp hn₁).1
    have h2 : (p₁ : ℝ) * (n₁' : ℝ) ≤ (p₁ : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 : (p₁ : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ)) = N / (p₂ : ℝ) := by
      rw [Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr (by omega : p₁ ≠ 0)]
    exact h2.trans (h3.trans_le (div_le_self (by positivity) (by exact_mod_cast hp2_pos)))
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
  have hsqrt_le_of_le : ∀ (X : ℕ), (X : ℝ) ≤ (2 * (L : ℝ)) ^ 2 * N → Real.sqrt (X : ℝ) ≤ 2 * (L : ℝ) * Real.sqrt N := fun X hX => by
    calc Real.sqrt (X : ℝ) ≤ Real.sqrt ((2 * (L : ℝ)) ^ 2 * N) := Real.sqrt_le_sqrt hX
      _ = 2 * (L : ℝ) * Real.sqrt N := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hmain_bound : ((h₁ : ℝ) / (h : ℝ)) * Real.sqrt (γ₁ : ℝ) ≤ 2 * (L : ℝ) * Real.sqrt N := by
    by_cases hq1_1 : q₁ = 1
    · by_cases hp1_1 : p₁ = 1
      · have hAγ_s : A_γ = ℓ₁ * ℓ₁' := by dsimp [A_γ, lt1, lt1']; rw [hq1_1, hp1_1]; simp
        have hγ_le : (γ₁ : ℝ) ≤ (2 * (L : ℝ)) ^ 2 * N := by
          have h1 : γ₁ ≤ γ := Nat.div_le_self γ h₁
          have h2 : (γ : ℝ) = (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) := by dsimp [γ]; rw [hAγ_s]; push_cast; ring
          have h3 : (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₁ hℓ1).2.1
          have h4 : (ℓ₁' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₁' hℓ1').2.1
          calc (γ₁ : ℝ) ≤ (γ : ℝ) := by exact_mod_cast h1
            _ = (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) := h2
            _ ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) * N :=
              mul_le_mul (mul_le_mul h3 h4 (Nat.cast_nonneg _) (by positivity)) hn1_leN (Nat.cast_nonneg _) (by positivity)
            _ = (2 * (L : ℝ)) ^ 2 * N := by ring
        by_cases heq_l : ℓ₁ = ℓ₁'
        · have hcop_k_l1 : Nat.Coprime k ℓ₁ := by
            have c1 : Nat.Coprime b ℓ₁ := (coprime_of_dvds hcop_all (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm
            have c2 : Nat.Coprime (p₂ / g₂) ℓ₁ := (coprime_of_dvds hcop12 dvd_rfl ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans hp2)).symm
            have c3 : Nat.Coprime d.natAbs ℓ₁ := by
              have h := hd_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
              simpa [hq1_1] using h
            have c4 : Nat.Coprime d'.natAbs ℓ₁ := by
              have h := hd'_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
              simpa [hq1_1, heq_l] using h
            have c5 : Nat.Coprime η ℓ₁ := by
              have h := coprime_of_dvds hm₀_cop hv₀.2.2.2.2.1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
              simpa [hq1_1] using h
            dsimp [k]; rw [hq1_1, mul_one]
            exact (((c1.mul_left c2).mul_left ((c3.mul_left c4).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))).mul_left c5)
          have hcop_k_A : Nat.Coprime k A_γ := by rw [hAγ_s, ← heq_l]; exact hcop_k_l1.mul_right hcop_k_l1
          have hh1_1 : h₁ = 1 := hh₁_eq.trans (gcdInfty_eq_one_of_coprime hAγ_pos hcop_k_A)
          have hh_1 : h = 1 := hh_eq.trans hcop_k_A.gcd_eq_one
          rw [hh1_1, hh_1]; simp only [Nat.cast_one, div_one, one_mul]; exact hsqrt_le_of_le γ₁ hγ_le
        · have hsq_A : Squarefree A_γ := by
            rw [hAγ_s]
            have hs1 : Squarefree ℓ₁ := by rcases (hA.2 ℓ₁ hℓ1).2.2 with rfl | hp; exact squarefree_one; exact hp.squarefree
            have hs2 : Squarefree ℓ₁' := by rcases (hA.2 ℓ₁' hℓ1').2.2 with rfl | hp; exact squarefree_one; exact hp.squarefree
            exact (Nat.squarefree_mul ((isAmpSet_eq_or_coprime hA hℓ1 hℓ1').resolve_left heq_l)).mpr ⟨hs1, hs2⟩
          have hh1_h : h₁ = h := by rw [hh₁_eq, hh_eq]; exact gcdInfty_eq_gcd_of_squarefree hAγ_pos hsq_A
          have hh0 : (h : ℝ) ≠ 0 := by have := Nat.gcd_pos_of_pos_left γ hk_pos; positivity
          rw [hh1_h, div_self hh0, one_mul]; exact hsqrt_le_of_le γ₁ hγ_le
      · have hℓ1_eq : ℓ₁ = p₁ := eq_of_dvd_amp_of_ne_one hA hp1_u hp1_1 hℓ1 hp1
        have hℓ1'_eq : ℓ₁' = p₁ := eq_of_dvd_amp_of_ne_one hA hp1_u hp1_1 hℓ1' hp1'
        have hAγ_s : A_γ = p₁ * p₁ * p₁ := by dsimp [A_γ, lt1, lt1']; rw [hq1_1, hℓ1_eq, hℓ1'_eq]; simp
        have hcop_k_p1 : Nat.Coprime k p₁ := by
          have c1 : Nat.Coprime b p₁ := coprime_of_dvds hqp.2.2.1 (dvd_mul_right _ _)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
          have c2 : Nat.Coprime (p₂ / g₂) p₁ := (coprime_of_dvds hqp.2.1 (dvd_mul_right _ _) (dvd_mul_right _ _)).symm.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
          have c3 : Nat.Coprime d.natAbs p₁ := hd_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          have c4 : Nat.Coprime d'.natAbs p₁ := hd'_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          have c5 : Nat.Coprime η p₁ := coprime_of_dvds hm₀_cop hv₀.2.2.2.2.1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          dsimp [k]; rw [hq1_1, mul_one]
          exact (((c1.mul_left c2).mul_left ((c3.mul_left c4).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))).mul_left c5)
        have hcop_k_A : Nat.Coprime k A_γ := by rw [hAγ_s]; exact (hcop_k_p1.mul_right hcop_k_p1).mul_right hcop_k_p1
        have hh1_1 : h₁ = 1 := hh₁_eq.trans (gcdInfty_eq_one_of_coprime hAγ_pos hcop_k_A)
        have hh_1 : h = 1 := hh_eq.trans hcop_k_A.gcd_eq_one
        rw [hh1_1, hh_1]; simp only [Nat.cast_one, div_one, one_mul]
        refine hsqrt_le_of_le γ₁ ?_
        have hp1_le : (p₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (mem_Lset_union_one_bounds hA hp1_u).2
        have hγ_eq : (γ : ℝ) = ((p₁ : ℝ) * (p₁ : ℝ)) * ((p₁ : ℝ) * (n₁' : ℝ)) := by dsimp [γ]; rw [hAγ_s]; push_cast; ring
        calc (γ₁ : ℝ) ≤ (γ : ℝ) := by exact_mod_cast Nat.div_le_self γ h₁
          _ = ((p₁ : ℝ) * (p₁ : ℝ)) * ((p₁ : ℝ) * (n₁' : ℝ)) := hγ_eq
          _ ≤ ((2 * (L : ℝ)) * (2 * (L : ℝ))) * N := mul_le_mul (mul_le_mul hp1_le hp1_le (Nat.cast_nonneg _) (by positivity)) hp1n1_leN (by positivity) (by positivity)
          _ = (2 * (L : ℝ)) ^ 2 * N := by ring
    · have hℓ1_eq : ℓ₁ = q₁ := eq_of_dvd_amp_of_ne_one hA hq1_u hq1_1 hℓ1 hq1
      have hℓ1'_eq : ℓ₁' = q₁ := eq_of_dvd_amp_of_ne_one hA hq1_u hq1_1 hℓ1' hq1'
      have hq1_pr : q₁.Prime := (hA.2 q₁ (hℓ1_eq ▸ hℓ1)).2.2.resolve_left hq1_1
      have hq1_dvd_k : q₁ ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
      have hAγ_s : A_γ = q₁ * p₁ := by dsimp [A_γ, lt1, lt1']; rw [hℓ1_eq, hℓ1'_eq, Nat.div_self hq1_pos]; ring
      have hq1_le : (q₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (mem_Lset_union_one_bounds hA hq1_u).2
      by_cases hp1_1 : p₁ = 1
      · have hAγ_q : A_γ = q₁ := by rw [hAγ_s, hp1_1, mul_one]
        have hh1_h : h₁ = h := by rw [hh₁_eq, hh_eq, hAγ_q]; exact gcdInfty_eq_gcd_of_squarefree hq1_pos hq1_pr.squarefree
        have hh0 : (h : ℝ) ≠ 0 := by have := Nat.gcd_pos_of_pos_left γ hk_pos; positivity
        rw [hh1_h, div_self hh0, one_mul]
        have hgi_q : h₁ = q₁ := by rw [hh₁_eq, hAγ_q, gcdInfty_eq_gcd_of_squarefree hq1_pos hq1_pr.squarefree, Nat.gcd_eq_right hq1_dvd_k]
        have hγ1_n1 : γ₁ = n₁' := by rw [hγ₁_eq, hAγ_q, hgi_q, Nat.div_self hq1_pos, one_mul]
        rw [hγ1_n1]
        calc Real.sqrt (n₁' : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt hn1_leN
          _ ≤ 2 * (L : ℝ) * Real.sqrt N := by nlinarith only [hL_ge1, Real.sqrt_nonneg N]
      · have hp1_eq : p₁ = q₁ := (eq_of_dvd_amp_of_ne_one hA hp1_u hp1_1 hℓ1 hp1).symm.trans hℓ1_eq
        have hAγ_qq : A_γ = q₁ * q₁ := by rw [hAγ_s, hp1_eq]
        have hgi_q : gcdInfty k q₁ = q₁ := by rw [gcdInfty_eq_gcd_of_squarefree hq1_pos hq1_pr.squarefree, Nat.gcd_eq_right hq1_dvd_k]
        have hh1_qq : h₁ = q₁ * q₁ := by rw [hh₁_eq, hAγ_qq, gcdInfty_mul hq1_pos hq1_pos, hgi_q]
        have hγ1_n1 : γ₁ = n₁' := by rw [hγ₁_eq, hAγ_qq, hh1_qq, Nat.div_self (Nat.mul_pos hq1_pos hq1_pos), one_mul]
        have hq1_le_h : q₁ ≤ h := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left γ hk_pos)
          (by rw [hh_eq, hAγ_qq]; exact Nat.dvd_gcd hq1_dvd_k (dvd_mul_right q₁ q₁))
        have hrat_le : (h₁ : ℝ) / (h : ℝ) ≤ (q₁ : ℝ) := by
          rw [hh1_qq, Nat.cast_mul, div_le_iff₀ (by exact_mod_cast Nat.gcd_pos_of_pos_left γ hk_pos)]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq1_le_h) (Nat.cast_nonneg _)
        rw [hγ1_n1]
        exact mul_le_mul (hrat_le.trans hq1_le) (Real.sqrt_le_sqrt hn1_leN) (Real.sqrt_nonneg _) (by positivity)
  refine ⟨hk_pos, hγ_pos, hγ₁_pos, fun m => ?_, hmain_bound⟩
  rw [hγ₁_eq]; exact gcd_mul_div_le_div m (A_γ / h₁) n₁' hA1_pos hn1_pos

private lemma inner_n2_param_bounds
    {b η L : ℕ} {M N A ε C_d : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' lo hi : ℕ} {d d' : ℤ}
    (hε : 0 < ε) (hCd : 0 < C_d)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_d * (n : ℝ) ^ (ε / 17))
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A)
    (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂)
    (hℓ1 : ℓ₁ ∈ Lset) (hℓ2 : ℓ₂ ∈ Lset) (hℓ1' : ℓ₁' ∈ Lset) (hℓ2' : ℓ₂' ∈ Lset)
    (hq1 : q₁ ∣ ℓ₁) (hdR : d ∈ dRange (dMax L M N / (q₁ * p₂)))
    (hd'R : d' ∈ dRange (dMax L M N / (q₁ * p₂)))
    (hI_sub : Icc lo hi ⊆ dyadic (N / ((q₁ * q₂ : ℕ) : ℝ)))
    (hγ₁_pos : 1 ≤ (ℓ₁ / q₁) * (ℓ₁' / q₁) * q₁ * p₁ * n₁' /
      gcdInfty (b * q₁ * (p₂ / Nat.gcd p₂ q₂) * Nat.lcm d.natAbs d'.natAbs * η)
        ((ℓ₁ / q₁) * (ℓ₁' / q₁) * q₁ * p₁ * n₁')) :
    let δ_e := ε / 17
    let B := 2 * (b : ℝ) * (L : ℝ) * M * N * A
    let K_kl := max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / δ_e + 1))) * B ^ (8 * δ_e)
    let γ := (ℓ₁ / q₁) * (ℓ₁' / q₁) * q₁ * p₁ * n₁'
    let δ := b * q₂ * ℓ₂ * ℓ₂'
    let k := b * q₁ * (p₂ / Nat.gcd p₂ q₂) * Nat.lcm d.natAbs d'.natAbs * η
    let γ₁ := γ / gcdInfty k γ
    ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) ≤ K_kl ∧
    ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) ≤ K_kl ∧
    ((hi + 1 - lo : ℕ) : ℝ) / ((n₁' : ℝ) * (k : ℝ)) ≤ 4 * (L : ℝ) * Real.sqrt N := by
  dsimp only
  set δ_e := ε / 17; set B := 2 * (b : ℝ) * (L : ℝ) * M * N * A
  set K_kl := max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / δ_e + 1))) * B ^ (8 * δ_e)
  set lt1 := ℓ₁ / q₁; set lt1' := ℓ₁' / q₁; set γ := lt1 * lt1' * q₁ * p₁ * n₁'
  set δ := b * q₂ * ℓ₂ * ℓ₂'; set g₂ := Nat.gcd p₂ q₂
  set k := b * q₁ * (p₂ / g₂) * Nat.lcm d.natAbs d'.natAbs * η
  set h₁ := gcdInfty k γ; set γ₁ := γ / h₁
  have hδ_pos : 0 < δ_e := by positivity
  obtain ⟨hp1_pos, hp2_pos, hq1_pos, hq2_pos⟩ := quadSet_pos hA hpq
  dsimp only at hp1_pos hp2_pos hq1_pos hq2_pos
  have hδ_pos' : 1 ≤ δ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hq2_pos) (isAmpSet_pos hA hℓ2)) (isAmpSet_pos hA hℓ2')
  have hB_ge2 : 2 ≤ B := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
    dsimp [B]; nlinarith [one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 hL1)
      (one_le_mul_of_one_le_of_one_le hM (one_le_mul_of_one_le_of_one_le hN hA_ge1))]
  have hB_ge1 : 1 ≤ B := by linarith only [hB_ge2]
  have hB_pos : 0 < B := by linarith only [hB_ge2]
  have hqp := mem_filter.mp hpq
  have hp1_le : (p₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (mem_Lset_union_one_bounds hA (mem_product.mp hqp.1).1).2
  have hq2_le : (q₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (mem_Lset_union_one_bounds hA (mem_product.mp (mem_product.mp (mem_product.mp hqp.1).2).2).2).2
  have hδ_le_B3 : (δ : ℝ) ≤ B ^ 3 := by
    have h1 : (ℓ₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₂ hℓ2).2.1
    have h2 : (ℓ₂' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₂' hℓ2').2.1
    have h3 : (δ : ℝ) ≤ 8 * (b : ℝ) * (L : ℝ) ^ 3 := by
      dsimp [δ]; push_cast
      have := mul_le_mul (mul_le_mul_of_nonneg_left hq2_le (Nat.cast_nonneg b)) (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
      linarith only [this]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hrest : (1 : ℝ) ≤ (b : ℝ) ^ 2 * M ^ 3 * N ^ 3 * A ^ 3 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hM))
          (one_le_pow₀ hN))
        (one_le_pow₀ hA_ge1)
    have hB3 : B ^ 3 = (8 * (b : ℝ) * (L : ℝ) ^ 3) * ((b : ℝ) ^ 2 * M ^ 3 * N ^ 3 * A ^ 3) := by dsimp [B]; ring
    rw [hB3]; nlinarith [show (0 : ℝ) ≤ 8 * (b : ℝ) * (L : ℝ) ^ 3 by positivity]
  have hγ₁_le_B2 : (γ₁ : ℝ) ≤ B ^ 2 := by
    have h1 : γ₁ ≤ γ := Nat.div_le_self γ h₁
    have hγ_nat : γ = ℓ₁ * lt1' * (p₁ * n₁') := by
      calc γ = (q₁ * lt1) * lt1' * (p₁ * n₁') := by dsimp [γ]; ring
        _ = ℓ₁ * lt1' * (p₁ * n₁') := by rw [Nat.mul_div_cancel' hq1]
    have hp1n1_leN : (p₁ : ℝ) * (n₁' : ℝ) ≤ N := by
      have hn1 := dyadic_le (by positivity) (mem_filter.mp hn₁).1
      have h2 := mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg p₁)
      rw [show (p₁ : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ)) = N / (p₂ : ℝ) by rw [Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr (by omega : p₁ ≠ 0)]] at h2
      exact h2.trans (div_le_self (by positivity) (by exact_mod_cast hp2_pos))
    have hℓ1_le : (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₁ hℓ1).2.1
    have hlt1'_le : (lt1' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (Nat.div_le_self _ _).trans (hA.2 ℓ₁' hℓ1').2.1
    have hγ_le : (γ : ℝ) ≤ 4 * (L : ℝ) ^ 2 * N := by
      have hγR : (γ : ℝ) = (ℓ₁ : ℝ) * (lt1' : ℝ) * ((p₁ : ℝ) * (n₁' : ℝ)) := by rw [hγ_nat]; push_cast; ring
      rw [hγR]
      calc _ ≤ ((2 * (L : ℝ)) * (2 * (L : ℝ))) * N :=
            mul_le_mul (mul_le_mul hℓ1_le hlt1'_le (Nat.cast_nonneg _) (by positivity)) hp1n1_leN (by positivity) (by positivity)
        _ = 4 * (L : ℝ) ^ 2 * N := by ring
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hrest : (1 : ℝ) ≤ (b : ℝ) ^ 2 * M ^ 2 * N * A ^ 2 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hM))
          hN)
        (one_le_pow₀ hA_ge1)
    have hB2 : B ^ 2 = (4 * (L : ℝ) ^ 2 * N) * ((b : ℝ) ^ 2 * M ^ 2 * N * A ^ 2) := by dsimp [B]; ring
    have hγ₁R : (γ₁ : ℝ) ≤ (γ : ℝ) := by exact_mod_cast h1
    exact (hγ₁R.trans hγ_le).trans (by rw [hB2]; nlinarith [show (0 : ℝ) ≤ 4 * (L : ℝ) ^ 2 * N by positivity])
  have hτ_δ : ((Nat.divisors δ).card : ℝ) ≤ C_d * B ^ (3 * δ_e) := by
    calc _ ≤ C_d * (δ : ℝ) ^ δ_e := hdiv δ hδ_pos'
      _ ≤ C_d * (B ^ 3) ^ δ_e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hδ_le_B3 hδ_pos.le) hCd.le
      _ = C_d * B ^ (3 * δ_e) := by rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hB_pos.le]; push_cast; rfl
  have hτ_γ1 : ((Nat.divisors γ₁).card : ℝ) ≤ C_d * B ^ (2 * δ_e) := by
    calc _ ≤ C_d * (γ₁ : ℝ) ^ δ_e := hdiv γ₁ hγ₁_pos
      _ ≤ C_d * (B ^ 2) ^ δ_e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hγ₁_le_B2 hδ_pos.le) hCd.le
      _ = C_d * B ^ (2 * δ_e) := by rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le]; push_cast; rfl
  have hlog_γ1 : Real.log (γ₁ : ℝ) + 1 ≤ 2 * (1 / δ_e + 1) * B ^ δ_e := by
    have h1 : Real.log (γ₁ : ℝ) ≤ 2 * Real.log B := by
      have h := Real.log_le_log (by exact_mod_cast hγ₁_pos) hγ₁_le_B2
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have h2 := log_add_one_le_rpow hB_ge1 hδ_pos
    linarith only [h1, h2]
  have hτ_prod1 : ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) ≤ K_kl := by
    have h1 : C_d * B ^ (3 * δ_e) * (C_d * B ^ (2 * δ_e)) = C_d ^ 2 * B ^ (5 * δ_e) := by
      rw [show C_d * B ^ (3 * δ_e) * (C_d * B ^ (2 * δ_e)) = C_d ^ 2 * (B ^ (3 * δ_e) * B ^ (2 * δ_e)) by ring,
        ← Real.rpow_add hB_pos, show 3 * δ_e + 2 * δ_e = 5 * δ_e by ring]
    have h2 : B ^ (5 * δ_e) ≤ B ^ (8 * δ_e) := Real.rpow_le_rpow_of_exponent_le hB_ge1 (by linarith only [hδ_pos])
    calc _ ≤ C_d * B ^ (3 * δ_e) * (C_d * B ^ (2 * δ_e)) := mul_le_mul hτ_δ hτ_γ1 (Nat.cast_nonneg _) (by positivity)
      _ = C_d ^ 2 * B ^ (5 * δ_e) := h1
      _ ≤ max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / δ_e + 1))) * B ^ (8 * δ_e) :=
        mul_le_mul (le_max_left _ _) h2 (by positivity) (by positivity)
  have hτ_prod2 : ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) ≤ K_kl := by
    have hsq : ((Nat.divisors γ₁).card : ℝ) ^ 2 ≤ C_d ^ 2 * B ^ (4 * δ_e) := by
      calc _ ≤ (C_d * B ^ (2 * δ_e)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_γ1 2
        _ = C_d ^ 2 * (B ^ (2 * δ_e) * B ^ (2 * δ_e)) := by ring
        _ = C_d ^ 2 * B ^ (4 * δ_e) := by rw [← Real.rpow_add hB_pos, show 2 * δ_e + 2 * δ_e = 4 * δ_e by ring]
    have h1 : (C_d * B ^ (3 * δ_e)) * (C_d ^ 2 * B ^ (4 * δ_e)) * (2 * (1 / δ_e + 1) * B ^ δ_e) =
        C_d ^ 3 * (2 * (1 / δ_e + 1)) * B ^ (8 * δ_e) := by
      rw [show (C_d * B ^ (3 * δ_e)) * (C_d ^ 2 * B ^ (4 * δ_e)) * (2 * (1 / δ_e + 1) * B ^ δ_e) =
        C_d ^ 3 * (2 * (1 / δ_e + 1)) * (B ^ (3 * δ_e) * B ^ (4 * δ_e) * B ^ δ_e) by ring,
        ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos, show 3 * δ_e + 4 * δ_e + δ_e = 8 * δ_e by ring]
    have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) + 1 := by
      have := Real.log_nonneg (by exact_mod_cast hγ₁_pos : (1 : ℝ) ≤ (γ₁ : ℝ)); linarith only [this]
    calc _ ≤ (C_d * B ^ (3 * δ_e)) * (C_d ^ 2 * B ^ (4 * δ_e)) * (2 * (1 / δ_e + 1) * B ^ δ_e) :=
          mul_le_mul (mul_le_mul hτ_δ hsq (sq_nonneg _) (by positivity)) hlog_γ1 hlog_nn (by positivity)
      _ = C_d ^ 3 * (2 * (1 / δ_e + 1)) * B ^ (8 * δ_e) := h1
      _ ≤ max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / δ_e + 1))) * B ^ (8 * δ_e) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hfrac_le : ((hi + 1 - lo : ℕ) : ℝ) / ((n₁' : ℝ) * (k : ℝ)) ≤ 4 * (L : ℝ) * Real.sqrt N := by
    have hlen : ((hi + 1 - lo : ℕ) : ℝ) ≤ N / ((q₁ * q₂ : ℕ) : ℝ) := by
      have hcard : (Icc lo hi).card ≤ (dyadic (N / ((q₁ * q₂ : ℕ) : ℝ))).card := card_le_card hI_sub
      rw [Nat.card_Icc] at hcard
      exact (by exact_mod_cast hcard : ((hi + 1 - lo : ℕ) : ℝ) ≤ _).trans (dyadic_card_le (by positivity))
    have hn1_gt : N / (2 * (p₁ : ℝ) * (p₂ : ℝ)) < (n₁' : ℝ) := by
      have h := dyadic_gt_half (mem_filter.mp hn₁).1
      rw [div_div, Nat.cast_mul, mul_comm ((p₁ : ℝ) * (p₂ : ℝ)) 2, ← mul_assoc] at h; exact h
    have hp2g_le_k : (p₂ / g₂ : ℕ) ≤ k := by
      have h1 : 1 ≤ b * q₁ := Nat.mul_pos hb hq1_pos
      have h2 : 1 ≤ Nat.lcm d.natAbs d'.natAbs * η :=
        Nat.mul_pos (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Int.natAbs_ne_zero.mpr (mem_filter.mp hdR).2)
          (Int.natAbs_ne_zero.mpr (mem_filter.mp hd'R).2))) hη
      dsimp [k]; calc p₂ / g₂ = 1 * (p₂ / g₂) * 1 := by ring
        _ ≤ (b * q₁) * (p₂ / g₂) * (Nat.lcm d.natAbs d'.natAbs * η) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
        _ = b * q₁ * (p₂ / g₂) * Nat.lcm d.natAbs d'.natAbs * η := by ring
    have hden_ge : (N / (2 * (p₁ : ℝ) * (p₂ : ℝ))) * ((p₂ / g₂ : ℕ) : ℝ) ≤ (n₁' : ℝ) * (k : ℝ) :=
      mul_le_mul hn1_gt.le (by exact_mod_cast hp2g_le_k) (Nat.cast_nonneg _) (by positivity)
    have hp2_eq : (p₂ : ℝ) = (g₂ : ℝ) * ((p₂ / g₂ : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂ q₂)).symm
    have hg2_le_q2 : (g₂ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast Nat.le_of_dvd hq2_pos (Nat.gcd_dvd_right p₂ q₂)
    have hq1_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1_pos
    have hp2g_pos : (0 : ℝ) < ((p₂ / g₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hp2_pos (Nat.gcd_dvd_left p₂ q₂)) (Nat.gcd_pos_of_pos_left q₂ hp2_pos)
    have hsqrtN : (1 : ℝ) ≤ Real.sqrt N := by rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]; exact hN
    calc ((hi + 1 - lo : ℕ) : ℝ) / ((n₁' : ℝ) * (k : ℝ))
        ≤ (N / ((q₁ * q₂ : ℕ) : ℝ)) / ((N / (2 * (p₁ : ℝ) * (p₂ : ℝ))) * ((p₂ / g₂ : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) hlen (by positivity) hden_ge
      _ = 2 * (p₁ : ℝ) * ((g₂ : ℝ) / (q₂ : ℝ)) / (q₁ : ℝ) := by
          rw [Nat.cast_mul, hp2_eq]
          have hN0 : N ≠ 0 := by linarith only [hN]
          have hq10 : (q₁ : ℝ) ≠ 0 := by positivity
          have hq20 : (q₂ : ℝ) ≠ 0 := by positivity
          have hp10 : (p₁ : ℝ) ≠ 0 := by positivity
          have hg20 : (g₂ : ℝ) ≠ 0 := by have := Nat.gcd_pos_of_pos_left q₂ hp2_pos; positivity
          field_simp [hN0, hq10, hq20, hp10, hg20, hp2g_pos.ne']
      _ ≤ 2 * (p₁ : ℝ) * 1 / 1 := by
          have hgr : (g₂ : ℝ) / (q₂ : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hg2_le_q2
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hgr (by positivity)) (by norm_num) hq1_ge1
      _ ≤ 4 * (L : ℝ) := by linarith only [hp1_le]
      _ ≤ 4 * (L : ℝ) * Real.sqrt N := by nlinarith only [hsqrtN, show (0 : ℝ) ≤ 4 * (L : ℝ) by positivity]
  exact ⟨hτ_prod1, hτ_prod2, hfrac_le⟩

private lemma inner_n2_sum_bound
    {b η L : ℕ} {M N A lam ε C_d : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {d d' : ℤ}
    (hε : 0 < ε) (hCd : 0 < C_d)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_d * (n : ℝ) ^ (ε / 17))
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂₀ : n₂'₀ ∈ n2Set b N q₁ q₂ n₁') (hc : c ∈ cSet b q₁ p₂)
    (hu₀ : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂'₀ c)
    (hu₀' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂'₀ c)
    (hcop_ll : Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A) :
    let B := 2 * (b : ℝ) * (L : ℝ) * M * N * A
    let K_kl := max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / (ε / 17) + 1))) * B ^ (8 * (ε / 17))
    ‖∑ n₂' ∈ (n2Set b N q₁ q₂ n₁').filter (fun n₂' =>
        (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
        (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c),
      eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
          phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' d') (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam)‖ ≤
      384 * (1 + ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N)) * K_kl * (L : ℝ) * Real.sqrt N *
        (4 * (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) + 6) := by
  dsimp only
  set δ_e := ε / 17; set B := 2 * (b : ℝ) * (L : ℝ) * M * N * A
  set K_kl := max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / δ_e + 1))) * B ^ (8 * δ_e)
  set lt1 := ℓ₁ / q₁; set lt1' := ℓ₁' / q₁; set γ := lt1 * lt1' * q₁ * p₁ * n₁'
  set δ := b * q₂ * ℓ₂ * ℓ₂'; set g₂ := Nat.gcd p₂ q₂
  set k := b * q₁ * (p₂ / g₂) * Nat.lcm d.natAbs d'.natAbs * η
  set h := Nat.gcd k γ; set h₁ := gcdInfty k γ; set γ₁ := γ / h₁
  obtain ⟨hp1_pos, hp2_pos, hq1_pos, hq2_pos⟩ := quadSet_pos hA hpq
  dsimp only at hp1_pos hp2_pos hq1_pos hq2_pos
  obtain ⟨hℓ1, hℓ2, hdR, _, hq1, _, _, _, _, _⟩ := mem_innerSet_iff_nz.mp hu₀
  obtain ⟨hℓ1', hℓ2', hd'R, _, hq1', _, _, _, _, _⟩ := mem_innerSet_iff_nz.mp hu₀'
  have hδ_pos' : 1 ≤ δ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hq2_pos) (isAmpSet_pos hA hℓ2)) (isAmpSet_pos hA hℓ2')
  obtain ⟨lo, hi, hlo_hi, hI_sub, hI_mReal, hfilt_eq⟩ := n2_filter_eq_Icc_modEq hM hA hpq hn₂₀ hc hu₀ hu₀'
  obtain ⟨hk_pos, hγ_pos, hγ₁_pos, hgcd_div, hh1_sqrt⟩ := gcdInfty_k_gamma_bounds hb hη hN hA hpq hn₁ hn₂₀ hu₀ hu₀' hcop_ll
  have hrew_sum :
      ∑ n₂' ∈ (n2Set b N q₁ q₂ n₁').filter (fun n₂' =>
          (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
          (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c),
        eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
            phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' d') (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam) =
      phaseConst b p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₁' a₁ a₁' a₂ d d' ϑ *
      ∑ x ∈ (Icc lo hi).filter (fun x : ℕ => (x : ℤ) ≡ (n₂'₀ : ℤ) [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ)),
        eC (((alphaK b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) *
        eC (phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam x) := by
    rw [mul_sum]
    refine sum_congr hfilt_eq fun x hx => ?_
    have hx_k : (x : ℤ) ≡ (n₂'₀ : ℤ) [ZMOD (k : ℤ)] := (mem_filter.mp hx).2.1
    obtain ⟨hn2_x, hu_x, hu'_x⟩ := mem_filter.mp (hfilt_eq.symm ▸ hx)
    have hb_dvd_k : b ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
    have hx_b : x ≡ n₂'₀ [MOD b] := Int.natCast_modEq_iff.mp (hx_k.of_dvd (Int.natCast_dvd_natCast.mpr hb_dvd_k))
    rw [eC_tb_phase_rewrite hb hA hpq hn₁ hn2_x hc hu_x hu'_x hcop_ll hx_b, mul_assoc]
  rw [hrew_sum, norm_mul, show ‖phaseConst b p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₁' a₁ a₁' a₂ d d' ϑ‖ = 1 from norm_eC _, one_mul]
  set V : ℝ := 48 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N)
  have hV_nn : 0 ≤ V := by
    have : (0 : ℝ) ≤ ((|ϑ| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg ϑ
    dsimp [V]; positivity
  have htv := tv_phiSmooth_le hb hM hN hA_ge1 hlam hA hpq hn₁ hℓ1 hℓ1' hq1 hq1' hdR hd'R ha₁ ha₁' ha₂ hlo_hi
    (hI_sub (mem_Icc.mpr ⟨le_rfl, hlo_hi⟩))
    (fun x hx => (hI_mReal x hx).1) (fun x hx => (hI_mReal x hx).2.2.1)
  have hkl := incomplete_kloosterman_ap_phase lo hi k γ δ hk_pos hγ_pos hδ_pos' (n₂'₀ : ℤ)
    (alphaK b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ)
    (phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam) V hV_nn htv
  dsimp only at hkl
  obtain ⟨hτ_prod1, hτ_prod2, hfrac_le⟩ := inner_n2_param_bounds hε hCd hdiv hb hη hM hN hA_ge1 hA hpq hn₁ hℓ1 hℓ2 hℓ1' hℓ2' hq1 hdR hd'R hI_sub hγ₁_pos
  have hfac_V : 1 + 2 * Real.pi * V ≤ 384 * (1 + ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N)) := by
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h1 : 2 * Real.pi * V ≤ 8 * V := by nlinarith only [hpi, hV_nn]
    have h2 : 8 * V = 384 * (((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N)) := by dsimp [V]; ring
    linarith only [h1, h2]
  have hram : ((Nat.divisors δ).card : ℝ) * (((Nat.divisors γ₁).card : ℝ) *
      (Nat.gcd (alphaK b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ).natAbs γ₁ : ℝ) *
      (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)))) ≤
      K_kl * (L : ℝ) * Real.sqrt N * (4 * (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ)) := by
    rw [gcd_alphaK_eq_gcd_deltaVal hA hpq hn₁ hn₂₀ hu₀ hu₀' hcop_ll (Nat.div_dvd_of_dvd (gcdInfty_dvd k γ))]
    have hmain_r : (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
        (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) ≤
        (L : ℝ) * Real.sqrt N * (4 * (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ)) := by
      have heq1 : (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
          (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) =
          ((Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) / (γ₁ : ℝ)) *
          (((hi + 1 - lo : ℕ) : ℝ) / (k : ℝ)) := by ring
      rw [heq1]
      calc _ ≤ ((Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) / (n₁' : ℝ)) *
            (((hi + 1 - lo : ℕ) : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (hgcd_div _) (by positivity)
        _ = (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) *
            (((hi + 1 - lo : ℕ) : ℝ) / ((n₁' : ℝ) * (k : ℝ))) := by ring
        _ ≤ (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) * (4 * (L : ℝ) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg _)
        _ = _ := by ring
    calc _ = (((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ)) *
          ((Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
            (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)))) := by ring
      _ ≤ K_kl * ((L : ℝ) * Real.sqrt N * (4 * (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ))) :=
          mul_le_mul hτ_prod1 hmain_r (by positivity) (by positivity)
      _ = _ := by ring
  have hweil : ((Nat.divisors δ).card : ℝ) *
      (3 * ((h₁ : ℝ) / (h : ℝ)) * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ)) ≤
      K_kl * (L : ℝ) * Real.sqrt N * 6 := by
    calc _ = (((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1)) *
          (3 * (((h₁ : ℝ) / (h : ℝ)) * Real.sqrt (γ₁ : ℝ))) := by ring
      _ ≤ K_kl * (3 * (2 * (L : ℝ) * Real.sqrt N)) :=
          mul_le_mul hτ_prod2 (mul_le_mul_of_nonneg_left hh1_sqrt (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  refine hkl.trans ?_
  have hsum_inner : ((Nat.divisors δ).card : ℝ) *
      (((Nat.divisors γ₁).card : ℝ) * (Nat.gcd (alphaK b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ).natAbs γ₁ : ℝ) *
        (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) +
       3 * ((h₁ : ℝ) / (h : ℝ)) * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ)) ≤
      K_kl * (L : ℝ) * Real.sqrt N *
        (4 * (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) + 6) := by
    rw [mul_add]; linarith only [hram, hweil]
  calc _ ≤ (384 * (1 + ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N))) *
        (K_kl * (L : ℝ) * Real.sqrt N *
          (4 * (Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)) :=
        mul_le_mul hfac_V hsum_inner (by
          have : 0 ≤ Real.log (γ₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hγ₁_pos); positivity) (by positivity)
    _ = _ := by ring

-- Section 7: Outer sums and main theorem sumVNonzero_bound

private lemma deltaVal_natAbs_le
    {b L : ℕ} {M N A : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hℓ₁ : ℓ₁ ∈ Lset) (hℓ₂ : ℓ₂ ∈ Lset) (hℓ₁' : ℓ₁' ∈ Lset) (hℓ₂' : ℓ₂' ∈ Lset)
    (hq₁ : q₁ ∣ ℓ₁) (hp₂ : p₂ ∣ ℓ₂)
    (hd : d ∈ dRange (dMax L M N / (q₁ * p₂))) (hd' : d' ∈ dRange (dMax L M N / (q₁ * p₂)))
    (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A) :
    ((deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs : ℝ) ≤ (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ 7 := by
  obtain ⟨_, hp2_pos, hq1_pos, _⟩ := quadSet_pos hA hpq
  dsimp only at hp2_pos hq1_pos
  have hD_le : ∀ z ∈ dRange (dMax L M N / (q₁ * p₂)), |(z : ℝ)| ≤ 3 * (L : ℝ) * N := fun z hz => by
    have hz_le : z.natAbs ≤ dMax L M N :=
      (by have := mem_Icc.mp (mem_filter.mp hz).1; omega : z.natAbs ≤ dMax L M N / (q₁ * p₂)).trans (Nat.div_le_self _ _)
    rw [show |(z : ℝ)| = (z.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
    exact ((by exact_mod_cast hz_le : (z.natAbs : ℝ) ≤ (dMax L M N : ℝ)).trans (Nat.floor_le (by positivity))).trans
      (div_le_self (by positivity) hM)
  have hd_le := hD_le d hd; have hd'_le := hD_le d' hd'
  have hL_le : ∀ x ∈ Lset, (x : ℝ) ≤ 2 * (L : ℝ) := fun x hx => by exact_mod_cast (hA.2 x hx).2.1
  have hlt1_le : ((ℓ₁ / q₁ : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (Nat.div_le_self _ _).trans (hA.2 ℓ₁ hℓ₁).2.1
  have hlt1'_le : ((ℓ₁' / q₁ : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (Nat.div_le_self _ _).trans (hA.2 ℓ₁' hℓ₁').2.1
  have hlt2_le : ((ℓ₂ / p₂ : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (Nat.div_le_self _ _).trans (hA.2 ℓ₂ hℓ₂).2.1
  have hlt2'_le : ((ℓ₂' / p₂ : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (Nat.div_le_self _ _).trans (hA.2 ℓ₂' hℓ₂').2.1
  have ha1_le := dyadic_le (by linarith only [hA_ge1]) ha₁
  have ha1'_le := dyadic_le (by linarith only [hA_ge1]) ha₁'
  have ha2_le := dyadic_le (by linarith only [hA_ge1]) ha₂
  have hℓ1_eq : ((ℓ₁ / q₁ : ℕ) : ℝ) * (q₁ : ℝ) = (ℓ₁ : ℝ) := by exact_mod_cast Nat.div_mul_cancel hq₁
  have hℓ2_eq : ((ℓ₂ / p₂ : ℕ) : ℝ) * (p₂ : ℝ) = (ℓ₂ : ℝ) := by exact_mod_cast Nat.div_mul_cancel hp₂
  have hcast : ((deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs : ℝ) =
      |(a₂ : ℝ) * ((d : ℝ) * ((ℓ₁' / q₁ : ℕ) : ℝ) - (d' : ℝ) * ((ℓ₁ / q₁ : ℕ) : ℝ)) * (ℓ₂ : ℝ) * ((ℓ₂' / p₂ : ℕ) : ℝ) -
        ((d : ℝ) * (a₁ : ℝ) * ((ℓ₂' / p₂ : ℕ) : ℝ) - (d' : ℝ) * (a₁' : ℝ) * ((ℓ₂ / p₂ : ℕ) : ℝ)) * (ℓ₁ : ℝ) * ((ℓ₁' / q₁ : ℕ) : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    congr 1; unfold deltaVal; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [← hℓ1_eq, ← hℓ2_eq]; ring
  rw [hcast]
  have h1 : |(a₂ : ℝ) * ((d : ℝ) * ((ℓ₁' / q₁ : ℕ) : ℝ) - (d' : ℝ) * ((ℓ₁ / q₁ : ℕ) : ℝ)) * (ℓ₂ : ℝ) * ((ℓ₂' / p₂ : ℕ) : ℝ)| ≤
      48 * A * (L : ℝ) ^ 4 * N := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (a₂ : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ (ℓ₂ : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ ((ℓ₂' / p₂ : ℕ) : ℝ) from Nat.cast_nonneg _)]
    have hd_sub : |(d : ℝ) * ((ℓ₁' / q₁ : ℕ) : ℝ) - (d' : ℝ) * ((ℓ₁ / q₁ : ℕ) : ℝ)| ≤ 12 * (L : ℝ) ^ 2 * N := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((ℓ₁' / q₁ : ℕ) : ℝ) from Nat.cast_nonneg _),
        abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((ℓ₁ / q₁ : ℕ) : ℝ) from Nat.cast_nonneg _)]
      have p1 := mul_le_mul hd_le hlt1'_le (Nat.cast_nonneg _) (by positivity)
      have p2 := mul_le_mul hd'_le hlt1_le (Nat.cast_nonneg _) (by positivity)
      linarith only [p1, p2]
    have hm1 := mul_le_mul ha2_le hd_sub (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul (hL_le ℓ₂ hℓ₂) hlt2'_le (Nat.cast_nonneg _) (by positivity)
    have hm3 := mul_le_mul hm1 hm2 (by positivity) (by positivity)
    linarith only [hm3]
  have h2 : |((d : ℝ) * (a₁ : ℝ) * ((ℓ₂' / p₂ : ℕ) : ℝ) - (d' : ℝ) * (a₁' : ℝ) * ((ℓ₂ / p₂ : ℕ) : ℝ)) * (ℓ₁ : ℝ) * ((ℓ₁' / q₁ : ℕ) : ℝ)| ≤
      48 * A * (L : ℝ) ^ 4 * N := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (ℓ₁ : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ ((ℓ₁' / q₁ : ℕ) : ℝ) from Nat.cast_nonneg _)]
    have hd_sub : |(d : ℝ) * (a₁ : ℝ) * ((ℓ₂' / p₂ : ℕ) : ℝ) - (d' : ℝ) * (a₁' : ℝ) * ((ℓ₂ / p₂ : ℕ) : ℝ)| ≤ 12 * A * (L : ℝ) ^ 2 * N := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (a₁ : ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (show (0 : ℝ) ≤ ((ℓ₂' / p₂ : ℕ) : ℝ) from Nat.cast_nonneg _),
        abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (a₁' : ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (show (0 : ℝ) ≤ ((ℓ₂ / p₂ : ℕ) : ℝ) from Nat.cast_nonneg _)]
      have p1 := mul_le_mul (mul_le_mul hd_le ha1_le (Nat.cast_nonneg _) (by positivity)) hlt2'_le (Nat.cast_nonneg _) (by positivity)
      have p2 := mul_le_mul (mul_le_mul hd'_le ha1'_le (Nat.cast_nonneg _) (by positivity)) hlt2_le (Nat.cast_nonneg _) (by positivity)
      linarith only [p1, p2]
    have hm2 := mul_le_mul (hL_le ℓ₁ hℓ₁) hlt1'_le (Nat.cast_nonneg _) (by positivity)
    have hm3 := mul_le_mul hd_sub hm2 (by positivity) (by positivity)
    linarith only [hm3]
  have htot : |(a₂ : ℝ) * ((d : ℝ) * ((ℓ₁' / q₁ : ℕ) : ℝ) - (d' : ℝ) * ((ℓ₁ / q₁ : ℕ) : ℝ)) * (ℓ₂ : ℝ) * ((ℓ₂' / p₂ : ℕ) : ℝ) -
      ((d : ℝ) * (a₁ : ℝ) * ((ℓ₂' / p₂ : ℕ) : ℝ) - (d' : ℝ) * (a₁' : ℝ) * ((ℓ₂ / p₂ : ℕ) : ℝ)) * (ℓ₁ : ℝ) * ((ℓ₁' / q₁ : ℕ) : ℝ)| ≤
      96 * A * (L : ℝ) ^ 4 * N := (abs_sub _ _).trans (by linarith only [h1, h2])
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
  have hrest : (1 : ℝ) ≤ (b : ℝ) ^ 7 * (L : ℝ) ^ 3 * M ^ 7 * N ^ 6 * A ^ 6 := by
    have : (1 : ℝ) ≤ (b : ℝ) ^ 7 := one_le_pow₀ hb1
    have : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
    have : (1 : ℝ) ≤ M ^ 7 := one_le_pow₀ hM
    have : (1 : ℝ) ≤ N ^ 6 := one_le_pow₀ hN
    have : (1 : ℝ) ≤ A ^ 6 := one_le_pow₀ hA_ge1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by assumption) (by assumption)) (by assumption)) (by assumption)) (by assumption)
  have hB7 : (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ 7 = (128 * A * (L : ℝ) ^ 4 * N) * ((b : ℝ) ^ 7 * (L : ℝ) ^ 3 * M ^ 7 * N ^ 6 * A ^ 6) := by ring
  refine htot.trans ?_
  rw [hB7]; nlinarith [show (0 : ℝ) ≤ A * (L : ℝ) ^ 4 * N by positivity]

private lemma outer_uu'_sum_bound
    {b L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ} {p₁ p₂ q₁ q₂ : ℕ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ) (hD₀ : 1 ≤ dMax L M N / (q₁ * p₂)) :
    let L1 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ)
    let L2 := Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ)
    let D₀ := dMax L M N / (q₁ * p₂)
    let U0 := L1 ×ˢ L2 ×ˢ dRange D₀
    (∑ u ∈ U0, ∑ u' ∈ U0, if ValidPair b L D₀ p₁ p₂ q₁ u u' then (uGcd b p₂ q₁ u u' : ℝ) else 0) ≤
      ((Nat.divisors (b * q₁ * p₂)).card : ℝ) *
        (1536 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 4 /
          ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))) := by
  classical
  dsimp only
  set L1 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ)
  set L2 := Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ)
  set D₀ := dMax L M N / (q₁ * p₂); set DR := dRange D₀; set U0 := L1 ×ˢ L2 ×ˢ DR
  set G := (b * q₁ * p₂).divisors.filter (· ≤ 4 * L * D₀)
  obtain ⟨hp1_pos, hp2_pos, hq1_pos, hq2_pos⟩ := quadSet_pos hA hpq
  dsimp only at hp1_pos hp2_pos hq1_pos hq2_pos
  have hbqp_pos : 1 ≤ b * q₁ * p₂ := Nat.mul_pos (Nat.mul_pos hb hq1_pos) hp2_pos
  have hsplit_g :
      (∑ u ∈ U0, ∑ u' ∈ U0, if ValidPair b L D₀ p₁ p₂ q₁ u u' then (uGcd b p₂ q₁ u u' : ℝ) else 0) =
      ∑ g ∈ G, (g : ℝ) * ∑ u ∈ U0, ∑ u' ∈ U0,
        if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ uGcd b p₂ q₁ u u' = g then (1 : ℝ) else 0 := by
    have h1 : ∀ u u', (if ValidPair b L D₀ p₁ p₂ q₁ u u' then (uGcd b p₂ q₁ u u' : ℝ) else 0) =
        ∑ g ∈ G, if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ uGcd b p₂ q₁ u u' = g then (g : ℝ) else 0 := fun u u' => by
      by_cases hv : ValidPair b L D₀ p₁ p₂ q₁ u u'
      · rw [ite_eq_left hv]
        have hmem : uGcd b p₂ q₁ u u' ∈ G := mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩, hv.1⟩
        rw [sum_eq_single (uGcd b p₂ q₁ u u') (fun g _ hne => ite_eq_right (fun h => hne h.2.symm))
          (fun h => absurd hmem h), ite_eq_left ⟨hv, rfl⟩]
      · rw [ite_eq_right hv]; exact (sum_eq_zero fun g _ => ite_eq_right (fun h => hv h.1)).symm
    simp_rw [h1]
    have hsw : (∑ u ∈ U0, ∑ u' ∈ U0, ∑ g ∈ G,
          if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ uGcd b p₂ q₁ u u' = g then (g : ℝ) else 0) =
        ∑ u ∈ U0, ∑ g ∈ G, ∑ u' ∈ U0,
          if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ uGcd b p₂ q₁ u u' = g then (g : ℝ) else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    rw [hsw, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun u' _ => by split_ifs <;> ring
  rw [hsplit_g]
  have hqp := mem_filter.mp hpq
  have hmem1 := (mem_product.mp hqp.1).1
  have hmem2 := (mem_product.mp (mem_product.mp hqp.1).2).1
  have hmem3 := (mem_product.mp (mem_product.mp (mem_product.mp hqp.1).2).2).1
  have hmem4 := (mem_product.mp (mem_product.mp (mem_product.mp hqp.1).2).2).2
  have hcardL1 := card_Lset_dvd_le hA hmem1 hmem3 hqp.2.2.2.1
  have hcardL2 := card_Lset_dvd_le hA hmem2 hmem4 hqp.2.2.2.2
  have hcardDR : (DR.card : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast card_dRange_le D₀
  have hper_g : ∀ g ∈ G,
      (g : ℝ) * (∑ u ∈ U0, ∑ u' ∈ U0, if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ uGcd b p₂ q₁ u u' = g then (1 : ℝ) else 0) ≤
        1536 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 4 /
          ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by
    intro g hg
    have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors (mem_filter.mp hg).1
    have hg_le : g ≤ 4 * L * D₀ := (mem_filter.mp hg).2
    have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
    have hD₀1R : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
    have hg_leR : (g : ℝ) ≤ 4 * (L : ℝ) * (D₀ : ℝ) := by exact_mod_cast hg_le
    have hreord :
        (∑ u ∈ U0, ∑ u' ∈ U0, if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ uGcd b p₂ q₁ u u' = g then (1 : ℝ) else 0) =
        ∑ ℓ₂ ∈ L2, ∑ ℓ₂' ∈ L2, ∑ ℓ₁' ∈ L1, ∑ d' ∈ DR, ∑ ℓ₁ ∈ L1, ∑ d ∈ DR,
          if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
              uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0 := by
      dsimp only [U0]
      simp_rw [sum_product]
      -- LHS: ℓ₁, ℓ₂, d, ℓ₁', ℓ₂', d'
      rw [sum_comm]
      refine sum_congr rfl fun ℓ₂ _ => ?_
      -- Now: ℓ₁, d, ℓ₁', ℓ₂', d' -> want: ℓ₂', ℓ₁', d', ℓ₁, d
      have h1 : ∀ ℓ₁ : ℕ,
          (∑ d ∈ DR, ∑ ℓ₁' ∈ L1, ∑ ℓ₂' ∈ L2, ∑ d' ∈ DR,
            if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0) =
          ∑ ℓ₂' ∈ L2, ∑ ℓ₁' ∈ L1, ∑ d' ∈ DR, ∑ d ∈ DR,
            if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0 := fun ℓ₁ => by
        rw [sum_comm]
        have h2 : (∑ ℓ₁' ∈ L1, ∑ d ∈ DR, ∑ ℓ₂' ∈ L2, ∑ d' ∈ DR,
            if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0) =
          ∑ ℓ₁' ∈ L1, ∑ ℓ₂' ∈ L2, ∑ d' ∈ DR, ∑ d ∈ DR,
            if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0 :=
          sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
        exact h2.trans sum_comm
      simp_rw [h1]
      rw [sum_comm]; refine sum_congr rfl fun ℓ₂' _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun ℓ₁' _ => ?_
      rw [sum_comm]
    have hinner : ∀ ℓ₂ ∈ L2, ∀ ℓ₂' ∈ L2, ∀ ℓ₁' ∈ L1, ∀ d' ∈ DR,
        (g : ℝ) * (∑ ℓ₁ ∈ L1, ∑ d ∈ DR,
          if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
              uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0) ≤
        12 * (L : ℝ) * (D₀ : ℝ) := by
      intro ℓ₂ _ ℓ₂' _ ℓ₁' _ d' _
      by_cases hcop_g : Nat.Coprime g (ℓ₂' / p₂)
      · have hd_cnt : ((DR.filter (fun d : ℤ => (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * d - ((ℓ₂ / p₂ : ℕ) : ℤ) * d')).card : ℝ) ≤
            2 * (D₀ : ℝ) / (g : ℝ) + 1 := by
          have hc := card_dRange_linear_congr_le D₀ g ((ℓ₂' / p₂ : ℕ) : ℤ) (((ℓ₂ / p₂ : ℕ) : ℤ) * d') (by rwa [Int.natAbs_natCast])
          have hdiv : ((2 * D₀ / g : ℕ) : ℝ) ≤ 2 * (D₀ : ℝ) / (g : ℝ) :=
            (le_div_iff₀ hgR_pos).mpr (by exact_mod_cast Nat.div_mul_le_self (2 * D₀) g)
          calc _ ≤ ((2 * D₀ / g + 1 : ℕ) : ℝ) := by exact_mod_cast hc
            _ = ((2 * D₀ / g : ℕ) : ℝ) + 1 := by push_cast; rfl
            _ ≤ 2 * (D₀ : ℝ) / (g : ℝ) + 1 := by linarith only [hdiv]
        have hstep_d : ∀ ℓ₁ ∈ L1,
            (∑ d ∈ DR, if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0) ≤
            (if (p₁ = 1 ∧ q₁ = 1 → (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ))
              then (2 * (D₀ : ℝ) / (g : ℝ) + 1) else 0) := fun ℓ₁ _ => by
          by_cases hcond : p₁ = 1 ∧ q₁ = 1 → (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ)
          · rw [ite_eq_left hcond]
            calc _ ≤ ∑ d ∈ DR, if (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * d - ((ℓ₂ / p₂ : ℕ) : ℤ) * d' then (1 : ℝ) else 0 :=
                  sum_le_sum fun d _ => by split_ifs with h1 h2 h2; rfl; exact absurd (h1.2 ▸ h1.1.2.2.1) h2; norm_num; rfl
              _ = ((DR.filter (fun d : ℤ => (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * d - ((ℓ₂ / p₂ : ℕ) : ℤ) * d')).card : ℝ) := by
                  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
              _ ≤ 2 * (D₀ : ℝ) / (g : ℝ) + 1 := hd_cnt
          · rw [ite_eq_right hcond]
            refine le_of_eq (sum_eq_zero fun d _ => ?_)
            split_ifs with h
            · exact absurd (h.2 ▸ h.1.2.2.2) hcond
            · rfl
        have hsum_l1 : (∑ ℓ₁ ∈ L1, ∑ d ∈ DR,
              if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                  uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0) ≤
            ((L1.filter (fun (ℓ₁ : ℕ) => p₁ = 1 ∧ q₁ = 1 →
                (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ))).card : ℝ) *
              (2 * (D₀ : ℝ) / (g : ℝ) + 1) := by
          calc _ ≤ ∑ ℓ₁ ∈ L1, if (p₁ = 1 ∧ q₁ = 1 →
                (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ))
                then (2 * (D₀ : ℝ) / (g : ℝ) + 1) else 0 := sum_le_sum hstep_d
            _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
        by_cases hp1q1 : p₁ = 1 ∧ q₁ = 1
        · have hl1_cnt : ((L1.filter (fun (ℓ₁ : ℕ) => p₁ = 1 ∧ q₁ = 1 →
              (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ))).card : ℝ) ≤
              2 * (L : ℝ) / (g : ℝ) + 1 := by
            have hsub : L1.filter (fun (ℓ₁ : ℕ) => p₁ = 1 ∧ q₁ = 1 →
                (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ)) ⊆
                Lset.filter (fun (ℓ₁ : ℕ) => (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ)) :=
              fun ℓ₁ hℓ₁ => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hℓ₁).1).1, (mem_filter.mp hℓ₁).2 hp1q1⟩
            have hc := (card_le_card hsub).trans (card_Lset_linear_congr_le hA g ((ℓ₂' / p₂ : ℕ) : ℤ)
              (((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ)) (by rwa [Int.natAbs_natCast]))
            have hdiv : ((2 * L / g : ℕ) : ℝ) ≤ 2 * (L : ℝ) / (g : ℝ) :=
              (le_div_iff₀ hgR_pos).mpr (by exact_mod_cast Nat.div_mul_le_self (2 * L) g)
            calc _ ≤ ((2 * L / g + 1 : ℕ) : ℝ) := by exact_mod_cast hc
              _ = ((2 * L / g : ℕ) : ℝ) + 1 := by push_cast; rfl
              _ ≤ 2 * (L : ℝ) / (g : ℝ) + 1 := by linarith only [hdiv]
          have hprod_le : (g : ℝ) * ((2 * (L : ℝ) / (g : ℝ) + 1) * (2 * (D₀ : ℝ) / (g : ℝ) + 1)) ≤ 12 * (L : ℝ) * (D₀ : ℝ) := by
            have hexp : (g : ℝ) * ((2 * (L : ℝ) / (g : ℝ) + 1) * (2 * (D₀ : ℝ) / (g : ℝ) + 1)) =
                4 * (L : ℝ) * (D₀ : ℝ) / (g : ℝ) + 2 * (L : ℝ) + 2 * (D₀ : ℝ) + (g : ℝ) := by
              field_simp [hgR_pos.ne']; ring
            rw [hexp]
            have h1 : 4 * (L : ℝ) * (D₀ : ℝ) / (g : ℝ) ≤ 4 * (L : ℝ) * (D₀ : ℝ) := div_le_self (by positivity) (by exact_mod_cast hg_pos)
            have h2 : 2 * (L : ℝ) ≤ 2 * (L : ℝ) * (D₀ : ℝ) := by nlinarith only [hD₀1R, hL1R]
            have h3 : 2 * (D₀ : ℝ) ≤ 2 * (L : ℝ) * (D₀ : ℝ) := by nlinarith only [hD₀1R, hL1R]
            linarith only [h1, h2, h3, hg_leR]
          calc _ ≤ (g : ℝ) * (((L1.filter _).card : ℝ) * (2 * (D₀ : ℝ) / (g : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hsum_l1 hgR_pos.le
            _ ≤ (g : ℝ) * ((2 * (L : ℝ) / (g : ℝ) + 1) * (2 * (D₀ : ℝ) / (g : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl1_cnt (by positivity)) hgR_pos.le
            _ ≤ 12 * (L : ℝ) * (D₀ : ℝ) := hprod_le
        · have hl1_cnt : ((L1.filter (fun (ℓ₁ : ℕ) => p₁ = 1 ∧ q₁ = 1 →
              (g : ℤ) ∣ ((ℓ₂' / p₂ : ℕ) : ℤ) * (ℓ₁ : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * (ℓ₁' : ℤ))).card : ℝ) ≤ 1 := by
            exact_mod_cast (card_filter_le _ _).trans (card_L1_le_one_of_ne_one hA hmem1 hmem3 hp1q1)
          have hprod_le : (g : ℝ) * (1 * (2 * (D₀ : ℝ) / (g : ℝ) + 1)) ≤ 12 * (L : ℝ) * (D₀ : ℝ) := by
            have hexp : (g : ℝ) * (1 * (2 * (D₀ : ℝ) / (g : ℝ) + 1)) = 2 * (D₀ : ℝ) + (g : ℝ) := by
              field_simp [hgR_pos.ne']
            rw [hexp]; nlinarith only [hL1R, hD₀1R, hg_leR]
          calc _ ≤ (g : ℝ) * (((L1.filter _).card : ℝ) * (2 * (D₀ : ℝ) / (g : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hsum_l1 hgR_pos.le
            _ ≤ (g : ℝ) * (1 * (2 * (D₀ : ℝ) / (g : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl1_cnt (by positivity)) hgR_pos.le
            _ ≤ 12 * (L : ℝ) * (D₀ : ℝ) := hprod_le
      · have hzero : (∑ ℓ₁ ∈ L1, ∑ d ∈ DR,
            if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
            split_ifs with h
            · exact absurd (h.2 ▸ h.1.2.1) hcop_g
            · rfl
        rw [hzero, mul_zero]; positivity
    have hD₀_le : (D₀ : ℝ) ≤ (3 * (L : ℝ) * N / M) / ((q₁ : ℝ) * (p₂ : ℝ)) := by
      have h1 : (D₀ : ℝ) ≤ (dMax L M N : ℝ) / ((q₁ * p₂ : ℕ) : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast Nat.mul_pos hq1_pos hp2_pos)).mpr (by exact_mod_cast Nat.div_mul_le_self (dMax L M N) (q₁ * p₂))
      rw [Nat.cast_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
    have hD₀_sq : (D₀ : ℝ) ^ 2 ≤ (3 * (L : ℝ) * N / M) ^ 2 / ((q₁ : ℝ) * (p₂ : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD₀_le 2
      rw [div_pow] at h1
      have hqp_ge : (q₁ : ℝ) * (p₂ : ℝ) ≤ ((q₁ : ℝ) * (p₂ : ℝ)) ^ 2 := by
        have hqp1 : (1 : ℝ) ≤ (q₁ : ℝ) * (p₂ : ℝ) := by exact_mod_cast Nat.mul_pos hq1_pos hp2_pos
        nlinarith only [hqp1]
      exact h1.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hqp_ge)
    have hp2q2_sq : (1 : ℝ) / ((p₂ + q₂ : ℕ) : ℝ) ^ 2 ≤ 1 / ((p₂ + q₂ : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((p₂ + q₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p₂ + q₂)
      exact one_div_le_one_div_of_le (by linarith only [h1]) (by nlinarith only [h1])
    calc (g : ℝ) * (∑ u ∈ U0, ∑ u' ∈ U0, if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ uGcd b p₂ q₁ u u' = g then (1 : ℝ) else 0)
        = ∑ ℓ₂ ∈ L2, ∑ ℓ₂' ∈ L2, ∑ ℓ₁' ∈ L1, ∑ d' ∈ DR, (g : ℝ) * (∑ ℓ₁ ∈ L1, ∑ d ∈ DR,
            if ValidPair b L D₀ p₁ p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') = g then (1 : ℝ) else 0) := by
          rw [hreord]; simp_rw [mul_sum]
      _ ≤ ∑ _ℓ₂ ∈ L2, ∑ _ℓ₂' ∈ L2, ∑ _ℓ₁' ∈ L1, ∑ _d' ∈ DR, (12 * (L : ℝ) * (D₀ : ℝ)) :=
          sum_le_sum fun ℓ₂ h2 => sum_le_sum fun ℓ₂' h2' => sum_le_sum fun ℓ₁' h1' => sum_le_sum fun d' hd' => hinner ℓ₂ h2 ℓ₂' h2' ℓ₁' h1' d' hd'
      _ = (L2.card : ℝ) ^ 2 * (L1.card : ℝ) * (DR.card : ℝ) * (12 * (L : ℝ) * (D₀ : ℝ)) := by
          simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ (4 * (L : ℝ) / ((p₂ + q₂ : ℕ) : ℝ)) ^ 2 * (4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ)) * (2 * (D₀ : ℝ)) * (12 * (L : ℝ) * (D₀ : ℝ)) := by
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcardL2 2
          gcongr
      _ = 1536 * (D₀ : ℝ) ^ 2 * (L : ℝ) ^ 4 * (1 / ((p₂ + q₂ : ℕ) : ℝ) ^ 2) / ((p₁ + q₁ : ℕ) : ℝ) := by ring
      _ ≤ 1536 * ((3 * (L : ℝ) * N / M) ^ 2 / ((q₁ : ℝ) * (p₂ : ℝ))) * (L : ℝ) ^ 4 * (1 / ((p₂ + q₂ : ℕ) : ℝ)) / ((p₁ + q₁ : ℕ) : ℝ) := by
          gcongr
      _ = 1536 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 4 /
            ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by ring
  calc _ ≤ ∑ _g ∈ G, (1536 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 4 /
          ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))) := sum_le_sum hper_g
    _ = (G.card : ℝ) * _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.divisors (b * q₁ * p₂)).card : ℝ) * _ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)

private lemma sumVNonzero_norm_le
    (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ) (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) :
    let D₀ := dMax L M N / (q₁ * p₂)
    let U0 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ) ×ˢ Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ) ×ˢ dRange D₀
    let S_in : ℕ → ℕ → ℕ → Finset (ℕ × ℕ × ℤ) := fun n₁' n₂' c =>
      innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c
    let P : (ℕ × ℕ × ℤ) → (ℕ × ℕ × ℤ) → ℕ → ℕ → ℕ → Prop := fun u u' a₁ a₁' a₂ =>
      Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧ ¬ (u = u' ∧ a₁ ≠ a₁') ∧
      deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0
    ‖sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
      ∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          by
            classical
            exact if P u u' a₁ a₁' a₂ then
              ‖ν a₁‖ * ‖ν a₁'‖ *
              ‖∑ n₂' ∈ (n2Set b N q₁ q₂ n₁').filter (fun n₂' => u ∈ S_in n₁' n₂' c ∧ u' ∈ S_in n₁' n₂' c),
                eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
                    phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam)‖
            else 0 := by
  classical
  dsimp only
  set D₀ := dMax L M N / (q₁ * p₂)
  set U0 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ) ×ˢ Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ) ×ˢ dRange D₀
  set S_in : ℕ → ℕ → ℕ → Finset (ℕ × ℕ × ℤ) := fun n₁' n₂' c =>
    innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c
  set P : (ℕ × ℕ × ℤ) → (ℕ × ℕ × ℤ) → ℕ → ℕ → ℕ → Prop := fun u u' a₁ a₁' a₂ =>
    Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧ ¬ (u = u' ∧ a₁ ≠ a₁') ∧
    deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0
  have hSin_sub : ∀ n₁' n₂' c, S_in n₁' n₂' c ⊆ U0 := fun n₁' n₂' c u hu => by
    rcases u with ⟨ℓ₁, ℓ₂, d⟩
    obtain ⟨h1, h2, h3, hp1, hq1, hp2, hq2, _⟩ := mem_innerSet_iff_nz.mp hu
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h1, hp1, hq1⟩, mem_product.mpr ⟨mem_filter.mpr ⟨h2, hp2, hq2⟩, h3⟩⟩
  have hSin_eq : ∀ (n₁' n₂' c : ℕ) (f : (ℕ × ℕ × ℤ) → ℂ),
      ∑ u ∈ S_in n₁' n₂' c, f u = ∑ u ∈ U0, if u ∈ S_in n₁' n₂' c then f u else 0 := fun n₁' n₂' c f => by
    rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
    ext u; simp only [mem_filter]; exact ⟨fun hu => ⟨hSin_sub n₁' n₂' c hu, hu⟩, And.right⟩
  have hrew : sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ =
      ∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if P u u' a₁ a₁' a₂ then
            ν a₁ * starRingEnd ℂ (ν a₁') *
            ∑ n₂' ∈ (n2Set b N q₁ q₂ n₁').filter (fun n₂' => u ∈ S_in n₁' n₂' c ∧ u' ∈ S_in n₁' n₂' c),
              eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
                  phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam)
          else 0 := by
    unfold sumVNonzero sumTbPred
    refine sum_congr rfl fun n₁' _ => ?_
    have h1 : ∀ n₂',
        (∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A, ∑ u ∈ S_in n₁' n₂' c, ∑ u' ∈ S_in n₁' n₂' c,
          ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A, if P u u' a₁ a₁' a₂ then tbTerm b p₁ p₂ q₁ q₂ n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν else 0) =
        ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (u ∈ S_in n₁' n₂' c ∧ u' ∈ S_in n₁' n₂' c ∧ P u u' a₁ a₁' a₂) then
            tbTerm b p₁ p₂ q₁ q₂ n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν else 0 := fun n₂' => by
      refine sum_congr rfl fun c _ => sum_congr rfl fun a₂ _ => ?_
      rw [hSin_eq]; refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ S_in n₁' n₂' c
      · rw [ite_eq_left hu, hSin_eq]; refine sum_congr rfl fun u' _ => ?_
        by_cases hu' : u' ∈ S_in n₁' n₂' c
        · rw [ite_eq_left hu']; refine sum_congr rfl fun a₁ _ => sum_congr rfl fun a₁' _ => by simp [hu, hu']
        · rw [ite_eq_right hu']; exact (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h => hu' h.2.1).symm
      · rw [ite_eq_right hu]; exact (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h => hu h.1).symm
    trans (∑ n₂' ∈ n2Set b N q₁ q₂ n₁', ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
          ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (u ∈ S_in n₁' n₂' c ∧ u' ∈ S_in n₁' n₂' c ∧ P u u' a₁ a₁' a₂) then
              tbTerm b p₁ p₂ q₁ q₂ n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν else 0)
    · refine sum_congr rfl fun n₂' _ => ?_
      refine (sum_congr rfl fun c _ => sum_congr rfl fun a₂ _ => sum_congr rfl fun u _ =>
        sum_congr rfl fun u' _ => sum_congr rfl fun a₁ _ => sum_congr rfl fun a₁' _ => ?_).trans (h1 n₂')
      by_cases hP : P u u' a₁ a₁' a₂
      · rw [ite_eq_left hP, ite_eq_left hP]
      · rw [ite_eq_right hP, ite_eq_right hP]
    rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a₂ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun u' _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a₁ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a₁' _ => ?_
    by_cases hP : P u u' a₁ a₁' a₂
    · rw [ite_eq_left hP, mul_sum, sum_filter]
      refine sum_congr rfl fun n₂' _ => ?_
      by_cases hmem : u ∈ S_in n₁' n₂' c ∧ u' ∈ S_in n₁' n₂' c
      · rw [ite_eq_left ⟨hmem.1, hmem.2, hP⟩, ite_eq_left hmem]; rfl
      · rw [ite_eq_right (fun h => hmem ⟨h.1, h.2.1⟩), ite_eq_right hmem]
    · rw [ite_eq_right hP]; exact sum_eq_zero fun _ _ => ite_eq_right fun h => hP h.2.2
  rw [hrew]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n₁' _ => (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum fun a₂ _ => (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum fun u' _ => (norm_sum_le _ _).trans (sum_le_sum fun a₁ _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum fun a₁' _ => ?_)
  by_cases hP : P u u' a₁ a₁' a₂
  · rw [ite_eq_left hP, ite_eq_left hP, norm_mul, norm_mul, Complex.norm_conj]
  · rw [ite_eq_right hP, ite_eq_right hP, norm_zero]

private lemma sumVNonzero_step12
    {b η L : ℕ} {M N A lam ε C_d : ℝ} {Lset : Finset ℕ} {ϑ : ℤ} {ν : ℕ → ℂ} {p₁ p₂ q₁ q₂ : ℕ}
    (hε : 0 < ε) (hCd : 0 < C_d)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_d * (n : ℝ) ^ (ε / 17))
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ) :
    let δ_e := ε / 17
    let B := 2 * (b : ℝ) * (L : ℝ) * M * N * A
    let C_kl := max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / δ_e + 1)))
    let F_kl := 384 * (1 + ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N)) * (C_kl * B ^ (8 * δ_e)) * (L : ℝ) * Real.sqrt N
    let D₀ := dMax L M N / (q₁ * p₂)
    let U0 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ) ×ˢ Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ) ×ˢ dRange D₀
    ‖sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
      ∑ a₂ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧
            deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 then
          ‖ν a₁‖ * ‖ν a₁'‖ * F_kl * (uGcd b p₂ q₁ u u' : ℝ) *
            ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
              (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)
        else 0 := by
  classical
  dsimp only
  obtain ⟨hp1_pos, hp2_pos, hq1_pos, hq2_pos⟩ := quadSet_pos hA hpq
  dsimp only at hp1_pos hp2_pos hq1_pos hq2_pos
  set δ_e : ℝ := ε / 17
  set B : ℝ := 2 * (b : ℝ) * (L : ℝ) * M * N * A
  set C_kl : ℝ := max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / δ_e + 1)))
  set K_kl : ℝ := C_kl * B ^ (8 * δ_e)
  set F_kl : ℝ := 384 * (1 + ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N)) * K_kl * (L : ℝ) * Real.sqrt N
  set D₀ := dMax L M N / (q₁ * p₂)
  set U0 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ) ×ˢ Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ) ×ˢ dRange D₀
  set P : (ℕ × ℕ × ℤ) → (ℕ × ℕ × ℤ) → ℕ → ℕ → ℕ → Prop := fun u u' a₁ a₁' a₂ =>
    Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧ ¬ (u = u' ∧ a₁ ≠ a₁') ∧
    deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0
  set S_in : ℕ → ℕ → ℕ → Finset (ℕ × ℕ × ℤ) := fun n₁' n₂' c =>
    innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c
  have hF_nn : 0 ≤ F_kl := by
    have : (0 : ℝ) ≤ ((|ϑ| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg ϑ
    have hL1 : 1 ≤ L := hA.1
    have : (0 : ℝ) < B := by dsimp [B]; positivity
    dsimp [F_kl, K_kl, C_kl, δ_e]; positivity
  have htri :
      ‖sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
      ∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if P u u' a₁ a₁' a₂ then
            ‖ν a₁‖ * ‖ν a₁'‖ *
            ‖∑ n₂' ∈ (n2Set b N q₁ q₂ n₁').filter (fun n₂' => u ∈ S_in n₁' n₂' c ∧ u' ∈ S_in n₁' n₂' c),
              eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
                  phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam)‖
          else 0 := by
    refine (sumVNonzero_norm_le b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂).trans (le_of_eq ?_)
    refine sum_congr rfl fun n₁' _ => sum_congr rfl fun c _ => sum_congr rfl fun a₂ _ =>
      sum_congr rfl fun u _ => sum_congr rfl fun u' _ => sum_congr rfl fun a₁ _ => sum_congr rfl fun a₁' _ => ?_
    by_cases hP : P u u' a₁ a₁' a₂
    · rw [ite_eq_left hP]
    · rw [ite_eq_right hP]
  set CongC : ℕ → ℕ → (ℕ × ℕ × ℤ) → (ℕ × ℕ × ℤ) → Prop := fun n₁' c u u' =>
    (((u'.2.1 / p₂ : ℕ) : ℤ) * u.2.2 - ((u.2.1 / p₂ : ℕ) : ℤ) * u'.2.2) * (c : ℤ) ≡
      (((u'.2.1 / p₂ : ℕ) : ℤ) * ((u.1 / q₁ : ℕ) : ℤ) - ((u.2.1 / p₂ : ℕ) : ℤ) * ((u'.1 / q₁ : ℕ) : ℤ)) *
        (p₁ : ℤ) * (n₁' : ℤ) [ZMOD ((b * q₁ * p₂ : ℕ) : ℤ)]
  have hstep1 :
      (∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if P u u' a₁ a₁' a₂ then
            ‖ν a₁‖ * ‖ν a₁'‖ *
            ‖∑ n₂' ∈ (n2Set b N q₁ q₂ n₁').filter (fun n₂' => u ∈ S_in n₁' n₂' c ∧ u' ∈ S_in n₁' n₂' c),
              eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
                  phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam)‖
          else 0) ≤
      ∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ CongC n₁' c u u' ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 then
            ‖ν a₁‖ * ‖ν a₁'‖ * F_kl *
              (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)
          else 0 := by
    refine sum_le_sum fun n₁' hn₁ => sum_le_sum fun c hc => sum_le_sum fun a₂ ha₂ =>
      sum_le_sum fun u _ => sum_le_sum fun u' _ => sum_le_sum fun a₁ ha₁ => sum_le_sum fun a₁' ha₁' => ?_
    by_cases hP : P u u' a₁ a₁' a₂
    · rw [ite_eq_left hP]
      by_cases hne : ((n2Set b N q₁ q₂ n₁').filter (fun n₂' => u ∈ S_in n₁' n₂' c ∧ u' ∈ S_in n₁' n₂' c)).Nonempty
      · obtain ⟨n₂'₀, hn₂'₀⟩ := hne
        obtain ⟨hn₂₀, hu₀, hu₀'⟩ := mem_filter.mp hn₂'₀
        have hvpair := validPair_of_witness hA hpq hn₁ hn₂₀ hu₀ hu₀' hP.1 (u_ne_u'_of_pred hP.2.1 hP.2.2)
        have hccong := c_congr_of_inner hu₀ hu₀'
        rw [ite_eq_left ⟨hvpair, hccong, hP.2.2⟩]
        calc _ ≤ (‖ν a₁‖ * ‖ν a₁'‖) * (F_kl *
                (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)) :=
              mul_le_mul_of_nonneg_left
                (inner_n2_sum_bound hε hCd hdiv hb hη hM hN hA_ge1 hlam hA hpq hn₁ hn₂₀ hc hu₀ hu₀' hP.1 ha₁ ha₁' ha₂)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by ring
      · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero, mul_zero]
        split_ifs <;> positivity
    · rw [ite_eq_right hP]; split_ifs <;> positivity
  have hstep2 :
      (∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ CongC n₁' c u u' ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 then
            ‖ν a₁‖ * ‖ν a₁'‖ * F_kl *
              (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)
          else 0) ≤
      ∑ a₂ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧
            deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 then
          ‖ν a₁‖ * ‖ν a₁'‖ * F_kl * (uGcd b p₂ q₁ u u' : ℝ) *
            ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
              (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)
        else 0 := by
    have hswap_c : ∀ n₁' ∈ n1Set b N ϑ p₁ p₂,
        (∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ CongC n₁' c u u' ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 then
            ‖ν a₁‖ * ‖ν a₁'‖ * F_kl *
              (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)
          else 0) ≤
        ∑ a₂ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 then
            ‖ν a₁‖ * ‖ν a₁'‖ * F_kl * (uGcd b p₂ q₁ u u' : ℝ) *
              (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)
          else 0 := fun n₁' _ => by
      rw [sum_comm]; refine sum_le_sum fun a₂ _ => ?_
      rw [sum_comm]; refine sum_le_sum fun u _ => ?_
      rw [sum_comm]; refine sum_le_sum fun u' _ => ?_
      rw [sum_comm]; refine sum_le_sum fun a₁ _ => ?_
      rw [sum_comm]; refine sum_le_sum fun a₁' _ => ?_
      by_cases hvp : ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0
      · rw [ite_eq_left hvp]
        have hcard_c : (((cSet b q₁ p₂).filter (fun c => CongC n₁' c u u')).card : ℝ) ≤ (uGcd b p₂ q₁ u u' : ℝ) := by
          have hsub : (cSet b q₁ p₂).filter (fun c => CongC n₁' c u u') ⊆
              (range (b * q₁ * p₂)).filter (fun c => CongC n₁' c u u') :=
            fun c hc => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1, (mem_filter.mp hc).2⟩
          exact_mod_cast (card_le_card hsub).trans (card_linear_congr_le_gcd (b * q₁ * p₂) (Nat.mul_pos (Nat.mul_pos hb hq1_pos) hp2_pos) _ _)
        calc _ = ∑ c ∈ (cSet b q₁ p₂).filter (fun c => CongC n₁' c u u'),
                (‖ν a₁‖ * ‖ν a₁'‖ * F_kl *
                  (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)) := by
              rw [sum_filter]; refine sum_congr rfl fun c _ => by split_ifs <;> tauto
          _ = (((cSet b q₁ p₂).filter (fun c => CongC n₁' c u u')).card : ℝ) *
                (‖ν a₁‖ * ‖ν a₁'‖ * F_kl *
                  (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (uGcd b p₂ q₁ u u' : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_c (by positivity)
          _ = _ := by ring
      · rw [ite_eq_right hvp]; exact le_of_eq (sum_eq_zero fun c _ => ite_eq_right fun h => hvp ⟨h.1, h.2.2⟩)
    refine (sum_le_sum hswap_c).trans (le_of_eq ?_)
    rw [sum_comm]; refine sum_congr rfl fun a₂ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun u' _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a₁ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a₁' _ => ?_
    by_cases hvp : ValidPair b L D₀ p₁ p₂ q₁ u u' ∧ deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0
    · simp only [ite_eq_left hvp, ← mul_sum]
    · simp only [ite_eq_right hvp, sum_const_zero]
  exact htri.trans (hstep1.trans hstep2)

theorem sumVNonzero_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
      (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ),
      1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      IsAmpSet L Lset →
      (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ →
      ‖sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) /
            ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by
  classical
  set δ_e : ℝ := ε / 17
  have hδ_pos : 0 < δ_e := by positivity
  obtain ⟨C_d, hCd, hdiv⟩ := divisor_bound δ_e hδ_pos
  set C_kl : ℝ := max (C_d ^ 2) (C_d ^ 3 * (2 * (1 / δ_e + 1)))
  refine ⟨384 * 1536 * C_kl * (4 * C_d + 6) * C_d, by positivity, ?_⟩
  intro b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ hb hη hM hN hA_ge1 _hϑ hlam hA hpq
  obtain ⟨hp1_pos, hp2_pos, hq1_pos, hq2_pos⟩ := quadSet_pos hA hpq
  dsimp only at hp1_pos hp2_pos hq1_pos hq2_pos
  set D₀ := dMax L M N / (q₁ * p₂)
  by_cases hD₀_zero : D₀ = 0
  · have hdr_empty : dRange D₀ = ∅ := by
      rw [hD₀_zero, dRange, Finset.filter_eq_empty_iff]; intro x hx; have := mem_Icc.mp hx; omega
    have hzero : sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ = 0 := by
      unfold sumVNonzero sumTbPred
      refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
      have hi_empty : ∀ n₁' n₂' c, innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c = ∅ := fun n₁' n₂' c => by
        unfold innerSet; change ((Lset ×ˢ Lset ×ˢ dRange D₀).filter _) = ∅
        rw [hdr_empty, product_empty, product_empty, filter_empty]
      rw [hi_empty, sum_empty]
    rw [hzero, norm_zero]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hϑ_nn : (0 : ℝ) ≤ ((|ϑ| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg ϑ
    positivity
  have hD₀_pos : 1 ≤ D₀ := Nat.pos_of_ne_zero hD₀_zero
  set B : ℝ := 2 * (b : ℝ) * (L : ℝ) * M * N * A
  set K_kl : ℝ := C_kl * B ^ (8 * δ_e)
  set F_kl : ℝ := 384 * (1 + ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N)) * K_kl * (L : ℝ) * Real.sqrt N
  set L1 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ)
  set L2 := Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ)
  set U0 := L1 ×ˢ L2 ×ˢ dRange D₀
  have hstep12 :
      ‖sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
      ∑ a₂ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧
            deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 then
          ‖ν a₁‖ * ‖ν a₁'‖ * F_kl * (uGcd b p₂ q₁ u u' : ℝ) *
            ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
              (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)
        else 0 :=
    sumVNonzero_step12 hε hCd hdiv hb hη hM hN hA_ge1 hlam hA hpq
  -- Bound the inner n₁' sum using sum_gcd_dyadic_le and deltaVal_natAbs_le
  have hB_ge1 : 1 ≤ B := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
    dsimp [B]; nlinarith [one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 hL1)
      (one_le_mul_of_one_le_of_one_le hM (one_le_mul_of_one_le_of_one_le hN hA_ge1))]
  have hB_pos : 0 < B := by linarith only [hB_ge1]
  have hstep3 :
      (∑ a₂ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if ValidPair b L D₀ p₁ p₂ q₁ u u' ∧
            deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 then
          ‖ν a₁‖ * ‖ν a₁'‖ * F_kl * (uGcd b p₂ q₁ u u' : ℝ) *
            ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
              (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)
        else 0) ≤
      F_kl * ((4 * C_d + 6) * B ^ (7 * δ_e) * N) *
        (∑ a₂ ∈ dyadic A, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A, ‖ν a₁‖ * ‖ν a₁'‖) *
        (∑ u ∈ U0, ∑ u' ∈ U0, if ValidPair b L D₀ p₁ p₂ q₁ u u' then (uGcd b p₂ q₁ u u' : ℝ) else 0) := by
    have hF_nn : 0 ≤ F_kl := by
      have : (0 : ℝ) ≤ ((|ϑ| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg ϑ
      dsimp [F_kl, K_kl, C_kl]; positivity
    have hn1_bound : ∀ a₂ ∈ dyadic A, ∀ u ∈ U0, ∀ u' ∈ U0, ∀ a₁ ∈ dyadic A, ∀ a₁' ∈ dyadic A,
        deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 →
        (∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
          (4 * (Nat.gcd (deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) + 6)) ≤
        (4 * C_d + 6) * B ^ (7 * δ_e) * N := by
      intro a₂ ha₂ u hu u' hu' a₁ ha₁ a₁' ha₁' hdel
      rcases u with ⟨ℓ₁, ℓ₂, d⟩; rcases u' with ⟨ℓ₁', ℓ₂', d'⟩
      obtain ⟨hℓ1, hp1, hq1⟩ := mem_filter.mp (mem_product.mp hu).1
      obtain ⟨hℓ2, hp2, _⟩ := mem_filter.mp (mem_product.mp (mem_product.mp hu).2).1
      have hd := (mem_product.mp (mem_product.mp hu).2).2
      obtain ⟨hℓ1', _, _⟩ := mem_filter.mp (mem_product.mp hu').1
      obtain ⟨hℓ2', _, _⟩ := mem_filter.mp (mem_product.mp (mem_product.mp hu').2).1
      have hd' := (mem_product.mp (mem_product.mp hu').2).2
      set Δ := (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs
      have hΔ_pos : 1 ≤ Δ := Int.natAbs_pos.mpr hdel
      have hΔ_le : (Δ : ℝ) ≤ B ^ 7 := deltaVal_natAbs_le hb hM hN hA_ge1 hA hpq hℓ1 hℓ2 hℓ1' hℓ2' hq1 hp2 hd hd' ha₁ ha₁' ha₂
      have hτ_Δ : ((Nat.divisors Δ).card : ℝ) ≤ C_d * B ^ (7 * δ_e) := by
        calc _ ≤ C_d * (Δ : ℝ) ^ δ_e := hdiv Δ hΔ_pos
          _ ≤ C_d * (B ^ 7) ^ δ_e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hΔ_le hδ_pos.le) hCd.le
          _ = C_d * B ^ (7 * δ_e) := by rw [← Real.rpow_natCast B 7, ← Real.rpow_mul hB_pos.le]; push_cast; rfl
      have hNdiv : N / ((p₁ * p₂ : ℕ) : ℝ) ≤ N := div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hp1_pos hp2_pos)
      have hsum_gcd : ∑ n₁' ∈ dyadic (N / ((p₁ * p₂ : ℕ) : ℝ)), (Nat.gcd Δ n₁' : ℝ) ≤ C_d * B ^ (7 * δ_e) * N := by
        have h1 := sum_gcd_dyadic_le Δ hΔ_pos (N / ((p₁ * p₂ : ℕ) : ℝ)) (by positivity)
        have hcomm : ∑ n₁' ∈ dyadic (N / ((p₁ * p₂ : ℕ) : ℝ)), (Nat.gcd Δ n₁' : ℝ) =
            ∑ n₁' ∈ dyadic (N / ((p₁ * p₂ : ℕ) : ℝ)), (Nat.gcd n₁' Δ : ℝ) :=
          sum_congr rfl fun _ _ => by rw [Nat.gcd_comm]
        rw [hcomm]
        exact h1.trans (mul_le_mul hτ_Δ hNdiv (by positivity) (by positivity))
      have hcard_n1 : ((dyadic (N / ((p₁ * p₂ : ℕ) : ℝ))).card : ℝ) ≤ N :=
        (dyadic_card_le (by positivity)).trans hNdiv
      have h1B : 1 ≤ B ^ (7 * δ_e) := Real.one_le_rpow hB_ge1 (by positivity)
      calc _ ≤ ∑ n₁' ∈ dyadic (N / ((p₁ * p₂ : ℕ) : ℝ)), (4 * (Nat.gcd Δ n₁' : ℝ) + 6) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = 4 * (∑ n₁' ∈ dyadic (N / ((p₁ * p₂ : ℕ) : ℝ)), (Nat.gcd Δ n₁' : ℝ)) +
            6 * ((dyadic (N / ((p₁ * p₂ : ℕ) : ℝ))).card : ℝ) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm _ (6 : ℝ)]
        _ ≤ 4 * (C_d * B ^ (7 * δ_e) * N) + 6 * N := by linarith only [hsum_gcd, hcard_n1]
        _ ≤ 4 * (C_d * B ^ (7 * δ_e) * N) + 6 * (B ^ (7 * δ_e) * N) := by nlinarith only [h1B, hN]
        _ = (4 * C_d + 6) * B ^ (7 * δ_e) * N := by ring
    calc _ ≤ ∑ a₂ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            (‖ν a₁‖ * ‖ν a₁'‖) * (if ValidPair b L D₀ p₁ p₂ q₁ u u' then (uGcd b p₂ q₁ u u' : ℝ) else 0) *
              (F_kl * ((4 * C_d + 6) * B ^ (7 * δ_e) * N)) := by
          refine sum_le_sum fun a₂ ha₂ => sum_le_sum fun u hu => sum_le_sum fun u' hu' =>
            sum_le_sum fun a₁ ha₁ => sum_le_sum fun a₁' ha₁' => ?_
          split_ifs with h1 h2 h2
          · calc _ ≤ ‖ν a₁‖ * ‖ν a₁'‖ * F_kl * (uGcd b p₂ q₁ u u' : ℝ) * ((4 * C_d + 6) * B ^ (7 * δ_e) * N) :=
                  mul_le_mul_of_nonneg_left (hn1_bound a₂ ha₂ u hu u' hu' a₁ ha₁ a₁' ha₁' h1.2) (by positivity)
              _ = _ := by ring
          · exact absurd h1.1 h2
          · positivity
          · simp
      _ = _ := by
          have hfact : (∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
              (‖ν a₁‖ * ‖ν a₁'‖) * (if ValidPair b L D₀ p₁ p₂ q₁ u u' then (uGcd b p₂ q₁ u u' : ℝ) else 0) *
                (F_kl * ((4 * C_d + 6) * B ^ (7 * δ_e) * N))) =
              F_kl * ((4 * C_d + 6) * B ^ (7 * δ_e) * N) *
              (∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A, ‖ν a₁‖ * ‖ν a₁'‖) *
              (∑ u ∈ U0, ∑ u' ∈ U0, if ValidPair b L D₀ p₁ p₂ q₁ u u' then (uGcd b p₂ q₁ u u' : ℝ) else 0) := by
            simp_rw [← sum_mul, ← mul_sum]; ring
          rw [sum_const, nsmul_eq_mul, hfact]
          have ha2 : (∑ _a₂ ∈ dyadic A, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A, ‖ν a₁‖ * ‖ν a₁'‖) =
              ((dyadic A).card : ℝ) * (∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A, ‖ν a₁‖ * ‖ν a₁'‖) := by
            rw [sum_const, nsmul_eq_mul]
          rw [ha2]; ring
  -- Bound the (a₂, a₁, a₁') sum and the (u, u') sum
  have ha_sum : (∑ a₂ ∈ dyadic A, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A, ‖ν a₁‖ * ‖ν a₁'‖) ≤
      A ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by
    have heq : (∑ a₂ ∈ dyadic A, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A, ‖ν a₁‖ * ‖ν a₁'‖) =
        ((dyadic A).card : ℝ) * (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 := by
      simp_rw [← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, sq]; ring
    rw [heq]
    have h1 := sum_norm_le_sqrt_X_mul_l2Norm (by linarith only [hA_ge1]) ν
    have hsq : (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 ≤ A * (l2Norm (dyadic A) ν) ^ 2 := by
      calc _ ≤ (Real.sqrt A * l2Norm (dyadic A) ν) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) h1 2
        _ = A * (l2Norm (dyadic A) ν) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith only [hA_ge1])]
    calc _ ≤ A * (A * (l2Norm (dyadic A) ν) ^ 2) :=
          mul_le_mul (dyadic_card_le (by linarith only [hA_ge1])) hsq (sq_nonneg _) (by positivity)
      _ = A ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by ring
  have hτ_bqp : ((Nat.divisors (b * q₁ * p₂)).card : ℝ) ≤ C_d * B ^ (2 * δ_e) := by
    have hqp := mem_filter.mp hpq
    have hq1_le : (q₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (mem_Lset_union_one_bounds hA (mem_product.mp (mem_product.mp (mem_product.mp hqp.1).2).2).1).2
    have hp2_le : (p₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (mem_Lset_union_one_bounds hA (mem_product.mp (mem_product.mp hqp.1).2).1).2
    have hbqp_le : ((b * q₁ * p₂ : ℕ) : ℝ) ≤ B ^ 2 := by
      have h1 : ((b * q₁ * p₂ : ℕ) : ℝ) ≤ 4 * (b : ℝ) * (L : ℝ) ^ 2 := by
        push_cast
        have := mul_le_mul_of_nonneg_left (mul_le_mul hq1_le hp2_le (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg b)
        linarith only [this]
      have hrest : (1 : ℝ) ≤ (b : ℝ) * M ^ 2 * N ^ 2 * A ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast hb) (one_le_pow₀ hM)) (one_le_pow₀ hN)) (one_le_pow₀ hA_ge1)
      have hB2 : B ^ 2 = (4 * (b : ℝ) * (L : ℝ) ^ 2) * ((b : ℝ) * M ^ 2 * N ^ 2 * A ^ 2) := by dsimp [B]; ring
      exact h1.trans (by rw [hB2]; nlinarith [show (0 : ℝ) ≤ 4 * (b : ℝ) * (L : ℝ) ^ 2 by positivity])
    calc _ ≤ C_d * ((b * q₁ * p₂ : ℕ) : ℝ) ^ δ_e := hdiv (b * q₁ * p₂) (Nat.mul_pos (Nat.mul_pos hb hq1_pos) hp2_pos)
      _ ≤ C_d * (B ^ 2) ^ δ_e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hbqp_le hδ_pos.le) hCd.le
      _ = C_d * B ^ (2 * δ_e) := by rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le]; push_cast; rfl
  have hu_sum := (outer_uu'_sum_bound hb hM hN hA hpq hD₀_pos).trans
    (mul_le_mul_of_nonneg_right hτ_bqp (by positivity))
  have hpow_eq : B ^ (8 * δ_e) * B ^ (7 * δ_e) * B ^ (2 * δ_e) = B ^ ε := by
    rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]; congr 1; dsimp [δ_e]; ring
  have hF_nn : 0 ≤ F_kl := by
    have : (0 : ℝ) ≤ ((|ϑ| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg ϑ
    dsimp [F_kl, K_kl, C_kl]; positivity
  have hfinal := hstep12.trans hstep3
  have hprod_le := mul_le_mul
    (mul_le_mul_of_nonneg_left ha_sum (mul_nonneg hF_nn (by positivity : 0 ≤ (4 * C_d + 6) * B ^ (7 * δ_e) * N))) hu_sum
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
  refine hfinal.trans (hprod_le.trans (le_of_eq ?_))
  have hϑ_eq : ((|ϑ| : ℤ) : ℝ) = |(ϑ : ℝ)| := Int.cast_abs
  dsimp only [F_kl, K_kl]
  rw [hϑ_eq]
  calc _ = (384 * 1536 * C_kl * (4 * C_d + 6) * C_d) *
        (B ^ (8 * δ_e) * B ^ (7 * δ_e) * B ^ (2 * δ_e)) *
        (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) * (l2Norm (dyadic A) ν) ^ 2 *
        (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) /
          ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hpow_eq]

end BettinChandee
