import Conjectures.Goldbach.Ogp12DiagonalWeighted.Progressions
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIFactors
import Conjectures.QuadraticPrimes.FiTorusParsevalAndGrouping

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter ArithmeticFunction Matrix
open scoped Classical
noncomputable section

-- Elementary representation bound for any reduced positive-definite binary quadratic form

private lemma mod_sq_roots_le {D k : ℕ} (hD : 0 < D) (hk : 0 < k) :
    ((range k).filter fun r : ℕ => Int.ModEq (k : ℤ) ((r : ℤ) ^ 2) (-(D : ℤ))).card ≤
      2 * D * k.divisors.card := by
  let S : Finset ℕ := (range k).filter fun r => Int.ModEq (k : ℤ) ((r : ℤ) ^ 2) (-(D : ℤ))
  rcases S.eq_empty_or_nonempty with hE | ⟨r₀, hr₀⟩
  · change S.card ≤ _; simp [hE]
  have hr₀_mod : Int.ModEq (k : ℤ) ((r₀ : ℤ) ^ 2) (-(D : ℤ)) := (mem_filter.mp hr₀).2
  let f : ℕ → ℕ := fun r => Int.gcd ((r : ℤ) - r₀) (k : ℤ)
  have hmaps : Set.MapsTo f S k.divisors := by
    intro r _
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), hk.ne'⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine (sum_le_sum (g := fun _ => 2 * D) fun d hd => ?_).trans_eq (by simp [mul_comm])
  let F := S.filter fun r => f r = d
  have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  let d' := k / d
  have hdd' : d * d' = k := Nat.mul_div_cancel' hd_dvd
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) hd_pos
  let g := Nat.gcd d d'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d' hd_pos
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d d'
  have hg_dvd_d' : g ∣ d' := Nat.gcd_dvd_right d d'
  let M := Nat.lcm d d'
  have hM_mul : g * M = k := by rw [Nat.gcd_mul_lcm, hdd']
  have hM_pos : 0 < M := Nat.lcm_pos hd_pos hd'_pos
  rcases F.eq_empty_or_nonempty with hFE | ⟨r₁, hr₁⟩
  · simp [F, hFE]
  have hr₁_S : r₁ ∈ S := (mem_filter.mp hr₁).1
  have hr₁_f : f r₁ = d := (mem_filter.mp hr₁).2
  have hmod_r (r : ℕ) (hr : r ∈ F) : Int.ModEq (M : ℤ) (r : ℤ) (r₁ : ℤ) := by
    have hrS := (mem_filter.mp hr).1
    have hrf := (mem_filter.mp hr).2
    have hd_sub : (d : ℤ) ∣ (r : ℤ) - r₀ := by
      rw [← hrf]; exact Int.gcd_dvd_left _ _
    have hd_sub1 : (d : ℤ) ∣ (r₁ : ℤ) - r₀ := by
      rw [← hr₁_f]; exact Int.gcd_dvd_left _ _
    have h1 : (d : ℤ) ∣ (r : ℤ) - r₁ := by
      have := dvd_sub hd_sub hd_sub1
      rwa [sub_sub_sub_cancel_right] at this
    have hdvd_sum (s : ℕ) (hs : s ∈ F) : (d' : ℤ) ∣ (s : ℤ) + r₀ := by
      have hsS := (mem_filter.mp hs).1
      have hsf := (mem_filter.mp hs).2
      have hsq : (k : ℤ) ∣ ((s : ℤ) - r₀) * ((s : ℤ) + r₀) := by
        have h := ((mem_filter.mp hsS).2.trans hr₀_mod.symm)
        have h' : (k : ℤ) ∣ (s : ℤ) ^ 2 - (r₀ : ℤ) ^ 2 := Int.modEq_iff_dvd.mp h.symm
        rwa [sq_sub_sq, mul_comm] at h'
      have hcop : IsCoprime (((s : ℤ) - r₀) / (d : ℤ)) (d' : ℤ) := by
        have hd_s : (d : ℤ) ∣ (s : ℤ) - r₀ := by rw [← hsf]; exact Int.gcd_dvd_left _ _
        have hgcd : Int.gcd (((s : ℤ) - r₀) / (d : ℤ)) (d' : ℤ) = 1 := by
          apply Nat.eq_of_mul_eq_mul_left hd_pos
          rw [mul_one]
          have hmul : (d : ℕ) * Int.gcd (((s : ℤ) - r₀) / (d : ℤ)) (d' : ℤ) =
              Int.gcd ((d : ℤ) * (((s : ℤ) - r₀) / (d : ℤ))) ((d : ℤ) * (d' : ℤ)) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
          rw [hmul, Int.mul_ediv_cancel' hd_s, ← Nat.cast_mul, hdd']
          exact hsf
        exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd
      have hd_s : (d : ℤ) ∣ (s : ℤ) - r₀ := by rw [← hsf]; exact Int.gcd_dvd_left _ _
      have hsq' : (d' : ℤ) ∣ (((s : ℤ) - r₀) / (d : ℤ)) * ((s : ℤ) + r₀) := by
        rw [← hdd', Nat.cast_mul] at hsq
        have : (d : ℤ) * (d' : ℤ) ∣ (d : ℤ) * ((((s : ℤ) - r₀) / (d : ℤ)) * ((s : ℤ) + r₀)) := by
          rw [← mul_assoc, Int.mul_ediv_cancel' hd_s]; exact hsq
        exact (mul_dvd_mul_iff_left (by omega : (d : ℤ) ≠ 0)).mp this
      exact hcop.symm.dvd_of_dvd_mul_left hsq'
    have h2 : (d' : ℤ) ∣ (r : ℤ) - r₁ := by
      have := dvd_sub (hdvd_sum r hr) (hdvd_sum r₁ hr₁)
      rwa [add_sub_add_right_eq_sub] at this
    have hM_dvd : (M : ℤ) ∣ (r : ℤ) - r₁ :=
      Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2))
    exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hM_dvd)
  have hg_le : g ≤ 2 * D := by
    have hd_sub1 : (d : ℤ) ∣ (r₁ : ℤ) - r₀ := by rw [← hr₁_f]; exact Int.gcd_dvd_left _ _
    have hd'_sum1 : (d' : ℤ) ∣ (r₁ : ℤ) + r₀ := by
      have hsq : (k : ℤ) ∣ ((r₁ : ℤ) - r₀) * ((r₁ : ℤ) + r₀) := by
        have h := ((mem_filter.mp hr₁_S).2.trans hr₀_mod.symm)
        have h' : (k : ℤ) ∣ (r₁ : ℤ) ^ 2 - (r₀ : ℤ) ^ 2 := Int.modEq_iff_dvd.mp h.symm
        rwa [sq_sub_sq, mul_comm] at h'
      have hcop : IsCoprime (((r₁ : ℤ) - r₀) / (d : ℤ)) (d' : ℤ) := by
        have hgcd : Int.gcd (((r₁ : ℤ) - r₀) / (d : ℤ)) (d' : ℤ) = 1 := by
          apply Nat.eq_of_mul_eq_mul_left hd_pos
          rw [mul_one]
          have hmul : (d : ℕ) * Int.gcd (((r₁ : ℤ) - r₀) / (d : ℤ)) (d' : ℤ) =
              Int.gcd ((d : ℤ) * (((r₁ : ℤ) - r₀) / (d : ℤ))) ((d : ℤ) * (d' : ℤ)) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
          rw [hmul, Int.mul_ediv_cancel' hd_sub1, ← Nat.cast_mul, hdd']
          exact hr₁_f
        exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd
      have hsq' : (d' : ℤ) ∣ (((r₁ : ℤ) - r₀) / (d : ℤ)) * ((r₁ : ℤ) + r₀) := by
        rw [← hdd', Nat.cast_mul] at hsq
        have : (d : ℤ) * (d' : ℤ) ∣ (d : ℤ) * ((((r₁ : ℤ) - r₀) / (d : ℤ)) * ((r₁ : ℤ) + r₀)) := by
          rw [← mul_assoc, Int.mul_ediv_cancel' hd_sub1]; exact hsq
        exact (mul_dvd_mul_iff_left (by omega : (d : ℤ) ≠ 0)).mp this
      exact hcop.symm.dvd_of_dvd_mul_left hsq'
    have hg_2r : (g : ℤ) ∣ 2 * (r₀ : ℤ) := by
      have h1 : (g : ℤ) ∣ (r₁ : ℤ) - r₀ := (Int.natCast_dvd_natCast.mpr hg_dvd_d).trans hd_sub1
      have h2 : (g : ℤ) ∣ (r₁ : ℤ) + r₀ := (Int.natCast_dvd_natCast.mpr hg_dvd_d').trans hd'_sum1
      have h3 := dvd_sub h2 h1
      convert h3 using 1; ring
    have hg2_k : (g : ℤ) ^ 2 ∣ (k : ℤ) := by
      rw [← hdd', Nat.cast_mul, sq]
      exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hg_dvd_d) (Int.natCast_dvd_natCast.mpr hg_dvd_d')
    have hg2_4r : (g : ℤ) ^ 2 ∣ 4 * (r₀ : ℤ) ^ 2 := by
      have := pow_dvd_pow_of_dvd hg_2r 2
      convert this using 1; ring
    have hg2_4D : (g : ℤ) ^ 2 ∣ 4 * (D : ℤ) := by
      have h4 : (k : ℤ) ∣ 4 * ((r₀ : ℤ) ^ 2 + (D : ℤ)) := by
        have h := Int.modEq_iff_dvd.mp hr₀_mod.symm
        have : (k : ℤ) ∣ (r₀ : ℤ) ^ 2 + (D : ℤ) := by simpa [sub_neg_eq_add] using h
        exact dvd_mul_of_dvd_right this 4
      have h4' := hg2_k.trans h4
      rw [mul_add] at h4'
      exact (dvd_add_right hg2_4r).mp h4'
    have hg2_nat : g ^ 2 ∣ 4 * D := by exact_mod_cast hg2_4D
    have hg2_le : g ^ 2 ≤ 4 * D := Nat.le_of_dvd (by positivity) hg2_nat
    nlinarith
  have hF_le : F.card ≤ g := by
    rw [← card_range g]
    refine card_le_card_of_injOn (fun r => r / M) ?_ ?_
    · intro r hr
      have hrk : r < k := mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1
      show r / M ∈ range g
      rw [mem_range, Nat.div_lt_iff_lt_mul hM_pos, hM_mul]
      exact hrk
    · intro r hr s hs hdiv
      dsimp only at hdiv
      have hm : Nat.ModEq M r s :=
        Int.natCast_modEq_iff.mp ((hmod_r r hr).trans (hmod_r s hs).symm)
      have h := Nat.div_add_mod r M
      rw [hdiv, show r % M = s % M from hm, Nat.div_add_mod] at h
      exact h.symm
  exact hF_le.trans hg_le

private lemma primitive_diag_fiber_le {D k : ℕ} (hD : 0 < D) (hk : 0 < k) (r : ℕ) :
    (((Icc (-(k : ℤ)) k ×ˢ Icc (-(k : ℤ)) k).filter fun p =>
      p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = k ∧ Int.ModEq (k : ℤ) p.1 ((r : ℤ) * p.2)).card) ≤ 6 := by
  let S := (Icc (-(k : ℤ)) k ×ˢ Icc (-(k : ℤ)) k).filter fun p =>
    p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = k ∧ Int.ModEq (k : ℤ) p.1 ((r : ℤ) * p.2)
  rcases S.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
  · simp [S, hE]
  obtain ⟨_, hq₀, hm₀⟩ := mem_filter.mp hp₀
  let idx : ℤ × ℤ → ℤ × Bool := fun p =>
    ((p₀.1 * p.2 - p₀.2 * p.1) / (k : ℤ), decide (0 ≤ p₀.1 * p.1 + (D : ℤ) * p₀.2 * p.2))
  let T : Finset (ℤ × Bool) := ({-1, 0, 1} : Finset ℤ) ×ˢ (univ : Finset Bool)
  have hT : T.card ≤ 6 := by decide
  refine (card_le_card_of_injOn (t := T) idx ?_ ?_).trans hT
  · intro p hp
    obtain ⟨_, hqp, hmp⟩ := mem_filter.mp hp
    have hdvd : (k : ℤ) ∣ p₀.1 * p.2 - p₀.2 * p.1 := by
      have h1 : Int.ModEq (k : ℤ) (p₀.1 * p.2) ((r : ℤ) * p₀.2 * p.2) := by
        simpa [mul_assoc] using hm₀.mul_right p.2
      have h2 : Int.ModEq (k : ℤ) (p₀.2 * p.1) ((r : ℤ) * p₀.2 * p.2) := by
        have := hmp.mul_left p₀.2
        convert this using 1; ring
      exact Int.modEq_iff_dvd.mp (h1.trans h2.symm).symm
    have hlag : (p₀.1 * p.1 + (D : ℤ) * p₀.2 * p.2) ^ 2 +
        (D : ℤ) * (p₀.1 * p.2 - p₀.2 * p.1) ^ 2 = (k : ℤ) ^ 2 := by
      have : (p₀.1 ^ 2 + (D : ℤ) * p₀.2 ^ 2) * (p.1 ^ 2 + (D : ℤ) * p.2 ^ 2) = (k : ℤ) ^ 2 := by
        rw [hq₀, hqp, sq]
      linear_combination this
    obtain ⟨t, ht⟩ := hdvd
    have hD1 : (1 : ℤ) ≤ D := by omega
    have ht_sq : t ^ 2 ≤ 1 := by
      have hk2 : 0 < (k : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hk)
      rw [ht] at hlag
      have h1 : (D : ℤ) * ((k : ℤ) * t) ^ 2 ≤ (k : ℤ) ^ 2 := by
        nlinarith [sq_nonneg (p₀.1 * p.1 + (D : ℤ) * p₀.2 * p.2)]
      have h2 : (k : ℤ) ^ 2 * t ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [sq_nonneg ((k : ℤ) * t)]
      nlinarith
    have ht_mem : t ∈ ({-1, 0, 1} : Finset ℤ) := by
      have : -1 ≤ t ∧ t ≤ 1 := by constructor <;> nlinarith
      simp only [mem_insert, mem_singleton]; omega
    have hdiv_eq : (p₀.1 * p.2 - p₀.2 * p.1) / (k : ℤ) = t := by
      rw [ht, Int.mul_ediv_cancel_left _ (by omega : (k : ℤ) ≠ 0)]
    exact mem_product.mpr ⟨by dsimp [idx]; rw [hdiv_eq]; exact ht_mem, mem_univ _⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨_, hq₁, hm₁⟩ := mem_filter.mp hp₁
    obtain ⟨_, hq₂, hm₂⟩ := mem_filter.mp hp₂
    have hdvd (p : ℤ × ℤ) (hmp : Int.ModEq (k : ℤ) p.1 ((r : ℤ) * p.2)) :
        (k : ℤ) ∣ p₀.1 * p.2 - p₀.2 * p.1 := by
      have h1 : Int.ModEq (k : ℤ) (p₀.1 * p.2) ((r : ℤ) * p₀.2 * p.2) := by
        simpa [mul_assoc] using hm₀.mul_right p.2
      have h2 : Int.ModEq (k : ℤ) (p₀.2 * p.1) ((r : ℤ) * p₀.2 * p.2) := by
        have := hmp.mul_left p₀.2; convert this using 1; ring
      exact Int.modEq_iff_dvd.mp (h1.trans h2.symm).symm
    have hdet_eq : p₀.1 * p₁.2 - p₀.2 * p₁.1 = p₀.1 * p₂.2 - p₀.2 * p₂.1 := by
      have hf := congrArg Prod.fst heq
      dsimp [idx] at hf
      rw [← Int.mul_ediv_cancel' (hdvd p₁ hm₁), ← Int.mul_ediv_cancel' (hdvd p₂ hm₂), hf]
    have hlag1 : (p₀.1 * p₁.1 + (D : ℤ) * p₀.2 * p₁.2) ^ 2 +
        (D : ℤ) * (p₀.1 * p₁.2 - p₀.2 * p₁.1) ^ 2 = (k : ℤ) ^ 2 := by
      have : (p₀.1 ^ 2 + (D : ℤ) * p₀.2 ^ 2) * (p₁.1 ^ 2 + (D : ℤ) * p₁.2 ^ 2) = (k : ℤ) ^ 2 := by
        rw [hq₀, hq₁, sq]
      linear_combination this
    have hlag2 : (p₀.1 * p₂.1 + (D : ℤ) * p₀.2 * p₂.2) ^ 2 +
        (D : ℤ) * (p₀.1 * p₂.2 - p₀.2 * p₂.1) ^ 2 = (k : ℤ) ^ 2 := by
      have : (p₀.1 ^ 2 + (D : ℤ) * p₀.2 ^ 2) * (p₂.1 ^ 2 + (D : ℤ) * p₂.2 ^ 2) = (k : ℤ) ^ 2 := by
        rw [hq₀, hq₂, sq]
      linear_combination this
    have hdot_sq : (p₀.1 * p₁.1 + (D : ℤ) * p₀.2 * p₁.2) ^ 2 =
        (p₀.1 * p₂.1 + (D : ℤ) * p₀.2 * p₂.2) ^ 2 := by
      rw [hdet_eq] at hlag1; linarith
    have hsgn : (0 ≤ p₀.1 * p₁.1 + (D : ℤ) * p₀.2 * p₁.2) ↔
        (0 ≤ p₀.1 * p₂.1 + (D : ℤ) * p₀.2 * p₂.2) := by
      have := congrArg Prod.snd heq
      simpa [idx] using this
    have hdot_eq : p₀.1 * p₁.1 + (D : ℤ) * p₀.2 * p₁.2 =
        p₀.1 * p₂.1 + (D : ℤ) * p₀.2 * p₂.2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdot_sq with h | h
      · exact h
      · by_cases h0 : 0 ≤ p₀.1 * p₁.1 + (D : ℤ) * p₀.2 * p₁.2
        · have h0' := hsgn.mp h0; linarith
        · have h0' := mt hsgn.mpr h0; linarith
    have hk0 : (k : ℤ) ≠ 0 := by omega
    have hx_eq : p₁.1 = p₂.1 := by
      apply mul_left_cancel₀ hk0
      linear_combination p₀.1 * hdot_eq - (D : ℤ) * p₀.2 * hdet_eq + (p₂.1 - p₁.1) * hq₀
    have hy_eq : p₁.2 = p₂.2 := by
      apply mul_left_cancel₀ hk0
      linear_combination p₀.2 * hdot_eq + p₀.1 * hdet_eq + (p₂.2 - p₁.2) * hq₀
    exact Prod.ext hx_eq hy_eq

private lemma diag_rep_bound {D m : ℕ} (hD : 0 < D) (hm : 0 < m) :
    ((Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m).filter fun p =>
      p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = m).card ≤ (12 * D + 2) * m.divisors.card ^ 2 := by
  let S := (Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m).filter fun p => p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = m
  let S₀ := S.filter fun p => p.2 = 0
  let S₁ := S.filter fun p => p.2 ≠ 0
  have hsplit : S.card = S₀.card + S₁.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext p; simp only [S₀, S₁, mem_union, mem_filter]; tauto
  have hS₀ : S₀.card ≤ 2 := by
    have h2 : (2 : ℕ) = (univ : Finset Bool).card := rfl
    rw [h2]
    refine card_le_card_of_injOn (fun p => decide (0 ≤ p.1)) (fun _ _ => mem_univ _) ?_
    intro p hp q hq heq
    have hp2 : p.2 = 0 := (mem_filter.mp hp).2
    have hq2 : q.2 = 0 := (mem_filter.mp hq).2
    have hp1 : p.1 ^ 2 = m := by
      have := (mem_filter.mp (mem_filter.mp hp).1).2; simp [hp2] at this; exact this
    have hq1 : q.1 ^ 2 = m := by
      have := (mem_filter.mp (mem_filter.mp hq).1).2; simp [hq2] at this; exact this
    have hsgn : (0 ≤ p.1) ↔ (0 ≤ q.1) := by simpa using heq
    have h1 : p.1 = q.1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hp1.trans hq1.symm) with h | h
      · exact h
      · by_cases h0 : 0 ≤ p.1
        · have h0' := hsgn.mp h0; linarith
        · have h0' := mt hsgn.mpr h0; linarith
    exact Prod.ext h1 (hp2.trans hq2.symm)
  have hS₁ : S₁.card ≤ 12 * D * m.divisors.card ^ 2 := by
    let gfun : ℤ × ℤ → ℕ := fun p => Int.gcd p.1 p.2
    have hmaps : Set.MapsTo gfun S₁ m.divisors := by
      intro p hp
      have hqp := (mem_filter.mp (mem_filter.mp hp).1).2
      have hg1 : (gfun p : ℤ) ∣ p.1 := Int.gcd_dvd_left _ _
      have hg2 : (gfun p : ℤ) ∣ p.2 := Int.gcd_dvd_right _ _
      have hgm : (gfun p : ℤ) ∣ (m : ℤ) := by
        rw [← hqp]
        exact dvd_add (dvd_trans hg1 (dvd_pow_self _ (by decide : 2 ≠ 0)))
          (dvd_mul_of_dvd_right (dvd_trans hg2 (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp hgm, hm.ne'⟩
    rw [card_eq_sum_card_fiberwise hmaps]
    refine (sum_le_sum (g := fun _ => 12 * D * m.divisors.card) fun g hg => ?_).trans_eq ?_
    · let Fg := S₁.filter fun p => gfun p = g
      by_cases hg2 : g ^ 2 ∣ m
      · set k := m / g ^ 2
        have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hm hg2) (pow_pos hg_pos 2)
        have hgk : g ^ 2 * k = m := Nat.mul_div_cancel' hg2
        let P := (Icc (-(k : ℤ)) k ×ˢ Icc (-(k : ℤ)) k).filter fun p =>
          p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = k ∧ Int.gcd p.1 p.2 = 1
        have hFg_le : Fg.card ≤ P.card := by
          refine card_le_card_of_injOn (fun p => (p.1 / (g : ℤ), p.2 / (g : ℤ))) ?_ ?_
          · intro p hp
            have hpS := (mem_filter.mp (mem_filter.mp hp).1).1
            have hpg : gfun p = g := (mem_filter.mp hp).2
            have hg1 : (g : ℤ) ∣ p.1 := hpg ▸ Int.gcd_dvd_left p.1 p.2
            have hg2' : (g : ℤ) ∣ p.2 := hpg ▸ Int.gcd_dvd_right p.1 p.2
            have hqp := (mem_filter.mp hpS).2
            have hq' : (p.1 / (g : ℤ)) ^ 2 + (D : ℤ) * (p.2 / (g : ℤ)) ^ 2 = k := by
              have hmul : (g : ℤ) ^ 2 * ((p.1 / (g : ℤ)) ^ 2 + (D : ℤ) * (p.2 / (g : ℤ)) ^ 2) =
                  (g : ℤ) ^ 2 * (k : ℤ) := by
                have h1 : (g : ℤ) * (p.1 / (g : ℤ)) = p.1 := Int.mul_ediv_cancel' hg1
                have h2 : (g : ℤ) * (p.2 / (g : ℤ)) = p.2 := Int.mul_ediv_cancel' hg2'
                have hgkZ : (g : ℤ) ^ 2 * (k : ℤ) = (m : ℤ) := by exact_mod_cast hgk
                rw [hgkZ, ← hqp]
                linear_combination (p.1 + (g : ℤ) * (p.1 / (g : ℤ))) * h1 +
                  (D : ℤ) * (p.2 + (g : ℤ) * (p.2 / (g : ℤ))) * h2
              exact mul_left_cancel₀ (pow_ne_zero 2 (by omega : (g : ℤ) ≠ 0)) hmul
            have hprim' : Int.gcd (p.1 / (g : ℤ)) (p.2 / (g : ℤ)) = 1 := by
              apply Nat.eq_of_mul_eq_mul_left hg_pos
              rw [mul_one]
              have := Int.gcd_mul_left (g : ℤ) (p.1 / (g : ℤ)) (p.2 / (g : ℤ))
              rw [Int.natAbs_natCast, Int.mul_ediv_cancel' hg1, Int.mul_ediv_cancel' hg2'] at this
              exact this.symm.trans hpg
            have hkZ : (0 : ℤ) ≤ k := by omega
            have hD1 : (1 : ℤ) ≤ D := by omega
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩, hq', hprim'⟩
            · have : (p.1 / (g : ℤ)) ^ 2 ≤ k := by nlinarith [sq_nonneg (p.2 / (g : ℤ))]
              constructor <;> nlinarith
            · have : (p.2 / (g : ℤ)) ^ 2 ≤ k := by nlinarith [sq_nonneg (p.1 / (g : ℤ))]
              constructor <;> nlinarith
          · intro p hp q hq heq
            have hpg : gfun p = g := (mem_filter.mp hp).2
            have hqg : gfun q = g := (mem_filter.mp hq).2
            have hp1 : (g : ℤ) ∣ p.1 := by rw [← hpg]; exact Int.gcd_dvd_left p.1 p.2
            have hp2 : (g : ℤ) ∣ p.2 := by rw [← hpg]; exact Int.gcd_dvd_right p.1 p.2
            have hq1 : (g : ℤ) ∣ q.1 := by rw [← hqg]; exact Int.gcd_dvd_left q.1 q.2
            have hq2 : (g : ℤ) ∣ q.2 := by rw [← hqg]; exact Int.gcd_dvd_right q.1 q.2
            have hfst : p.1 / (g : ℤ) = q.1 / (g : ℤ) := congrArg Prod.fst heq
            have hsnd : p.2 / (g : ℤ) = q.2 / (g : ℤ) := congrArg Prod.snd heq
            have h1 : p.1 = q.1 := by
              rw [← Int.mul_ediv_cancel' hp1, ← Int.mul_ediv_cancel' hq1, hfst]
            have h2 : p.2 = q.2 := by
              rw [← Int.mul_ediv_cancel' hp2, ← Int.mul_ediv_cancel' hq2, hsnd]
            exact Prod.ext h1 h2
        let R : Finset ℕ := (range k).filter fun r => Int.ModEq (k : ℤ) ((r : ℤ) ^ 2) (-(D : ℤ))
        have hP_sub : P ⊆ R.biUnion fun r =>
            (Icc (-(k : ℤ)) k ×ˢ Icc (-(k : ℤ)) k).filter fun p =>
              p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = k ∧ Int.ModEq (k : ℤ) p.1 ((r : ℤ) * p.2) := by
          intro p hp
          obtain ⟨hbox, hqp, hprim⟩ := mem_filter.mp hp
          have hcop : p.2.natAbs.Coprime k := by
            set e := Nat.gcd p.2.natAbs k
            have he1 : e ∣ p.2.natAbs := Nat.gcd_dvd_left _ _
            have he2 : e ∣ k := Nat.gcd_dvd_right _ _
            have hex : (e : ℤ) ∣ p.1 ^ 2 := by
              have : p.1 ^ 2 = (k : ℤ) - (D : ℤ) * p.2 ^ 2 := by linarith
              rw [this]
              exact dvd_sub (Int.natCast_dvd_natCast.mpr he2)
                (dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd.mpr he1) (by decide : 2 ≠ 0)) _)
            have hex' : e ∣ p.1.natAbs ^ 2 := by
              have := Int.natCast_dvd.mp hex; rwa [Int.natAbs_pow] at this
            have he_cop : e.Coprime p.1.natAbs := by
              have h1 : p.1.natAbs.Coprime p.2.natAbs := by rwa [Int.gcd_eq_natAbs] at hprim
              exact h1.symm.coprime_dvd_left he1
            exact Nat.dvd_one.mp (he_cop.pow_right 2 |>.dvd_of_dvd_mul_left (by simpa using hex'))
          have hcopZ : IsCoprime p.2 (k : ℤ) := by
            rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
            exact hcop
          have ⟨u, v, huv⟩ := hcopZ
          let r : ℕ := ((p.1 * u) % (k : ℤ)).toNat
          have hr_lt : r < k := by
            have h1 := Int.emod_nonneg (p.1 * u) (by omega : (k : ℤ) ≠ 0)
            have h2 := Int.emod_lt_of_pos (p.1 * u) (Int.natCast_pos.mpr hk_pos)
            omega
          have hr_cast : (r : ℤ) = (p.1 * u) % (k : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have hmod_p : Int.ModEq (k : ℤ) p.1 ((r : ℤ) * p.2) := by
            have h1 : Int.ModEq (k : ℤ) (r : ℤ) (p.1 * u) := by
              rw [hr_cast]; exact Int.emod_emod _ _
            have h2 : Int.ModEq (k : ℤ) (p.2 * u) 1 := by
              refine Int.modEq_iff_dvd.mpr ⟨v, ?_⟩; linarith
            have h3 : Int.ModEq (k : ℤ) ((r : ℤ) * p.2) (p.1 * (p.2 * u)) := by
              have hmul := h1.mul_right p.2
              convert hmul using 1; ring
            have h4 : Int.ModEq (k : ℤ) (p.1 * (p.2 * u)) p.1 := by
              simpa using h2.mul_left p.1
            exact (h3.trans h4).symm
          have hmod_r : Int.ModEq (k : ℤ) ((r : ℤ) ^ 2) (-(D : ℤ)) := by
            have h1 : Int.ModEq (k : ℤ) (((r : ℤ) ^ 2 + (D : ℤ)) * p.2 ^ 2) 0 := by
              have h2 := (hmod_p.symm.pow 2).add_right ((D : ℤ) * p.2 ^ 2)
              have h3 : ((r : ℤ) * p.2) ^ 2 + (D : ℤ) * p.2 ^ 2 = ((r : ℤ) ^ 2 + (D : ℤ)) * p.2 ^ 2 := by ring
              rw [h3, hqp] at h2
              exact h2.trans (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
            have h2 : (k : ℤ) ∣ ((r : ℤ) ^ 2 + (D : ℤ)) * p.2 ^ 2 := Int.modEq_zero_iff_dvd.mp h1
            have hcop2 : IsCoprime (p.2 ^ 2) (k : ℤ) := IsCoprime.pow_left hcopZ
            have h3 : (k : ℤ) ∣ (r : ℤ) ^ 2 + (D : ℤ) :=
              hcop2.symm.dvd_of_dvd_mul_right h2
            refine Int.modEq_iff_dvd.mpr ?_
            have h4 : (-(D : ℤ)) - (r : ℤ) ^ 2 = -((r : ℤ) ^ 2 + (D : ℤ)) := by ring
            rw [h4]
            exact dvd_neg.mpr h3
          exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr hr_lt, hmod_r⟩,
            mem_filter.mpr ⟨hbox, hqp, hmod_p⟩⟩
        have hP_le : P.card ≤ 6 * R.card := by
          refine ((card_le_card hP_sub).trans card_biUnion_le).trans ?_
          refine (sum_le_sum (g := fun _ => 6) fun r _ => primitive_diag_fiber_le hD hk_pos r).trans ?_
          rw [sum_const, smul_eq_mul, mul_comm]
        have hk_div : k.divisors.card ≤ m.divisors.card :=
          card_le_card (Nat.divisors_subset_of_dvd hm.ne' (Nat.div_dvd_of_dvd hg2))
        calc
          Fg.card ≤ P.card := hFg_le
          _ ≤ 6 * R.card := hP_le
          _ ≤ 6 * (2 * D * k.divisors.card) := Nat.mul_le_mul_left 6 (mod_sq_roots_le hD hk_pos)
          _ ≤ 12 * D * m.divisors.card := by nlinarith
      · have hFE : Fg = ∅ := by
          ext p; simp only [Fg, mem_filter, notMem_empty, iff_false, not_and]
          intro hp hpg
          have hqp := (mem_filter.mp (mem_filter.mp hp).1).2
          have hg1 : (g : ℤ) ∣ p.1 := by rw [← hpg]; exact Int.gcd_dvd_left p.1 p.2
          have hg2' : (g : ℤ) ∣ p.2 := by rw [← hpg]; exact Int.gcd_dvd_right p.1 p.2
          have hgm : (g : ℤ) ^ 2 ∣ (m : ℤ) := by
            rw [← hqp]
            exact dvd_add (pow_dvd_pow_of_dvd hg1 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg2' 2) _)
          exact hg2 (by exact_mod_cast hgm)
        change Fg.card ≤ _
        rw [hFE, card_empty]; exact Nat.zero_le _
    · simp only [sum_const, smul_eq_mul]; ring
  have h1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have h1sq : 1 ≤ m.divisors.card ^ 2 := by nlinarith
  nlinarith

def discQ (A : Matrix (Fin 2) (Fin 2) ℤ) (Y : ℝ) : Finset (ℤ × ℤ) :=
  (formBall A ⌊Y⌋₊).image vecToPair

lemma mem_discQ {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {Y : ℝ} {z : ℤ × ℤ} : z ∈ discQ A Y ↔ radForm A z ≤ ⌊Y⌋₊ := by
  rw [discQ, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h := (mem_formBall hA).mp hv
    rw [radForm, vec2_vecToPair]
    exact Int.toNat_le.mpr h
  · intro h
    refine ⟨vec2 z, (mem_formBall hA).mpr ?_, rfl⟩
    rw [← radForm_int hA]
    exact_mod_cast h

theorem rep_bound_form {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsReduced a b M) {n : ℕ} (hn : 1 ≤ n) :
    ((discQ M n).filter fun z => radForm M z = n).card ≤
      56 * (a * b) ^ 3 * n.divisors.card ^ 2 := by
  set p := (M 0 0).toNat
  set D := a * b
  have hD : 0 < D := Nat.mul_pos ha hb
  have hp_cast : (p : ℤ) = M 0 0 := Int.toNat_of_nonneg hM.pos.le
  have hp_pos : 0 < p := by have := hM.pos; omega
  have hp_le : p ≤ 2 * D := by
    have := (isReduced_bounds (by exact_mod_cast ha) (by exact_mod_cast hb) hM).1
    omega
  set m := p * n
  have hm_pos : 0 < m := Nat.mul_pos hp_pos hn
  let f : ℤ × ℤ → ℤ × ℤ := fun z => (M 0 0 * z.1 + M 0 1 * z.2, z.2)
  have hdet : M 0 0 * M 1 1 - M 0 1 ^ 2 = (D : ℤ) := by
    have h10 : M 1 0 = M 0 1 := congrArg (fun N => N 0 1) hM.sym
    have hd := hM.det
    rw [Matrix.det_fin_two, h10] at hd
    dsimp [D]; linear_combination hd
  have hident (z : ℤ × ℤ) :
      (f z).1 ^ 2 + (D : ℤ) * (f z).2 ^ 2 = M 0 0 * quadForm M (vec2 z) := by
    rw [quadForm_expand M hM.sym]
    simp only [f, vec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination -z.2 ^ 2 * hdet
  let S := (Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m).filter fun w =>
    w.1 ^ 2 + (D : ℤ) * w.2 ^ 2 = m
  have hle : ((discQ M n).filter fun z => radForm M z = n).card ≤ S.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro z hz
      have hrad : radForm M z = n := (mem_filter.mp hz).2
      have hq : (f z).1 ^ 2 + (D : ℤ) * (f z).2 ^ 2 = m := by
        rw [hident z, ← radForm_int hM, hrad, ← hp_cast, Nat.cast_mul]
      have hmZ : (0 : ℤ) ≤ m := by omega
      have hD1 : (1 : ℤ) ≤ D := by omega
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩, hq⟩
      · have : (f z).1 ^ 2 ≤ m := by nlinarith [sq_nonneg (f z).2]
        constructor <;> nlinarith
      · have : (f z).2 ^ 2 ≤ m := by nlinarith [sq_nonneg (f z).1]
        constructor <;> nlinarith
    · intro z₁ _ z₂ _ heq
      have h2 : z₁.2 = z₂.2 := by simpa [f] using congrArg Prod.snd heq
      have h1 : M 0 0 * z₁.1 + M 0 1 * z₁.2 = M 0 0 * z₂.1 + M 0 1 * z₂.2 := by
        simpa [f] using congrArg Prod.fst heq
      rw [h2] at h1
      have h1' : z₁.1 = z₂.1 := mul_left_cancel₀ hM.pos.ne' (by linarith)
      exact Prod.ext h1' h2
  have hm_div : m.divisors.card ≤ 2 * D * n.divisors.card := by
    have h1 : m.divisors.card ≤ p.divisors.card * n.divisors.card := by
      rw [Nat.divisors_mul]; exact Finset.card_mul_le
    have h2 : p.divisors.card ≤ p := by
      have : p.divisors ⊆ Icc 1 p := fun d hd => mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hp_pos (Nat.dvd_of_mem_divisors hd)⟩
      exact (card_le_card this).trans (by simp)
    exact h1.trans (Nat.mul_le_mul_right _ (h2.trans hp_le))
  calc
    ((discQ M n).filter fun z => radForm M z = n).card ≤ S.card := hle
    _ ≤ (12 * D + 2) * m.divisors.card ^ 2 := diag_rep_bound hD hm_pos
    _ ≤ (12 * D + 2) * (2 * D * n.divisors.card) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_div 2)
    _ ≤ 56 * D ^ 3 * n.divisors.card ^ 2 := by
      have hD1 : 1 ≤ D := hD
      nlinarith [sq_nonneg n.divisors.card]

-- Incidence, LatticeSum, LineAverage, and Energy for a fixed quadruple Q

def turnQ (C : Matrix (Fin 2) (Fin 2) ℤ) (w : ℤ × ℤ) : ℤ × ℤ :=
  vecToPair ((JMat * C).mulVec (vec2 w))

lemma turnQ_injective {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2) :
    Function.Injective (turnQ Q.2.2.2) := by
  obtain ⟨_, hdetC, _, _⟩ := quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hab) hQ
  set T := JMat * Q.2.2.2
  have hdetT : T.det = b := by
    rw [Matrix.det_mul, show JMat.det = 1 from by rw [Matrix.det_fin_two]; decide, one_mul, hdetC]
  intro w₁ w₂ heq
  have hv : T.mulVec (vec2 w₁) = T.mulVec (vec2 w₂) := by
    have h1 := congrArg vec2 heq
    simpa [T, turnQ, vec2_vecToPair] using h1
  have hadj : adj2 T * T = (b : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.det_fin_two] at hdetT
    ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdetT
    · ring
    · ring
    · linear_combination hdetT
  have hmul : (b : ℤ) • vec2 w₁ = (b : ℤ) • vec2 w₂ := by
    calc
      (b : ℤ) • vec2 w₁ = ((b : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).mulVec (vec2 w₁) := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (adj2 T).mulVec (T.mulVec (vec2 w₁)) := by rw [← hadj, Matrix.mulVec_mulVec]
      _ = (adj2 T).mulVec (T.mulVec (vec2 w₂)) := by rw [hv]
      _ = (adj2 T * T).mulVec (vec2 w₂) := Matrix.mulVec_mulVec (vec2 w₂) (adj2 T) T
      _ = (b : ℤ) • vec2 w₂ := by rw [hadj, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hb0 : (b : ℤ) ≠ 0 := by omega
  have h0 : w₁.1 = w₂.1 := mul_left_cancel₀ hb0 (by simpa [vec2] using congrFun hmul 0)
  have h1 : w₁.2 = w₂.2 := mul_left_cancel₀ hb0 (by simpa [vec2] using congrFun hmul 1)
  exact Prod.ext h0 h1

def pairNormQ (Q : FormQuad) (t : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  radForm Q.2.1 t.1 * radForm Q.1 t.2

lemma pair_bound_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) {n : ℕ} (hn : 1 ≤ n) :
    (S.filter fun t => pairNormQ Q t = n).card ≤
      (56 * (a * b) ^ 3) ^ 2 * n.divisors.card ^ 5 := by
  let block (d : ℕ) :=
    ((discQ Q.2.1 (d : ℝ)).filter fun w => radForm Q.2.1 w = d) ×ˢ
    ((discQ Q.1 ((n / d : ℕ) : ℝ)).filter fun z => radForm Q.1 z = n / d)
  have hs : (S.filter fun t => pairNormQ Q t = n) ⊆ n.divisors.biUnion block := by
    intro t ht
    have he : radForm Q.2.1 t.1 * radForm Q.1 t.2 = n := (mem_filter.mp ht).2
    have hp : 0 < radForm Q.2.1 t.1 := Nat.pos_of_ne_zero fun hz => by simp [hz] at he; omega
    refine mem_biUnion.mpr ⟨radForm Q.2.1 t.1, Nat.mem_divisors.mpr ⟨⟨radForm Q.1 t.2, he.symm⟩, by omega⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨(mem_discQ hB).mpr (by rw [Nat.floor_natCast]), rfl⟩,
        mem_filter.mpr ⟨(mem_discQ hA).mpr ?_, ?_⟩⟩⟩
    · rw [Nat.floor_natCast, ← he, Nat.mul_div_cancel_left _ hp]
    · rw [← he, Nat.mul_div_cancel_left _ hp]
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _d ∈ n.divisors, (56 * (a * b) ^ 3 * n.divisors.card ^ 2) *
        (56 * (a * b) ^ 3 * n.divisors.card ^ 2) := by
      refine sum_le_sum fun d hd => ?_
      have hd' := Nat.dvd_of_mem_divisors hd
      have hd_pos := Nat.pos_of_mem_divisors hd
      have hnd_pos := Nat.div_pos (Nat.le_of_dvd hn hd') hd_pos
      have h1 := (rep_bound_form ha hb hB hd_pos).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd (by omega) hd')) 2))
      have h2 := (rep_bound_form ha hb hA hnd_pos).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hd'))) 2))
      change (((discQ Q.2.1 (d : ℝ)).filter fun w => radForm Q.2.1 w = d) ×ˢ
        ((discQ Q.1 ((n / d : ℕ) : ℝ)).filter fun z => radForm Q.1 z = n / d)).card ≤ _
      rw [card_product]
      exact Nat.mul_le_mul h1 h2
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

def windowQ (Q : FormQuad) (Y : ℝ) (q c : ℕ) (w : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (discQ Q.1 Y).filter fun z =>
    1 ≤ radForm Q.2.1 w * radForm Q.1 z ∧ radForm Q.2.1 w * radForm Q.1 z ≤ ⌊Y⌋₊ ∧
    radForm Q.2.1 w * radForm Q.1 z % q = c % q

lemma mem_windowQ {a b : ℤ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {Y : ℝ} {q c : ℕ} {w z : ℤ × ℤ} :
    z ∈ windowQ Q Y q c w ↔
      1 ≤ radForm Q.2.1 w * radForm Q.1 z ∧ radForm Q.2.1 w * radForm Q.1 z ≤ ⌊Y⌋₊ ∧
      radForm Q.2.1 w * radForm Q.1 z % q = c % q := by
  rw [windowQ, mem_filter, mem_discQ hA, and_iff_right_iff_imp]
  rintro ⟨hpos, hle, _⟩
  exact (Nat.le_of_dvd hpos (dvd_mul_left _ _)).trans hle

lemma ap_divisor_moment_pow {Y : ℝ} {R : ℕ} (hR : 1 ≤ R) (hRY : (R : ℝ) ^ 2 ≤ Y)
    {Qset : Finset ℕ} (hs : Qset ⊆ Icc 1 R) (c : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ 2 ^ (2 * k)) :
    ∑ q ∈ Qset, ∑ n ∈ Icc 1 ⌊Y⌋₊ with n % q = c q % q, tau n ^ k ≤
      3 * Y * (1 + Real.log Y) ^ (2 ^ (2 * k) : ℕ) := by
  have hr : 1 ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hr' : (R : ℝ) ≤ Y := le_trans (by nlinarith : (R : ℝ) ≤ (R : ℝ) ^ 2) hRY
  have hy := hr.trans hr'
  have hl := Real.log_nonneg hr
  have hly := Real.log_nonneg hy
  set K : ℕ := 2 ^ (2 * k)
  calc
    _ = ∑ n ∈ Icc 1 ⌊Y⌋₊, multiplicity Qset c n * tau n ^ k := by
      simp only [sum_filter, multiplicity, sum_mul, hits, ite_mul, one_mul, zero_mul]
      exact sum_comm
    _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, (multiplicity Qset c n ^ 2 + tau n ^ (2 * k)) := by
      refine sum_le_sum fun n _ => ?_
      have hsq : (tau n ^ k) ^ 2 = tau n ^ (2 * k) := by rw [← pow_mul, mul_comm]
      nlinarith [sq_nonneg (multiplicity Qset c n - tau n ^ k), sq_nonneg (tau n ^ k)]
    _ ≤ 2 * Y * (1 + Real.log R) ^ 3 + Y * (1 + Real.log Y) ^ K := by
      rw [sum_add_distrib]
      exact add_le_add (multiplicity_second hR hRY hs c) (tau_moment hy (2 * k))
    _ ≤ 2 * Y * (1 + Real.log Y) ^ K + Y * (1 + Real.log Y) ^ K := by
      have hr0 : 0 < (R : ℝ) := by linarith
      have hy0 : 0 < Y := by linarith
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) (add_le_add_right
        (Real.log_le_log hr0 hr') 1) 3).trans (pow_le_pow_right₀ (by linarith) hk)
    _ = _ := by linarith

def energyExp : ℕ := 2 ^ (2 * 5)

theorem window_count_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    {X θ : ℝ} (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) :
    ∑ q ∈ unitModuli X θ c, ∑ w ∈ W, ((windowQ Q (4 * X) q (c q) w).card : ℝ) ≤
      12 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log (4 * X)) ^ energyExp := by
  have hx' : 0 < X := by linarith
  have hR : 1 ≤ ⌊X ^ θ⌋₊ := Nat.le_floor (by simpa using Real.one_le_rpow hx hθ)
  have hr' : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ 4 * X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)
  have hper (q c0 : ℕ) : ∑ w ∈ W, ((windowQ Q (4 * X) q c0 w).card : ℝ) ≤
      ((56 * (a * b) ^ 3 : ℝ) ^ 2) * ∑ n ∈ Icc 1 ⌊4 * X⌋₊ with n % q = c0 % q, tau n ^ 5 := by
    let S := (W ×ˢ discQ Q.1 (4 * X)).filter fun t =>
      1 ≤ pairNormQ Q t ∧ pairNormQ Q t ≤ ⌊4 * X⌋₊ ∧ pairNormQ Q t % q = c0 % q
    let T := (Icc 1 ⌊4 * X⌋₊).filter fun n => n % q = c0 % q
    have hm : ∀ t ∈ S, pairNormQ Q t ∈ T := fun t ht => by
      obtain ⟨_, hp, hu, he⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hu⟩, he⟩
    calc
      _ = ∑ _t ∈ S, (1 : ℝ) := by
        unfold S; rw [sum_filter, sum_product]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
      _ ≤ ((56 * (a * b) ^ 3 : ℝ) ^ 2) * ∑ n ∈ T, tau n ^ 5 := by
        rw [← sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)), mul_sum]
        refine sum_le_sum fun n hn => ?_
        rw [sum_const, nsmul_eq_mul, mul_one, tau]
        exact_mod_cast pair_bound_Q ha hb hA hB S (mem_Icc.mp (mem_filter.mp hn).1).1
  refine (sum_le_sum fun q _ => hper q (c q)).trans ?_
  rw [← mul_sum]
  have hsub : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  have hk5 : 3 ≤ 2 ^ (2 * 5) := by decide
  have hmul := mul_le_mul_of_nonneg_left (ap_divisor_moment_pow hR hr' hsub c 5 hk5)
    (by positivity : (0 : ℝ) ≤ (56 * (a * b) ^ 3 : ℝ) ^ 2)
  change _ ≤ 12 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log (4 * X)) ^ energyExp
  have hmul' : ((56 * (a * b) ^ 3 : ℝ) ^ 2) *
      (∑ q ∈ unitModuli X θ c, ∑ n ∈ Icc 1 ⌊4 * X⌋₊ with n % q = c q % q, tau n ^ 5) ≤
      ((56 * (a * b) ^ 3 : ℝ) ^ 2) * (3 * (4 * X) * (1 + Real.log (4 * X)) ^ energyExp) := hmul
  exact hmul'.trans_eq (by ring)

def directionsQ (a b : ℕ) (Q : FormQuad) (X θ : ℝ) : Finset (ℤ × ℤ) :=
  (discQ Q.2.1 X).filter fun w =>
    Odd (radForm Q.2.1 w) ∧ (radForm Q.2.1 w).Coprime (a * b) ∧
    Int.gcd w.1 w.2 = 1 ∧ smallCut X θ < radForm Q.2.1 w ∧
    (radForm Q.2.1 w : ℝ) < X ^ (3 / 8 : ℝ)

lemma directionQ_size {a b : ℕ} {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {X θ : ℝ} {w : ℤ × ℤ} (hw : w ∈ directionsQ a b Q X θ) :
    0 < radForm Q.2.1 w ∧ radForm Q.2.1 w ≤ ⌊X⌋₊ := by
  obtain ⟨hw, _, _, _, hs, _⟩ := mem_filter.mp hw
  exact ⟨(Nat.zero_le _).trans_lt hs, (mem_discQ hB).mp hw⟩

def activeAxis (X : ℝ) (ℓ : ℕ) : Prop := ℓ.Prime ∧ X ^ (3 / 8 : ℝ) < (ℓ : ℝ) ∧ ℓ ≤ ⌊X⌋₊

def coefficientQ (Q : FormQuad) (X θ : ℝ) (w z : ℤ × ℤ) : ℂ :=
  let ℓ := (projForm Q.2.2.2 w z).toNat
  if activeAxis X ℓ then ((Real.log ℓ * beta (smallCut X θ) (radForm Q.2.1 w) : ℝ) : ℂ) else 0

def amplitudeQ (a b : ℕ) (Q : FormQuad) (X : ℝ) (w z : ℤ × ℤ) : ℂ :=
  if Odd (radForm Q.1 z) ∧ (radForm Q.1 z).Coprime (a * b) ∧
      largeCut X < radForm Q.1 z ∧ radForm Q.2.1 w * radForm Q.1 z ≤ ⌊X⌋₊
  then (moebius (radForm Q.1 z) : ℂ) else 0

def maskQ (Q : FormQuad) (q c : ℕ) (w : ℤ × ℤ) (f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) : ℂ :=
  if radForm Q.2.1 w * radForm Q.1 z % q = c % q then f z else 0

lemma coefficientQ_le {a b : ℕ} {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {X θ : ℝ} (hx : 1 ≤ X) {w : ℤ × ℤ} (hw : w ∈ directionsQ a b Q X θ) (z : ℤ × ℤ) :
    ‖coefficientQ Q X θ w z‖ ≤ Real.log X ^ 2 := by
  have hx' : 0 ≤ X := by linarith
  obtain ⟨hp, hle⟩ := directionQ_size hB hw
  unfold coefficientQ; dsimp only
  split
  next h =>
    obtain ⟨hpr, _, hl⟩ := h
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hpr.pos : 1 ≤ ((projForm Q.2.2.2 w z).toNat : ℝ))
    have hbeta := beta_bounds (smallCut X θ) (radForm Q.2.1 w)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog hbeta.1), sq]
    exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
      ((Nat.cast_le.mpr hl).trans (Nat.floor_le hx')))
      (hbeta.2.trans (Real.log_le_log (Nat.cast_pos.mpr hp)
        ((Nat.cast_le.mpr hle).trans (Nat.floor_le hx')))) hbeta.1 (Real.log_nonneg hx)
  next => rw [norm_zero]; exact sq_nonneg _

lemma amplitudeQ_bound {a b : ℕ} {Q : FormQuad} {X : ℝ} {w z : ℤ × ℤ}
    (ha : amplitudeQ a b Q X w z ≠ 0) :
    Odd (radForm Q.1 z) ∧ (radForm Q.1 z).Coprime (a * b) ∧
    largeCut X < radForm Q.1 z ∧ radForm Q.2.1 w * radForm Q.1 z ≤ ⌊X⌋₊ ∧
    Squarefree (radForm Q.1 z) := by
  unfold amplitudeQ at ha
  split at ha
  next h =>
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
    exact of_not_not fun hsf => ha (by simp [moebius_eq_zero_of_not_squarefree hsf])
  next => exact (ha rfl).elim

lemma amplitudeQ_support {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {X : ℝ} {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w) :
    Function.support (amplitudeQ a b Q X w) ⊆ (discQ Q.1 X : Set (ℤ × ℤ)) := by
  intro z hz
  exact (mem_discQ hA).mpr ((Nat.le_mul_of_pos_left _ hw).trans (amplitudeQ_bound hz).2.2.2.1)

lemma maskQ_ne {Q : FormQuad} {q c : ℕ} {w z : ℤ × ℤ} {f : ℤ × ℤ → ℂ}
    (h : maskQ Q q c w f z ≠ 0) :
    radForm Q.2.1 w * radForm Q.1 z % q = c % q ∧ f z ≠ 0 := by
  unfold maskQ at h; split at h
  next he => exact ⟨he, h⟩
  next => exact (h rfl).elim

lemma directionQ_of_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : Q ∈ canonicalQuadruples a b)
    {X θ : ℝ} (hx : 1 ≤ X) {q c : ℕ} {p : (ℤ × ℤ) × (ℤ × ℤ)}
    (hp : p ∈ quadPairs a b Q X θ q c) :
    p.2 ∈ directionsQ a b Q X θ ∧ p.1 ∈ discQ Q.1 X ∧ activeAxis X (projForm Q.2.2.2 p.2 p.1).toNat := by
  obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
  obtain ⟨_, _, _, hod, hcd, hbig, hsm, hle, _, hpr, hgt⟩ := (mem_quadPairs hA hB).mp hp
  obtain ⟨ht, _⟩ := mem_sigma.mp (indexOfQ_mem ha hb hab hQ hx hp)
  obtain ⟨hret, hprim_uv, _, _⟩ := mem_filter.mp ht
  have hpos : 0 < projForm Q.2.2.2 p.2 p.1 := by have := hpr.pos; omega
  have hprim_int : Int.gcd (projForm Q.2.2.2 p.2 p.1) (orthForm Q.2.2.1 p.2 p.1) = 1 := by
    rw [Int.gcd_eq_natAbs, ← Int.toNat_of_nonneg hpos.le, Int.natAbs_natCast]
    exact hprim_uv
  have hw_prim : Int.gcd p.2.1 p.2.2 = 1 := (gcd_of_dot_pair hprim_int).2
  have hax : (projForm Q.2.2.2 p.2 p.1).toNat ≤ ⌊X⌋₊ :=
    (mem_pairs.mp (mem_filter.mp hret).1).2.1
  have hz : radForm Q.1 p.1 ≤ ⌊X⌋₊ := (Nat.le_mul_of_pos_right _ (by omega)).trans hle
  have hw : radForm Q.2.1 p.2 ≤ ⌊X⌋₊ := (Nat.le_mul_of_pos_left _ (by omega)).trans hle
  exact ⟨mem_filter.mpr ⟨(mem_discQ hB).mpr hw, hod, hcd, hw_prim, hsm, small_factor hx hbig hle⟩,
    (mem_discQ hA).mpr hz, hpr, hgt, hax⟩

theorem bilinearQ_eq_lines {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : Q ∈ canonicalQuadruples a b)
    {X : ℝ} (hx : 1 ≤ X) (θ : ℝ) (q c : ℕ) :
    (bilinearQ a b Q X θ q c : ℂ) = ∑ w ∈ directionsQ a b Q X θ,
      ∑' z, coefficientQ Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z := by
  obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
  let F := fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
    coefficientQ Q X θ t.1 t.2 * maskQ Q q c t.1 (amplitudeQ a b Q X t.1) t.2
  let S := directionsQ a b Q X θ ×ˢ discQ Q.1 X
  let T := S.filter fun t => (t.2, t.1) ∈ quadPairs a b Q X θ q c
  calc
    _ = ∑ t ∈ T, F t := by
      rw [bilinearQ, Complex.ofReal_sum]
      refine sum_bij' (fun p _ => (p.2, p.1)) (fun t _ => (t.2, t.1))
        ?_ (fun t ht => (mem_filter.mp ht).2) (fun _ _ => rfl) (fun _ _ => rfl) ?_
      · intro p hp
        obtain ⟨hw, hz, _⟩ := directionQ_of_pair ha hb hab hQ hx hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hz⟩, hp⟩
      · intro p hp
        obtain ⟨hom, hcm, _, _, _, hbig, _, hle, hmod, _, _⟩ := (mem_quadPairs hA hB).mp hp
        have hax := (directionQ_of_pair ha hb hab hQ hx hp).2.2
        rw [mul_comm] at hle hmod
        dsimp only [F, coefficientQ, maskQ, amplitudeQ]
        rw [if_pos hax, if_pos hmod, if_pos ⟨hom, hcm, hbig, hle⟩]
        push_cast; ring
    _ = ∑ t ∈ S, F t := by
      refine sum_subset (filter_subset _ _) fun t ht hnot => ?_
      refine of_not_not fun h => hnot (mem_filter.mpr ⟨ht, ?_⟩)
      obtain ⟨hcoeff, hmask⟩ := mul_ne_zero_iff.mp h
      obtain ⟨hmod, hamp⟩ := maskQ_ne hmask
      obtain ⟨hom, hcm, hbig, hle, hsf⟩ := amplitudeQ_bound hamp
      obtain ⟨_, hod, hcd, _, hsm, _⟩ := mem_filter.mp (mem_product.mp ht).1
      have hax : activeAxis X (projForm Q.2.2.2 t.1 t.2).toNat := by
        by_contra hc; exact hcoeff (by simp [coefficientQ, hc])
      rw [mul_comm] at hle hmod
      exact (mem_quadPairs hA hB).mpr ⟨hom, hcm, hsf, hod, hcd, hbig, hsm, hle, hmod, hax.1, hax.2.1⟩
    _ = _ := by
      unfold S; rw [sum_product]
      refine sum_congr rfl fun w hw => Eq.symm (tsum_eq_sum ?_)
      intro z hz
      exact of_not_not fun h => hz (amplitudeQ_support hA (directionQ_size hB hw).1
        (maskQ_ne (mul_ne_zero_iff.mp h).2).2)

def shiftQ (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (w : ℤ × ℤ) (k : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  z + (k * (q : ℤ)) • turnQ C w

def KernelQ (b : ℕ) (Q : FormQuad) (X : ℝ) (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) : Prop :=
  (Function.support p).Finite ∧ (∑' k, p k) = 1 ∧
  ∀ k, p k ≠ 0 → (b : ℝ) * ((k : ℝ) * q * radForm Q.2.1 w) ^ 2 ≤ X

def averageQ (a b : ℕ) (Q : FormQuad) (X : ℝ) (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (z : ℤ × ℤ) : ℂ :=
  ∑' k, p k * maskQ Q q c w (amplitudeQ a b Q X w) (shiftQ Q.2.2.2 q w k z)

lemma vec2_shiftQ (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (w : ℤ × ℤ) (k : ℤ) (z : ℤ × ℤ) :
    vec2 (shiftQ C q w k z) = vec2 z + (k * (q : ℤ)) • ((JMat * C).mulVec (vec2 w)) := by
  ext i; fin_cases i <;> simp [vec2, shiftQ, turnQ, vecToPair, zsmul_eq_mul] <;> ring

lemma shiftQ_invariants {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    (q : ℕ) (w : ℤ × ℤ) (k : ℤ) (z : ℤ × ℤ) :
    projForm Q.2.2.2 w (shiftQ Q.2.2.2 q w k z) = projForm Q.2.2.2 w z ∧
    Nat.ModEq q (radForm Q.1 (shiftQ Q.2.2.2 q w k z)) (radForm Q.1 z) := by
  have hid := (quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hab) hQ).2.2.2 (vec2 z) (vec2 w) k q
  refine ⟨?_, Int.natCast_modEq_iff.mp ?_⟩
  · dsimp [projForm]; rw [vec2_shiftQ]; exact hid.2.2.1
  · rw [radForm_int hA, radForm_int hA, vec2_shiftQ]; exact hid.2.2.2.1

lemma quadForm_parallelogram (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.transpose = A)
    (x y : Fin 2 → ℤ) :
    quadForm A (x + y) + quadForm A (x - y) = 2 * quadForm A x + 2 * quadForm A y := by
  rw [quadForm_expand A hA, quadForm_expand A hA, quadForm_expand A hA, quadForm_expand A hA]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

lemma shiftQ_size {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    (q : ℕ) (w : ℤ × ℤ) (k : ℤ) (z : ℤ × ℤ) :
    (radForm Q.1 z : ℝ) ≤ 2 * radForm Q.1 (shiftQ Q.2.2.2 q w k z) +
      2 * ((k : ℝ) * q) ^ 2 * (b : ℝ) * radForm Q.2.1 w := by
  set x := vec2 (shiftQ Q.2.2.2 q w k z)
  set y := -((k * (q : ℤ)) • ((JMat * Q.2.2.2).mulVec (vec2 w)))
  have hxy : x + y = vec2 z := by
    dsimp [x, y]; rw [vec2_shiftQ, add_neg_cancel_right]
  have hpar := quadForm_parallelogram Q.1 hA.sym x y
  have hnn : 0 ≤ quadForm Q.1 (x - y) := isReduced_nonneg hA (x - y)
  have hT := (quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hab) hQ).2.2.2 (vec2 z) (vec2 w) k q |>.1
  have hy_norm : quadForm Q.1 y = (k * (q : ℤ)) ^ 2 * ((b : ℤ) * quadForm Q.2.1 (vec2 w)) := by
    dsimp [y]
    rw [quadForm_expand Q.1 hA.sym]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have hT' := hT
    rw [quadForm_expand Q.1 hA.sym] at hT'
    linear_combination (k * (q : ℤ)) ^ 2 * hT'
  have hleZ : quadForm Q.1 (vec2 z) ≤
      2 * quadForm Q.1 x + 2 * (k * (q : ℤ)) ^ 2 * ((b : ℤ) * quadForm Q.2.1 (vec2 w)) := by
    rw [← hxy]; linarith
  have hleR : ((radForm Q.1 z : ℕ) : ℝ) ≤
      2 * ((radForm Q.1 (shiftQ Q.2.2.2 q w k z) : ℕ) : ℝ) +
      2 * ((k : ℝ) * q) ^ 2 * (b : ℝ) * ((radForm Q.2.1 w : ℕ) : ℝ) := by
    have h' : (quadForm Q.1 (vec2 z) : ℝ) ≤
        2 * (quadForm Q.1 x : ℝ) + 2 * ((k : ℝ) * q) ^ 2 * (b : ℝ) * (quadForm Q.2.1 (vec2 w) : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using hleZ :
        quadForm Q.1 (vec2 z) ≤ 2 * quadForm Q.1 x + 2 * (k * (q : ℤ)) ^ 2 * (b : ℤ) * quadForm Q.2.1 (vec2 w))
    rwa [← radForm_int hA z, ← radForm_int hA (shiftQ Q.2.2.2 q w k z), ← radForm_int hB w,
      Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h'
  exact hleR

lemma averageQ_support {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X : ℝ} (hx : 1 ≤ X) (q c : ℕ) {w : ℤ × ℤ} {p : ℤ → ℂ} (hp : KernelQ b Q X q w p)
    {z : ℤ × ℤ} (hz : averageQ a b Q X q c w p z ≠ 0) :
    radForm Q.2.1 w * radForm Q.1 z ≤ ⌊4 * X⌋₊ ∧ radForm Q.2.1 w * radForm Q.1 z % q = c % q := by
  have hex : ∃ k : ℤ, p k * maskQ Q q c w (amplitudeQ a b Q X w) (shiftQ Q.2.2.2 q w k z) ≠ 0 := by
    by_contra! h; exact hz (by simp [averageQ, h])
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hpk, hm⟩ := mul_ne_zero_iff.mp hk
  obtain ⟨hmod, hamp⟩ := maskQ_ne hm
  have hn := (amplitudeQ_bound hamp).2.2.2.1
  have hn' : (radForm Q.2.1 w : ℝ) * radForm Q.1 (shiftQ Q.2.2.2 q w k z) ≤ X := by
    rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by linarith))
  refine ⟨Nat.le_floor ?_, ?_⟩
  · rw [Nat.cast_mul]
    have hsz := mul_le_mul_of_nonneg_left (shiftQ_size ha hb hab hA hB hQ q w k z)
      (Nat.cast_nonneg (α := ℝ) (radForm Q.2.1 w))
    have hker := hp.2.2 k hpk
    nlinarith only [hsz, hker, hn']
  · exact ((shiftQ_invariants ha hb hab hA hQ q w k z).2.symm.mul_left (radForm Q.2.1 w)).trans hmod

lemma coefficientQ_pos_norm {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {X θ : ℝ} {w z : ℤ × ℤ} (hc : coefficientQ Q X θ w z ≠ 0) :
    0 < radForm Q.1 z := by
  by_contra! h
  have hn : quadForm Q.1 (vec2 z) = 0 := by
    have := radForm_int hA z; omega
  have hsq := isReduced_sq_le hA (vec2 z)
  rw [hn] at hsq
  have h1 : z.1 = 0 := by dsimp [vec2] at hsq; nlinarith [sq_nonneg z.2]
  have h2 : z.2 = 0 := by dsimp [vec2] at hsq; nlinarith [sq_nonneg z.1]
  have hz0 : vec2 z = 0 := by ext i; fin_cases i <;> simp [vec2, h1, h2]
  exact hc (by simp [coefficientQ, projForm, hz0, activeAxis])

lemma averageQ_summable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X : ℝ} (hx : 1 ≤ X) (q c : ℕ) {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w)
    {p : ℤ → ℂ} (hp : KernelQ b Q X q w p) :
    Summable fun z => ‖averageQ a b Q X q c w p z‖ ^ 2 := by
  apply summable_of_ne_finset_zero (s := discQ Q.1 (4 * X))
  intro z hz
  have h : averageQ a b Q X q c w p z = 0 := by
    by_contra hne
    exact hz ((mem_discQ hA).mpr ((Nat.le_mul_of_pos_left _ hw).trans
      (averageQ_support ha hb hab hA hB hQ hx q c hp hne).1))
  simp [h]

theorem averageQ_window {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ : ℝ} (hx : 1 ≤ X) (q c : ℕ) {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w)
    {p : ℤ → ℂ} (hp : KernelQ b Q X q w p) :
    (∑' z, coefficientQ Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z) =
      ∑ z ∈ windowQ Q (4 * X) q c w, coefficientQ Q X θ w z * averageQ a b Q X q c w p z := by
  have hpair : (∑' z, coefficientQ Q X θ w z * averageQ a b Q X q c w p z) =
      ∑' z, coefficientQ Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z := by
    let F := fun z => coefficientQ Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z
    let K := hp.1.toFinset
    have hp0 : ∀ k ∉ K, p k = 0 := fun k hk => not_ne_iff.mp fun h => hk (hp.1.mem_toFinset.mpr h)
    have hsum : ∑ k ∈ K, p k = 1 := (tsum_eq_sum hp0).symm.trans hp.2.1
    have he (z : ℤ × ℤ) : coefficientQ Q X θ w z * averageQ a b Q X q c w p z =
        ∑ k ∈ K, p k * F (shiftQ Q.2.2.2 q w k z) := by
      rw [averageQ, tsum_eq_sum (s := K) (fun k hk => by rw [hp0 k hk, zero_mul]), mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hcoeff : coefficientQ Q X θ w (shiftQ Q.2.2.2 q w k z) = coefficientQ Q X θ w z := by
        unfold coefficientQ; rw [(shiftQ_invariants ha hb hab hA hQ q w k z).1]
      unfold F; rw [hcoeff, mul_left_comm]
    have hfin : ∀ k ∈ K, Summable fun z => p k * F (shiftQ Q.2.2.2 q w k z) := by
      intro k _
      have hs : Summable F := summable_of_ne_finset_zero (s := discQ Q.1 X) fun z hz =>
        of_not_not fun h => hz (amplitudeQ_support hA hw (maskQ_ne (mul_ne_zero_iff.mp h).2).2)
      exact (hs.comp_injective (Equiv.addRight ((k * (q : ℤ)) • turnQ Q.2.2.2 w)).injective).mul_left (p k)
    simp_rw [he]
    rw [Summable.tsum_finsetSum hfin]
    calc
      _ = ∑ k ∈ K, p k * (∑' z, F z) := by
        refine sum_congr rfl fun k _ => ?_
        rw [tsum_mul_left]
        exact congrArg (p k * ·) ((Equiv.addRight ((k * (q : ℤ)) • turnQ Q.2.2.2 w)).tsum_eq F)
      _ = _ := by rw [← sum_mul, hsum, one_mul]
  rw [← hpair]
  apply tsum_eq_sum
  intro z hz
  by_contra h
  obtain ⟨hc, havg⟩ := mul_ne_zero_iff.mp h
  exact hz ((mem_windowQ hA).mpr ⟨Nat.mul_pos hw (coefficientQ_pos_norm hA hc),
    averageQ_support ha hb hab hA hB hQ hx q c hp havg⟩)

-- Torus Parseval and Energy for a fixed quadruple Q

def wave (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

def liftResidue (i : ℕ × ℕ) : ℤ × ℤ := (i.1, i.2)

def allowedQ (Q : FormQuad) (q c : ℕ) (w z : ℤ × ℤ) : Prop :=
  radForm Q.2.1 w * radForm Q.1 z % q = c % q

def spectrumQ (a b : ℕ) (Q : FormQuad) (X : ℝ) (q : ℕ) (w : ℤ × ℤ) (i : ℕ × ℕ) (x y : ℝ) : ℂ :=
  ∑' n : ℤ × ℤ, amplitudeQ a b Q X w (liftResidue i + q • n) * wave (n.1 * x + n.2 * y)

def energyQ (a b : ℕ) (Q : FormQuad) (X : ℝ) (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    ‖∑' k : ℤ, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * x + (turnQ Q.2.2.2 w).2 * y))‖ ^ 2 *
      ∑ i ∈ range q ×ˢ range q, if allowedQ Q q c w (liftResidue i) then ‖spectrumQ a b Q X q w i x y‖ ^ 2 else 0

lemma allowedQ_shift {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    (q c : ℕ) (w i n : ℤ × ℤ) :
    allowedQ Q q c w (i + q • n) ↔ allowedQ Q q c w i := by
  have hmod : Nat.ModEq q (radForm Q.1 (i + q • n)) (radForm Q.1 i) := by
    apply Int.natCast_modEq_iff.mp
    rw [radForm_int hA, radForm_int hA, quadForm_expand Q.1 hA.sym, quadForm_expand Q.1 hA.sym]
    have h1 : (vec2 (i + q • n)) 0 = i.1 + (q : ℤ) * n.1 := by simp [vec2]
    have h2 : (vec2 (i + q • n)) 1 = i.2 + (q : ℤ) * n.2 := by simp [vec2]
    have h3 : (vec2 i) 0 = i.1 := rfl
    have h4 : (vec2 i) 1 = i.2 := rfl
    rw [h1, h2, h3, h4]
    refine Int.modEq_iff_dvd.mpr ⟨-(Q.1 0 0 * (2 * i.1 * n.1 + q * n.1 ^ 2) +
      2 * Q.1 0 1 * (i.1 * n.2 + n.1 * i.2 + q * n.1 * n.2) +
      Q.1 1 1 * (2 * i.2 * n.2 + q * n.2 ^ 2)), ?_⟩
    ring
  unfold allowedQ
  have hmul : radForm Q.2.1 w * radForm Q.1 (i + q • n) % q =
      radForm Q.2.1 w * radForm Q.1 i % q := hmod.mul_left _
  rw [hmul]

set_option maxHeartbeats 800000 in
theorem energyQ_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w)
    {p : ℤ → ℂ} (hp : KernelQ b Q X q w p) :
    (∑' z, ‖averageQ a b Q X q c w p z‖ ^ 2) = energyQ a b Q X q c w p := by
  have hq0 : (q : ℤ) ≠ 0 := by omega
  let e : (range q ×ˢ range q) × (ℤ × ℤ) ≃ ℤ × ℤ := {
    toFun := fun t => liftResidue t.1.1 + q • t.2
    invFun := fun z =>
      (⟨((z.1 % (q : ℤ)).toNat, (z.2 % (q : ℤ)).toNat),
        mem_product.mpr ⟨mem_range.mpr (by
          have h1 := Int.emod_nonneg z.1 hq0
          have h2 := Int.emod_lt_of_pos z.1 (by omega : 0 < (q : ℤ)); omega),
        mem_range.mpr (by
          have h1 := Int.emod_nonneg z.2 hq0
          have h2 := Int.emod_lt_of_pos z.2 (by omega : 0 < (q : ℤ)); omega)⟩⟩,
       (z.1 / (q : ℤ), z.2 / (q : ℤ)))
    left_inv := by
      rintro ⟨⟨⟨i1, i2⟩, hi⟩, ⟨n1, n2⟩⟩
      obtain ⟨hi1, hi2⟩ := mem_product.mp hi
      have h1 : ((i1 : ℤ) + (q : ℤ) * n1) % (q : ℤ) = i1 := by
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast mem_range.mp hi1)]
      have h2 : ((i2 : ℤ) + (q : ℤ) * n2) % (q : ℤ) = i2 := by
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast mem_range.mp hi2)]
      have d1 : ((i1 : ℤ) + (q : ℤ) * n1) / (q : ℤ) = n1 := by
        rw [Int.add_mul_ediv_left _ _ hq0, Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast mem_range.mp hi1), zero_add]
      have d2 : ((i2 : ℤ) + (q : ℤ) * n2) / (q : ℤ) = n2 := by
        rw [Int.add_mul_ediv_left _ _ hq0, Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast mem_range.mp hi2), zero_add]
      ext <;> simp [liftResidue, h1, h2, d1, d2]
    right_inv := by
      rintro ⟨z1, z2⟩
      have h1 : (((z1 % (q : ℤ)).toNat : ℤ)) = z1 % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z1 hq0)
      have h2 : (((z2 % (q : ℤ)).toNat : ℤ)) = z2 % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z2 hq0)
      ext <;> simp [liftResidue, h1, h2, Int.emod_add_mul_ediv]
  }
  have hsum_all := averageQ_summable ha hb hab hA hB hQ hx q c hw hp
  rw [← e.tsum_eq]
  have hsum_e : Summable fun t : ↥(range q ×ˢ range q) × (ℤ × ℤ) => ‖averageQ a b Q X q c w p (e t)‖ ^ 2 :=
    e.summable_iff.mpr hsum_all
  rw [Summable.tsum_prod' hsum_e (fun i => hsum_e.comp_injective (Prod.mk_right_injective i))]
  rw [tsum_fintype]
  have hcoe : (∑ i : ↥(range q ×ˢ range q), ∑' n : ℤ × ℤ,
      ‖averageQ a b Q X q c w p (liftResidue i.1 + q • n)‖ ^ 2) =
      ∑ i ∈ range q ×ˢ range q, ∑' n : ℤ × ℤ,
        ‖averageQ a b Q X q c w p (liftResidue i + q • n)‖ ^ 2 :=
    Finset.sum_coe_sort (range q ×ˢ range q) (fun i => ∑' n : ℤ × ℤ,
      ‖averageQ a b Q X q c w p (liftResidue i + q • n)‖ ^ 2)
  rw [show (∑ i : ↥(range q ×ˢ range q), ∑' n : ℤ × ℤ, ‖averageQ a b Q X q c w p (e (i, n))‖ ^ 2) =
      ∑ i ∈ range q ×ˢ range q, ∑' n : ℤ × ℤ, ‖averageQ a b Q X q c w p (liftResidue i + q • n)‖ ^ 2
      from hcoe]
  -- For each residue i, apply FiTorusParsevalAndGrouping with q = 1, a = 0!
  have hterm (i : ℕ × ℕ) :
      (∑' n : ℤ × ℤ, ‖averageQ a b Q X q c w p (liftResidue i + q • n)‖ ^ 2) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ‖∑' k : ℤ, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * x + (turnQ Q.2.2.2 w).2 * y))‖ ^ 2 *
          (if allowedQ Q q c w (liftResidue i) then ‖spectrumQ a b Q X q w i x y‖ ^ 2 else 0) := by
    by_cases hall : allowedQ Q q c w (liftResidue i)
    · simp only [hall, ↓reduceIte]
      let f_i : ℤ × ℤ → ℂ := fun n => amplitudeQ a b Q X w (liftResidue i + q • n)
      have hfin_i : (Function.support f_i).Finite := by
        have hsub : Function.support (amplitudeQ a b Q X w) ⊆ (discQ Q.1 X : Set (ℤ × ℤ)) :=
          amplitudeQ_support hA hw
        have hinj : Function.Injective (fun n : ℤ × ℤ => liftResidue i + q • n) := fun n1 n2 h => by
          have h1 : n1.1 = n2.1 ∨ q = 0 := by
            have := congrArg Prod.fst h; simpa [liftResidue] using this
          have h2 : n1.2 = n2.2 ∨ q = 0 := by
            have := congrArg Prod.snd h; simpa [liftResidue] using this
          exact Prod.ext (h1.resolve_right (by omega)) (h2.resolve_right (by omega))
        exact ((discQ Q.1 X).finite_toSet.preimage hinj.injOn).subset fun n hn => hsub hn
      have hparse := (Conjectures.QuadraticPrimes.FiTorusParsevalAndGrouping
        f_i p 1 0 (turnQ Q.2.2.2 w) zero_lt_one hfin_i hp.1).2
      have havg_eq (n : ℤ × ℤ) :
          averageQ a b Q X q c w p (liftResidue i + q • n) =
            ∑' k : ℤ, p k * f_i (n + k • turnQ Q.2.2.2 w) := by
        unfold averageQ
        refine tsum_congr fun k => ?_
        have hsh : shiftQ Q.2.2.2 q w k (liftResidue i + q • n) =
            liftResidue i + q • (n + k • turnQ Q.2.2.2 w) := by
          ext <;> simp [shiftQ, liftResidue] <;> ring
        have hall' : radForm Q.2.1 w * radForm Q.1 (liftResidue i + q • (n + k • turnQ Q.2.2.2 w)) % q = c % q :=
          (allowedQ_shift hA q c w (liftResidue i) _).mpr hall
        rw [hsh, maskQ, ite_eq_left hall']
      simp_rw [havg_eq]
      convert hparse using 1
      · refine tsum_congr fun n => congrArg (fun z : ℂ => ‖z‖ ^ 2) (tsum_congr fun k => ?_)
        simp [Int.ModEq, Int.emod_one]
      · refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
        simp [Finset.range_one, Int.ModEq, wave, spectrumQ, f_i]
        left
        congr 1
        refine tsum_congr fun n => ?_
        congr 2
        rw [show ((0 : ℤ), (0 : ℤ)) + n = n from Prod.ext (zero_add _) (zero_add _)]
    · simp only [hall, ↓reduceIte, mul_zero, intervalIntegral.integral_zero]
      have hzero (n : ℤ × ℤ) : ‖averageQ a b Q X q c w p (liftResidue i + q • n)‖ ^ 2 = 0 := by
        have h0 : averageQ a b Q X q c w p (liftResidue i + q • n) = 0 := by
          have hk0 (k : ℤ) : p k * maskQ Q q c w (amplitudeQ a b Q X w)
              (shiftQ Q.2.2.2 q w k (liftResidue i + q • n)) = 0 := by
            have hsh : shiftQ Q.2.2.2 q w k (liftResidue i + q • n) =
                liftResidue i + q • (n + k • turnQ Q.2.2.2 w) := by
              ext <;> simp [shiftQ, liftResidue] <;> ring
            have hnot : ¬ (radForm Q.2.1 w * radForm Q.1 (liftResidue i + q • (n + k • turnQ Q.2.2.2 w)) % q = c % q) :=
              mt (allowedQ_shift hA q c w (liftResidue i) _).mp hall
            rw [hsh, maskQ, ite_eq_right hnot, mul_zero]
          unfold averageQ
          rw [tsum_congr hk0, tsum_zero]
        rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      rw [tsum_congr hzero, tsum_zero]
  simp_rw [hterm]
  -- Pull finite sum inside the double integral (all integrands are continuous on [0, 1] × [0, 1])
  have hcont_p : Continuous fun t : ℝ × ℝ =>
      ‖∑' k : ℤ, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * t.1 + (turnQ Q.2.2.2 w).2 * t.2))‖ ^ 2 := by
    have heq : (fun t : ℝ × ℝ => ∑' k : ℤ, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * t.1 + (turnQ Q.2.2.2 w).2 * t.2))) =
        fun t => ∑ k ∈ hp.1.toFinset, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * t.1 + (turnQ Q.2.2.2 w).2 * t.2)) := by
      funext t
      exact tsum_eq_sum fun k hk => by rw [not_ne_iff.mp fun h => hk (hp.1.mem_toFinset.mpr h), zero_mul]
    have hfn : Continuous fun t : ℝ × ℝ =>
        ∑' k : ℤ, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * t.1 + (turnQ Q.2.2.2 w).2 * t.2)) := by
      rw [heq]; unfold wave; fun_prop
    exact hfn.norm.pow 2
  have hcont_s (i : ℕ × ℕ) : Continuous fun t : ℝ × ℝ =>
      if allowedQ Q q c w (liftResidue i) then ‖spectrumQ a b Q X q w i t.1 t.2‖ ^ 2 else 0 := by
    by_cases hall : allowedQ Q q c w (liftResidue i)
    · simp only [hall, ↓reduceIte]
      have hfin_i : (Function.support (fun n : ℤ × ℤ => amplitudeQ a b Q X w (liftResidue i + q • n))).Finite := by
        have hinj : Function.Injective (fun n : ℤ × ℤ => liftResidue i + q • n) := fun n1 n2 h => by
          have h1 : n1.1 = n2.1 ∨ q = 0 := by
            have := congrArg Prod.fst h; simpa [liftResidue] using this
          have h2 : n1.2 = n2.2 ∨ q = 0 := by
            have := congrArg Prod.snd h; simpa [liftResidue] using this
          exact Prod.ext (h1.resolve_right (by omega)) (h2.resolve_right (by omega))
        exact ((discQ Q.1 X).finite_toSet.preimage hinj.injOn).subset fun n hn => amplitudeQ_support hA hw hn
      have heq : (fun t : ℝ × ℝ => spectrumQ a b Q X q w i t.1 t.2) =
          fun t => ∑ n ∈ hfin_i.toFinset, amplitudeQ a b Q X w (liftResidue i + q • n) * wave (n.1 * t.1 + n.2 * t.2) := by
        funext t
        refine tsum_eq_sum fun n hn => ?_
        have h0 : amplitudeQ a b Q X w (liftResidue i + q • n) = 0 :=
          not_ne_iff.mp fun h => hn (hfin_i.mem_toFinset.mpr h)
        rw [h0, zero_mul]
      have hfn : Continuous fun t : ℝ × ℝ => spectrumQ a b Q X q w i t.1 t.2 := by
        rw [heq]; unfold wave; fun_prop
      exact hfn.norm.pow 2
    · simp only [hall, ↓reduceIte]; exact continuous_const
  have hint_sum (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ → ℝ)
      (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
      (∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x) = ∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, ih (fun i hi => hf i (mem_insert_of_mem hi))]
      simp_rw [sum_insert ha]
      have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume 0 1 := by
        have h' := IntervalIntegrable.sum s fun i hi => hf i (mem_insert_of_mem hi)
        convert h' using 1
        funext x
        exact (Finset.sum_apply x s f).symm
      exact (intervalIntegral.integral_add (hf a (mem_insert_self _ _)) hsum_int).symm
  refine (hint_sum (range q ×ˢ range q) (fun i x => ∫ y in (0 : ℝ)..1,
      ‖∑' k : ℤ, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * x + (turnQ Q.2.2.2 w).2 * y))‖ ^ 2 *
      (if allowedQ Q q c w (liftResidue i) then ‖spectrumQ a b Q X q w i x y‖ ^ 2 else 0)) ?_).trans ?_
  · intro i _
    have hcont_xy : Continuous fun x : ℝ => ∫ y in (0 : ℝ)..1,
        ‖∑' k : ℤ, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * x + (turnQ Q.2.2.2 w).2 * y))‖ ^ 2 *
        (if allowedQ Q q c w (liftResidue i) then ‖spectrumQ a b Q X q w i x y‖ ^ 2 else 0) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont_p.mul (hcont_s i)) 0 1
    exact hcont_xy.intervalIntegrable 0 1
  · unfold energyQ
    refine intervalIntegral.integral_congr fun x _ => ?_
    refine (hint_sum (range q ×ˢ range q) (fun i y =>
        ‖∑' k : ℤ, p k * wave (-(k : ℝ) * ((turnQ Q.2.2.2 w).1 * x + (turnQ Q.2.2.2 w).2 * y))‖ ^ 2 *
        (if allowedQ Q q c w (liftResidue i) then ‖spectrumQ a b Q X q w i x y‖ ^ 2 else 0)) ?_).trans ?_
    · intro i _
      exact ((hcont_p.mul (hcont_s i)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    · refine intervalIntegral.integral_congr fun y _ => by rw [mul_sum]

theorem line_cost_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ T : ℝ} (hx : 1 ≤ X) (ht : 0 < T) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : w ∈ directionsQ a b Q X θ) {p : ℤ → ℂ} (hp : KernelQ b Q X q w p) :
    ‖∑' z, coefficientQ Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z‖ ≤
      ((windowQ Q (4 * X) q c w).card : ℝ) * (Real.log X ^ 4 / T) + T * energyQ a b Q X q c w p := by
  have hw' := (directionQ_size hB hw).1
  rw [averageQ_window ha hb hab hA hB hQ hx q c hw' hp, ← energyQ_eq ha hb hab hA hB hQ hx hq c hw' hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ windowQ Q (4 * X) q c w, (Real.log X ^ 4 / T + T * ‖averageQ a b Q X q c w p z‖ ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (coefficientQ_le hB hx hw z) (norm_nonneg _)).trans ?_
      rw [← sub_le_iff_le_add, le_div_iff₀ ht]
      nlinarith only [sq_nonneg (Real.log X ^ 2 - T * ‖averageQ a b Q X q c w p z‖),
        sq_nonneg (Real.log X ^ 2), sq_nonneg (T * ‖averageQ a b Q X q c w p z‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        ((averageQ_summable ha hb hab hA hB hQ hx q c hw' hp).sum_le_tsum
          _ (fun _ _ => sq_nonneg _)) ht.le) _

def EnergySavingQ (a b : ℕ) (Q : FormQuad) (θ : ℝ) : Prop :=
  ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
    ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
      (∀ q ∈ unitModuli X θ c, ∀ w ∈ directionsQ a b Q X θ, KernelQ b Q X q w (p q w)) ∧
      ∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ a b Q X θ, energyQ a b Q X q (c q) w (p q w) ≤
        X / Real.log X ^ j

theorem bilinearQ_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : Q ∈ canonicalQuadruples a b)
    {X θ T : ℝ} (hx : 1 ≤ X) (ht : 0 < T) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (c : ℕ → ℕ) (p : ℕ → ℤ × ℤ → ℤ → ℂ)
    (hp : ∀ q ∈ unitModuli X θ c, ∀ w ∈ directionsQ a b Q X θ, KernelQ b Q X q w (p q w)) :
    ∑ q ∈ unitModuli X θ c, |bilinearQ a b Q X θ q (c q)| ≤
      12 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log (4 * X)) ^ energyExp * (Real.log X ^ 4 / T) +
      T * (∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ a b Q X θ, energyQ a b Q X q (c q) w (p q w)) := by
  obtain ⟨_, _, hA, hB, hQuad⟩ := (mem_canonicalQuadruples ha hb).mp hQ
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    (window_count_Q ha hb hA hB hx hθ hθ' c (directionsQ a b Q X θ))
    (by positivity : 0 ≤ Real.log X ^ 4 / T)) _)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq' := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, bilinearQ_eq_lines ha hb hab hQ hx,
    sum_mul, mul_sum, ← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun w hw =>
    line_cost_Q ha hb hab hA hB hQuad hx ht hq' (c q) hw (hp q hq w hw))

private lemma second_estimate_alg (K j : ℕ) (C0 X L : ℝ) (hL : 0 < L) :
    C0 * X * (2 * L) ^ K * (L ^ 4 / L ^ (K + 4 + (j + 1))) +
      L ^ (K + 4 + (j + 1)) * (X / L ^ (K + 4 + (j + 1) + (j + 1))) =
      (C0 * (2 : ℝ) ^ K + 1) * (X / L ^ (j + 1)) := by
  rw [mul_pow, pow_add L (K + 4 + (j + 1)), pow_add L (K + 4), pow_add L K]
  set P2 : ℝ := (2 : ℝ) ^ K
  set L1 : ℝ := L ^ K
  set L4 : ℝ := L ^ 4
  set Lj : ℝ := L ^ (j + 1)
  have hL1 : L1 ≠ 0 := by positivity
  have hL4 : L4 ≠ 0 := by positivity
  have hLj : Lj ≠ 0 := by positivity
  field_simp

theorem second_estimate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (h : ∀ Q ∈ canonicalQuadruples a b, EnergySavingQ a b Q θ) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |secondSum a b X θ q (c q)| ≤ X / Real.log X ^ j := by
  intro j
  let C0 : ℝ := 12 * ((56 * (a * b) ^ 3 : ℝ) ^ 2)
  let Nq : ℕ := (canonicalQuadruples a b).card
  let m : ℕ := energyExp + 4 + (j + 1)
  have hall : ∀ᶠ X : ℝ in atTop, ∀ Q ∈ canonicalQuadruples a b, ∀ c : ℕ → ℕ,
      ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
        (∀ q ∈ unitModuli X θ c, ∀ w ∈ directionsQ a b Q X θ, KernelQ b Q X q w (p q w)) ∧
        ∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ a b Q X θ, energyQ a b Q X q (c q) w (p q w) ≤
          X / Real.log X ^ (m + (j + 1)) := by
    rw [Filter.eventually_all_finset]
    intro Q hQ
    exact h Q hQ (m + (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large (1 + Real.log 4),
    log_large ((Nq : ℝ) * (C0 * (2 : ℝ) ^ energyExp + 1)), hall] with X hx hl hl' he
  intro c
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  have hu : 1 + Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hx'.ne']; linarith
  have hu' : 0 ≤ 1 + Real.log (4 * X) := by linarith [Real.log_nonneg (show 1 ≤ 4 * X by linarith)]
  calc
    ∑ q ∈ unitModuli X θ c, |secondSum a b X θ q (c q)|
      ≤ ∑ q ∈ unitModuli X θ c, ∑ Q ∈ canonicalQuadruples a b, |bilinearQ a b Q X θ q (c q)| := by
        refine sum_le_sum fun q _ => ?_
        rw [secondSum_eq_bilinear ha hb hab hx.le]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Q hQ => ?_)
        obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
        have h1 : (1 : ℝ) ≤ ((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ) :=
          one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (autForm_card_pos hA))
            (Nat.one_le_cast.mpr (autForm_card_pos hB))
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ)))]
        exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ h1 (by positivity))
    _ = ∑ Q ∈ canonicalQuadruples a b, ∑ q ∈ unitModuli X θ c, |bilinearQ a b Q X θ q (c q)| := sum_comm
    _ ≤ ∑ _Q ∈ canonicalQuadruples a b, (C0 * (2 : ℝ) ^ energyExp + 1) * (X / Real.log X ^ (j + 1)) := by
        refine sum_le_sum fun Q hQ => ?_
        obtain ⟨p, hp, hE⟩ := he Q hQ c
        refine (bilinearQ_bound ha hb hab hQ hx.le (by positivity : 0 < Real.log X ^ m) hθ hθ' c p hp).trans ?_
        have hstep1 : C0 * X * (1 + Real.log (4 * X)) ^ energyExp * (Real.log X ^ 4 / Real.log X ^ m) +
            Real.log X ^ m * (∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ a b Q X θ, energyQ a b Q X q (c q) w (p q w)) ≤
            C0 * X * (2 * Real.log X) ^ energyExp * (Real.log X ^ 4 / Real.log X ^ m) +
            Real.log X ^ m * (X / Real.log X ^ (m + (j + 1))) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' hu energyExp) (by positivity)
          · exact mul_le_mul_of_nonneg_left hE (by positivity)
        exact hstep1.trans_eq (second_estimate_alg energyExp j C0 X (Real.log X) hlog)
    _ = (Nq : ℝ) * (C0 * (2 : ℝ) ^ energyExp + 1) * (X / Real.log X ^ (j + 1)) := by
        rw [sum_const, nsmul_eq_mul]
        exact (mul_assoc (Nq : ℝ) (C0 * (2 : ℝ) ^ energyExp + 1) (X / Real.log X ^ (j + 1))).symm
    _ ≤ Real.log X * (X / Real.log X ^ (j + 1)) :=
        mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
