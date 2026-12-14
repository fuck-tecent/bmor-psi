import Mathlib

/- The slope stratification below adapts the dyadic energy argument in
Conjectures.Goldbach.Solymosi2009SumProductFourThirds (Goldbach Proofs contributors,
commit da96231a), under Apache License 2.0 (see LICENSE).
The chosen level and its multiplicities are exposed for further use.
The exponent calculation follows Section 4 of Rudnev and Stevens. -/

namespace RudnevStevens.Slopes

noncomputable section

open Finset

def products (A : Finset ℝ) : Finset ℝ := by
  classical
  exact (A.product A).image (fun p => p.1 * p.2)

def ratios (A : Finset ℝ) : Finset ℝ := by
  classical
  exact (A.product A).image (fun p => p.2 / p.1)

def multiplicity (A : Finset ℝ) (lam : ℝ) : ℕ := by
  classical
  exact ((A.product A).filter (fun p => p.2 / p.1 = lam)).card

def layer (A : Finset ℝ) (j : ℕ) : Finset ℝ := by
  classical
  exact (ratios A).filter (fun lam => 2 ^ j ≤ multiplicity A lam ∧
    multiplicity A lam < 2 ^ (j + 1))

/-- A populated dyadic level carrying a logarithmic fraction of the slope energy. -/
theorem exists_dyadic_layer (A : Finset ℝ) (hA : 2 ≤ A.card)
    (hpos : ∀ x ∈ A, (0 : ℝ) < x) :
    ∃ j ≤ Nat.log 2 A.card, (layer A j).Nonempty ∧
      (∑ lam ∈ ratios A, (multiplicity A lam : ℝ)^2) ≤
        16 * Real.log A.card * ((layer A j).card : ℝ) * ((2 ^ j : ℕ) : ℝ)^2 ∧
      (A.card : ℝ)^4 ≤ 16 * Real.log A.card * ((products A).card : ℝ) *
        ((layer A j).card : ℝ) * ((2 ^ j : ℕ) : ℝ)^2 := by
  classical
  set n : ℕ := A.card
  set P : Finset ℝ := (A.product A).image (fun p : ℝ × ℝ => p.1 * p.2)
  set Q : Finset ℝ := (A.product A).image (fun p : ℝ × ℝ => p.2 / p.1)
  let r : ℝ → ℕ := fun lam => ((A.product A).filter (fun p => p.2 / p.1 = lam)).card
  let d : ℝ → ℕ := fun m => ((A.product A).filter (fun p => p.1 * p.2 = m)).card
  have hn_pos : 0 < n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA
  have hn_posR : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_half : 1 / 2 ≤ Real.log 2 := by
    have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact ((Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mpr hexp_half).le
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
    linarith
  have hsum_d : ∑ m ∈ P, d m = n * n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := A.product A) (t := P)
      (f := fun p : ℝ × ℝ => p.1 * p.2) (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [Finset.product_eq_sprod, Finset.card_product] at h1
    exact h1.symm
  let E_mul := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun pq => pq.1.1 * pq.1.2 = pq.2.1 * pq.2.2)
  let E_div := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun pq => pq.1.2 / pq.1.1 = pq.2.2 / pq.2.1)
  have hEmul_sum : E_mul.card = ∑ m ∈ P, (d m) ^ 2 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := E_mul) (t := P)
      (f := fun pq => pq.1.1 * pq.1.2) fun pq hpq => by
        simp only [E_mul, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq
        exact Finset.mem_image_of_mem _ (Finset.mem_product.mpr hpq.1.1)
    rw [h1]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hfib : E_mul.filter (fun pq => pq.1.1 * pq.1.2 = m) =
        ((A ×ˢ A).filter (fun p => p.1 * p.2 = m)) ×ˢ ((A ×ˢ A).filter (fun q => q.1 * q.2 = m)) := by
      ext ⟨p, q⟩
      simp only [E_mul, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hq⟩, heq⟩, hpm⟩
        exact ⟨⟨hp, hpm⟩, ⟨hq, heq.symm.trans hpm⟩⟩
      · rintro ⟨⟨hp, hpm⟩, ⟨hq, hqm⟩⟩
        exact ⟨⟨⟨hp, hq⟩, hpm.trans hqm.symm⟩, hpm⟩
    rw [hfib, Finset.card_product, sq]
    simp only [d, Finset.product_eq_sprod]
  have hEdiv_sum : E_div.card = ∑ lam ∈ Q, (r lam) ^ 2 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := E_div) (t := Q)
      (f := fun pq => pq.1.2 / pq.1.1) fun pq hpq => by
        simp only [E_div, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq
        exact Finset.mem_image_of_mem _ (Finset.mem_product.mpr hpq.1.1)
    rw [h1]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    have hfib : E_div.filter (fun pq => pq.1.2 / pq.1.1 = lam) =
        ((A ×ˢ A).filter (fun p => p.2 / p.1 = lam)) ×ˢ ((A ×ˢ A).filter (fun q => q.2 / q.1 = lam)) := by
      ext ⟨p, q⟩
      simp only [E_div, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hq⟩, heq⟩, hpl⟩
        exact ⟨⟨hp, hpl⟩, ⟨hq, heq.symm.trans hpl⟩⟩
      · rintro ⟨⟨hp, hpl⟩, ⟨hq, hql⟩⟩
        exact ⟨⟨⟨hp, hq⟩, hpl.trans hql.symm⟩, hpl⟩
    rw [hfib, Finset.card_product, sq]
    simp only [r, Finset.product_eq_sprod]
  have hEmul_eq_Ediv : E_mul.card = E_div.card := by
    refine Finset.card_bij (fun x _ => ((x.2.1, x.1.2), (x.1.1, x.2.2))) ?_ ?_ ?_
    · intro ⟨⟨a, b⟩, ⟨c, d'⟩⟩ hx
      simp only [E_mul, Finset.mem_filter, Finset.mem_product] at hx
      rcases hx with ⟨⟨⟨ha, hb⟩, ⟨hc, hd'⟩⟩, heq⟩
      simp only [E_div, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hc, hb⟩, ⟨ha, hd'⟩⟩, ?_⟩
      have ha0 : a ≠ 0 := (hpos a ha).ne'
      have hc0 : c ≠ 0 := (hpos c hc).ne'
      rw [div_eq_div_iff hc0 ha0]
      linarith
    · intro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro ⟨⟨c, b⟩, ⟨a, d'⟩⟩ hy
      simp only [E_div, Finset.mem_filter, Finset.mem_product] at hy
      rcases hy with ⟨⟨⟨hc, hb⟩, ⟨ha, hd'⟩⟩, heq⟩
      refine ⟨((a, b), (c, d')), ?_, rfl⟩
      simp only [E_mul, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd'⟩⟩, ?_⟩
      have ha0 : a ≠ 0 := (hpos a ha).ne'
      have hc0 : c ≠ 0 := (hpos c hc).ne'
      rw [div_eq_div_iff hc0 ha0] at heq
      linarith
  have hCS : (n : ℝ) ^ 4 ≤ (P.card : ℝ) * ∑ lam ∈ Q, (r lam : ℝ) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := P) (f := fun m => (d m : ℝ))
    have hsum_dR : ∑ m ∈ P, (d m : ℝ) = (n : ℝ) ^ 2 := by
      have : (∑ m ∈ P, d m : ℝ) = ((n * n : ℕ) : ℝ) := by exact_mod_cast hsum_d
      simpa [Nat.cast_sum, sq] using this
    have hsq_eq : ∑ m ∈ P, (d m : ℝ) ^ 2 = ∑ lam ∈ Q, (r lam : ℝ) ^ 2 := by
      have he : ∑ m ∈ P, (d m) ^ 2 = ∑ lam ∈ Q, (r lam) ^ 2 := by
        rw [← hEmul_sum, hEmul_eq_Ediv, hEdiv_sum]
      exact_mod_cast he
    rw [hsum_dR, hsq_eq] at hcs
    linarith [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
  have hr_bounds : ∀ lam ∈ Q, 1 ≤ r lam ∧ r lam ≤ n := by
    intro lam hlam
    rcases Finset.mem_image.mp hlam with ⟨p0, hp0, rfl⟩
    constructor
    · exact Finset.card_pos.mpr ⟨p0, Finset.mem_filter.mpr ⟨hp0, rfl⟩⟩
    · refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) ?_
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
        exact hp.1.1
      · intro p hp q hq hfst
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp hq
        have hp1 : p.1 ≠ 0 := (hpos p.1 hp.1.1).ne'
        have hq1 : q.1 ≠ 0 := (hpos q.1 hq.1.1).ne'
        have hp2 : p.2 = (p0.2 / p0.1) * p.1 := (div_eq_iff hp1).mp hp.2
        have hq2 : q.2 = (p0.2 / p0.1) * q.1 := (div_eq_iff hq1).mp hq.2
        exact Prod.ext hfst (by rw [hp2, hq2, hfst])
  set K : ℕ := Nat.log 2 n + 1
  have hK_pos : 0 < K := by omega
  let Qj : ℕ → Finset ℝ := fun j => Q.filter (fun lam => 2 ^ j ≤ r lam ∧ r lam < 2 ^ (j + 1))
  have hQ_cover : ∀ lam ∈ Q, ∃ j ∈ Finset.range K, lam ∈ Qj j := by
    intro lam hlam
    obtain ⟨hr1, hrn⟩ := hr_bounds lam hlam
    refine ⟨Nat.log 2 (r lam), Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.log_monotone hrn)
    · simp only [Qj, Finset.mem_filter]
      refine ⟨hlam, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hQ_sum_le : ∑ lam ∈ Q, (r lam : ℝ) ^ 2 ≤ ∑ j ∈ Finset.range K, ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 := by
    have hdisj : ∀ lam ∈ Q, (r lam : ℝ) ^ 2 ≤ ∑ j ∈ Finset.range K, if lam ∈ Qj j then (r lam : ℝ) ^ 2 else 0 := by
      intro lam hlam
      obtain ⟨j0, hj0, hmem⟩ := hQ_cover lam hlam
      calc
        (r lam : ℝ) ^ 2 = if lam ∈ Qj j0 then (r lam : ℝ) ^ 2 else 0 := by simp [hmem]
        _ ≤ ∑ j ∈ Finset.range K, if lam ∈ Qj j then (r lam : ℝ) ^ 2 else 0 :=
          Finset.single_le_sum (f := fun j => if lam ∈ Qj j then (r lam : ℝ) ^ 2 else 0)
            (fun j _ => by split_ifs <;> positivity) hj0
    calc
      ∑ lam ∈ Q, (r lam : ℝ) ^ 2 ≤ ∑ lam ∈ Q, ∑ j ∈ Finset.range K, if lam ∈ Qj j then (r lam : ℝ) ^ 2 else 0 :=
        Finset.sum_le_sum hdisj
      _ = ∑ j ∈ Finset.range K, ∑ lam ∈ Q, if lam ∈ Qj j then (r lam : ℝ) ^ 2 else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range K, ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext lam
        simp [Qj]
  have hpig : ∃ j ∈ Finset.range K, ∑ lam ∈ Q, (r lam : ℝ) ^ 2 ≤ (K : ℝ) * ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK_pos⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hcon
    have hsumL : ∑ j ∈ Finset.range K, (K : ℝ) * ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 =
        (K : ℝ) * ∑ j ∈ Finset.range K, ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hsumR : ∑ _j ∈ Finset.range K, ∑ lam ∈ Q, (r lam : ℝ) ^ 2 =
        (K : ℝ) * ∑ lam ∈ Q, (r lam : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsumL, hsumR] at hlt
    have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hlt2 := lt_of_lt_of_le (lt_of_mul_lt_mul_left hlt hK_posR.le) hQ_sum_le
    exact lt_irrefl _ hlt2
  obtain ⟨j, _hjK, hj_dom⟩ := hpig
  set M : ℕ := (Qj j).card
  set D : ℕ := 2 ^ j
  have hK_bound : (K : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
    have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at this
    have h1 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have := Real.log_le_log (by norm_num) hn_ge2
      linarith
    have hKeq : (K : ℝ) = (Nat.log 2 n : ℝ) + 1 := by simp [K]
    linarith
  have hQj_sum : ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 ≤ (M : ℝ) * (4 * (D : ℝ) ^ 2) := by
    have hterm : ∀ lam ∈ Qj j, (r lam : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
      intro lam hlam
      rw [Finset.mem_filter] at hlam
      have hlt : r lam < 2 ^ (j + 1) := hlam.2.2
      have hle : (r lam : ℝ) ≤ 2 * (D : ℝ) := by
        have h1 : r lam ≤ 2 * D := by dsimp [D]; rw [pow_succ'] at hlt; omega
        exact_mod_cast h1
      have hnn : 0 ≤ (r lam : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 ≤ ∑ _lam ∈ Qj j, 4 * (D : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = (M : ℝ) * (4 * (D : ℝ) ^ 2) := by simp [M, nsmul_eq_mul]
  have hQ_le : ∑ lam ∈ Q, (r lam : ℝ) ^ 2 ≤ 16 * Real.log (n : ℝ) * (M : ℝ) * (D : ℝ) ^ 2 := by
    calc
      ∑ lam ∈ Q, (r lam : ℝ) ^ 2 ≤ (K : ℝ) * ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 := hj_dom
      _ ≤ (4 * Real.log (n : ℝ)) * ((M : ℝ) * (4 * (D : ℝ) ^ 2)) :=
        mul_le_mul hK_bound hQj_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 16 * Real.log (n : ℝ) * (M : ℝ) * (D : ℝ) ^ 2 := by ring
  have hn4_bound : (n : ℝ) ^ 4 ≤ 16 * Real.log (n : ℝ) * (P.card : ℝ) * (M : ℝ) * (D : ℝ) ^ 2 := by
    calc
      (n : ℝ) ^ 4 ≤ (P.card : ℝ) * ∑ lam ∈ Q, (r lam : ℝ) ^ 2 := hCS
      _ ≤ (P.card : ℝ) * (16 * Real.log (n : ℝ) * (M : ℝ) * (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg _)
      _ = 16 * Real.log (n : ℝ) * (P.card : ℝ) * (M : ℝ) * (D : ℝ) ^ 2 := by ring
  have hM_pos : 1 ≤ M := by
    by_contra hM0
    have hM0' : M = 0 := by omega
    rw [hM0'] at hn4_bound
    norm_num at hn4_bound
    linarith [pow_pos hn_posR 4]
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp _hjK),
    Finset.card_pos.mp hM_pos, hQ_le, hn4_bound⟩

def sums (A : Finset ℝ) : Finset ℝ := by
  classical
  exact (A.product A).image (fun p => p.1 + p.2)

/-- A column through the rich slopes contains at least the average number of points.
The same dilation embeds the column's sumset in the original sumset. -/
theorem exists_vertical_column (A good : Finset ℝ) (tau : ℕ)
    (hA : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a)
    (hrich : ∀ lam ∈ good, tau ≤ multiplicity A lam) :
    ∃ a ∈ A, ∃ B : Finset ℝ, B ⊆ good ∧
      (∀ lam ∈ B, lam * a ∈ A) ∧ tau * good.card ≤ A.card * B.card ∧
      (sums B).card ≤ (sums A).card := by
  classical
  let grid := (A.product A).filter (fun p => p.2 / p.1 ∈ good)
  let column := fun a : ℝ => good.filter (fun lam => lam * a ∈ A)
  have lower : tau * good.card ≤ grid.card := by
    calc
      tau * good.card = ∑ _lam ∈ good, tau := by simp [Nat.mul_comm]
      _ ≤ ∑ lam ∈ good, multiplicity A lam := Finset.sum_le_sum hrich
      _ = grid.card := Finset.sum_card_fiberwise_eq_card_filter (A.product A) good
        (fun p => p.2 / p.1)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A (fun x => (column x).card) hA
  have fiber_bound (x : ℝ) (hx : x ∈ A) :
      (grid.filter (fun p => p.1 = x)).card ≤ (column x).card := by
    have hx0 := (hpos x hx).ne'
    apply Finset.card_le_card_of_injOn (fun p : ℝ × ℝ => p.2 / x)
    · rintro ⟨y, z⟩ hp
      change (y, z) ∈ grid.filter _ at hp
      obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hp
      change y = x at heq
      subst y
      obtain ⟨hpair, hratio⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨hratio, by
        simpa [div_mul_cancel₀ z hx0] using (Finset.mem_product.mp hpair).2⟩
    · rintro ⟨y, z⟩ h₁ ⟨y', z'⟩ h₂ heq
      have h₁' := (Finset.mem_filter.mp h₁).2
      have h₂' := (Finset.mem_filter.mp h₂).2
      apply Prod.ext
      · exact h₁'.trans h₂'.symm
      · exact (div_left_inj₀ hx0).mp heq
  have decomp := Finset.card_eq_sum_card_fiberwise (s := grid) (t := A) (f := Prod.fst)
    (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
  refine ⟨a, ha, column a, Finset.filter_subset _ _, fun lam hlam => (Finset.mem_filter.mp hlam).2, ?_, ?_⟩
  · calc
      tau * good.card ≤ grid.card := lower
      _ = _ := decomp
      _ ≤ ∑ _x ∈ A, (column a).card :=
        Finset.sum_le_sum (fun x hx => (fiber_bound x hx).trans (hmax x hx))
      _ = A.card * (column a).card := by simp
  · apply Finset.card_le_card_of_injOn (fun x : ℝ => x * a)
    · intro x hx
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      apply Finset.mem_image.mpr
      exact ⟨(u*a, v*a), Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).2,
        (Finset.mem_filter.mp hv).2⟩, (add_mul u v a).symm⟩
    · intro x _ y _ heq
      exact mul_right_cancel₀ (hpos a ha).ne' heq

/-- The products of the x-coordinates on a slope give distinct ratio representations
of that slope in the product set. -/
theorem product_fiber_le_ratio_multiplicity (A : Finset ℝ) (lam : ℝ)
    (hpos : ∀ a ∈ A, 0 < a) :
    let X := A.filter (fun a => lam*a ∈ A)
    let AX := (A.product X).image (fun p => p.1 * p.2)
    AX.card ≤ multiplicity (products A) lam := by
  classical
  intro X AX
  apply Finset.card_le_card_of_injOn (fun x : ℝ => (x, lam*x))
  · rintro x hx
    obtain ⟨⟨a, y⟩, hpair, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hy⟩ := Finset.mem_product.mp hpair
    obtain ⟨hyA, hly⟩ := Finset.mem_filter.mp hy
    have hx0 := (mul_pos (hpos a ha) (hpos y hyA)).ne'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨(a,y), Finset.mem_product.mpr ⟨ha,hyA⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(a,lam*y), Finset.mem_product.mpr ⟨ha,hly⟩, by dsimp; ring⟩
    · exact (div_eq_iff hx0).mpr rfl
  · intro x _ y _ heq
    exact congrArg Prod.fst heq

/-- The logarithmic elimination for Section 4, with a distinct loss per estimate. -/
theorem section_four_logs {a u v t s d b l eE eP eB e4 : ℝ}
    (hE : 4*a ≤ v+s+2*d+l+eE)
    (hP : 18*a ≤ t+s/2+4*v+8*u+7*l+eP)
    (hT : t ≤ v)
    (hB : d+s ≤ a+b+eB)
    (h4 : 41*b+33*t ≤ 19*u+44*v+23*l+e4) :
    1558*a ≤ 694*u+473*v+661*l+41*eE+82*eP+82*eB+2*e4 := by
  linarith only [hE, hP, hT, hB, h4]

/-- The two power estimates and the two fiber counts imply the final product inequality.
Here the popular-slope estimate is squared to avoid a square root. -/
theorem section_four_product {loss : ℕ} {n U V t s d b L CE CP CB C4 : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (ht : 0 < t)
    (hs : 0 < s) (hd : 0 < d) (hb : 0 < b) (hL : 0 < L)
    (hCE : 0 < CE) (hCP : 0 < CP) (hCB : 0 < CB) (hC4 : 0 < C4)
    (hE : n^4 ≤ CE*V*s*d^2*L)
    (hP : n^36 ≤ CP*t^2*s*V^8*U^16*L^14)
    (hT : t ≤ V)
    (hB : d*s ≤ CB*n*b)
    (h4 : b^41*t^33 ≤ C4*U^19*V^44*L^loss) :
    n^1558 ≤ CE^41*CP^41*CB^82*C4^2*U^694*V^473*L^(615+2*loss) := by
  have he := Real.log_le_log (by positivity) hE
  have hp := Real.log_le_log (by positivity) hP
  have htV := Real.log_le_log ht hT
  have hcol := Real.log_le_log (by positivity) hB
  have hrep := Real.log_le_log (by positivity) h4
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp [Real.log_mul, Real.log_pow, hn.ne', hU.ne', hV.ne', ht.ne', hs.ne',
    hd.ne', hb.ne', hL.ne', hCE.ne', hCP.ne', hCB.ne', hC4.ne'] at he hp hcol hrep ⊢
  linarith only [he, hp, htV, hcol, hrep]

/-- The product-set size at a single slope, before applying the incidence estimate. -/
def slopeProducts (A : Finset ℝ) (lam : ℝ) : Finset ℝ := by
  classical
  exact (A.product (A.filter (fun a => lam*a ∈ A))).image (fun p => p.1*p.2)

/-- Section 4 for a fixed positive set. The two hypotheses isolate the popular
slope estimate of Proposition 1 and the representation estimate of Theorem 4.
Constants are displayed so that a uniform estimate can be used at every size. -/
theorem product_of_popular_slopes_and_representation
    (A : Finset ℝ) (hA : 2 ≤ A.card) (hpos : ∀ a ∈ A, 0 < a)
    {loss : ℕ} {CP C4 : ℝ} (hCP : 0 < CP) (hC4 : 0 < C4)
    (popular : ∀ j ≤ Nat.log 2 A.card, (layer A j).Nonempty →
      (∑ lam ∈ ratios A, (multiplicity A lam : ℝ)^2) ≤
        16 * Real.log A.card * ((layer A j).card : ℝ) * ((2 ^ j : ℕ) : ℝ)^2 →
      ∃ G : Finset ℝ, G ⊆ layer A j ∧ (layer A j).card ≤ 64 * G.card ∧
        ∃ T : ℝ, 1 ≤ T ∧ (∀ lam ∈ G, T ≤ ((slopeProducts A lam).card : ℝ)) ∧
          (A.card : ℝ)^36 ≤ CP*T^2*((layer A j).card : ℝ)*
            ((products A).card : ℝ)^8*((sums A).card : ℝ)^16*
            (max 1 (Real.log A.card))^14)
    (representation : ∀ (B : Finset ℝ) (T : ℝ), B.Nonempty →
      (∀ b ∈ B, 0 < b) → B.card ≤ (products A).card → 1 ≤ T →
      (∀ b ∈ B, T ≤ (multiplicity (products A) b : ℝ)) →
      (B.card : ℝ)^41*T^33 ≤ C4*((sums B).card : ℝ)^19*
        ((products A).card : ℝ)^44*(max 1 (Real.log B.card))^loss) :
    (A.card : ℝ)^1558 ≤ (16:ℝ)^41*CP^41*(64:ℝ)^82*C4^2*
      ((sums A).card : ℝ)^694*((products A).card : ℝ)^473*(max 1 (Real.log A.card))^(615+2*loss) := by
  classical
  obtain ⟨j, hj, hne, henergy, hdensity⟩ := exists_dyadic_layer A hA hpos
  obtain ⟨G, hG, hGcard, T, hT, hrepG, hpower⟩ := popular j hj hne henergy
  have hGne : G.Nonempty := by
    have := hne.card_pos
    apply Finset.card_pos.mp
    omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hrich : ∀ lam ∈ G, 2 ^ j ≤ multiplicity A lam := by
    intro lam hlam
    exact (Finset.mem_filter.mp (hG hlam)).2.1
  obtain ⟨a, ha, B, hBG, hBA, hcol, hsum⟩ := exists_vertical_column A G (2^j) hAne hpos hrich
  have ha0 := (hpos a ha).ne'
  have hBn : 0 < B.card := by
    have hl : 0 < 2 ^ j * G.card := Nat.mul_pos (by positivity) hGne.card_pos
    have hh := lt_of_lt_of_le hl hcol
    by_contra hb
    have hbz : B.card = 0 := by omega
    simp [hbz] at hh
  have hBpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    have hh := hpos _ (hBA b hb)
    exact pos_of_mul_pos_left hh (hpos a ha).le
  have hcardBA : B.card ≤ A.card :=
    Finset.card_le_card_of_injOn (fun x => x*a) hBA (fun _ _ _ _ h => mul_right_cancel₀ ha0 h)
  have hcardAP : A.card ≤ (products A).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℝ => x*a)
    · intro x hx
      exact Finset.mem_image.mpr ⟨(x,a), Finset.mem_product.mpr ⟨hx,ha⟩, rfl⟩
    · intro x _ y _ h
      exact mul_right_cancel₀ ha0 h
  have hBrep : ∀ b ∈ B, T ≤ (multiplicity (products A) b : ℝ) := by
    intro b hb
    exact (hrepG b (hBG hb)).trans (Nat.cast_le.mpr (product_fiber_le_ratio_multiplicity A b hpos))
  have hfour := representation B T (Finset.card_pos.mp hBn) hBpos (hcardBA.trans hcardAP) hT hBrep
  have hleV : T ≤ ((products A).card : ℝ) := by
    obtain ⟨lam, hlam⟩ := hGne
    apply (hrepG lam hlam).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro z hz
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,(Finset.mem_filter.mp hy).1⟩,rfl⟩
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
  have hU : 0 < ((sums A).card : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    exact ⟨a+a, Finset.mem_image.mpr ⟨(a,a), Finset.mem_product.mpr ⟨ha,ha⟩,rfl⟩⟩
  have hV : 0 < ((products A).card : ℝ) := by exact_mod_cast hAne.card_pos.trans_le hcardAP
  have hs : 0 < ((layer A j).card : ℝ) := by exact_mod_cast hne.card_pos
  have hbR : 0 < (B.card : ℝ) := by exact_mod_cast hBn
  have hd : 0 < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hL : 0 < max 1 (Real.log A.card) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hcol64 : (2^j : ℕ) * (layer A j).card ≤ 64 * A.card * B.card := by
    calc
      _ ≤ 2^j * (64 * G.card) := Nat.mul_le_mul_left _ hGcard
      _ = 64 * (2^j * G.card) := by ring
      _ ≤ 64 * (A.card * B.card) := Nat.mul_le_mul_left _ hcol
      _ = _ := by ring
  apply section_four_product hn hU hV (lt_of_lt_of_le zero_lt_one hT) hs hd hbR hL
    (by norm_num : (0:ℝ)<16) hCP (by norm_num : (0:ℝ)<64) hC4 _ hpower hleV _ _
  · calc
      _ ≤ _ := hdensity
      _ = 16 * ((products A).card : ℝ) * ((layer A j).card : ℝ) *
          (((2^j : ℕ) : ℝ)^2) * Real.log A.card := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · exact_mod_cast hcol64
  · apply hfour.trans
    have hlog : Real.log (B.card : ℝ) ≤ Real.log (A.card : ℝ) :=
      Real.log_le_log hbR (Nat.cast_le.mpr hcardBA)
    gcongr

end
end RudnevStevens.Slopes
