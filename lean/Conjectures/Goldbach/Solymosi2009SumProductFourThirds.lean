import Mathlib

theorem Conjectures.Goldbach.Solymosi2009SumProductFourThirds : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ A : Finset ℝ, 2 ≤ A.card → (∀ x ∈ A, (0 : ℝ) < x) →
    c * ((A.card : ℝ) ^ ((4 : ℝ) / 3)) / ((Real.log (A.card : ℝ)) ^ ((1 : ℝ) / 3)) ≤
      max
        (((A.product A).image (fun p : ℝ × ℝ => p.1 + p.2)).card : ℝ)
        (((A.product A).image (fun p : ℝ × ℝ => p.1 * p.2)).card : ℝ)) := by
  refine ⟨(1 / 4 : ℝ), by norm_num, ?_⟩
  intro A hA hpos
  classical
  set n : ℕ := A.card
  set S : Finset ℝ := (A.product A).image (fun p : ℝ × ℝ => p.1 + p.2)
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
  have hn4_bound : (n : ℝ) ^ 4 ≤ 16 * Real.log (n : ℝ) * (P.card : ℝ) * (M : ℝ) * (D : ℝ) ^ 2 := by
    have hQ_le : ∑ lam ∈ Q, (r lam : ℝ) ^ 2 ≤ 16 * Real.log (n : ℝ) * (M : ℝ) * (D : ℝ) ^ 2 := by
      calc
        ∑ lam ∈ Q, (r lam : ℝ) ^ 2 ≤ (K : ℝ) * ∑ lam ∈ Qj j, (r lam : ℝ) ^ 2 := hj_dom
        _ ≤ (4 * Real.log (n : ℝ)) * ((M : ℝ) * (4 * (D : ℝ) ^ 2)) :=
          mul_le_mul hK_bound hQj_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 16 * Real.log (n : ℝ) * (M : ℝ) * (D : ℝ) ^ 2 := by ring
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
  have hn_le_S : n ≤ S.card := by
    have hAne : A.Nonempty := Finset.card_pos.mp hn_pos
    obtain ⟨a0, ha0⟩ := hAne
    refine Finset.card_le_card_of_injOn (fun a => a + a0)
      (fun a ha => Finset.mem_image.mpr ⟨(a, a0), Finset.mem_product.mpr ⟨ha, ha0⟩, rfl⟩) ?_
    intro a₁ _ a₂ _ h12
    linarith
  have hMD2 : (M : ℝ) * (D : ℝ) ^ 2 ≤ 2 * (S.card : ℝ) ^ 2 := by
    by_cases hM1 : M = 1
    · have hAne_Q : (Qj j).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨lam, hlam⟩ := hAne_Q
      have hlam_f := Finset.mem_filter.mp hlam
      have hDr : D ≤ r lam := hlam_f.2.1
      have hrn : r lam ≤ n := (hr_bounds lam hlam_f.1).2
      have hDS : (D : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hDr.trans (hrn.trans hn_le_S)
      rw [hM1]
      norm_num
      nlinarith [show (0 : ℝ) ≤ (D : ℝ) by positivity]
    · have hM2 : 2 ≤ M := by omega
      let e : Fin M ↪o ℝ := (Qj j).orderEmbOfFin rfl
      let F : Fin M → Finset (ℝ × ℝ) := fun i => (A.product A).filter (fun p => p.2 / p.1 = e i)
      have hF_card : ∀ i : Fin M, D ≤ (F i).card := by
        intro i
        have hmem := (Qj j).orderEmbOfFin_mem rfl i
        have hf := (Finset.mem_filter.mp hmem).2.1
        simpa [F, r, D] using hf
      let Dom : Finset (Σ _ : Fin (M - 1), (ℝ × ℝ) × (ℝ × ℝ)) :=
        Finset.univ.sigma fun i => (F ⟨i.1, by omega⟩) ×ˢ (F ⟨i.1 + 1, by omega⟩)
      let φ : (Σ _ : Fin (M - 1), (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ :=
        fun ⟨_, pq⟩ => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
      have hDom_card : (M - 1) * D ^ 2 ≤ Dom.card := by
        rw [Finset.card_sigma]
        have hsum : ∀ i ∈ (Finset.univ : Finset (Fin (M - 1))),
            D ^ 2 ≤ ((F ⟨i.1, by omega⟩) ×ˢ (F ⟨i.1 + 1, by omega⟩)).card := by
          intro i _
          rw [Finset.card_product, sq]
          exact Nat.mul_le_mul (hF_card ⟨i.1, by omega⟩) (hF_card ⟨i.1 + 1, by omega⟩)
        calc
          (M - 1) * D ^ 2 = ∑ _i ∈ (Finset.univ : Finset (Fin (M - 1))), D ^ 2 := by
            simp [Finset.sum_const]
          _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))),
              ((F ⟨i.1, by omega⟩) ×ˢ (F ⟨i.1 + 1, by omega⟩)).card := Finset.sum_le_sum hsum
      have hDom_maps : ∀ x ∈ Dom, φ x ∈ S ×ˢ S := by
        intro ⟨i, ⟨p, q⟩⟩ hx
        simp only [Dom, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, F,
          Finset.mem_filter, Finset.product_eq_sprod] at hx
        rcases hx with ⟨⟨⟨hp1, hp2⟩, _⟩, ⟨⟨hq1, hq2⟩, _⟩⟩
        rw [Finset.mem_product]
        exact ⟨Finset.mem_image.mpr ⟨(p.1, q.1), Finset.mem_product.mpr ⟨hp1, hq1⟩, rfl⟩,
          Finset.mem_image.mpr ⟨(p.2, q.2), Finset.mem_product.mpr ⟨hp2, hq2⟩, rfl⟩⟩
      have hDom_slope : ∀ x ∈ Dom,
          let ⟨i, ⟨p, q⟩⟩ := x
          0 < p.1 ∧ 0 < q.1 ∧ p.2 = e ⟨i.1, by omega⟩ * p.1 ∧ q.2 = e ⟨i.1 + 1, by omega⟩ * q.1 ∧
            e ⟨i.1, by omega⟩ < (p.2 + q.2) / (p.1 + q.1) ∧ (p.2 + q.2) / (p.1 + q.1) < e ⟨i.1 + 1, by omega⟩ := by
        intro ⟨i, ⟨p, q⟩⟩ hx
        simp only [Dom, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, F,
          Finset.mem_filter, Finset.product_eq_sprod] at hx
        rcases hx with ⟨⟨⟨hp1, _⟩, hpe⟩, ⟨⟨hq1, _⟩, hqe⟩⟩
        have hp_pos : 0 < p.1 := hpos p.1 hp1
        have hq_pos : 0 < q.1 := hpos q.1 hq1
        have hp2 : p.2 = e ⟨i.1, by omega⟩ * p.1 := (div_eq_iff hp_pos.ne').mp hpe
        have hq2 : q.2 = e ⟨i.1 + 1, by omega⟩ * q.1 := (div_eq_iff hq_pos.ne').mp hqe
        have hel : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        have hden : 0 < p.1 + q.1 := by linarith
        refine ⟨hp_pos, hq_pos, hp2, hq2, ?_, ?_⟩
        · rw [lt_div_iff₀ hden, hp2, hq2]
          nlinarith
        · rw [div_lt_iff₀ hden, hp2, hq2]
          nlinarith
      have hDom_inj : Set.InjOn φ (Dom : Set _) := by
        rintro ⟨i₁, ⟨p₁, q₁⟩⟩ hx₁ ⟨i₂, ⟨p₂, q₂⟩⟩ hx₂ heq
        obtain ⟨hp₁, hq₁, hp₁2, hq₁2, hsl₁L, hsl₁R⟩ := hDom_slope _ hx₁
        obtain ⟨hp₂, hq₂, hp₂2, hq₂2, hsl₂L, hsl₂R⟩ := hDom_slope _ hx₂
        simp only [φ, Prod.mk.injEq] at heq
        rcases heq with ⟨heq1, heq2⟩
        have hratio : (p₁.2 + q₁.2) / (p₁.1 + q₁.1) = (p₂.2 + q₂.2) / (p₂.1 + q₂.1) := by
          rw [heq1, heq2]
        have hi_eq : i₁ = i₂ := by
          by_contra hine
          have hc : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt_of_ne (fun h => hine (Fin.ext h))
          rcases hc with hlt | hgt
          · have hele : e ⟨i₁.1 + 1, by omega⟩ ≤ e ⟨i₂.1, by omega⟩ :=
              e.monotone (Fin.mk_le_mk.mpr hlt)
            linarith
          · have hele : e ⟨i₂.1 + 1, by omega⟩ ≤ e ⟨i₁.1, by omega⟩ :=
              e.monotone (Fin.mk_le_mk.mpr hgt)
            linarith
        subst hi_eq
        have hel : e ⟨i₁.1, by omega⟩ < e ⟨i₁.1 + 1, by omega⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₁.1))
        have hmul_diff : (e ⟨i₁.1 + 1, by omega⟩ - e ⟨i₁.1, by omega⟩) * (q₁.1 - q₂.1) = 0 := by
          rw [hp₁2, hq₁2, hp₂2, hq₂2] at heq2
          linear_combination heq2 - e ⟨i₁.1, by omega⟩ * heq1
        have hq1_eq : q₁.1 = q₂.1 := by
          rcases mul_eq_zero.mp hmul_diff with h0 | h0
          · linarith
          · linarith
        have hp1_eq : p₁.1 = p₂.1 := by linarith
        have hp2_eq : p₁.2 = p₂.2 := by rw [hp₁2, hp₂2, hp1_eq]
        have hq2_eq : q₁.2 = q₂.2 := by rw [hq₁2, hq₂2, hq1_eq]
        have hp_eq : p₁ = p₂ := Prod.ext hp1_eq hp2_eq
        have hq_eq : q₁ = q₂ := Prod.ext hq1_eq hq2_eq
        rw [hp_eq, hq_eq]
      have hcard_le : Dom.card ≤ (S ×ˢ S).card :=
        Finset.card_le_card_of_injOn φ hDom_maps hDom_inj
      rw [Finset.card_product, ← sq] at hcard_le
      have hM_le_2 : M ≤ 2 * (M - 1) := by omega
      have hMD_nat : M * D ^ 2 ≤ 2 * S.card ^ 2 := by
        calc
          M * D ^ 2 ≤ 2 * (M - 1) * D ^ 2 := Nat.mul_le_mul_right _ hM_le_2
          _ = 2 * ((M - 1) * D ^ 2) := by ring
          _ ≤ 2 * Dom.card := Nat.mul_le_mul_left 2 hDom_card
          _ ≤ 2 * S.card ^ 2 := Nat.mul_le_mul_left 2 hcard_le
      exact_mod_cast hMD_nat
  have hn4_SP : (n : ℝ) ^ 4 ≤ 32 * Real.log (n : ℝ) * (P.card : ℝ) * (S.card : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hMD2 (by positivity : 0 ≤ 16 * Real.log (n : ℝ) * (P.card : ℝ))
    calc
      (n : ℝ) ^ 4 ≤ 16 * Real.log (n : ℝ) * (P.card : ℝ) * ((M : ℝ) * (D : ℝ) ^ 2) := by linarith
      _ ≤ 16 * Real.log (n : ℝ) * (P.card : ℝ) * (2 * (S.card : ℝ) ^ 2) := hmul
      _ = 32 * Real.log (n : ℝ) * (P.card : ℝ) * (S.card : ℝ) ^ 2 := by ring
  set X : ℝ := max (S.card : ℝ) (P.card : ℝ)
  have hX_nn : 0 ≤ X := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hSP_le_X3 : (P.card : ℝ) * (S.card : ℝ) ^ 2 ≤ X ^ 3 := by
    have hPX : (P.card : ℝ) ≤ X := le_max_right _ _
    have hSX : (S.card : ℝ) ≤ X := le_max_left _ _
    have hS2 : (S.card : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSX 2
    calc
      (P.card : ℝ) * (S.card : ℝ) ^ 2 ≤ X * X ^ 2 :=
        mul_le_mul hPX hS2 (sq_nonneg _) hX_nn
      _ = X ^ 3 := by ring
  have hdiv : (1 / 4 : ℝ) ^ 3 * (n : ℝ) ^ 4 / Real.log (n : ℝ) ≤ X ^ 3 := by
    rw [div_le_iff₀ hlogn_pos]
    have h32 : 32 * Real.log (n : ℝ) * (P.card : ℝ) * (S.card : ℝ) ^ 2 ≤ 32 * Real.log (n : ℝ) * X ^ 3 := by
      have := mul_le_mul_of_nonneg_left hSP_le_X3 (by positivity : 0 ≤ 32 * Real.log (n : ℝ))
      linarith
    have h64 : (1 / 4 : ℝ) ^ 3 * (n : ℝ) ^ 4 ≤ 1 / 32 * (n : ℝ) ^ 4 := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
      linarith
    linarith [hn4_SP]
  have hpow3 : ((1 / 4 : ℝ) * ((n : ℝ) ^ ((4 : ℝ) / 3)) / ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) =
      (1 / 4 : ℝ) ^ 3 * (n : ℝ) ^ 4 / Real.log (n : ℝ) := by
    rw [div_pow, mul_pow]
    have hnr : ((n : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hn_posR.le]
      norm_num
    have hlr : ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = Real.log (n : ℝ) := by
      rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hlogn_pos.le]
      norm_num
    rw [hnr, hlr]
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hX_nn (by rw [hpow3]; exact hdiv)
