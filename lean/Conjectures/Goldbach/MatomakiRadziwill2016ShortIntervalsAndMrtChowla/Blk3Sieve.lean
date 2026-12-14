import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk2Scales

namespace Mr2016
noncomputable section
open Real Finset

/-! ### Selberg weights for a squarefree support coprime to `W`

Adapted from the lead team's Selberg-weight development (Green--Tao workspace, block 6). -/

private def blk3_supp (W R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ Nat.Coprime d W)

private def blk3_G (W R : ℕ) : ℝ := TZPS.sqfHarmonic W R

private def blk3_Z (W R e : ℕ) : ℝ :=
  if e ∈ blk3_supp W R then
    (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℝ) * blk3_G W R)
  else 0

private def blk3_lam (W R d : ℕ) : ℝ :=
  (d : ℝ) * ∑ e ∈ (blk3_supp W R).filter (fun e => d ∣ e),
    (ArithmeticFunction.moebius (e / d) : ℝ) * blk3_Z W R e

private theorem blk3_mem_supp {W R d : ℕ} :
    d ∈ blk3_supp W R ↔ (1 ≤ d ∧ d ≤ R) ∧ Squarefree d ∧ Nat.Coprime d W := by
  simp only [blk3_supp, Finset.mem_filter, Finset.mem_Icc]

private theorem blk3_supp_of_dvd {W R d e : ℕ} (he : e ∈ blk3_supp W R) (hde : d ∣ e) :
    d ∈ blk3_supp W R := by
  rw [blk3_mem_supp] at he ⊢
  obtain ⟨⟨he1, heR⟩, hsq, hcop⟩ := he
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := Nat.eq_zero_of_zero_dvd hde
    omega
  exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0, le_trans (Nat.le_of_dvd (by omega) hde) heR⟩,
    TZPS.squarefree_of_dvd hsq hde, Nat.Coprime.coprime_dvd_left hde hcop⟩

private theorem blk3_pos {W R d : ℕ} (hd : d ∈ blk3_supp W R) : 0 < d := by
  rw [blk3_mem_supp] at hd
  omega

private theorem blk3_totient_pos {W R d : ℕ} (hd : d ∈ blk3_supp W R) :
    (0 : ℝ) < (d.totient : ℝ) := by
  have := blk3_pos hd
  exact_mod_cast Nat.totient_pos.mpr this

private theorem blk3_G_eq (W R : ℕ) :
    blk3_G W R = ∑ d ∈ blk3_supp W R, (1 : ℝ) / (d.totient : ℝ) := rfl

private theorem blk3_one_mem {W R : ℕ} (hR : 1 ≤ R) : (1 : ℕ) ∈ blk3_supp W R := by
  rw [blk3_mem_supp]
  exact ⟨⟨le_refl 1, hR⟩, squarefree_one, Nat.coprime_one_left W⟩

private theorem blk3_G_pos (W R : ℕ) (hR : 1 ≤ R) : 0 < blk3_G W R := by
  rw [blk3_G_eq]
  have := Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / (d.totient : ℝ))
    (fun d _ => by positivity) (blk3_one_mem (W := W) hR)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at this
  linarith

private theorem blk3_lam_eq_zero (W R d : ℕ) (hd : d ∉ blk3_supp W R) :
    blk3_lam W R d = 0 := by
  unfold blk3_lam
  rw [Finset.sum_eq_zero, mul_zero]
  intro e he
  rw [Finset.mem_filter] at he
  exact absurd (blk3_supp_of_dvd he.1 he.2) hd

private theorem blk3_mu_mul_z {W R e : ℕ} (he : e ∈ blk3_supp W R) :
    (ArithmeticFunction.moebius e : ℝ) * blk3_Z W R e =
      1 / ((e.totient : ℝ) * blk3_G W R) := by
  unfold blk3_Z
  simp only [he, ↓reduceIte]
  have hμ := TZPS.moebius_sq_of_squarefree (blk3_mem_supp.mp he).2.1
  rw [← mul_div_assoc, ← sq, hμ]

private theorem blk3_lam_one (W R : ℕ) (hR : 1 ≤ R) : blk3_lam W R 1 = 1 := by
  have hG := blk3_G_pos W R hR
  unfold blk3_lam
  rw [Finset.filter_true_of_mem (fun e _ => one_dvd e), Nat.cast_one, one_mul]
  have h : ∀ e ∈ blk3_supp W R,
      (ArithmeticFunction.moebius (e / 1) : ℝ) * blk3_Z W R e =
        (1 / (e.totient : ℝ)) / blk3_G W R := by
    intro e he
    rw [Nat.div_one, blk3_mu_mul_z he, div_div]
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← blk3_G_eq, div_self hG.ne']

private theorem blk3_sum_moebius (n : ℕ) :
    ∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 : ∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : ℝ) =
      ((∑ i ∈ n.divisors, ArithmeticFunction.moebius i : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h2, h]
  split_ifs <;> simp

private theorem blk3_inner {W R e m : ℕ} (he : e ∈ blk3_supp W R) :
    ∑ d ∈ (blk3_supp W R).filter (fun d => m ∣ d ∧ d ∣ e),
      (ArithmeticFunction.moebius (e / d) : ℝ) = if e = m then 1 else 0 := by
  have he0 : 0 < e := blk3_pos he
  by_cases hme : m ∣ e
  · obtain ⟨n, rfl⟩ := hme
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at he0)
    have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at he0)
    have hif : (if m * n = m then (1 : ℝ) else 0) = if n = 1 then 1 else 0 := by
      have : m * n = m ↔ n = 1 := by
        constructor
        · intro h
          have h' : m * n = m * 1 := by rw [mul_one]; exact h
          exact Nat.eq_of_mul_eq_mul_left hm0 h'
        · intro h
          rw [h, mul_one]
      simp only [this]
    rw [hif, ← blk3_sum_moebius n, ← Nat.sum_div_divisors n]
    refine Finset.sum_nbij' (fun d => d / m) (fun t => m * t) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter] at hd
      obtain ⟨_, ⟨t, rfl⟩, hdvd⟩ := hd
      rw [Nat.mul_div_cancel_left t hm0, Nat.mem_divisors]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left hm0 hdvd, hn0.ne'⟩
    · intro t ht
      simp only [Nat.mem_divisors] at ht
      simp only [Finset.mem_filter]
      exact ⟨blk3_supp_of_dvd he (Nat.mul_dvd_mul_left m ht.1), dvd_mul_right m t,
        Nat.mul_dvd_mul_left m ht.1⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact Nat.mul_div_cancel' hd.2.1
    · intro t _
      exact Nat.mul_div_cancel_left t hm0
    · intro d hd
      simp only [Finset.mem_filter] at hd
      obtain ⟨_, ⟨t, rfl⟩, _⟩ := hd
      rw [Nat.mul_div_cancel_left t hm0, Nat.mul_div_mul_left n t hm0]
  · have hne : e ≠ m := fun h => hme (h ▸ dvd_refl e)
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_filter] at hd
    exact absurd (dvd_trans hd.2.1 hd.2.2) hme

private theorem blk3_inv_lcm {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') :
    (1 : ℝ) / (Nat.lcm d d' : ℝ) =
      (∑ e ∈ (Nat.gcd d d').divisors, (e.totient : ℝ)) / ((d : ℝ) * (d' : ℝ)) := by
  have h1 : (∑ e ∈ (Nat.gcd d d').divisors, (e.totient : ℝ)) = (Nat.gcd d d' : ℝ) := by
    have := Nat.sum_totient (Nat.gcd d d')
    exact_mod_cast this
  have h2 : (Nat.gcd d d' : ℝ) * (Nat.lcm d d' : ℝ) = (d : ℝ) * (d' : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d d'
  have hl : (Nat.lcm d d' : ℝ) ≠ 0 := by
    have := Nat.lcm_pos hd hd'
    positivity
  have hg : (Nat.gcd d d' : ℝ) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_left d' hd
    positivity
  rw [h1, ← h2]
  field_simp

private theorem blk3_sum_inv_totient {d : ℕ} (hd : Squarefree d) :
    ∑ f ∈ d.divisors, (1 : ℝ) / (f.totient : ℝ) = (d : ℝ) / (d.totient : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have h1 : ∀ f ∈ d.divisors,
      (1 : ℝ) / (f.totient : ℝ) = ((d / f).totient : ℝ) / (d.totient : ℝ) := by
    intro f hf
    have hfd := Nat.dvd_of_mem_divisors hf
    have hf0 : 0 < f := Nat.pos_of_mem_divisors hf
    have hcop := TZPS.coprime_div_of_squarefree hd hfd
    have hmul : d.totient = f.totient * (d / f).totient := by
      rw [← Nat.totient_mul hcop, Nat.mul_div_cancel' hfd]
    have htf : (0 : ℝ) < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf0
    have htq : (0 : ℝ) < ((d / f).totient : ℝ) := by
      have : 0 < d / f := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hfd) hf0
      exact_mod_cast Nat.totient_pos.mpr this
    rw [hmul]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
  congr 1
  rw [Nat.sum_div_divisors d (fun g => (g.totient : ℝ))]
  exact_mod_cast Nat.sum_totient d

private theorem blk3_lam_closed (W R d : ℕ) (hd : d ∈ blk3_supp W R) :
    blk3_lam W R d = (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) / (d.totient : ℝ)) *
      TZPS.sqfHarmonic (d * W) (R / d) / blk3_G W R := by
  obtain ⟨⟨hd1, _⟩, hdsq, hdcop⟩ := blk3_mem_supp.mp hd
  have hd0 : 0 < d := by omega
  have htd := blk3_totient_pos hd
  have key : ∑ e ∈ (blk3_supp W R).filter (fun e => d ∣ e),
      (ArithmeticFunction.moebius (e / d) : ℝ) * blk3_Z W R e =
      ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m (d * W)),
        (ArithmeticFunction.moebius d : ℝ) / ((d.totient : ℝ) * blk3_G W R) *
          ((1 : ℝ) / (m.totient : ℝ)) := by
    refine Finset.sum_nbij' (fun e => e / d) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter] at he
      obtain ⟨heS, ⟨m, rfl⟩⟩ := he
      rw [Nat.mul_div_cancel_left m hd0]
      obtain ⟨⟨he1, heR⟩, hesq, hecop⟩ := blk3_mem_supp.mp heS
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at he1)
      refine ⟨⟨hm0, (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact heR)⟩,
        (Nat.squarefree_mul_iff.mp hesq).2.2, ?_⟩
      exact Nat.Coprime.mul_right (Nat.squarefree_mul_iff.mp hesq).1.symm
        (Nat.Coprime.coprime_dvd_left (dvd_mul_left m d) hecop)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmR⟩, hmsq, hmcop⟩ := hm
      simp only [Finset.mem_filter]
      refine ⟨?_, dvd_mul_right d m⟩
      rw [blk3_mem_supp]
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩, ?_, ?_⟩
      · calc d * m ≤ d * (R / d) := Nat.mul_le_mul_left d hmR
          _ ≤ R := Nat.mul_div_le R d
      · exact Nat.squarefree_mul_iff.mpr
          ⟨(Nat.Coprime.coprime_mul_right_right hmcop).symm, hdsq, hmsq⟩
      · exact Nat.Coprime.symm (Nat.Coprime.mul_right hdcop.symm
          (Nat.Coprime.coprime_mul_left_right hmcop).symm)
    · intro e he
      simp only [Finset.mem_filter] at he
      exact Nat.mul_div_cancel' he.2
    · intro m _
      exact Nat.mul_div_cancel_left m hd0
    · intro e he
      simp only [Finset.mem_filter] at he
      obtain ⟨heS, ⟨m, rfl⟩⟩ := he
      rw [Nat.mul_div_cancel_left m hd0]
      have hsq := (blk3_mem_supp.mp heS).2.1
      have hcop : Nat.Coprime d m := (Nat.squarefree_mul_iff.mp hsq).1
      have hmsq : Squarefree m := (Nat.squarefree_mul_iff.mp hsq).2.2
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by
        have := blk3_pos heS
        rw [h, mul_zero] at this
        exact lt_irrefl 0 this)
      have htm : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm0
      unfold blk3_Z
      simp only [heS, ↓reduceIte]
      rw [TZPS.moebius_mul_coprime hcop, Nat.totient_mul hcop]
      push_cast
      have hμm := TZPS.moebius_sq_of_squarefree hmsq
      have hG0 : blk3_G W R = 0 ∨ blk3_G W R ≠ 0 := eq_or_ne _ _
      rcases hG0 with hG0 | hG0
      · rw [hG0]
        simp
      · field_simp
        linear_combination hμm
  unfold blk3_lam
  rw [key, ← Finset.mul_sum]
  unfold TZPS.sqfHarmonic
  rcases eq_or_ne (blk3_G W R) 0 with hG0 | hG0
  · rw [hG0]
    simp
  · field_simp

private theorem blk3_abs_lam_le_one (W R d : ℕ) : |blk3_lam W R d| ≤ 1 := by
  by_cases hd : d ∈ blk3_supp W R
  · obtain ⟨⟨hd1, hdR⟩, hdsq, hdcop⟩ := blk3_mem_supp.mp hd
    have hd0 : 0 < d := by omega
    have hR : 1 ≤ R := le_trans hd1 hdR
    have hG := blk3_G_pos W R hR
    rw [blk3_lam_closed W R d hd]
    set I := (Finset.Icc 1 (R / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m (d * W))
      with hI
    have hH : TZPS.sqfHarmonic (d * W) (R / d) = ∑ m ∈ I, (1 : ℝ) / (m.totient : ℝ) := rfl
    set H := TZPS.sqfHarmonic (d * W) (R / d) with hHdef
    have hH0 : 0 ≤ H := by
      rw [hH]
      exact Finset.sum_nonneg (fun m _ => by positivity)
    have htd := blk3_totient_pos hd
    have hkey : ((d : ℝ) / (d.totient : ℝ)) * H ≤ blk3_G W R := by
      rw [← blk3_sum_inv_totient hdsq, hH, Finset.sum_mul_sum, ← Finset.sum_product']
      have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * q.2) ↑(d.divisors ×ˢ I) := by
        rintro ⟨f, m⟩ hfm ⟨f', m'⟩ hfm' heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at hfm hfm'
        simp only at heq
        have hmI := hfm.2
        have hmI' := hfm'.2
        rw [hI, Finset.mem_filter] at hmI hmI'
        have hcm : Nat.Coprime m d := Nat.Coprime.coprime_mul_right_right hmI.2.2
        have hcm' : Nat.Coprime m' d := Nat.Coprime.coprime_mul_right_right hmI'.2.2
        have hgf : Nat.gcd (f * m) d = f := by
          rw [Nat.Coprime.gcd_mul_right_cancel f hcm, Nat.gcd_eq_left hfm.1.1]
        have hgf' : Nat.gcd (f' * m') d = f' := by
          rw [Nat.Coprime.gcd_mul_right_cancel f' hcm', Nat.gcd_eq_left hfm'.1.1]
        have hff : f = f' := by rw [← hgf, ← hgf', heq]
        subst hff
        have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfm.1.1 hd0
        have hmm : m = m' := Nat.eq_of_mul_eq_mul_left hf0 heq
        rw [hmm]
      have hterm : ∀ q ∈ d.divisors ×ˢ I,
          (1 : ℝ) / (q.1.totient : ℝ) * ((1 : ℝ) / (q.2.totient : ℝ)) =
            (1 : ℝ) / ((q.1 * q.2).totient : ℝ) := by
        rintro ⟨f, m⟩ hq
        simp only [Finset.mem_product, Nat.mem_divisors] at hq
        have hmI := hq.2
        rw [hI, Finset.mem_filter] at hmI
        have hcm : Nat.Coprime f m :=
          Nat.Coprime.coprime_dvd_left hq.1.1 (Nat.Coprime.coprime_mul_right_right hmI.2.2).symm
        simp only
        rw [Nat.totient_mul hcm]
        push_cast
        rw [one_div_mul_one_div]
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_image (f := fun e : ℕ => (1 : ℝ) / (e.totient : ℝ)) hinj, blk3_G_eq]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        rw [Finset.mem_image] at he
        obtain ⟨⟨f, m⟩, hq, rfl⟩ := he
        simp only [Finset.mem_product, Nat.mem_divisors] at hq
        have hmI := hq.2
        rw [hI, Finset.mem_filter, Finset.mem_Icc] at hmI
        obtain ⟨⟨hm1, hmR⟩, hmsq, hmcop⟩ := hmI
        have hfd := hq.1.1
        have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfd hd0
        have hcm : Nat.Coprime f m :=
          Nat.Coprime.coprime_dvd_left hfd (Nat.Coprime.coprime_mul_right_right hmcop).symm
        rw [blk3_mem_supp]
        refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩, ?_, ?_⟩
        · calc f * m ≤ d * (R / d) := Nat.mul_le_mul (Nat.le_of_dvd hd0 hfd) hmR
            _ ≤ R := Nat.mul_div_le R d
        · exact Nat.squarefree_mul_iff.mpr ⟨hcm, TZPS.squarefree_of_dvd hdsq hfd, hmsq⟩
        · exact Nat.Coprime.symm (Nat.Coprime.mul_right
            (Nat.Coprime.coprime_dvd_left hfd hdcop).symm
            (Nat.Coprime.coprime_mul_left_right hmcop).symm)
      · intro e _ _
        positivity
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hdd : (0 : ℝ) ≤ (d : ℝ) / (d.totient : ℝ) := by positivity
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hG, abs_of_nonneg hdd, abs_of_nonneg hH0,
      div_le_one hG]
    calc |(ArithmeticFunction.moebius d : ℝ)| * ((d : ℝ) / (d.totient : ℝ)) * H
        ≤ 1 * ((d : ℝ) / (d.totient : ℝ)) * H := by
          apply mul_le_mul_of_nonneg_right _ hH0
          exact mul_le_mul_of_nonneg_right hμ hdd
      _ = ((d : ℝ) / (d.totient : ℝ)) * H := by ring
      _ ≤ blk3_G W R := hkey
  · rw [blk3_lam_eq_zero W R d hd, abs_zero]
    exact zero_le_one

private theorem blk3_dvd_sum (W R m : ℕ) :
    ∑ d ∈ (blk3_supp W R).filter (fun d => m ∣ d), blk3_lam W R d / (d : ℝ) =
      blk3_Z W R m := by
  have h1 : ∀ d ∈ (blk3_supp W R).filter (fun d => m ∣ d), blk3_lam W R d / (d : ℝ) =
      ∑ e ∈ (blk3_supp W R).filter (fun e => d ∣ e),
        (ArithmeticFunction.moebius (e / d) : ℝ) * blk3_Z W R e := by
    intro d hd
    rw [Finset.mem_filter] at hd
    have hd0 : (d : ℝ) ≠ 0 := by
      have := blk3_pos hd.1
      positivity
    unfold blk3_lam
    field_simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := blk3_supp W R)
    (s' := fun e => (blk3_supp W R).filter (fun d => m ∣ d ∧ d ∣ e))]
  · have h2 : ∀ e ∈ blk3_supp W R,
        ∑ d ∈ (blk3_supp W R).filter (fun d => m ∣ d ∧ d ∣ e),
          (ArithmeticFunction.moebius (e / d) : ℝ) * blk3_Z W R e =
        if e = m then blk3_Z W R e else 0 := by
      intro e he
      rw [← Finset.sum_mul, blk3_inner he]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    by_cases hm : m ∈ blk3_supp W R
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte, blk3_Z]
  · intro d e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hmd⟩, he, hde⟩
      exact ⟨⟨hd, hmd, hde⟩, he⟩
    · rintro ⟨⟨hd, hmd, hde⟩, he⟩
      exact ⟨⟨hd, hmd⟩, he, hde⟩

private theorem blk3_orthogonal (W R d : ℕ) (hd : d ∈ blk3_supp W R) :
    ∑ d' ∈ blk3_supp W R, blk3_lam W R d' / (Nat.lcm d d' : ℝ) =
      if d = 1 then 1 / blk3_G W R else 0 := by
  have hd0 := blk3_pos hd
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have h1 : ∀ d' ∈ blk3_supp W R, blk3_lam W R d' / (Nat.lcm d d' : ℝ) =
      ∑ e ∈ (Nat.gcd d d').divisors,
        (1 / (d : ℝ)) * ((e.totient : ℝ) * (blk3_lam W R d' / (d' : ℝ))) := by
    intro d' hd'
    have hd'0 := blk3_pos hd'
    have hd'R : (d' : ℝ) ≠ 0 := by positivity
    rw [← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_one_div (blk3_lam W R d'),
      blk3_inv_lcm hd0 hd'0]
    field_simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := d.divisors)
    (s' := fun e => (blk3_supp W R).filter (fun d' => e ∣ d'))]
  · have h2 : ∀ e ∈ d.divisors,
        ∑ d' ∈ (blk3_supp W R).filter (fun d' => e ∣ d'),
          (1 / (d : ℝ)) * ((e.totient : ℝ) * (blk3_lam W R d' / (d' : ℝ))) =
        (1 / (d : ℝ)) * ((ArithmeticFunction.moebius e : ℝ) / blk3_G W R) := by
      intro e he
      rw [← Finset.mul_sum, ← Finset.mul_sum, blk3_dvd_sum]
      have heS : e ∈ blk3_supp W R := blk3_supp_of_dvd hd (Nat.dvd_of_mem_divisors he)
      have ht := blk3_totient_pos heS
      unfold blk3_Z
      simp only [heS, ↓reduceIte]
      rcases eq_or_ne (blk3_G W R) 0 with hG0 | hG0
      · rw [hG0]
        simp
      · field_simp
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.sum_div, blk3_sum_moebius]
    split_ifs with h
    · subst h
      simp
    · simp
  · intro d' e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd', he, _⟩
      exact ⟨⟨hd', dvd_trans he (Nat.gcd_dvd_right d d')⟩,
        dvd_trans he (Nat.gcd_dvd_left d d'), hd0.ne'⟩
    · rintro ⟨⟨hd', hed'⟩, hed, _⟩
      exact ⟨hd', Nat.dvd_gcd hed hed', (Nat.gcd_pos_of_pos_left d' hd0).ne'⟩

private theorem blk3_quadform (W R : ℕ) (hR : 1 ≤ R) :
    ∑ d ∈ blk3_supp W R, ∑ d' ∈ blk3_supp W R,
      blk3_lam W R d * blk3_lam W R d' / (Nat.lcm d d' : ℝ) = 1 / blk3_G W R := by
  have h : ∀ d ∈ blk3_supp W R, ∑ d' ∈ blk3_supp W R,
      blk3_lam W R d * blk3_lam W R d' / (Nat.lcm d d' : ℝ) =
      blk3_lam W R d * (if d = 1 then 1 / blk3_G W R else 0) := by
    intro d hd
    rw [← blk3_orthogonal W R d hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d' _
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_eq_single 1]
  · simp [blk3_lam_one W R hR]
  · intro d _ hd1
    simp [hd1]
  · intro h1
    exact absurd (blk3_one_mem hR) h1

/-! ### The Lambda-squared inequality on an interval of integers -/

private theorem blk3_count_div (a b m : ℕ) (hab : a ≤ b) :
    (((Finset.Ioc a b).filter (fun n => m ∣ n)).card : ℝ) =
      ((b / m : ℕ) : ℝ) - ((a / m : ℕ) : ℝ) := by
  have hunion : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  have h := Nat.Ioc_filter_dvd_card_eq_div b m
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Nat.Ioc_filter_dvd_card_eq_div a m] at h
  have hc : ((Finset.Ioc a b).filter (fun n => m ∣ n)).card = b / m - a / m := by omega
  rw [hc, Nat.cast_sub (by omega)]

private theorem blk3_div_lt (b m : ℕ) (hm : 0 < m) :
    (b : ℝ) / (m : ℝ) < ((b / m : ℕ) : ℝ) + 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [div_lt_iff₀ hmR]
  have h1 := Nat.div_add_mod b m
  have h2 := Nat.mod_lt b hm
  have h3 : (b : ℝ) = (m : ℝ) * ((b / m : ℕ) : ℝ) + ((b % m : ℕ) : ℝ) := by
    exact_mod_cast h1.symm
  have h4 : ((b % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast h2
  nlinarith

private theorem blk3_count_err (a b m : ℕ) (hab : a ≤ b) (hm : 0 < m) :
    |(((Finset.Ioc a b).filter (fun n => m ∣ n)).card : ℝ) - ((b : ℝ) - (a : ℝ)) / (m : ℝ)| ≤
      1 := by
  rw [blk3_count_div a b m hab]
  have hb1 : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / (m : ℝ) := Nat.cast_div_le
  have ha1 : ((a / m : ℕ) : ℝ) ≤ (a : ℝ) / (m : ℝ) := Nat.cast_div_le
  have hb2 := blk3_div_lt b m hm
  have ha2 := blk3_div_lt a m hm
  rw [sub_div, abs_le]
  constructor <;> linarith

private theorem blk3_card_supp_le (W R : ℕ) : ((blk3_supp W R).card : ℝ) ≤ (R : ℝ) := by
  have h1 : (blk3_supp W R).card ≤ (Finset.Icc 1 R).card := Finset.card_filter_le _ _
  rw [Nat.card_Icc] at h1
  have h2 : (blk3_supp W R).card ≤ R := by omega
  exact_mod_cast h2

private theorem blk3_sq_expand (s : Finset ℕ) (g : ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ s.filter (fun d => d ∣ n), g d) ^ 2 =
      ∑ d ∈ s, ∑ d' ∈ s, if Nat.lcm d d' ∣ n then g d * g d' else 0 := by
  rw [Finset.sum_filter, sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro d' _
  rw [ite_zero_mul_ite_zero]
  by_cases h : Nat.lcm d d' ∣ n
  · have h' : d ∣ n ∧ d' ∣ n := Nat.lcm_dvd_iff.mp h
    simp only [h, h', and_self, ↓reduceIte]
  · have h' : ¬ (d ∣ n ∧ d' ∣ n) := fun hh => h (Nat.lcm_dvd_iff.mpr hh)
    simp only [h, h', ↓reduceIte]

/-- The Selberg upper bound on `(a, b]`: main term `(b - a) / G`, error at most `R ^ 2`. -/
private theorem blk3_selberg_bound (W R a b : ℕ) (hR : 1 ≤ R) (hab : a ≤ b) (f : ℕ → ℝ)
    (hf : ∀ n, f n ≤ (∑ d ∈ (blk3_supp W R).filter (fun d => d ∣ n), blk3_lam W R d) ^ 2) :
    ∑ n ∈ Finset.Ioc a b, f n ≤ ((b : ℝ) - (a : ℝ)) / blk3_G W R + (R : ℝ) ^ 2 := by
  have hsum1 : ∑ n ∈ Finset.Ioc a b, f n ≤ ∑ n ∈ Finset.Ioc a b,
      (∑ d ∈ (blk3_supp W R).filter (fun d => d ∣ n), blk3_lam W R d) ^ 2 :=
    Finset.sum_le_sum (fun n _ => hf n)
  have hsum2 : ∑ n ∈ Finset.Ioc a b,
      (∑ d ∈ (blk3_supp W R).filter (fun d => d ∣ n), blk3_lam W R d) ^ 2 =
      ∑ d ∈ blk3_supp W R, ∑ d' ∈ blk3_supp W R,
        (((b : ℝ) - (a : ℝ)) * (blk3_lam W R d * blk3_lam W R d' / (Nat.lcm d d' : ℝ)) +
          blk3_lam W R d * blk3_lam W R d' *
            ((((Finset.Ioc a b).filter (fun n => Nat.lcm d d' ∣ n)).card : ℝ) -
              ((b : ℝ) - (a : ℝ)) / (Nat.lcm d d' : ℝ))) := by
    rw [Finset.sum_congr rfl (fun n _ => blk3_sq_expand (blk3_supp W R) (blk3_lam W R) n)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d' _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hmain : ∑ d ∈ blk3_supp W R, ∑ d' ∈ blk3_supp W R,
      ((b : ℝ) - (a : ℝ)) * (blk3_lam W R d * blk3_lam W R d' / (Nat.lcm d d' : ℝ)) =
      ((b : ℝ) - (a : ℝ)) / blk3_G W R := by
    have hq := blk3_quadform W R hR
    calc _ = ((b : ℝ) - (a : ℝ)) * ∑ d ∈ blk3_supp W R, ∑ d' ∈ blk3_supp W R,
          blk3_lam W R d * blk3_lam W R d' / (Nat.lcm d d' : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.mul_sum]
      _ = ((b : ℝ) - (a : ℝ)) / blk3_G W R := by rw [hq, mul_one_div]
  have herr : ∀ d ∈ blk3_supp W R, ∀ d' ∈ blk3_supp W R,
      blk3_lam W R d * blk3_lam W R d' *
          ((((Finset.Ioc a b).filter (fun n => Nat.lcm d d' ∣ n)).card : ℝ) -
            ((b : ℝ) - (a : ℝ)) / (Nat.lcm d d' : ℝ)) ≤ 1 := by
    intro d hd d' hd'
    have hl : 0 < Nat.lcm d d' := Nat.lcm_pos (blk3_pos hd) (blk3_pos hd')
    have h1 := blk3_abs_lam_le_one W R d
    have h2 := blk3_abs_lam_le_one W R d'
    have h3 := blk3_count_err a b (Nat.lcm d d') hab hl
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul]
    calc |blk3_lam W R d| * |blk3_lam W R d'| *
          |(((Finset.Ioc a b).filter (fun n => Nat.lcm d d' ∣ n)).card : ℝ) -
            ((b : ℝ) - (a : ℝ)) / (Nat.lcm d d' : ℝ)| ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have herrsum : ∑ d ∈ blk3_supp W R, ∑ d' ∈ blk3_supp W R,
      blk3_lam W R d * blk3_lam W R d' *
          ((((Finset.Ioc a b).filter (fun n => Nat.lcm d d' ∣ n)).card : ℝ) -
            ((b : ℝ) - (a : ℝ)) / (Nat.lcm d d' : ℝ)) ≤ (R : ℝ) ^ 2 := by
    calc _ ≤ ∑ d ∈ blk3_supp W R, ∑ d' ∈ blk3_supp W R, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          apply Finset.sum_le_sum
          intro d' hd'
          exact herr d hd d' hd'
      _ = ((blk3_supp W R).card : ℝ) * ((blk3_supp W R).card : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (R : ℝ) * (R : ℝ) := by
          have := blk3_card_supp_le W R
          gcongr
      _ = (R : ℝ) ^ 2 := by ring
  rw [hsum2, Finset.sum_congr rfl (fun d _ => Finset.sum_add_distrib), Finset.sum_add_distrib,
    hmain] at hsum1
  linarith

/-! ### Upper Mertens bound `∑_{p ≤ N} log p / p ≤ log N + log 4` -/

private theorem blk3_div_le_fact (N p : ℕ) (hp : p.Prime) (hpN : p ≤ N) :
    N / p ≤ (N.factorial).factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p N))]
  have hlog : 0 < Nat.log p N := Nat.log_pos hp.one_lt hpN
  have h1 : 1 ∈ Finset.Ico 1 (Nat.log p N + 1) := by
    rw [Finset.mem_Ico]
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

private theorem blk3_mertens_up (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (N : ℝ) + Real.log 4 := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfact : ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      Real.log ((N.factorial : ℕ) : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization]
    rw [Finsupp.sum_of_support_subset _ (s := Nat.primesLE N)]
    · apply Finset.sum_le_sum
      intro p hp
      rw [Nat.mem_primesLE] at hp
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
      apply mul_le_mul_of_nonneg_right _ hlog
      exact_mod_cast blk3_div_le_fact N p hp.2 hp.1
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      rw [Nat.mem_primesLE]
      exact ⟨(hp.1.dvd_factorial).mp hp.2.1, hp.1⟩
    · intro p _
      simp
  have hlogfact : Real.log ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    have h1 : ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have h2 : (0 : ℝ) < ((N.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos N
    calc Real.log ((N.factorial : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log h2 h1
      _ = (N : ℝ) * Real.log (N : ℝ) := by rw [Real.log_pow]
  have hkey : ∑ p ∈ Nat.primesLE N, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have := blk3_div_lt N p hp.2.pos
    linarith
  have hexp : ∑ p ∈ Nat.primesLE N, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
      (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) -
        ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.2.ne_zero
    field_simp
  have htheta : ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) ≤ Real.log 4 * (N : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hfin : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ≤
      (N : ℝ) * (Real.log (N : ℝ) + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left hfin hNR

/-! ### `∑_{a ∣ W} 1 / φ(a) ≪ log D` for `W = primorial D` (log-weighting trick) -/

private theorem blk3_coprime_primorial {n D : ℕ} :
    Nat.Coprime n (primorial D) ↔ ∀ p : ℕ, p.Prime → p ∣ n → D < p := by
  constructor
  · intro hcop p hp hpn
    by_contra hle
    push Not at hle
    have hpd : p ∣ primorial D := hp.dvd_primorial_iff.mpr hle
    have h1 : Nat.Coprime p (primorial D) := Nat.Coprime.coprime_dvd_left hpn hcop
    have h2 : Nat.Coprime p p := Nat.Coprime.coprime_dvd_right hpd h1
    rw [Nat.coprime_self] at h2
    exact hp.one_lt.ne' h2
  · intro h
    apply Nat.coprime_of_dvd
    intro k hk hkn hkd
    have h1 := h k hk hkn
    have h2 := hk.dvd_primorial_iff.mp hkd
    omega

private theorem blk3_sum_dvd_p {W p : ℕ} (hW : Squarefree W) (hp : p.Prime) (hpW : p ∣ W) :
    ∑ a ∈ W.divisors.filter (fun a => p ∣ a), (1 : ℝ) / (a.totient : ℝ) =
      (∑ a ∈ W.divisors, (1 : ℝ) / (a.totient : ℝ)) / (p : ℝ) := by
  have hW0 : W ≠ 0 := hW.ne_zero
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsplit := (Finset.sum_filter_add_sum_filter_not W.divisors (fun a => p ∣ a)
    (fun a => (1 : ℝ) / (a.totient : ℝ))).symm
  have hAB : ∑ a ∈ W.divisors.filter (fun a => p ∣ a), (1 : ℝ) / (a.totient : ℝ) =
      (∑ a ∈ W.divisors.filter (fun a => ¬ p ∣ a), (1 : ℝ) / (a.totient : ℝ)) /
        ((p : ℝ) - 1) := by
    rw [Finset.sum_div]
    symm
    refine Finset.sum_nbij' (fun b => p * b) (fun a => a / p) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Nat.mem_divisors] at hb ⊢
      obtain ⟨⟨hbW, _⟩, hpb⟩ := hb
      have hcop : Nat.Coprime p b := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpb
      exact ⟨⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpW hbW, hW0⟩, dvd_mul_right p b⟩
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨haW, _⟩, hpa⟩ := ha
      obtain ⟨c, rfl⟩ := hpa
      rw [Nat.mul_div_cancel_left c hp.pos]
      refine ⟨⟨dvd_trans (dvd_mul_left c p) haW, hW0⟩, ?_⟩
      intro hpc
      have hsq : Squarefree (p * c) := TZPS.squarefree_of_dvd hW haW
      have hpp : p * p ∣ p * c := Nat.mul_dvd_mul_left p hpc
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p hpp))
    · intro b _
      exact Nat.mul_div_cancel_left b hp.pos
    · intro a ha
      simp only [Finset.mem_filter] at ha
      exact Nat.mul_div_cancel' ha.2
    · intro b hb
      simp only [Finset.mem_filter] at hb
      have hcop : Nat.Coprime p b := (Nat.Prime.coprime_iff_not_dvd hp).mpr hb.2
      rw [Nat.totient_mul hcop, Nat.totient_prime hp]
      have hb0 : 0 < b := Nat.pos_of_mem_divisors hb.1
      have htb : (0 : ℝ) < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hb0
      rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
  rw [hsplit, hAB]
  have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hne2 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

private theorem blk3_log_sq (a : ℕ) (ha : Squarefree a) :
    Real.log (a : ℝ) = ∑ p ∈ a.primeFactors, Real.log (p : ℝ) := by
  have h : (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha]
  rw [h, Real.log_prod]
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).pos
  positivity

private theorem blk3_log_sum (W : ℕ) (hW : Squarefree W) :
    ∑ a ∈ W.divisors, Real.log (a : ℝ) / (a.totient : ℝ) =
      (∑ a ∈ W.divisors, (1 : ℝ) / (a.totient : ℝ)) *
        ∑ p ∈ W.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by
  have hW0 : W ≠ 0 := hW.ne_zero
  have h1 : ∀ a ∈ W.divisors, Real.log (a : ℝ) / (a.totient : ℝ) =
      ∑ p ∈ a.primeFactors, Real.log (p : ℝ) / (a.totient : ℝ) := by
    intro a ha
    have hsq : Squarefree a := TZPS.squarefree_of_dvd hW (Nat.dvd_of_mem_divisors ha)
    rw [blk3_log_sq a hsq, Finset.sum_div]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := W.primeFactors) (s' := fun p => W.divisors.filter (fun a => p ∣ a))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpW := Nat.dvd_of_mem_primeFactors hp
    have h2 : ∑ a ∈ W.divisors.filter (fun a => p ∣ a), Real.log (p : ℝ) / (a.totient : ℝ) =
        Real.log (p : ℝ) *
          ∑ a ∈ W.divisors.filter (fun a => p ∣ a), (1 : ℝ) / (a.totient : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [h2, blk3_sum_dvd_p hW hpp hpW]
    ring
  · intro a p
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨haW, _⟩, hp, hpa, _⟩
      exact ⟨⟨⟨haW, hW0⟩, hpa⟩, hp, dvd_trans hpa haW, hW0⟩
    · rintro ⟨⟨⟨haW, _⟩, hpa⟩, hp, _, _⟩
      exact ⟨⟨haW, hW0⟩, hp, hpa, fun h => hW0 (Nat.eq_zero_of_zero_dvd (h ▸ haW))⟩

private theorem blk3_two_le_log {y : ℝ} (hy : 10 ≤ y) : 2 ≤ Real.log y := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h4 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

private theorem blk3_S_bound : ∃ A : ℝ, 0 < A ∧ ∀ D : ℕ, 9 ≤ D →
    ∑ a ∈ (primorial D).divisors, (1 : ℝ) / (a.totient : ℝ) ≤ A * Real.log ((D : ℝ) + 1) := by
  obtain ⟨C0, hC0, hharm, _⟩ := TZPS.exists_sqf_div_totient_bound
  refine ⟨8 + 2 * C0, by linarith, ?_⟩
  intro D hD
  have hW : Squarefree (primorial D) := squarefree_primorial D
  have hW0 : primorial D ≠ 0 := hW.ne_zero
  have hS0 : (0 : ℝ) ≤ ∑ a ∈ (primorial D).divisors, (1 : ℝ) / (a.totient : ℝ) :=
    Finset.sum_nonneg (fun a _ => by positivity)
  have hD9 : (9 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hL : (2 : ℝ) ≤ Real.log ((D : ℝ) + 1) := blk3_two_le_log (by linarith)
  have hM1 : 1 ≤ (D + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hlogM : Real.log (((D + 1) ^ 4 : ℕ) : ℝ) = 4 * Real.log ((D : ℝ) + 1) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow]
    norm_num
  have hsplit := (Finset.sum_filter_add_sum_filter_not (primorial D).divisors
    (fun a => a ≤ (D + 1) ^ 4) (fun a => (1 : ℝ) / (a.totient : ℝ))).symm
  have hsmall : ∑ a ∈ (primorial D).divisors.filter (fun a => a ≤ (D + 1) ^ 4),
      (1 : ℝ) / (a.totient : ℝ) ≤ 4 * Real.log ((D : ℝ) + 1) + C0 := by
    have h := hharm ((D + 1) ^ 4) hM1
    rw [hlogM] at h
    refine le_trans ?_ h
    unfold TZPS.sqfHarmonic
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
      obtain ⟨⟨haW, _⟩, haM⟩ := ha
      have ha0 : a ≠ 0 := fun h => hW0 (Nat.eq_zero_of_zero_dvd (h ▸ haW))
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr ha0, haM⟩, TZPS.squarefree_of_dvd hW haW,
        Nat.coprime_one_right a⟩
    · intro a _ _
      positivity
  have hlarge : ∑ a ∈ (primorial D).divisors.filter (fun a => ¬ a ≤ (D + 1) ^ 4),
      (1 : ℝ) / (a.totient : ℝ) ≤
      (∑ a ∈ (primorial D).divisors, Real.log (a : ℝ) / (a.totient : ℝ)) /
        (4 * Real.log ((D : ℝ) + 1)) := by
    rw [Finset.sum_div]
    calc _ ≤ ∑ a ∈ (primorial D).divisors.filter (fun a => ¬ a ≤ (D + 1) ^ 4),
          Real.log (a : ℝ) / (a.totient : ℝ) / (4 * Real.log ((D : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro a ha
          simp only [Finset.mem_filter] at ha
          have haM : (D + 1) ^ 4 < a := by omega
          have hlogA : 4 * Real.log ((D : ℝ) + 1) ≤ Real.log (a : ℝ) := by
            rw [← hlogM]
            exact Real.log_le_log (by positivity) (by exact_mod_cast haM.le)
          have hpos : 0 < 4 * Real.log ((D : ℝ) + 1) := by linarith
          have ha0 : 0 < a := by omega
          have hta : (0 : ℝ) < (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha0
          rw [div_div, div_le_div_iff₀ hta (by positivity)]
          nlinarith
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro a ha _
          have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
          have : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha0)
          positivity
  have hlogsum := blk3_log_sum (primorial D) hW
  rw [primeFactors_primorial] at hlogsum
  have hmert := blk3_mertens_up D (by omega)
  have hmert2 : ∑ p ∈ Nat.primesLE D, Real.log (p : ℝ) / (p : ℝ) ≤
      2 * Real.log ((D : ℝ) + 1) := by
    have h1 : Real.log (D : ℝ) ≤ Real.log ((D : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log 4 ≤ Real.log ((D : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have h3 : (∑ a ∈ (primorial D).divisors, Real.log (a : ℝ) / (a.totient : ℝ)) /
      (4 * Real.log ((D : ℝ) + 1)) ≤
      (∑ a ∈ (primorial D).divisors, (1 : ℝ) / (a.totient : ℝ)) / 2 := by
    rw [hlogsum, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : ∑ a ∈ (primorial D).divisors, (1 : ℝ) / (a.totient : ℝ) ≤
      8 * Real.log ((D : ℝ) + 1) + 2 * C0 := by
    linarith
  nlinarith

/-! ### Lower bound for `G` -/

private theorem blk3_G_lower (W R : ℕ) (hW : Squarefree W) :
    blk3_G 1 R ≤ (∑ a ∈ W.divisors, (1 : ℝ) / (a.totient : ℝ)) * blk3_G W R := by
  have hW0 : W ≠ 0 := hW.ne_zero
  rw [blk3_G_eq, blk3_G_eq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * q.2) ↑(W.divisors ×ˢ blk3_supp W R) := by
    rintro ⟨f, m⟩ hfm ⟨f', m'⟩ hfm' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at hfm hfm'
    simp only at heq
    have hcm : Nat.Coprime m W := (blk3_mem_supp.mp hfm.2).2.2
    have hcm' : Nat.Coprime m' W := (blk3_mem_supp.mp hfm'.2).2.2
    have hgf : Nat.gcd (f * m) W = f := by
      rw [Nat.Coprime.gcd_mul_right_cancel f hcm, Nat.gcd_eq_left hfm.1.1]
    have hgf' : Nat.gcd (f' * m') W = f' := by
      rw [Nat.Coprime.gcd_mul_right_cancel f' hcm', Nat.gcd_eq_left hfm'.1.1]
    have hff : f = f' := by rw [← hgf, ← hgf', heq]
    subst hff
    have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfm.1.1 (Nat.pos_of_ne_zero hW0)
    have hmm : m = m' := Nat.eq_of_mul_eq_mul_left hf0 heq
    rw [hmm]
  have hterm : ∀ q ∈ W.divisors ×ˢ blk3_supp W R,
      (1 : ℝ) / (q.1.totient : ℝ) * ((1 : ℝ) / (q.2.totient : ℝ)) =
        (1 : ℝ) / ((q.1 * q.2).totient : ℝ) := by
    rintro ⟨f, m⟩ hq
    simp only [Finset.mem_product, Nat.mem_divisors] at hq
    have hcm : Nat.Coprime f m :=
      Nat.Coprime.coprime_dvd_left hq.1.1 (blk3_mem_supp.mp hq.2).2.2.symm
    simp only
    rw [Nat.totient_mul hcm]
    push_cast
    rw [one_div_mul_one_div]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_image (f := fun e : ℕ => (1 : ℝ) / (e.totient : ℝ)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [blk3_mem_supp] at hn
    obtain ⟨⟨hn1, hnR⟩, hnsq, _⟩ := hn
    rw [Finset.mem_image]
    refine ⟨(Nat.gcd n W, n / Nat.gcd n W), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      have hg0 : 0 < Nat.gcd n W := Nat.gcd_pos_of_pos_left W (by omega)
      have hgn : Nat.gcd n W ∣ n := Nat.gcd_dvd_left n W
      refine ⟨⟨Nat.gcd_dvd_right n W, hW0⟩, ?_⟩
      rw [blk3_mem_supp]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg0
      · exact le_trans (Nat.div_le_self n _) hnR
      · exact TZPS.squarefree_of_dvd hnsq (Nat.div_dvd_of_dvd hgn)
      · apply Nat.coprime_of_dvd
        intro k hk hkd hkW
        have hkn : k ∣ n := dvd_trans hkd (Nat.div_dvd_of_dvd hgn)
        have hkg : k ∣ Nat.gcd n W := Nat.dvd_gcd hkn hkW
        have hkk : k * k ∣ n := by
          have := Nat.mul_dvd_mul hkg hkd
          rwa [Nat.mul_div_cancel' hgn] at this
        exact hk.one_lt.ne' (Nat.isUnit_iff.mp (hnsq k hkk))
    · simp only
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n W)
  · intro e _ _
    positivity

/-- Selberg upper-bound sieve on an interval for the primes of `[P, Q]`. -/
theorem sieve_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q x z : ℝ, 10 ≤ P → P ≤ Q → Q ^ 40 ≤ z → 0 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + z⌋₊, roughInd P Q n ≤ C * z * (Real.log P / Real.log Q) := by
  obtain ⟨A, hA, hSb⟩ := blk3_S_bound
  obtain ⟨Ch, hCh, happrox⟩ := TZPS.sqfHarmonic_approx (W := 1) le_rfl
  refine ⟨16 * A + 2 + 2 * Ch, by positivity, ?_⟩
  intro P Q x z hP hPQ hz hx
  have hQ10 : (10 : ℝ) ≤ Q := le_trans hP hPQ
  have hP0 : (0 : ℝ) < P := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hl : (2 : ℝ) ≤ Real.log P := blk3_two_le_log hP
  have hL : (2 : ℝ) ≤ Real.log Q := blk3_two_le_log hQ10
  have hlL : Real.log P ≤ Real.log Q := Real.log_le_log hP0 hPQ
  have hLpos : (0 : ℝ) < Real.log Q := by linarith
  have hz0 : (0 : ℝ) ≤ z := le_trans (by positivity) hz
  have hr0 : (0 : ℝ) ≤ Real.log P / Real.log Q := div_nonneg (by linarith) hLpos.le
  have hzQ : Q ^ 2 ≤ z * (Real.log P / Real.log Q) := by
    rw [mul_div_assoc', le_div_iff₀ hLpos]
    have h1 : Real.log Q ≤ Q := by
      have := Real.add_one_le_exp (Real.log Q)
      rw [Real.exp_log hQ0] at this
      linarith
    have h2 : Q ^ 3 ≤ Q ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : Q ^ 2 * Real.log Q ≤ Q ^ 3 := by
      have : Q ^ 3 = Q ^ 2 * Q := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 ≤ z * (Real.log P - 1) := mul_nonneg hz0 (by linarith)
    linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = ⌈P⌉₊ - 1 := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌊Q⌋₊ := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℕ, a = ⌊x⌋₊ := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = ⌊x + z⌋₊ := ⟨_, rfl⟩
  rw [← hadef, ← hbdef]
  have hceil : 10 ≤ ⌈P⌉₊ := by
    have h1 : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
    have h2 : (10 : ℝ) ≤ (⌈P⌉₊ : ℝ) := le_trans hP h1
    exact_mod_cast h2
  have hD9 : 9 ≤ D := by omega
  have hD1 : (D : ℝ) + 1 = (⌈P⌉₊ : ℝ) := by
    have : D + 1 = ⌈P⌉₊ := by omega
    exact_mod_cast this
  have hDP : (D : ℝ) + 1 < P + 1 := by
    rw [hD1]
    exact Nat.ceil_lt_add_one hP0.le
  have hR10 : 10 ≤ R := by
    rw [hRdef]
    exact Nat.le_floor (by exact_mod_cast hQ10)
  have hR1 : 1 ≤ R := by omega
  have hRQ : (R : ℝ) ≤ Q := by
    rw [hRdef]
    exact Nat.floor_le hQ0.le
  have hRQ2 : Q < (R : ℝ) + 1 := by
    rw [hRdef]
    exact Nat.lt_floor_add_one Q
  have hab : a ≤ b := by
    rw [hadef, hbdef]
    exact Nat.floor_mono (by linarith)
  have hba : (b : ℝ) - (a : ℝ) ≤ z + 1 := by
    have h1 : (b : ℝ) ≤ x + z := by
      rw [hbdef]
      exact Nat.floor_le (by linarith)
    have h2 : x < (a : ℝ) + 1 := by
      rw [hadef]
      exact Nat.lt_floor_add_one x
    linarith
  have hf : ∀ n, roughInd P Q n ≤
      (∑ d ∈ (blk3_supp (primorial D) R).filter (fun d => d ∣ n),
        blk3_lam (primorial D) R d) ^ 2 := by
    intro n
    unfold roughInd
    split_ifs with hn
    · have hfilt : (blk3_supp (primorial D) R).filter (fun d => d ∣ n) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hdn⟩
          by_contra hd1
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
          obtain ⟨⟨hd1', hdR⟩, _, hcop⟩ := blk3_mem_supp.mp hd
          have hpW : Nat.Coprime p (primorial D) := Nat.Coprime.coprime_dvd_left hpd hcop
          have hDp : D < p := blk3_coprime_primorial.mp hpW p hp dvd_rfl
          have hPp : P ≤ (p : ℝ) := by
            have : ⌈P⌉₊ ≤ p := by omega
            exact Nat.ceil_le.mp this
          have hpQ : (p : ℝ) ≤ Q := by
            have h1 : p ≤ d := Nat.le_of_dvd (by omega) hpd
            have h2 : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans h1 hdR
            linarith
          exact hn p hp hPp hpQ (dvd_trans hpd hdn)
        · rintro rfl
          exact ⟨blk3_one_mem hR1, one_dvd n⟩
      rw [hfilt, Finset.sum_singleton, blk3_lam_one (primorial D) R hR1]
      norm_num
    · positivity
  have hsel := blk3_selberg_bound (primorial D) R a b hR1 hab (fun n => roughInd P Q n) hf
  have htriv : ∑ n ∈ Finset.Ioc a b, roughInd P Q n ≤ (b : ℝ) - (a : ℝ) := by
    calc ∑ n ∈ Finset.Ioc a b, roughInd P Q n ≤ ∑ n ∈ Finset.Ioc a b, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n _
          unfold roughInd
          split_ifs <;> norm_num
      _ = (b : ℝ) - (a : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hab]
  have hG := blk3_G_pos (primorial D) R hR1
  have hGl := blk3_G_lower (primorial D) R (squarefree_primorial D)
  have hS := hSb D hD9
  have hS1 : (1 : ℝ) ≤ ∑ a ∈ (primorial D).divisors, (1 : ℝ) / (a.totient : ℝ) := by
    have h := Finset.single_le_sum (f := fun a : ℕ => (1 : ℝ) / (a.totient : ℝ))
      (fun a _ => by positivity)
      (Nat.mem_divisors.mpr ⟨one_dvd (primorial D), (squarefree_primorial D).ne_zero⟩)
    simpa using h
  have hlogD : Real.log ((D : ℝ) + 1) ≤ 2 * Real.log P := by
    have h1 : Real.log ((D : ℝ) + 1) ≤ Real.log (2 * P) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * P) = Real.log 2 + Real.log P :=
      Real.log_mul (by norm_num) hP0.ne'
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hS2 : ∑ a ∈ (primorial D).divisors, (1 : ℝ) / (a.totient : ℝ) ≤
      2 * A * Real.log P := by
    have := mul_le_mul_of_nonneg_left hlogD hA.le
    linarith
  have hharm : Real.log (R : ℝ) - Ch ≤ blk3_G 1 R := by
    have h := happrox R hR1
    rw [blk3_G_eq]
    have hh : TZPS.sqfHarmonic 1 R = ∑ d ∈ blk3_supp 1 R, (1 : ℝ) / (d.totient : ℝ) := rfl
    rw [← hh]
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
    rw [abs_le] at h
    linarith
  rcases le_or_gt (2 * Ch) (Real.log (R : ℝ)) with hcase | hcase
  · have hR2 : Q / 2 ≤ (R : ℝ) := by linarith
    have hlogR : Real.log Q / 2 ≤ Real.log (R : ℝ) := by
      have h1 : Real.log (Q / 2) ≤ Real.log (R : ℝ) := Real.log_le_log (by positivity) hR2
      have h2 : Real.log (Q / 2) = Real.log Q - Real.log 2 :=
        Real.log_div hQ0.ne' (by norm_num)
      have h3 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      linarith
    have hG8 : Real.log Q ≤ blk3_G (primorial D) R * (8 * A * Real.log P) := by
      have h1 : Real.log (R : ℝ) / 2 ≤
          (∑ a ∈ (primorial D).divisors, (1 : ℝ) / (a.totient : ℝ)) *
            blk3_G (primorial D) R := by
        linarith
      have h2 : (∑ a ∈ (primorial D).divisors, (1 : ℝ) / (a.totient : ℝ)) *
          blk3_G (primorial D) R ≤ (2 * A * Real.log P) * blk3_G (primorial D) R :=
        mul_le_mul_of_nonneg_right hS2 hG.le
      linarith
    have hmain : ((b : ℝ) - (a : ℝ)) / blk3_G (primorial D) R ≤
        16 * A * z * (Real.log P / Real.log Q) := by
      rw [div_le_iff₀ hG]
      have hr : Real.log P / Real.log Q * Real.log Q = Real.log P :=
        div_mul_cancel₀ _ hLpos.ne'
      have key : 2 * z * Real.log Q ≤
          16 * A * z * (Real.log P / Real.log Q) * blk3_G (primorial D) R * Real.log Q := by
        calc 2 * z * Real.log Q ≤ 2 * z * (blk3_G (primorial D) R * (8 * A * Real.log P)) :=
              mul_le_mul_of_nonneg_left hG8 (by linarith)
          _ = 16 * A * z * (Real.log P / Real.log Q * Real.log Q) *
                blk3_G (primorial D) R := by
              rw [hr]
              ring
          _ = 16 * A * z * (Real.log P / Real.log Q) * blk3_G (primorial D) R *
                Real.log Q := by ring
      have h2z : 2 * z ≤ 16 * A * z * (Real.log P / Real.log Q) * blk3_G (primorial D) R :=
        le_of_mul_le_mul_right key hLpos
      have hz1 : (b : ℝ) - (a : ℝ) ≤ 2 * z := by
        have : (1 : ℝ) ≤ z := by
          have : (1 : ℝ) ≤ Q ^ 40 := one_le_pow₀ (by linarith)
          linarith
        linarith
      linarith
    have hRsq : (R : ℝ) ^ 2 ≤ z * (Real.log P / Real.log Q) := by
      have : (R : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hRQ 2
      linarith
    have hzr : 0 ≤ z * (Real.log P / Real.log Q) := mul_nonneg hz0 hr0
    calc ∑ n ∈ Finset.Ioc a b, roughInd P Q n
        ≤ ((b : ℝ) - (a : ℝ)) / blk3_G (primorial D) R + (R : ℝ) ^ 2 := hsel
      _ ≤ 16 * A * z * (Real.log P / Real.log Q) + z * (Real.log P / Real.log Q) := by linarith
      _ ≤ (16 * A + 2 + 2 * Ch) * z * (Real.log P / Real.log Q) := by
          have := mul_nonneg hCh.le hzr
          linarith
  · have hLQ : Real.log Q < 1 + 2 * Ch := by
      have h1 : Real.log Q ≤ Real.log (2 * (R : ℝ)) :=
        Real.log_le_log hQ0 (by linarith)
      have h2 : Real.log (2 * (R : ℝ)) = Real.log 2 + Real.log (R : ℝ) :=
        Real.log_mul (by norm_num) (by positivity)
      have h3 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      linarith
    have hCr : 2 ≤ (16 * A + 2 + 2 * Ch) * (Real.log P / Real.log Q) := by
      rw [mul_div_assoc', le_div_iff₀ hLpos]
      have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 16 * A + 2 + 2 * Ch)
      linarith
    have hz1 : (1 : ℝ) ≤ z := by
      have : (1 : ℝ) ≤ Q ^ 40 := one_le_pow₀ (by linarith)
      linarith
    calc ∑ n ∈ Finset.Ioc a b, roughInd P Q n ≤ (b : ℝ) - (a : ℝ) := htriv
      _ ≤ 2 * z := by linarith
      _ ≤ (16 * A + 2 + 2 * Ch) * (Real.log P / Real.log Q) * z :=
          mul_le_mul_of_nonneg_right hCr hz0
      _ = (16 * A + 2 + 2 * Ch) * z * (Real.log P / Real.log Q) := by ring

/-! ### The complement of the MR set -/

private theorem blk3_mrQ_mono {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁) (j k : ℕ)
    (hj : 1 ≤ j) (hjk : j ≤ k) : mrQ P₁ Q₁ j ≤ mrQ P₁ Q₁ k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have h1 := (mr_scale_order hP hPQ k (le_trans hj hjk)).2.2.1
    have h2 := (mr_scale_order hP hPQ (k + 1) (by omega)).2.1
    linarith

private theorem blk3_one_sub_mrInd_le (P₁ Q₁ Y : ℝ) (n : ℕ) :
    1 - mrInd P₁ Q₁ Y n ≤
      ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), roughInd (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) n := by
  have hnn : ∀ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), 0 ≤ roughInd (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) n := by
    intro j _
    unfold roughInd
    split_ifs <;> norm_num
  unfold mrInd
  split_ifs with hS
  · rw [sub_self]
    exact Finset.sum_nonneg hnn
  · rw [sub_zero]
    unfold mrSet at hS
    push Not at hS
    obtain ⟨j, hj, hjp⟩ := hS
    have hr : roughInd (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) n = 1 := by
      unfold roughInd
      split_ifs
      rfl
    calc (1 : ℝ) = roughInd (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) n := hr.symm
      _ ≤ _ := Finset.single_le_sum hnn hj

/-- Density of the complement of the MR set on an interval (MRT Lemma 2.2). -/
theorem sieve_mrSet :
    ∃ C : ℝ, 0 < C ∧ ∀ P₁ Q₁ Y x z : ℝ, 10 ≤ P₁ → P₁ ≤ Q₁ → mrT0 P₁ Q₁ Y ^ 40 ≤ z → 0 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + z⌋₊, (1 - mrInd P₁ Q₁ Y n) ≤
        C * z * (Real.log P₁ / Real.log Q₁) := by
  obtain ⟨C, hC, hsieve⟩ := sieve_interval
  refine ⟨2 * C, by positivity, ?_⟩
  intro P₁ Q₁ Y x z hP hPQ hz hx
  have he : Real.exp 1 ≤ P₁ := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hlogQ : 0 < Real.log Q₁ := Real.log_pos (by linarith)
  have hlogP : 0 < Real.log P₁ := Real.log_pos (by linarith)
  have hr0 : 0 ≤ Real.log P₁ / Real.log Q₁ := div_nonneg hlogP.le hlogQ.le
  have hz0 : 0 ≤ z := le_trans (by unfold mrT0 mrQ; positivity) hz
  have hj : ∀ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y),
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + z⌋₊, roughInd (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) n ≤
        C * z * (Real.log P₁ / Real.log Q₁) * ((j : ℝ) ^ 2)⁻¹ := by
    intro j hjJ
    rw [Finset.mem_Icc] at hjJ
    obtain ⟨h1, h2, _, h4⟩ := mr_scale_order he hPQ j hjJ.1
    have hQj : mrQ P₁ Q₁ j ≤ mrT0 P₁ Q₁ Y := blk3_mrQ_mono he hPQ j _ hjJ.1 hjJ.2
    have hQj0 : 0 ≤ mrQ P₁ Q₁ j := (Real.exp_pos _).le
    have hz' : mrQ P₁ Q₁ j ^ 40 ≤ z := le_trans (pow_le_pow_left₀ hQj0 hQj 40) hz
    have hs := hsieve (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) x z (by linarith) h2 hz' hx
    rw [h4] at hs
    refine le_trans hs (le_of_eq ?_)
    have hj0 : (j : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjJ.1
      linarith
    field_simp
  have hsq : ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have hIcc : Finset.Icc 1 (mrJ P₁ Q₁ Y) = Finset.Ioo 0 (mrJ P₁ Q₁ Y + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ioo]
      omega
    rw [hIcc]
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (mrJ P₁ Q₁ Y + 1)
    norm_num at h
    exact h
  calc ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + z⌋₊, (1 - mrInd P₁ Q₁ Y n)
      ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + z⌋₊, ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y),
          roughInd (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) n :=
        Finset.sum_le_sum (fun n _ => blk3_one_sub_mrInd_le P₁ Q₁ Y n)
    _ = ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + z⌋₊,
          roughInd (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) n := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y),
          C * z * (Real.log P₁ / Real.log Q₁) * ((j : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hj
    _ = C * z * (Real.log P₁ / Real.log Q₁) *
          ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), ((j : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ C * z * (Real.log P₁ / Real.log Q₁) * 2 := by
        apply mul_le_mul_of_nonneg_left hsq
        positivity
    _ = 2 * C * z * (Real.log P₁ / Real.log Q₁) := by ring

end
end Mr2016
