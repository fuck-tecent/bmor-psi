import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base

namespace GreenTao
noncomputable section
open Finset BigOperators

/-! Gate-1: exact identities of the diagonalised Selberg weights. -/

private theorem blk6_mem_supp {W R d : ℕ} :
    d ∈ selbergSupp W R ↔ (1 ≤ d ∧ d ≤ R) ∧ Squarefree d ∧ Nat.Coprime d W := by
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]

private theorem blk6_supp_of_dvd {W R d e : ℕ} (he : e ∈ selbergSupp W R) (hde : d ∣ e) :
    d ∈ selbergSupp W R := by
  rw [blk6_mem_supp] at he ⊢
  obtain ⟨⟨he1, heR⟩, hsq, hcop⟩ := he
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := Nat.eq_zero_of_zero_dvd hde
    omega
  exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0, le_trans (Nat.le_of_dvd (by omega) hde) heR⟩,
    TZPS.squarefree_of_dvd hsq hde, Nat.Coprime.coprime_dvd_left hde hcop⟩

private theorem blk6_pos {W R d : ℕ} (hd : d ∈ selbergSupp W R) : 0 < d := by
  rw [blk6_mem_supp] at hd
  omega

private theorem blk6_totient_pos {W R d : ℕ} (hd : d ∈ selbergSupp W R) :
    (0 : ℝ) < (d.totient : ℝ) := by
  have := blk6_pos hd
  exact_mod_cast Nat.totient_pos.mpr this

private theorem blk6_G_eq (W R : ℕ) :
    selbergG W R = ∑ d ∈ selbergSupp W R, (1 : ℝ) / (d.totient : ℝ) := rfl

private theorem blk6_one_mem {W R : ℕ} (hR : 1 ≤ R) : (1 : ℕ) ∈ selbergSupp W R := by
  rw [blk6_mem_supp]
  exact ⟨⟨le_refl 1, hR⟩, squarefree_one, Nat.coprime_one_left W⟩

theorem selbergG_nonneg (W R : ℕ) : 0 ≤ selbergG W R := by
  rw [blk6_G_eq]
  exact Finset.sum_nonneg (fun d _ => by positivity)

theorem selbergG_pos (W R : ℕ) (hR : 1 ≤ R) : 0 < selbergG W R := by
  rw [blk6_G_eq]
  have := Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / (d.totient : ℝ))
    (fun d _ => by positivity) (blk6_one_mem (W := W) hR)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at this
  linarith

theorem selbergG_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ W R : ℕ, 1 ≤ R →
    selbergG W R ≤ Real.log (R : ℝ) + C₀ := by
  obtain ⟨C0, hC0, hbound, _⟩ := TZPS.exists_sqf_div_totient_bound
  refine ⟨C0, by linarith, fun W R hR => ?_⟩
  have hsub : selbergSupp W R ⊆ selbergSupp 1 R := by
    intro d hd
    rw [blk6_mem_supp] at hd ⊢
    exact ⟨hd.1, hd.2.1, Nat.coprime_one_right d⟩
  calc selbergG W R ≤ selbergG 1 R := by
        rw [blk6_G_eq, blk6_G_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    _ = TZPS.sqfHarmonic 1 R := rfl
    _ ≤ Real.log (R : ℝ) + C0 := hbound R hR

theorem selbergLam_eq_zero (W R d : ℕ) (hd : d ∉ selbergSupp W R) :
    selbergLam W R d = 0 := by
  unfold selbergLam
  rw [Finset.sum_eq_zero, mul_zero]
  intro e he
  rw [Finset.mem_filter] at he
  exact absurd (blk6_supp_of_dvd he.1 he.2) hd

/-- `μ e * z e = 1 / (φ e * G)` on the support. -/
private theorem blk6_mu_mul_z {W R e : ℕ} (he : e ∈ selbergSupp W R) :
    (ArithmeticFunction.moebius e : ℝ) * selbergZ W R e =
      1 / ((e.totient : ℝ) * selbergG W R) := by
  unfold selbergZ
  simp only [he, ↓reduceIte]
  have hμ := TZPS.moebius_sq_of_squarefree (blk6_mem_supp.mp he).2.1
  rw [← mul_div_assoc, ← sq, hμ]

/-- (S1) -/
theorem selbergLam_one (W R : ℕ) (hR : 1 ≤ R) : selbergLam W R 1 = 1 := by
  have hG := selbergG_pos W R hR
  unfold selbergLam
  rw [Finset.filter_true_of_mem (fun e _ => one_dvd e), Nat.cast_one, one_mul]
  have h : ∀ e ∈ selbergSupp W R,
      (ArithmeticFunction.moebius (e / 1) : ℝ) * selbergZ W R e =
        (1 / (e.totient : ℝ)) / selbergG W R := by
    intro e he
    rw [Nat.div_one, blk6_mu_mul_z he, div_div]
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← blk6_G_eq, div_self hG.ne']

/-- `∑_{i ∣ n} μ i = [n = 1]`. -/
private theorem blk6_sum_moebius (n : ℕ) :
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

/-- The Mobius sum over the divisor interval `m ∣ d ∣ e`. -/
private theorem blk6_inner {W R e m : ℕ} (he : e ∈ selbergSupp W R) :
    ∑ d ∈ (selbergSupp W R).filter (fun d => m ∣ d ∧ d ∣ e),
      (ArithmeticFunction.moebius (e / d) : ℝ) = if e = m then 1 else 0 := by
  have he0 : 0 < e := blk6_pos he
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
    rw [hif, ← blk6_sum_moebius n, ← Nat.sum_div_divisors n]
    refine Finset.sum_nbij' (fun d => d / m) (fun t => m * t) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter] at hd
      obtain ⟨_, ⟨t, rfl⟩, hdvd⟩ := hd
      rw [Nat.mul_div_cancel_left t hm0, Nat.mem_divisors]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left hm0 hdvd, hn0.ne'⟩
    · intro t ht
      simp only [Nat.mem_divisors] at ht
      simp only [Finset.mem_filter]
      exact ⟨blk6_supp_of_dvd he (Nat.mul_dvd_mul_left m ht.1), dvd_mul_right m t,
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

/-- `1 / lcm(d, d') = (∑_{e ∣ gcd(d, d')} φ e) / (d d')`. -/
private theorem blk6_inv_lcm {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') :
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

/-- `∑_{f ∣ d} 1 / φ f = d / φ d` for squarefree `d`. -/
private theorem blk6_sum_inv_totient {d : ℕ} (hd : Squarefree d) :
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

/-- The lcm of two squarefree numbers is squarefree. -/
private theorem blk6_sq_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  have hl0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  rw [Nat.squarefree_iff_factorization_le_one hl0, Nat.factorization_lcm ha0 hb0]
  intro p
  rw [Finsupp.sup_apply]
  exact max_le ((Nat.squarefree_iff_factorization_le_one ha0).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb0).mp hb p)

/-- (S2) closed form. -/
theorem selbergLam_closed (W R d : ℕ) (hd : d ∈ selbergSupp W R) :
    selbergLam W R d = (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) / (d.totient : ℝ)) *
      TZPS.sqfHarmonic (d * W) (R / d) / selbergG W R := by
  obtain ⟨⟨hd1, _⟩, hdsq, hdcop⟩ := blk6_mem_supp.mp hd
  have hd0 : 0 < d := by omega
  have htd := blk6_totient_pos hd
  have key : ∑ e ∈ (selbergSupp W R).filter (fun e => d ∣ e),
      (ArithmeticFunction.moebius (e / d) : ℝ) * selbergZ W R e =
      ∑ m ∈ (Finset.Icc 1 (R / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m (d * W)),
        (ArithmeticFunction.moebius d : ℝ) / ((d.totient : ℝ) * selbergG W R) *
          ((1 : ℝ) / (m.totient : ℝ)) := by
    refine Finset.sum_nbij' (fun e => e / d) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter] at he
      obtain ⟨heS, ⟨m, rfl⟩⟩ := he
      rw [Nat.mul_div_cancel_left m hd0]
      obtain ⟨⟨he1, heR⟩, hesq, hecop⟩ := blk6_mem_supp.mp heS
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
      rw [blk6_mem_supp]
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
      have hsq := (blk6_mem_supp.mp heS).2.1
      have hcop : Nat.Coprime d m := (Nat.squarefree_mul_iff.mp hsq).1
      have hmsq : Squarefree m := (Nat.squarefree_mul_iff.mp hsq).2.2
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by
        have := blk6_pos heS
        rw [h, mul_zero] at this
        exact lt_irrefl 0 this)
      have htm : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm0
      unfold selbergZ
      simp only [heS, ↓reduceIte]
      rw [TZPS.moebius_mul_coprime hcop, Nat.totient_mul hcop]
      push_cast
      have hμm := TZPS.moebius_sq_of_squarefree hmsq
      have hG0 : selbergG W R = 0 ∨ selbergG W R ≠ 0 := eq_or_ne _ _
      rcases hG0 with hG0 | hG0
      · rw [hG0]
        simp
      · field_simp
        linear_combination hμm
  unfold selbergLam
  rw [key, ← Finset.mul_sum]
  unfold TZPS.sqfHarmonic
  rcases eq_or_ne (selbergG W R) 0 with hG0 | hG0
  · rw [hG0]
    simp
  · field_simp

/-- (S2) Selberg's bound. -/
theorem abs_selbergLam_le_one (W R d : ℕ) : |selbergLam W R d| ≤ 1 := by
  by_cases hd : d ∈ selbergSupp W R
  · obtain ⟨⟨hd1, hdR⟩, hdsq, hdcop⟩ := blk6_mem_supp.mp hd
    have hd0 : 0 < d := by omega
    have hR : 1 ≤ R := le_trans hd1 hdR
    have hG := selbergG_pos W R hR
    rw [selbergLam_closed W R d hd]
    set I := (Finset.Icc 1 (R / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m (d * W))
      with hI
    have hH : TZPS.sqfHarmonic (d * W) (R / d) = ∑ m ∈ I, (1 : ℝ) / (m.totient : ℝ) := rfl
    set H := TZPS.sqfHarmonic (d * W) (R / d) with hHdef
    have hH0 : 0 ≤ H := by
      rw [hH]
      exact Finset.sum_nonneg (fun m _ => by positivity)
    have htd := blk6_totient_pos hd
    have hkey : ((d : ℝ) / (d.totient : ℝ)) * H ≤ selbergG W R := by
      rw [← blk6_sum_inv_totient hdsq, hH, Finset.sum_mul_sum, ← Finset.sum_product']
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
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun e : ℕ => (1 : ℝ) / (e.totient : ℝ)) hinj,
        blk6_G_eq]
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
        rw [blk6_mem_supp]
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
      _ ≤ selbergG W R := hkey
  · rw [selbergLam_eq_zero W R d hd, abs_zero]
    exact zero_le_one

/-- Mobius inversion: `∑_{m ∣ d} λ d / d = z m`. -/
theorem selberg_dvd_sum (W R m : ℕ) :
    ∑ d ∈ (selbergSupp W R).filter (fun d => m ∣ d), selbergLam W R d / (d : ℝ) =
      selbergZ W R m := by
  have h1 : ∀ d ∈ (selbergSupp W R).filter (fun d => m ∣ d), selbergLam W R d / (d : ℝ) =
      ∑ e ∈ (selbergSupp W R).filter (fun e => d ∣ e),
        (ArithmeticFunction.moebius (e / d) : ℝ) * selbergZ W R e := by
    intro d hd
    rw [Finset.mem_filter] at hd
    have hd0 : (d : ℝ) ≠ 0 := by
      have := blk6_pos hd.1
      positivity
    unfold selbergLam
    field_simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := selbergSupp W R)
    (s' := fun e => (selbergSupp W R).filter (fun d => m ∣ d ∧ d ∣ e))]
  · have h2 : ∀ e ∈ selbergSupp W R,
        ∑ d ∈ (selbergSupp W R).filter (fun d => m ∣ d ∧ d ∣ e),
          (ArithmeticFunction.moebius (e / d) : ℝ) * selbergZ W R e =
        if e = m then selbergZ W R e else 0 := by
      intro e he
      rw [← Finset.sum_mul, blk6_inner he]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    by_cases hm : m ∈ selbergSupp W R
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte, selbergZ]
  · intro d e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hmd⟩, he, hde⟩
      exact ⟨⟨hd, hmd, hde⟩, he⟩
    · rintro ⟨⟨hd, hmd, hde⟩, he⟩
      exact ⟨⟨hd, hmd⟩, he, hde⟩

/-- Exact orthogonality of the Selberg weights. -/
theorem selberg_orthogonal (W R d : ℕ) (hd : d ∈ selbergSupp W R) :
    ∑ d' ∈ selbergSupp W R, selbergLam W R d' / (Nat.lcm d d' : ℝ) =
      if d = 1 then 1 / selbergG W R else 0 := by
  have hd0 := blk6_pos hd
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have h1 : ∀ d' ∈ selbergSupp W R, selbergLam W R d' / (Nat.lcm d d' : ℝ) =
      ∑ e ∈ (Nat.gcd d d').divisors,
        (1 / (d : ℝ)) * ((e.totient : ℝ) * (selbergLam W R d' / (d' : ℝ))) := by
    intro d' hd'
    have hd'0 := blk6_pos hd'
    have hd'R : (d' : ℝ) ≠ 0 := by positivity
    rw [← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_one_div (selbergLam W R d'),
      blk6_inv_lcm hd0 hd'0]
    field_simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := d.divisors)
    (s' := fun e => (selbergSupp W R).filter (fun d' => e ∣ d'))]
  · have h2 : ∀ e ∈ d.divisors,
        ∑ d' ∈ (selbergSupp W R).filter (fun d' => e ∣ d'),
          (1 / (d : ℝ)) * ((e.totient : ℝ) * (selbergLam W R d' / (d' : ℝ))) =
        (1 / (d : ℝ)) * ((ArithmeticFunction.moebius e : ℝ) / selbergG W R) := by
      intro e he
      rw [← Finset.mul_sum, ← Finset.mul_sum, selberg_dvd_sum]
      have heS : e ∈ selbergSupp W R := blk6_supp_of_dvd hd (Nat.dvd_of_mem_divisors he)
      have ht := blk6_totient_pos heS
      unfold selbergZ
      simp only [heS, ↓reduceIte]
      rcases eq_or_ne (selbergG W R) 0 with hG0 | hG0
      · rw [hG0]
        simp
      · field_simp
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.sum_div, blk6_sum_moebius]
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

/-- (S3) exact diagonalisation. -/
theorem selberg_quadform (W R : ℕ) (hR : 1 ≤ R) :
    ∑ d ∈ selbergSupp W R, ∑ d' ∈ selbergSupp W R,
      selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ) = 1 / selbergG W R := by
  have h : ∀ d ∈ selbergSupp W R, ∑ d' ∈ selbergSupp W R,
      selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ) =
      selbergLam W R d * (if d = 1 then 1 / selbergG W R else 0) := by
    intro d hd
    rw [← selberg_orthogonal W R d hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d' _
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_eq_single 1]
  · simp [selbergLam_one W R hR]
  · intro d _ hd1
    simp [hd1]
  · intro h1
    exact absurd (blk6_one_mem hR) h1

/-- Restricted bilinear sums in diagonal form. -/
theorem selberg_restricted_eq (W R a a' : ℕ) :
    ∑ d ∈ (selbergSupp W R).filter (fun d => a ∣ d),
      ∑ d' ∈ (selbergSupp W R).filter (fun d' => a' ∣ d'),
        selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ) =
      ∑ e ∈ selbergSupp W R, (e.totient : ℝ) *
        selbergZ W R (Nat.lcm e a) * selbergZ W R (Nat.lcm e a') := by
  set A := (selbergSupp W R).filter (fun d => a ∣ d) with hA
  set A' := (selbergSupp W R).filter (fun d' => a' ∣ d') with hA'
  have h1 : ∀ d ∈ A, ∑ d' ∈ A', selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ) =
      ∑ e ∈ d.divisors, ∑ d' ∈ A'.filter (fun d' => e ∣ d'),
        (e.totient : ℝ) * (selbergLam W R d / (d : ℝ)) * (selbergLam W R d' / (d' : ℝ)) := by
    intro d hd
    have hdS : d ∈ selbergSupp W R := (Finset.mem_filter.mp hd).1
    have hd0 := blk6_pos hdS
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have step : ∀ d' ∈ A', selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ) =
        ∑ e ∈ (Nat.gcd d d').divisors,
          (e.totient : ℝ) * (selbergLam W R d / (d : ℝ)) * (selbergLam W R d' / (d' : ℝ)) := by
      intro d' hd'
      have hd'0 := blk6_pos (Finset.mem_filter.mp hd').1
      have hd'R : (d' : ℝ) ≠ 0 := by positivity
      rw [← Finset.sum_mul, ← Finset.sum_mul,
        div_eq_mul_one_div (selbergLam W R d * selbergLam W R d'), blk6_inv_lcm hd0 hd'0]
      field_simp
    rw [Finset.sum_congr rfl step]
    exact Finset.sum_comm' (fun d' e => by
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hd', he, _⟩
        exact ⟨⟨hd', dvd_trans he (Nat.gcd_dvd_right d d')⟩,
          dvd_trans he (Nat.gcd_dvd_left d d'), hd0.ne'⟩
      · rintro ⟨⟨hd', hed'⟩, hed, _⟩
        exact ⟨hd', Nat.dvd_gcd hed hed', (Nat.gcd_pos_of_pos_left d' hd0).ne'⟩)
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := selbergSupp W R) (s' := fun e => A.filter (fun d => e ∣ d))]
  · apply Finset.sum_congr rfl
    intro e _
    have hfa : A.filter (fun d => e ∣ d) =
        (selbergSupp W R).filter (fun d => Nat.lcm e a ∣ d) := by
      rw [hA, Finset.filter_filter]
      apply Finset.filter_congr
      intro d _
      rw [Nat.lcm_dvd_iff]
      exact And.comm
    have hfa' : A'.filter (fun d' => e ∣ d') =
        (selbergSupp W R).filter (fun d' => Nat.lcm e a' ∣ d') := by
      rw [hA', Finset.filter_filter]
      apply Finset.filter_congr
      intro d _
      rw [Nat.lcm_dvd_iff]
      exact And.comm
    rw [hfa, hfa', ← selberg_dvd_sum W R (Nat.lcm e a), ← selberg_dvd_sum W R (Nat.lcm e a'),
      mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d' _
    ring
  · intro d e
    simp only [hA, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdS, had⟩, hed, _⟩
      exact ⟨⟨⟨hdS, had⟩, hed⟩, blk6_supp_of_dvd hdS hed⟩
    · rintro ⟨⟨⟨hdS, had⟩, hed⟩, _⟩
      exact ⟨⟨hdS, had⟩, hed, (blk6_pos hdS).ne'⟩

/-- Totient inequality behind the restricted bound:
`φ e φ l φ (e / gcd e l) ≤ φ [e,a] φ [e,a']` with `l = [a,a']`. -/
private theorem blk6_totient_key {e a a' : ℕ} (he : Squarefree e) (hl : Squarefree (Nat.lcm a a'))
    (hL : Squarefree (Nat.lcm e a)) (hL' : Squarefree (Nat.lcm e a')) :
    e.totient * (Nat.lcm a a').totient * (e / Nat.gcd e (Nat.lcm a a')).totient ≤
      (Nat.lcm e a).totient * (Nat.lcm e a').totient := by
  set l := Nat.lcm a a' with hldef
  set u := Nat.gcd e l with hudef
  have he0 : e ≠ 0 := he.ne_zero
  have hl0 : l ≠ 0 := hl.ne_zero
  have hL0 : Nat.lcm e a ≠ 0 := hL.ne_zero
  have hL'0 : Nat.lcm e a' ≠ 0 := hL'.ne_zero
  have hlcm : Nat.lcm (Nat.lcm e a) (Nat.lcm e a') = Nat.lcm e l := by
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact Nat.lcm_dvd (Nat.dvd_lcm_left e l)
          (dvd_trans (Nat.dvd_lcm_left a a') (Nat.dvd_lcm_right e l))
      · exact Nat.lcm_dvd (Nat.dvd_lcm_left e l)
          (dvd_trans (Nat.dvd_lcm_right a a') (Nat.dvd_lcm_right e l))
    · apply Nat.lcm_dvd
      · exact dvd_trans (Nat.dvd_lcm_left e a) (Nat.dvd_lcm_left _ _)
      · exact Nat.lcm_dvd (dvd_trans (Nat.dvd_lcm_right e a) (Nat.dvd_lcm_left _ _))
          (dvd_trans (Nat.dvd_lcm_right e a') (Nat.dvd_lcm_right _ _))
  have h1 := TZPS.totient_lcm_mul_gcd hL hL'
  rw [hlcm] at h1
  have hegcd : e ∣ Nat.gcd (Nat.lcm e a) (Nat.lcm e a') :=
    Nat.dvd_gcd (Nat.dvd_lcm_left e a) (Nat.dvd_lcm_left e a')
  have hgpos : 0 < Nat.gcd (Nat.lcm e a) (Nat.lcm e a') :=
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hL0)
  have h3 : e.totient ≤ (Nat.gcd (Nat.lcm e a) (Nat.lcm e a')).totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hgpos) (Nat.totient_dvd_of_dvd hegcd)
  have h4 := TZPS.totient_lcm_mul_gcd he hl
  have hu_dvd : u ∣ e := Nat.gcd_dvd_left e l
  have hcop := TZPS.coprime_div_of_squarefree he hu_dvd
  have h5 : e.totient = u.totient * (e / u).totient := by
    rw [← Nat.totient_mul hcop, Nat.mul_div_cancel' hu_dvd]
  have hupos : 0 < u.totient :=
    Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left l (Nat.pos_of_ne_zero he0))
  have h6 : (Nat.lcm e l).totient = (e / u).totient * l.totient := by
    have h4' : (Nat.lcm e l).totient * u.totient = u.totient * ((e / u).totient * l.totient) := by
      rw [h4, h5]
      ring
    have := Nat.eq_of_mul_eq_mul_right hupos (h4'.trans (mul_comm _ _))
    exact this
  calc e.totient * l.totient * (e / u).totient
      = (Nat.lcm e l).totient * e.totient := by rw [h6]; ring
    _ ≤ (Nat.lcm e l).totient * (Nat.gcd (Nat.lcm e a) (Nat.lcm e a')).totient :=
        Nat.mul_le_mul_left _ h3
    _ = (Nat.lcm e a).totient * (Nat.lcm e a').totient := h1

/-- Pointwise bound on the diagonal terms. -/
private theorem blk6_pointwise {W R e a a' : ℕ} (he : e ∈ selbergSupp W R)
    (hl : Squarefree (Nat.lcm a a')) (hG : 0 < selbergG W R) :
    |(e.totient : ℝ) * selbergZ W R (Nat.lcm e a) * selbergZ W R (Nat.lcm e a')| ≤
      (1 / selbergG W R ^ 2) * ((1 / ((Nat.lcm a a').totient : ℝ)) *
        (1 / ((e / Nat.gcd e (Nat.lcm a a')).totient : ℝ))) := by
  have hRHS : 0 ≤ (1 / selbergG W R ^ 2) * ((1 / ((Nat.lcm a a').totient : ℝ)) *
      (1 / ((e / Nat.gcd e (Nat.lcm a a')).totient : ℝ))) := by positivity
  by_cases hL : Nat.lcm e a ∈ selbergSupp W R
  · by_cases hL' : Nat.lcm e a' ∈ selbergSupp W R
    · have hesq := (blk6_mem_supp.mp he).2.1
      have hLsq := (blk6_mem_supp.mp hL).2.1
      have hL'sq := (blk6_mem_supp.mp hL').2.1
      have hkey := blk6_totient_key hesq hl hLsq hL'sq
      have ht := blk6_totient_pos he
      have htL := blk6_totient_pos hL
      have htL' := blk6_totient_pos hL'
      have hl0 : 0 < Nat.lcm a a' := Nat.pos_of_ne_zero hl.ne_zero
      have htl : (0 : ℝ) < ((Nat.lcm a a').totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hl0
      have hq0 : 0 < e / Nat.gcd e (Nat.lcm a a') :=
        Nat.div_pos (Nat.le_of_dvd (blk6_pos he) (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_left _ (blk6_pos he))
      have htq : (0 : ℝ) < ((e / Nat.gcd e (Nat.lcm a a')).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hq0
      have hkeyR : (e.totient : ℝ) * ((Nat.lcm a a').totient : ℝ) *
          ((e / Nat.gcd e (Nat.lcm a a')).totient : ℝ) ≤
          ((Nat.lcm e a).totient : ℝ) * ((Nat.lcm e a').totient : ℝ) := by
        exact_mod_cast hkey
      have hμ1 : |(ArithmeticFunction.moebius (Nat.lcm e a) : ℝ)| = 1 := by
        have := TZPS.moebius_sq_of_squarefree hLsq
        rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs]
        simpa using this
      have hμ2 : |(ArithmeticFunction.moebius (Nat.lcm e a') : ℝ)| = 1 := by
        have := TZPS.moebius_sq_of_squarefree hL'sq
        rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs]
        simpa using this
      unfold selbergZ
      simp only [hL, hL', ↓reduceIte]
      rw [abs_mul, abs_mul, abs_div, abs_div, hμ1, hμ2, abs_of_pos ht,
        abs_of_pos (mul_pos htL hG), abs_of_pos (mul_pos htL' hG)]
      set φe := (e.totient : ℝ) with hφe
      set φL := ((Nat.lcm e a).totient : ℝ) with hφL
      set φL' := ((Nat.lcm e a').totient : ℝ) with hφL'
      set φl := ((Nat.lcm a a').totient : ℝ) with hφl
      set φq := ((e / Nat.gcd e (Nat.lcm a a')).totient : ℝ) with hφq
      set G := selbergG W R with hGdef
      have hG2 : (0 : ℝ) < G ^ 2 := by positivity
      have lhs_eq : φe * (1 / (φL * G)) * (1 / (φL' * G)) = φe / (φL * φL' * G ^ 2) := by
        field_simp
      have rhs_eq : 1 / G ^ 2 * (1 / φl * (1 / φq)) = 1 / (G ^ 2 * φl * φq) := by
        field_simp
      rw [lhs_eq, rhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      calc φe * (G ^ 2 * φl * φq) = G ^ 2 * (φe * φl * φq) := by ring
        _ ≤ G ^ 2 * (φL * φL') := mul_le_mul_of_nonneg_left hkeyR hG2.le
        _ = 1 * (φL * φL' * G ^ 2) := by ring
    · unfold selbergZ
      simp only [hL', ↓reduceIte, mul_zero, abs_zero]
      exact hRHS
  · unfold selbergZ
    simp only [hL, ↓reduceIte, mul_zero, zero_mul, abs_zero]
    exact hRHS

/-- Fiberwise sum over `gcd e l`. -/
private theorem blk6_fiber_sum (W R l : ℕ) (hl0 : l ≠ 0) :
    ∑ e ∈ selbergSupp W R, (1 : ℝ) / ((e / Nat.gcd e l).totient : ℝ) ≤
      (l.divisors.card : ℝ) * selbergG W R := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e => Nat.gcd e l) (t := l.divisors)
    (fun e _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e l, hl0⟩)]
  calc ∑ u ∈ l.divisors, ∑ e ∈ selbergSupp W R with Nat.gcd e l = u,
        (1 : ℝ) / ((e / Nat.gcd e l).totient : ℝ)
      ≤ ∑ _u ∈ l.divisors, selbergG W R := by
        apply Finset.sum_le_sum
        intro u _
        have hcongr : ∑ e ∈ selbergSupp W R with Nat.gcd e l = u,
            (1 : ℝ) / ((e / Nat.gcd e l).totient : ℝ) =
            ∑ e ∈ selbergSupp W R with Nat.gcd e l = u, (1 : ℝ) / ((e / u).totient : ℝ) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [(Finset.mem_filter.mp he).2]
        have hinj : Set.InjOn (fun e => e / u) ↑((selbergSupp W R).filter (fun e => Nat.gcd e l = u)) := by
          intro e₁ he₁ e₂ he₂ heq
          have h₁ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
          have h₂ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
          have hd1 : u ∣ e₁ := h₁.2 ▸ Nat.gcd_dvd_left e₁ l
          have hd2 : u ∣ e₂ := h₂.2 ▸ Nat.gcd_dvd_left e₂ l
          exact (Nat.div_left_inj hd1 hd2).mp heq
        rw [hcongr, ← Finset.sum_image (f := fun v : ℕ => (1 : ℝ) / (v.totient : ℝ)) hinj,
          blk6_G_eq]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          rw [Finset.mem_image] at hv
          obtain ⟨e, he, rfl⟩ := hv
          have he' := Finset.mem_filter.mp he
          have hd : u ∣ e := he'.2 ▸ Nat.gcd_dvd_left e l
          exact blk6_supp_of_dvd he'.1 (Nat.div_dvd_of_dvd hd)
        · intro v _ _
          positivity
    _ = (l.divisors.card : ℝ) * selbergG W R := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- `τ(l) / φ(l) ≤ ∏_{p ∣ l} 4 / p` for squarefree `l`. -/
private theorem blk6_tau_div_phi {l : ℕ} (hl : Squarefree l) :
    (l.divisors.card : ℝ) / (l.totient : ℝ) ≤ ∏ p ∈ l.primeFactors, (4 / (p : ℝ)) := by
  have hl0 : l ≠ 0 := hl.ne_zero
  have hcard : (l.divisors.card : ℝ) = ∏ p ∈ l.primeFactors, (2 : ℝ) := by
    rw [Nat.card_divisors hl0]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hl (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
    norm_num
  have hphi : (l.totient : ℝ) = ∏ p ∈ l.primeFactors, ((p : ℝ) - 1) := by
    rw [TZPS.totient_eq_prod_primeFactors hl hl0]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_le
    push_cast [this]
    ring
  rw [hcard, hphi, ← Finset.prod_div_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    apply div_nonneg <;> linarith
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Cancellation-preserving bound for restricted bilinear sums. -/
theorem selberg_restricted_le (W R a a' : ℕ) :
    |∑ d ∈ (selbergSupp W R).filter (fun d => a ∣ d),
      ∑ d' ∈ (selbergSupp W R).filter (fun d' => a' ∣ d'),
        selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ)| ≤
      (1 / selbergG W R) * ∏ p ∈ (Nat.lcm a a').primeFactors, (4 / (p : ℝ)) := by
  rw [selberg_restricted_eq]
  have hG0 := selbergG_nonneg W R
  have hprod : 0 ≤ ∏ p ∈ (Nat.lcm a a').primeFactors, (4 / (p : ℝ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hRHS : 0 ≤ (1 / selbergG W R) * ∏ p ∈ (Nat.lcm a a').primeFactors, (4 / (p : ℝ)) :=
    mul_nonneg (by positivity) hprod
  by_cases hsq : Squarefree a ∧ Squarefree a'
  swap
  · have hzero : ∀ e ∈ selbergSupp W R, (e.totient : ℝ) *
        selbergZ W R (Nat.lcm e a) * selbergZ W R (Nat.lcm e a') = 0 := by
      intro e _
      by_cases h1 : Nat.lcm e a ∈ selbergSupp W R
      · by_cases h2 : Nat.lcm e a' ∈ selbergSupp W R
        · exfalso
          apply hsq
          exact ⟨TZPS.squarefree_of_dvd (blk6_mem_supp.mp h1).2.1 (Nat.dvd_lcm_right e a),
            TZPS.squarefree_of_dvd (blk6_mem_supp.mp h2).2.1 (Nat.dvd_lcm_right e a')⟩
        · simp [selbergZ, h2]
      · simp [selbergZ, h1]
    rw [Finset.sum_eq_zero hzero, abs_zero]
    exact hRHS
  obtain ⟨hasq, ha'sq⟩ := hsq
  have hlsq : Squarefree (Nat.lcm a a') := blk6_sq_lcm hasq ha'sq
  have hl0 : Nat.lcm a a' ≠ 0 := hlsq.ne_zero
  rcases hG0.eq_or_lt with hGz | hGpos
  · have hz : ∀ e, selbergZ W R e = 0 := by
      intro e
      unfold selbergZ
      rw [← hGz]
      simp
    simp only [hz, mul_zero, Finset.sum_const_zero, abs_zero]
    exact hRHS
  have htl : (0 : ℝ) < ((Nat.lcm a a').totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hl0)
  calc |∑ e ∈ selbergSupp W R, (e.totient : ℝ) *
          selbergZ W R (Nat.lcm e a) * selbergZ W R (Nat.lcm e a')|
      ≤ ∑ e ∈ selbergSupp W R, |(e.totient : ℝ) *
          selbergZ W R (Nat.lcm e a) * selbergZ W R (Nat.lcm e a')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ selbergSupp W R, (1 / selbergG W R ^ 2) *
          ((1 / ((Nat.lcm a a').totient : ℝ)) *
            (1 / ((e / Nat.gcd e (Nat.lcm a a')).totient : ℝ))) := by
        apply Finset.sum_le_sum
        intro e he
        exact blk6_pointwise he hlsq hGpos
    _ = (1 / selbergG W R ^ 2) * (1 / ((Nat.lcm a a').totient : ℝ)) *
          ∑ e ∈ selbergSupp W R, (1 : ℝ) / ((e / Nat.gcd e (Nat.lcm a a')).totient : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
    _ ≤ (1 / selbergG W R ^ 2) * (1 / ((Nat.lcm a a').totient : ℝ)) *
          (((Nat.lcm a a').divisors.card : ℝ) * selbergG W R) := by
        apply mul_le_mul_of_nonneg_left (blk6_fiber_sum W R _ hl0)
        positivity
    _ = (1 / selbergG W R) *
          (((Nat.lcm a a').divisors.card : ℝ) / ((Nat.lcm a a').totient : ℝ)) := by
        field_simp
    _ ≤ (1 / selbergG W R) * ∏ p ∈ (Nat.lcm a a').primeFactors, (4 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (blk6_tau_div_phi hlsq) (by positivity)

/-- p-restricted quadratic form. -/
theorem restricted_quadform_le (W R p : ℕ) (hp : p.Prime) :
    |∑ d ∈ (selbergSupp W R).filter (fun d => p ∣ d),
      ∑ d' ∈ (selbergSupp W R).filter (fun d' => p ∣ d'),
        selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ)| ≤
      4 / ((p : ℝ) * selbergG W R) := by
  have h := selberg_restricted_le W R p p
  rw [Nat.lcm_self, hp.primeFactors, Finset.prod_singleton] at h
  calc _ ≤ (1 / selbergG W R) * (4 / (p : ℝ)) := h
    _ = 4 / ((p : ℝ) * selbergG W R) := by
        rw [div_mul_div_comm, one_mul, mul_comm (selbergG W R)]

/-- One-sided p-restricted sums vanish. -/
theorem restricted_single_eq_zero (W R p : ℕ) (hp : p.Prime) :
    ∑ d ∈ (selbergSupp W R).filter (fun d => p ∣ d), ∑ d' ∈ selbergSupp W R,
      selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ) = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_filter] at hd
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one hd.2)
  have horth := selberg_orthogonal W R d hd.1
  simp only [hd1, ↓reduceIte] at horth
  have hsplit : ∑ d' ∈ selbergSupp W R,
      selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ) =
      selbergLam W R d * ∑ d' ∈ selbergSupp W R, selbergLam W R d' / (Nat.lcm d d' : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d' _
    ring
  rw [hsplit, horth, mul_zero]

theorem selbergNu_nonneg (W R b n : ℕ) : 0 ≤ selbergNu W R b n := by
  unfold selbergNu
  exact mul_nonneg (selbergG_nonneg W R) (sq_nonneg _)

theorem selbergNu_of_prime (W R b n : ℕ) (hp : (W * n + b).Prime) (hR : R < W * n + b) :
    selbergNu W R b n = selbergG W R := by
  unfold selbergNu selbergSum
  by_cases hR1 : 1 ≤ R
  · have hfilt : (selbergSupp W R).filter (fun d => d ∣ W * n + b) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hdq⟩
        rcases hp.eq_one_or_self_of_dvd d hdq with h | h
        · exact h
        · exfalso
          have := (blk6_mem_supp.mp hd).1.2
          omega
      · rintro rfl
        exact ⟨blk6_one_mem hR1, one_dvd _⟩
    rw [hfilt, Finset.sum_singleton, selbergLam_one W R hR1]
    ring
  · have hsupp : selbergSupp W R = ∅ := by
      ext d
      simp only [blk6_mem_supp, Finset.notMem_empty, iff_false]
      omega
    have hG0 : selbergG W R = 0 := by
      rw [blk6_G_eq, hsupp, Finset.sum_empty]
    rw [hG0]
    ring

end
end GreenTao
