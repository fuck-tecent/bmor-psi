import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

theorem WA_dir (G : Finset ℝ) : ∃ q : ℕ, 1 ≤ q ∧
    ∀ γ ∈ G, ‖Complex.exp ((((q : ℝ) * γ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 1 / 2 := by
  let a : ℕ → (G → ℂ) := fun m γ => Complex.exp ((((m : ℝ) * (γ : ℝ) : ℝ) : ℂ) * Complex.I)
  have hmem : ∀ m, a m ∈ Metric.closedBall (0 : G → ℂ) 1 := by
    intro m
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro γ
    exact (Complex.norm_exp_ofReal_mul_I _).le
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : G → ℂ) 1).tendsto_subseq hmem
  have hc : CauchySeq (a ∘ φ) := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (1 / 2) (by norm_num)
  have hd := hN (N + 1) (Nat.le_succ N) N le_rfl
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  intro γ hγ
  have h1 := (dist_le_pi_dist ((a ∘ φ) (N + 1)) ((a ∘ φ) N) ⟨γ, hγ⟩).trans hd.le
  rw [Complex.dist_eq] at h1
  simp only [a, Function.comp_apply] at h1
  have hsplit : Complex.exp ((((φ (N + 1) : ℝ) * γ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((((φ (N + 1) - φ N : ℕ) : ℝ) * γ : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((φ N : ℝ) * γ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hlt.le]
    push_cast
    ring
  rw [hsplit] at h1
  have hfac : Complex.exp (((((φ (N + 1) - φ N : ℕ) : ℝ) * γ : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((φ N : ℝ) * γ : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((φ N : ℝ) * γ : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (((((φ (N + 1) - φ N : ℕ) : ℝ) * γ : ℝ) : ℂ) * Complex.I) - 1) *
        Complex.exp ((((φ N : ℝ) * γ : ℝ) : ℂ) * Complex.I) := by ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
  exact h1

theorem WA_count
    (hZ : ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) -
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
        0.2 * Real.log T + 5)
    (hRH : RiemannHypothesis) (t l : ℝ) (ht : 10 ≤ t) (hl : 0 ≤ l) (hlt : l ≤ t) :
    ∃ G : Finset ℝ,
      (∀ γ : ℝ, t ≤ γ → γ ≤ t + l →
        analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0 → γ ∈ G) ∧
      (∀ γ ∈ G, t ≤ γ ∧ γ ≤ t + l) ∧
      l * Real.log (t / (2 * Real.pi)) / (2 * Real.pi) - 0.4 * Real.log (2 * t) - 10 ≤
        ((∑ γ ∈ G, analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℕ) : ℝ) := by
  obtain ⟨Z1, hZ1, hb1⟩ := hZ t (by linarith)
  obtain ⟨Z2, hZ2, hb2⟩ := hZ (t + l) (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨(Z2.image Complex.im).filter (fun γ => t ≤ γ), ?_, ?_, ?_⟩
  · intro γ h1 h2 h3
    have hz : riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      intro h0
      apply h3
      unfold analyticOrderNatAt
      rw [h0]
      rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(1 / 2 : ℂ) + (γ : ℂ) * Complex.I,
      (hZ2 _).mpr ⟨?_, ?_, ?_, ?_, hz⟩, ?_⟩, h1⟩
    · norm_num
    · norm_num
    · norm_num; linarith
    · norm_num; exact h2
    · norm_num
  · intro γ hγ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp h1
    exact ⟨h2, ((hZ2 ρ).mp hρ).2.2.2.1⟩
  · have hsub : Z1 ⊆ Z2 := by
      intro s hs
      obtain ⟨a1, a2, a3, a4, a5⟩ := (hZ1 s).mp hs
      exact (hZ2 s).mpr ⟨a1, a2, a3, by linarith, a5⟩
    have hsplit := Finset.sum_sdiff (f := fun ρ => analyticOrderNatAt riemannZeta ρ) hsub
    have hform : ∀ ρ ∈ Z2 \ Z1, ρ = (1 / 2 : ℂ) + ((ρ.im : ℝ) : ℂ) * Complex.I ∧ t < ρ.im := by
      intro ρ hρ
      obtain ⟨h2, h1⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨a1, a2, a3, a4, a5⟩ := (hZ2 ρ).mp h2
      have hre : ρ.re = 1 / 2 := by
        apply hRH ρ a5
        · rintro ⟨n, hn⟩
          rw [hn] at a1
          norm_num at a1
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        · intro h
          rw [h] at a2
          norm_num at a2
      constructor
      · apply Complex.ext
        · norm_num [hre]
        · norm_num
      · by_contra hle
        exact h1 ((hZ1 ρ).mpr ⟨a1, a2, a3, not_lt.mp hle, a5⟩)
    have hle : (∑ ρ ∈ Z2 \ Z1, analyticOrderNatAt riemannZeta ρ) ≤
        ∑ γ ∈ (Z2.image Complex.im).filter (fun γ => t ≤ γ),
          analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) := by
      have h1 : (∑ ρ ∈ Z2 \ Z1, analyticOrderNatAt riemannZeta ρ) =
          ∑ ρ ∈ Z2 \ Z1,
            analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + ((ρ.im : ℝ) : ℂ) * Complex.I) := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        rw [← (hform ρ hρ).1]
      have hinj : Set.InjOn Complex.im (Z2 \ Z1 : Finset ℂ) := by
        intro x hx y hy hxy
        rw [(hform x hx).1, (hform y hy).1, hxy]
      rw [h1, ← Finset.sum_image
        (f := fun γ : ℝ => analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) hinj]
      apply Finset.sum_le_sum_of_subset
      intro γ hγ
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hγ
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ρ, (Finset.mem_sdiff.mp hρ).1, rfl⟩,
        (hform ρ hρ).2.le⟩
    have hleR := (Nat.cast_le (α := ℝ)).mpr hle
    have hsplitR : ((∑ ρ ∈ Z2 \ Z1, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) +
        ((∑ ρ ∈ Z1, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) =
        ((∑ ρ ∈ Z2, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    have hlogE : ∀ T : ℝ, 0 < T → Real.log (T / (2 * Real.pi * Real.exp 1)) =
        Real.log (T / (2 * Real.pi)) - 1 := by
      intro T hT
      rw [← div_div T (2 * Real.pi) (Real.exp 1),
        Real.log_div (by positivity : T / (2 * Real.pi) ≠ 0) (Real.exp_ne_zero _),
        Real.log_exp]
    rw [hlogE t (by linarith)] at hb1
    rw [hlogE (t + l) (by linarith)] at hb2
    have ht0 : 0 < t := by linarith
    have htl0 : 0 < t + l := by linarith
    have hA : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
      Real.log_div ht0.ne' (by positivity)
    have hB : Real.log ((t + l) / (2 * Real.pi)) = Real.log (t + l) - Real.log (2 * Real.pi) :=
      Real.log_div htl0.ne' (by positivity)
    have hBA : l / (t + l) ≤ Real.log (t + l) - Real.log t := by
      have h := Real.one_sub_inv_le_log_of_pos (show 0 < (t + l) / t by positivity)
      rw [Real.log_div htl0.ne' ht0.ne', inv_div] at h
      have he : 1 - t / (t + l) = l / (t + l) := by field_simp; ring
      linarith
    have hBA' : l ≤ (t + l) * (Real.log (t + l) - Real.log t) := by
      have := mul_le_mul_of_nonneg_left hBA htl0.le
      rwa [mul_div_cancel₀ _ htl0.ne'] at this
    have hmono : Real.log (t + l) ≤ Real.log (2 * t) :=
      Real.log_le_log htl0 (by linarith)
    have hmono2 : Real.log t ≤ Real.log (2 * t) :=
      Real.log_le_log ht0 (by linarith)
    have h1 := (abs_le.mp hb1).2
    have h2 := (abs_le.mp hb2).1
    have hkey : l * Real.log (t / (2 * Real.pi)) / (2 * Real.pi) ≤
        (t + l) / (2 * Real.pi) * (Real.log ((t + l) / (2 * Real.pi)) - 1) -
          t / (2 * Real.pi) * (Real.log (t / (2 * Real.pi)) - 1) := by
      rw [hA, hB]
      have h2pi : 0 < 2 * Real.pi := by positivity
      rw [div_le_iff₀ h2pi]
      have e : ((t + l) / (2 * Real.pi) * (Real.log (t + l) - Real.log (2 * Real.pi) - 1) -
          t / (2 * Real.pi) * (Real.log t - Real.log (2 * Real.pi) - 1)) * (2 * Real.pi) =
          (t + l) * (Real.log (t + l) - Real.log (2 * Real.pi) - 1) -
          t * (Real.log t - Real.log (2 * Real.pi) - 1) := by
        field_simp
      rw [e]
      nlinarith [hBA']
    linarith

theorem Conjectures.Cuts.Refuteaf9c2f9824407f6e5f094a62 : ¬ (RiemannHypothesis →
∀ (c : ℝ), 0 < c → ∃ (C t0 : ℝ), 0 < C ∧ 10 ≤ t0 ∧
  ∀ (t : ℝ), t0 ≤ t → ∀ (J : ℕ) (freq : Fin J → ℝ) (v : Fin J → ℂ),
    let l : ℝ := c * Real.sqrt t
    let K : ℕ := ⌊Real.sqrt (t / (2 * Real.pi))⌋₊
    let nI : ℝ := l * Real.log (t / (2 * Real.pi)) / (2 * Real.pi)
    let cell : ℝ := 2 * Real.pi / l
    let W : ℝ → ℂ := fun L =>
      ∑ᶠ γ : ℝ, if t ≤ γ ∧ γ ≤ t + l then
        (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℂ) *
          Complex.exp (Complex.I * (L : ℂ) * ((γ - t : ℝ) : ℂ))
      else 0
    (∀ j : Fin J, Real.log 2 ≤ freq j) →
    (∀ j k : Fin J, j ≠ k → Int.floor (freq j / cell) ≠ Int.floor (freq k / cell)) →
    ‖∑ j : Fin J, v j * W (freq j)‖ ^ 2 ≤
      C * ((K + J : ℕ) : ℝ) * nI * ∑ j : Fin J, ‖v j‖ ^ 2) := by
  have hRH := riemannHypothesis
  have hZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  intro h
  obtain ⟨C, t0, hC, ht0, H⟩ := h hRH 1 one_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  set t : ℝ := max t0 (max 1000000 (2 * Real.pi * Real.exp (202 * C + 1))) with htdef
  have ht1 : t0 ≤ t := le_max_left _ _
  have ht2 : (1000000 : ℝ) ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht3 : 2 * Real.pi * Real.exp (202 * C + 1) ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have htpos : 0 < t := by linarith
  have hs : (1000 : ℝ) ≤ Real.sqrt t := by
    rw [show (1000 : ℝ) = Real.sqrt (1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
  have hst : Real.sqrt t ≤ t := by nlinarith
  have hLam : 202 * C + 1 ≤ Real.log (t / (2 * Real.pi)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨G, hG1, hG2, hG3⟩ := WA_count hZ hRH t (1 * Real.sqrt t) (by linarith)
    (by positivity) (by linarith)
  obtain ⟨q, hq1, hq⟩ := WA_dir (G.image (fun γ => γ - t))
  have H1 := H t ht1 1 (fun _ => (q : ℝ)) (fun _ => 1)
  simp only [] at H1
  have H2 := H1 (fun _ => by
      have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      exact this.trans (by exact_mod_cast hq1))
    (fun j k hjk => (hjk (Subsingleton.elim j k)).elim)
  rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, one_mul, norm_one,
    one_pow, mul_one] at H2
  set m : ℝ → ℕ := fun γ =>
    analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) with hm
  have hW : (∑ᶠ γ : ℝ, if t ≤ γ ∧ γ ≤ t + 1 * Real.sqrt t then
        (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℂ) *
          Complex.exp (Complex.I * ((q : ℝ) : ℂ) * ((γ - t : ℝ) : ℂ))
      else 0) = ∑ γ ∈ G, (m γ : ℂ) * Complex.exp (Complex.I * ((q : ℝ) : ℂ) * ((γ - t : ℝ) : ℂ)) := by
    rw [finsum_eq_sum_of_support_subset]
    · apply Finset.sum_congr rfl
      intro γ hγ
      rw [if_pos (hG2 γ hγ)]
    · intro γ hγ
      rw [Function.mem_support] at hγ
      by_cases hc : t ≤ γ ∧ γ ≤ t + 1 * Real.sqrt t
      · rw [if_pos hc] at hγ
        apply hG1 γ hc.1 hc.2
        intro h0
        apply hγ
        rw [h0, Nat.cast_zero, zero_mul]
      · rw [if_neg hc] at hγ
        exact (hγ rfl).elim
  rw [hW] at H2
  set n : ℝ := ((∑ γ ∈ G, m γ : ℕ) : ℝ) with hn
  have hre : n / 2 ≤ (∑ γ ∈ G, (m γ : ℂ) *
      Complex.exp (Complex.I * ((q : ℝ) : ℂ) * ((γ - t : ℝ) : ℂ))).re := by
    rw [Complex.re_sum, hn, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro γ hγ
    have hb := hq (γ - t) (Finset.mem_image.mpr ⟨γ, hγ, rfl⟩)
    have he : Complex.I * ((q : ℝ) : ℂ) * ((γ - t : ℝ) : ℂ) =
        ((((q : ℝ) * (γ - t) : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [he, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm
      (Complex.exp ((((q : ℝ) * (γ - t) : ℝ) : ℂ) * Complex.I) - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 : (1 / 2 : ℝ) ≤ (Complex.exp ((((q : ℝ) * (γ - t) : ℝ) : ℂ) * Complex.I)).re := by
      linarith
    have h3 : (0 : ℝ) ≤ (m γ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hnorm := (Complex.re_le_norm (∑ γ ∈ G, (m γ : ℂ) *
      Complex.exp (Complex.I * ((q : ℝ) : ℂ) * ((γ - t : ℝ) : ℂ))))
  set Sm : ℝ := ‖∑ γ ∈ G, (m γ : ℂ) *
      Complex.exp (Complex.I * ((q : ℝ) : ℂ) * ((γ - t : ℝ) : ℂ))‖ with hSm
  set Lam : ℝ := Real.log (t / (2 * Real.pi)) with hLamdef
  set s : ℝ := Real.sqrt t with hsdef
  have hlog2t : Real.log (2 * t) ≤ Lam + 12 := by
    have e : 2 * t = t / (2 * Real.pi) * (4 * Real.pi) := by field_simp; ring
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 4 * Real.pi by positivity)
    linarith
  have hK : ((⌊Real.sqrt (t / (2 * Real.pi))⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * s := by
    have h1 : (⌊Real.sqrt (t / (2 * Real.pi))⌋₊ : ℝ) ≤ Real.sqrt (t / (2 * Real.pi)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (t / (2 * Real.pi)) ≤ s :=
      Real.sqrt_le_sqrt (div_le_self htpos.le (by linarith))
    push_cast
    linarith
  have hG3' : 1 * s * Lam / (2 * Real.pi) - 0.4 * Real.log (2 * t) - 10 ≤ n := hG3
  set nI : ℝ := 1 * s * Lam / (2 * Real.pi) with hnI
  have hC0 : 0 ≤ C := hC.le
  have hLam1 : 1 ≤ Lam := by linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hnIlow : 150 * Lam ≤ nI := by
    rw [hnI, le_div_iff₀ h2pi]
    nlinarith
  have hnIpos : 0 < nI := by linarith
  have hquarter : nI / 4 ≤ Sm := by linarith
  have hsq : (nI / 4) ^ 2 ≤ Sm ^ 2 := pow_le_pow_left₀ (by positivity) hquarter 2
  have hup : C * ((⌊Real.sqrt (t / (2 * Real.pi))⌋₊ + 1 : ℕ) : ℝ) * nI ≤ C * (2 * s) * nI :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hC0) hnIpos.le
  have hfin : nI ≤ 32 * C * s := by
    have : nI * nI ≤ (32 * C * s) * nI := by nlinarith
    exact le_of_mul_le_mul_right this hnIpos
  rw [hnI, div_le_iff₀ h2pi] at hfin
  have hspos : 0 < s := by linarith
  have : Lam ≤ 32 * C * (2 * Real.pi) := by
    have h : s * Lam ≤ s * (32 * C * (2 * Real.pi)) := by nlinarith
    exact le_of_mul_le_mul_left h hspos
  nlinarith

