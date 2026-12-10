import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.Base.
section

/-! Block B-Min-A (Proposition 7.3 / Appendix A of Karalis-Cleveland), part 0.

Forked from the verified modules Conjectures.Goldbach.ChowlaRelativeUnlinkedOperatorNorm
(sections 0, VJ, ADPARAMS and 11) and Conjectures.Goldbach.ChowlaRelativeMomentContraction
(origin/main 4e849daa5), both used directly here; all lemmas that do not depend on the mark
intervals are used directly from those modules.  The dyadic intervals
`exp(2^j L^(ε/8))` of the Chowla modules are replaced by the polylog marks `exp(lam (j+1))`,
sanitized through `sc` so that distinct intervals are always disjoint. -/

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

/-- Scale of the `j`-th interval: `lam (j+1)` when it is at least twice every earlier
scale, and `0` (empty interval) otherwise. -/
def sc (lam : ℕ → ℝ) (j : ℕ) : ℝ :=
  if ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) then lam (j + 1) else 0

abbrev inIntP (lam : ℕ → ℝ) (H : ℕ) (j p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ H ∧ Real.exp (sc lam j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * sc lam j)

def Pj (lam : ℕ → ℝ) (H j : ℕ) : Finset ℕ := (Finset.Icc 1 H).filter (inIntP lam H j)

def Vj (lam : ℕ → ℝ) (H j : ℕ) : ℝ := ∑ p ∈ Pj lam H j, (1 : ℝ) / (p : ℝ)

def VV (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) : ℝ := ∏ j ∈ Jp, Vj lam H j

def IsActiveProd (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) (a : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inIntP lam H j (f j)) ∧ a = ∏ j ∈ Jp, f j

def IsProdCard (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) (m c : ℕ) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (Pj lam H j).powersetCard m) ∧
    c = ∏ j ∈ Jp, ∏ p ∈ S j, p

def AY (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (4 * Y)).filter (IsActiveProd lam H Jp)

def Ad (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) (Y d : ℕ) : Finset ℕ :=
  (AY lam H Jp Y).filter (fun a => Nat.Coprime a d)

def mwt (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) (a : ℕ) : ℝ :=
  (1 : ℝ) / (VV lam H Jp * ∏ p ∈ a.primeFactors, ((p : ℝ) + 1))

theorem inInt_disjoint_lt {lam : ℕ → ℝ} {j₁ j₂ : ℕ} {p : ℝ} (hlt : j₁ < j₂)
    (h1 : Real.exp (sc lam j₁) < p ∧ p ≤ Real.exp (2 * sc lam j₁))
    (h2 : Real.exp (sc lam j₂) < p ∧ p ≤ Real.exp (2 * sc lam j₂)) : False := by
  by_cases c2 : ∀ i < j₂, 2 * lam (i + 1) ≤ lam (j₂ + 1)
  · simp only [sc, if_pos c2] at h2
    by_cases c1 : ∀ i < j₁, 2 * lam (i + 1) ≤ lam (j₁ + 1)
    · simp only [sc, if_pos c1] at h1
      have he : Real.exp (2 * lam (j₁ + 1)) ≤ Real.exp (lam (j₂ + 1)) :=
        Real.exp_le_exp.mpr (c2 j₁ hlt)
      linarith [h1.2, h2.1]
    · simp only [sc, if_neg c1, mul_zero] at h1
      linarith [h1.1, h1.2]
  · simp only [sc, if_neg c2, mul_zero] at h2
    linarith [h2.1, h2.2]

theorem ADPARAMS_inInt_disjoint {H : ℕ} {lam : ℕ → ℝ} (_hH : 4 ≤ H)
    {j₁ j₂ p : ℕ} (hne : j₁ ≠ j₂)
    (h1 : Real.exp (sc lam j₁) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * sc lam j₁))
    (h2 : Real.exp (sc lam j₂) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * sc lam j₂)) :
    False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact inInt_disjoint_lt hlt h1 h2
  · exact inInt_disjoint_lt hgt h2 h1

theorem VJ_Vj_lower {H j : ℕ} {lam : ℕ → ℝ} (hH : 4 ≤ H)
    (hT_ge : 40 ≤ sc lam j) (h2T_le : 2 * sc lam j ≤ LL H)
    (hHsub : 2 * LL H * Real.exp (-(sc lam j)) ≤ 1 / 120) :
    (1 : ℝ) / 30 ≤ Vj lam H j := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hexpL : Real.exp (LL H) = (H : ℝ) := Real.exp_log hHpos
  have hexp2T_le_H : Real.exp (2 * sc lam j) ≤ (H : ℝ) := by
    rw [← hexpL]; exact Real.exp_le_exp.mpr h2T_le
  set T : ℝ := sc lam j with hTdef
  set Full : Finset ℕ := (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
    (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) with hFull
  set Hbad : Finset ℕ := H.primeFactors.filter (fun p : ℕ => Real.exp T < (p : ℝ)) with hHbad
  have hFsub : Full ⊆ Pj lam H j ∪ Hbad := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hp_le_H : p ≤ H := by
      have : (p : ℝ) ≤ (H : ℝ) := hp_le_exp.trans hexp2T_le_H
      exact_mod_cast this
    by_cases hdvd : p ∣ H
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩, hgt⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hp_le_H⟩, ?_⟩)
      exact ⟨hpr, hdvd, hgt, hp_le_exp⟩
  have hdiv_sum : ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
    have hterm : ∀ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ Real.exp (-T) := by
      intro p hp
      have hgt := (Finset.mem_filter.mp hp).2
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hgt.le
    calc
      ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ Hbad, Real.exp (-T) := Finset.sum_le_sum hterm
      _ = (Hbad.card : ℝ) * Real.exp (-T) := by simp
      _ ≤ (H.primeFactors.card : ℝ) * Real.exp (-T) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ ≤ (2 * LL H) * Real.exp (-T) :=
            mul_le_mul_of_nonneg_right (VJ_primeFactors_card_le_two_log (by omega)) (by positivity)
      _ ≤ 1 / 120 := hHsub
  have hF_ge : (1 : ℝ) / 24 ≤ ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) :=
    VJ_sum_inv_primes_exp_interval_ge hT_ge
  have hF_le : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤
      Vj lam H j + ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) := by
    have h1 : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Pj lam H j ∪ Hbad, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
    have hunion := Finset.sum_union_inter (s₁ := Pj lam H j) (s₂ := Hbad)
      (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    have hinter : 0 ≤ ∑ p ∈ Pj lam H j ∩ Hbad, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hVj : Vj lam H j = ∑ p ∈ Pj lam H j, (1 : ℝ) / (p : ℝ) := rfl
    linarith
  linarith

theorem VV_lower {lam : ℕ → ℝ} {H k : ℕ} {Jp : Finset ℕ} (hcard : Jp.card = k)
    (hv : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) :
    ((1 : ℝ) / 30) ^ k ≤ VV lam H Jp := by
  calc ((1 : ℝ) / 30) ^ k = ∏ _j ∈ Jp, ((1 : ℝ) / 30) := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ j ∈ Jp, Vj lam H j := VJ_prod_le_prod_nonneg (fun _ _ => by positivity) hv
    _ = VV lam H Jp := rfl

theorem Ad_facts {lam : ℕ → ℝ} {H k : ℕ} (hH : 4 ≤ H)
    {Jp : Finset ℕ} (hcard : Jp.card = k) (hv : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j)
    {Y d : ℕ} (hY : 1 ≤ Y) (a : ℕ) (ha : a ∈ Ad lam H Jp Y d) :
    a ≠ 0 ∧ (a.divisors.card : ℝ) ≤ 2 ^ k ∧ 0 ≤ mwt lam H Jp a ∧
      mwt lam H Jp a ≤ 30 ^ k / (Y : ℝ) := by
  have haY : a ∈ AY lam H Jp Y := (Finset.mem_filter.mp ha).1
  unfold AY at haY
  obtain ⟨haIcc, hact⟩ := Finset.mem_filter.mp haY
  obtain ⟨f, hf, ha_eq⟩ := hact
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    by_contra hne
    have h1 := hf j₁ hj₁
    have h2 := hf j₂ hj₂
    rw [hfeq] at h1
    exact ADPARAMS_inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
  obtain ⟨hsq, _hpf, hdiv⟩ := ADPARAMS_sqfree_prod Jp f (fun j hj => (hf j hj).1) hinj
  rw [← ha_eq] at hsq hdiv
  have hV := VV_lower hcard hv
  have hVpos : 0 < VV lam H Jp := lt_of_lt_of_le (by positivity) hV
  have hYa : Y ≤ a := (Finset.mem_Icc.mp haIcc).1
  have hprod : (a : ℝ) ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) + 1) := by
    calc (a : ℝ) = ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.prod_primeFactors_of_squarefree hsq]
      _ = ∏ p ∈ a.primeFactors, (p : ℝ) := by push_cast; rfl
      _ ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) + 1) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => by linarith)
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYa' : (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast hYa
  have hPpos : 0 < ∏ p ∈ a.primeFactors, ((p : ℝ) + 1) := by linarith
  refine ⟨hsq.ne_zero, ?_, ?_, ?_⟩
  · rw [hdiv, hcard]
    push_cast
    exact le_refl _
  · unfold mwt
    exact (one_div_pos.mpr (mul_pos hVpos hPpos)).le
  · unfold mwt
    rw [div_le_div_iff₀ (mul_pos hVpos hPpos) (by linarith)]
    have h30 : (1 : ℝ) ≤ 30 ^ k * VV lam H Jp := by
      calc (1 : ℝ) = 30 ^ k * (1 / 30) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ 30 ^ k * VV lam H Jp := mul_le_mul_of_nonneg_left hV (by positivity)
    have h3 : (Y : ℝ) ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) + 1) := le_trans hYa' hprod
    have h4 := mul_le_mul h30 h3 (by linarith) (by linarith)
    linarith [h4]

/-- The unlinked operator bound (forked from `ChowlaRUON.mainProp_holds`): only the
mark-dependent inputs `Ad_facts` and the lower bound `2 L^{A₀} ≤ Y` change. -/
theorem unlinked_main {A₀ : ℝ} (hA₀ : 0 < A₀) (k : ℕ)
    (η : ℝ → ℝ) (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℕ → ℝ) (H : ℕ), 4 ≤ H → ∀ Jp : Finset ℕ, Jp.card = k →
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      ∀ M N₀ Y D : ℕ, 1 ≤ Y → 1 ≤ LL H ^ A₀ → 2 * LL H ^ A₀ ≤ (Y : ℝ) → 1 ≤ D →
      ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∀ d : ℕ, D ≤ d → ∀ v : ℤ × ℤ, Int.gcd v.1 v.2 = 1 →
        ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
          ‖∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d,
              ∑ u' ∈ (Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d).filter
                (fun u' => Nat.Coprime u.2 u'.2),
              star (g₁ u) * g₂ u' *
                ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
                  Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
                Hrel ψ (LL H ^ A₀) Y ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ)) u'.2 u.2‖ ≤
            C * (LL H ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) *
              Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d, ‖g₁ u‖ ^ 2) *
              Real.sqrt (∑ u' ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d,
                ‖g₂ u'‖ ^ 2) := by
  obtain ⟨Kψ, hKψ0, hKψ⟩ := psi_fourier_exists ψ hψ hψ0
  refine ⟨2 ^ k * 30 ^ k * 230 * 10 ^ 12 * Kψ,
    mul_pos (mul_pos (mul_pos (mul_pos (pow_pos two_pos k) (pow_pos (by norm_num) k))
      (by norm_num)) (by norm_num)) hKψ0, ?_⟩
  intro lam H hH4 Jp hcard hv M N₀ Y D hY hP1 hPY' hD s hs t₀ r hr d hDd v hv' g₁ g₂
  simp only [Hrel_eq]
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hL0 : 0 ≤ LL H := by
    unfold LL
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hPpos : 0 < LL H ^ A₀ := by linarith
  have hAf : ∀ a ∈ Ad lam H Jp Y d, a ≠ 0 ∧ (a.divisors.card : ℝ) ≤ 2 ^ k ∧
      0 ≤ mwt lam H Jp a ∧ mwt lam H Jp a ≤ 30 ^ k / (Y : ℝ) := fun a ha =>
    Ad_facts hH4 hcard hv hY a ha
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / LL H ^ A₀ := one_div_pos.mpr hPpos
  have hN0 : 0 ≤ Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1)) :=
    mul_nonneg hKψ0.le (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hθ : ∀ θ ∈ marc (LL H ^ A₀) (Y : ℝ), OpBound (Wgood H M N₀ Y D d s t₀ r v)
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := fun θ hθ =>
    W_theta_operator_bound ψ hKψ0 hKψ (H := H) (M := M) (N₀ := N₀) (t₀ := t₀)
      hY hP1 hPY' hD hDd hs hr hv' θ hθ
  have hω : ∀ a ∈ Ad lam H Jp Y d, ∀ a' ∈ Ad lam H Jp Y d,
      ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (mwt lam H Jp a' * mwt lam H Jp a)) : ℂ) =
        (((η ((a' : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a')) *
          (η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a)) : ℝ) : ℂ) := by
    intro a _ha a' ha'
    rw [Real.sqrt_mul (hAf a' ha').2.2.1]
    push_cast
    ring
  have hc : ∀ a ∈ Ad lam H Jp Y d,
      (η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a)) ^ 2 ≤ 30 ^ k / (Y : ℝ) := by
    intro a ha
    have h1 := hAf a ha
    have hη := hη01 ((a : ℝ) / (Y : ℝ))
    rw [mul_pow, Real.sq_sqrt h1.2.2.1]
    have hη2 : η ((a : ℝ) / (Y : ℝ)) ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
    nlinarith [mul_le_mul_of_nonneg_right hη2 h1.2.2.1, h1.2.2.2]
  have hfull : ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
      ‖∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d,
          ∑ u' ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d,
          star (g₁ u) * g₂ u' *
            ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
              Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
            (((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              ∫ θ in marc (LL H ^ A₀) (Y : ℝ),
                eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))‖ ≤
        Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
          (Real.log (Y : ℝ) + 1)) * (30 ^ k / (Y : ℝ)) *
          Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d, ‖g₁ u‖ ^ 2) *
          Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d, ‖g₂ u‖ ^ 2) :=
    fun g₁ g₂ => theta_parseval_bound (Wgood H M N₀ Y D d s t₀ r v) (Ad lam H Jp Y d)
      (fun a => η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a))
      (fun a' a => ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (mwt lam H Jp a' * mwt lam H Jp a)) : ℂ)) hω
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ))
      (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))
      (marc (LL H ^ A₀) (Y : ℝ)) (marc_measurable _ _) (marc_subset _ _) _ (30 ^ k / (Y : ℝ))
      hN0 hc hθ g₁ g₂
  have hmob := coprime_filter_bound (Wgood H M N₀ Y D d s t₀ r v ×ˢ Ad lam H Jp Y d)
    (fun u => u.2)
    (fun u u' => ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
      Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ))
    (fun u u' => ((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      ∫ θ in marc (LL H ^ A₀) (Y : ℝ),
        eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))
    (2 ^ k) _ (mul_nonneg hN0 (by positivity))
    (fun u hu => (hAf u.2 (Finset.mem_product.mp hu).2).1)
    (fun u hu => (hAf u.2 (Finset.mem_product.mp hu).2).2.1)
    hfull g₁ g₂
  have hPinv : LL H ^ (-A₀) = 1 / LL H ^ A₀ := by
    rw [Real.rpow_neg hL0, one_div]
  have hY0 : (Y : ℝ) ≠ 0 := hYpos.ne'
  have hconst : (2 : ℝ) ^ k * (Kψ * (230 * 10 ^ 12 * (Y : ℝ) *
      (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)) * (30 ^ k / (Y : ℝ))) =
      2 ^ k * 30 ^ k * 230 * 10 ^ 12 * Kψ * (LL H ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1) := by
    rw [hPinv, div_eq_mul_inv (30 ^ k : ℝ) (Y : ℝ)]
    have hYY : (Y : ℝ) * (Y : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hY0
    linear_combination (2 ^ k * Kψ * 230 * 10 ^ 12 * 30 ^ k *
      ((1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1))) * hYY
  rw [hconst] at hmob
  exact hmob

structure ScaleConditions (lam : ℕ → ℝ) (H k : ℕ) (Jp : Finset ℕ)
    (M N₀ Y D : ℕ) (s t r : ℝ) : Prop where
  card : Jp.card = k
  yOne : 1 ≤ Y
  dOne : 1 ≤ D
  sRange : s ∈ Set.Icc (1 : ℝ) 16
  tRange : t ∈ Set.Icc (1 : ℝ) 2
  rRange : r ∈ Set.Icc (0 : ℝ) 1

def unlinkKernel (lam : ℕ → ℝ) (A : ℝ) (H : ℕ) (Jp : Finset ℕ) (Y d : ℕ) (η ψ : ℝ → ℝ)
    (u u' : Point × ℕ) : ℂ :=
  if Nat.Coprime u.2 u'.2 then
    ((η (u'.2 / (Y : ℝ)) * η (u.2 / (Y : ℝ)) *
      Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
      Hrel ψ (LL H ^ A) Y ((-det u.1 u'.1) / (d : ℤ)) u'.2 u.2
  else 0

theorem absorb_unlinked {L Y C E : ℝ}
    (hL : 1 ≤ L) (hC : 0 < C) (hCL : 18 * C ≤ L)
    (hY : 1 ≤ Y) (hYlo : L ^ (10 * (E + 2)) ≤ Y)
    (hlog : Real.log Y ≤ 2 * L) :
    C * (L ^ (-(E + 2)) + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1) ≤ L ^ (-E) / 3 := by
  have hLpos : 0 < L := by linarith
  have hdec := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlo
    (by norm_num : -(1 : ℝ) / 10 ≤ 0)
  rw [← Real.rpow_mul hLpos.le, show 10 * (E + 2) * (-(1 : ℝ) / 10) = -(E + 2) by ring] at hdec
  have hlog' : Real.log Y + 1 ≤ 3 * L := by linarith
  have heq : L ^ (-(E + 2)) * L ^ 2 = L ^ (-E) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
    congr 1
    push_cast
    ring
  calc C * (L ^ (-(E + 2)) + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1)
         ≤ C * (L ^ (-(E + 2)) + L ^ (-(E + 2))) * (3 * L) := by
             gcongr
             linarith [Real.log_nonneg hY]
    _ = 18 * C * (L ^ (-(E + 2)) * L / 3) := by ring
    _ ≤ L * (L ^ (-(E + 2)) * L / 3) := by gcongr
    _ = L ^ (-E) / 3 := by rw [← heq]; ring

theorem unlinked_block_contraction {E : ℝ} {k : ℕ}
    (hE : 0 < E) (η ψ : ℝ → ℝ)
    (hη₁ : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ₀ : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ {lam : ℕ → ℝ} {H : ℕ}, H₀ ≤ H → ∀ {Jp M N₀ Y D s t r},
      ScaleConditions lam H k Jp M N₀ Y D s t r →
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      LL H ^ (10 * (E + 2)) ≤ (Y : ℝ) → Real.log (Y : ℝ) ≤ 2 * LL H →
      ∀ {d}, D ≤ d →
      ∀ {v : Point}, Int.gcd v.1 v.2 = 1 →
        OpBound (Wgood H M N₀ Y D d s t r v ×ˢ Ad lam H Jp Y d)
          (unlinkKernel lam (E + 2) H Jp Y d η ψ) (LL H ^ (-E) / 3) := by
  obtain ⟨C, hC, h⟩ := unlinked_main (A₀ := E + 2) (by linarith) k η hη₁ ψ hψ hψ₀
  have hL : Filter.Tendsto LL Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ H : ℕ in Filter.atTop, 18 * C ≤ LL H ∧ 2 ≤ LL H ∧ 4 ≤ LL H ^ (9 * (E + 2)) :=
    (hL.eventually_ge_atTop (18 * C)).and ((hL.eventually_ge_atTop 2).and
      (hL.eventually ((tendsto_rpow_atTop (by linarith : 0 < 9 * (E + 2))).eventually_ge_atTop 4)))
  obtain ⟨N₂, h₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 4 N₂, le_max_left _ _, ?_⟩
  intro lam H hH Jp M N₀ Y D s t r hsc hv hsmall hlogY d hDd v hv'
  have hH4 : 4 ≤ H := (le_max_left _ _).trans hH
  obtain ⟨hCL, hL2, hL9⟩ := h₂ H ((le_max_right _ _).trans hH)
  have hLpos : 0 < LL H := by linarith
  have hP1 : 1 ≤ LL H ^ (E + 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hPY : 2 * LL H ^ (E + 2) ≤ (Y : ℝ) := by
    have hsplit : LL H ^ (10 * (E + 2)) = LL H ^ (E + 2) * LL H ^ (9 * (E + 2)) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    nlinarith
  refine OpBound.mono (N := C * (LL H ^ (-(E + 2)) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
    (Real.log (Y : ℝ) + 1)) ?_
    (absorb_unlinked (by linarith) hC hCL (by exact_mod_cast hsc.yOne) hsmall hlogY)
  intro x y
  simpa only [unlinkKernel, det, Finset.sum_filter, mul_ite, mul_zero, mul_assoc] using
    h lam H hH4 Jp hsc.card hv M N₀ Y D hsc.yOne hP1 hPY hsc.dOne
      s hsc.sRange t r hsc.rRange d hDd v hv' x y



def members (lam : ℕ → ℝ) (H c j : ℕ) := c.primeFactors.filter (inIntP lam H j)

theorem prodcard_members {lam : ℕ → ℝ} {H c m : ℕ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hc : IsProdCard lam H Jp m c) :
    Squarefree c ∧ (∀ j ∈ Jp, members lam H c j ∈ (Pj lam H j).powersetCard m) ∧
      c = ∏ j ∈ Jp, ∏ p ∈ members lam H c j, p := by
  classical
  obtain ⟨S, hS, hprod⟩ := hc
  have hm {j p : ℕ} (hj : j ∈ Jp) (hp : p ∈ S j) : inIntP lam H j p :=
    (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2
  have hdis : Set.PairwiseDisjoint (Jp : Set ℕ) S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact ADPARAMS_inInt_disjoint hH hij (hm hi hpi).2.2 (hm hj hpj).2.2
  have he : c = ∏ p ∈ Jp.biUnion S, p := by rw [hprod, Finset.prod_biUnion hdis]
  have hpr : ∀ p ∈ Jp.biUnion S, p.Prime := by
    intro p hp
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hp
    exact (hm hj h).1
  obtain ⟨hsq, hpf, _⟩ := ADPARAMS_sqfree_prod (Jp.biUnion S) id hpr (Set.injOn_id _)
  simp only [id_eq, Finset.image_id, ← he] at hsq hpf
  have hs (j : ℕ) (hj : j ∈ Jp) : members lam H c j = S j := by
    ext p
    rw [members, Finset.mem_filter, hpf, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨i, hi, hpi⟩, hp⟩
      have hij : i = j := by
        by_contra hne
        exact ADPARAMS_inInt_disjoint hH hne (hm hi hpi).2.2 hp.2.2
      simpa only [← hij] using hpi
    · intro hp
      exact ⟨⟨j, hj, hp⟩, hm hj hp⟩
  refine ⟨hsq, fun j hj => hs j hj ▸ hS j hj, ?_⟩
  exact hprod.trans (Finset.prod_congr rfl fun j hj => by rw [hs j hj])

theorem active_divisor_count {lam : ℕ → ℝ} {H c m Y k : ℕ} {Jp : Finset ℕ}
    (hH : 4 ≤ H) (hslots : Jp.card = k) (hc : IsProdCard lam H Jp m c) :
    ((AY lam H Jp Y).filter (fun b => b ∣ c)).card ≤ m ^ k := by
  classical
  obtain ⟨hsq, hmem, _⟩ := prodcard_members hH hc
  let B := (AY lam H Jp Y).filter (fun b => b ∣ c)
  let f (b : ℕ) : ℕ → ℕ := if hb : IsActiveProd lam H Jp b then hb.choose else fun _ => 1
  have hf (b : ℕ) (hb : b ∈ B) :
      (∀ j ∈ Jp, inIntP lam H j (f b j)) ∧ b = ∏ j ∈ Jp, f b j := by
    have ha : IsActiveProd lam H Jp b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    simpa only [f, dite_eq_left ha] using ha.choose_spec
  let g (b : ℕ) (j : ℕ) (_ : j ∈ Jp) := f b j
  have hmap : Set.MapsTo g (B : Set ℕ) (Jp.pi (fun j => members lam H c j) : Set _) := by
    intro b hb
    refine Finset.mem_pi.mpr fun j hj => ?_
    have h := (hf b hb).1 j hj
    have hbc : b ∣ c := (Finset.mem_filter.mp hb).2
    have hp : f b j ∣ b := by
      calc f b j ∣ ∏ j ∈ Jp, f b j := Finset.dvd_prod_of_mem (f b) hj
        _ = b := (hf b hb).2.symm
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1, hp.trans hbc, hsq.ne_zero⟩, h⟩
  have hi : Set.InjOn g (B : Set ℕ) := by
    intro b hb b' hb' he
    exact ((hf b hb).2.trans (Finset.prod_congr rfl
      (fun j hj => congrFun (congrFun he j) hj))).trans (hf b' hb').2.symm
  have h := Finset.card_le_card_of_injOn g hmap hi
  rw [Finset.card_pi] at h
  calc B.card ≤ ∏ j ∈ Jp, (members lam H c j).card := h
    _ = ∏ _j ∈ Jp, m := Finset.prod_congr rfl fun j hj =>
      (Finset.mem_powersetCard.mp (hmem j hj)).2
    _ = m ^ k := by rw [Finset.prod_const, hslots]

def nu (lam : ℕ → ℝ) (H j p : ℕ) : ℝ := (1 / ((p : ℝ) + 1)) / Vj lam H j

theorem birth_mass_le_one (lam : ℕ → ℝ) (H j : ℕ) : ∑ p ∈ Pj lam H j, nu lam H j p ≤ 1 := by
  have hV : 0 ≤ Vj lam H j := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ p ∈ Pj lam H j, nu lam H j p ≤ ∑ p ∈ Pj lam H j, (1 / (p : ℝ)) / Vj lam H j := by
         refine Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ hV
         have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
         exact one_div_le_one_div_of_le (by exact_mod_cast hpr.pos) (by linarith)
    _ = Vj lam H j / Vj lam H j := (Finset.sum_div ..).symm
    _ ≤ 1 := by by_cases h : Vj lam H j = 0 <;> simp [h]

theorem birth_atom_bound {lam : ℕ → ℝ} {H j p : ℕ} (hv : 1 / 30 ≤ Vj lam H j)
    (hp : p ∈ Pj lam H j) : nu lam H j p ≤ 30 * Real.exp (-(sc lam j)) := by
  have he := (Finset.mem_filter.mp hp).2.2.2.1
  have hepos : 0 < Real.exp (sc lam j) := Real.exp_pos _
  have hvpos : 0 < Vj lam H j := by linarith
  unfold nu
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hvpos]
  calc 1 / ((p : ℝ) + 1) ≤ 1 / Real.exp (sc lam j) :=
          one_div_le_one_div_of_le hepos (by linarith)
    _ ≤ 30 / Real.exp (sc lam j) * Vj lam H j := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hepos]
          linarith


open Classical in
private lemma prodCard_sum_inv_le {H k m N : ℕ} {lam : ℕ → ℝ} (hH : 4 ≤ H)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (sc lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * (sc lam j))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤ V ^ m := by
  intro L inInt P_j V_j V isProdCard
  have hsingle : ∀ j ∈ Jp,
      (Nat.factorial m : ℝ) *
        ∑ S ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (V_j j) ^ m := by
    intro j _
    have hgen : ∀ (n : ℕ) (A : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ A, 0 ≤ f x) →
        (Nat.factorial n : ℝ) * ∑ S ∈ A.powersetCard n, ∏ x ∈ S, f x ≤ (∑ x ∈ A, f x) ^ n := by
      intro n
      induction n with
      | zero =>
        intro A f _
        simp [Finset.powersetCard_zero]
      | succ r ih =>
        intro A f hf
        have hstep :
            ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x ≤
              (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x := by
          have h1 : ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
          rw [h1]
          have h2 : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mul_prod_erase S f hx]
          rw [h2]
          let dom := (A.powersetCard (r + 1)).sigma (fun S => S)
          have hsigma : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y =
              ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y :=
            (Finset.sum_sigma (A.powersetCard (r + 1)) (fun S => S)
              (fun u => f u.2 * ∏ y ∈ u.1.erase u.2, f y)).symm
          rw [hsigma]
          have hprod : (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ y ∈ T, f y =
              ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y := by
            rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
          rw [hprod]
          let g : (Σ _ : Finset ℕ, ℕ) → ℕ × Finset ℕ := fun u => (u.2, u.1.erase u.2)
          have hinj : Set.InjOn g (dom : Set _) := by
            intro u₁ hu₁ u₂ hu₂ heq
            rcases Finset.mem_sigma.mp hu₁ with ⟨_, hx1⟩
            rcases Finset.mem_sigma.mp hu₂ with ⟨_, hx2⟩
            have hfst : u₁.2 = u₂.2 := congrArg Prod.fst heq
            have hsnd : u₁.1.erase u₁.2 = u₂.1.erase u₂.2 := congrArg Prod.snd heq
            have hS : u₁.1 = u₂.1 := by
              calc u₁.1 = insert u₁.2 (u₁.1.erase u₁.2) := (Finset.insert_erase hx1).symm
                _ = insert u₂.2 (u₂.1.erase u₂.2) := by rw [hsnd, hfst]
                _ = u₂.1 := Finset.insert_erase hx2
            cases u₁; cases u₂; simp only at hS hfst; subst hS; subst hfst; rfl
          have hsub : dom.image g ⊆ A ×ˢ A.powersetCard r := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
            rcases Finset.mem_sigma.mp hu with ⟨hS, hxS⟩
            rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
            refine Finset.mem_product.mpr ⟨hSA hxS, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
            · exact Finset.Subset.trans (Finset.erase_subset _ _) hSA
            · rw [Finset.card_erase_of_mem hxS, hScard]; omega
          calc
            ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y
                = ∑ p ∈ dom.image g, f p.1 * ∏ y ∈ p.2, f y :=
                  (Finset.sum_image (f := fun p : ℕ × Finset ℕ => f p.1 * ∏ y ∈ p.2, f y) hinj).symm
            _ ≤ ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
                    rcases Finset.mem_product.mp hp with ⟨hxA, hT⟩
                    exact mul_nonneg (hf p.1 hxA)
                      (Finset.prod_nonneg fun y hy => hf y ((Finset.mem_powersetCard.mp hT).1 hy))
        rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        calc
          ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x)
              = (Nat.factorial r : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x) := by ring
          _ ≤ (Nat.factorial r : ℝ) * ((∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (∑ x ∈ A, f x) * ((Nat.factorial r : ℝ) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) := by ring
          _ ≤ (∑ x ∈ A, f x) * (∑ x ∈ A, f x) ^ r :=
                mul_le_mul_of_nonneg_left (ih A f hf) (Finset.sum_nonneg hf)
          _ = (∑ x ∈ A, f x) ^ (r + 1) := by rw [pow_succ']
    have hres := hgen m (P_j j) (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
    convert hres using 2
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
  let piSet := Jp.pi (fun j => (P_j j).powersetCard m)
  have hsum_c :
      ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤
        ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    let toPi : ℕ → (j : ℕ) → j ∈ Jp → Finset ℕ :=
      fun c j _ => c.primeFactors.filter (inInt j)
    have hprod_eq : ∀ c ∈ (Finset.Icc 1 N).filter isProdCard,
        toPi c ∈ piSet ∧ c = ∏ j ∈ Jp.attach, ∏ p ∈ toPi c j.1 j.2, p := by
      intro c hc
      obtain ⟨_, hmem, he⟩ := prodcard_members (lam := lam) (Jp := Jp) hH (Finset.mem_filter.mp hc).2
      refine ⟨Finset.mem_pi.mpr hmem, he.trans ?_⟩
      exact (Finset.prod_attach Jp (fun j => ∏ p ∈ members lam H c j, p)).symm
    let valPi : ((j : ℕ) → j ∈ Jp → Finset ℕ) → ℝ :=
      fun S => ∏ j ∈ Jp.attach, (1 : ℝ) / ((∏ p ∈ S j.1 j.2, p : ℕ) : ℝ)
    have hsum_pi :
        ∑ S ∈ piSet, valPi S =
          ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      simp only [valPi, piSet, Finset.prod_sum]
    have hinj : Set.InjOn toPi (((Finset.Icc 1 N).filter isProdCard : Finset ℕ) : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [(hprod_eq c₁ hc₁).2, (hprod_eq c₂ hc₂).2, heq]
    have hsub_pi : ((Finset.Icc 1 N).filter isProdCard).image toPi ⊆ piSet := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
      exact (hprod_eq c hc).1
    calc
      ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ)
          = ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, valPi (toPi c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have heq := (hprod_eq c hc).2
            conv_lhs => rw [heq]
            simp only [valPi, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      _ = ∑ S ∈ ((Finset.Icc 1 N).filter isProdCard).image toPi, valPi S :=
            (Finset.sum_image (f := valPi) hinj).symm
      _ ≤ ∑ S ∈ piSet, valPi S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := hsum_pi
  calc
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ)
        ≤ ((Nat.factorial m : ℝ) ^ k) *
            ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = ∏ j ∈ Jp, ((Nat.factorial m : ℝ) *
          ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hJp_card]
    _ ≤ ∏ j ∈ Jp, (V_j j) ^ m :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hsingle
    _ = V ^ m := by rw [Finset.prod_pow]

open Classical in
theorem initial_mass_le_one {H k m N : ℕ} {lam : ℕ → ℝ} {Jp : Finset ℕ}
    (hH : 4 ≤ H) (hk : Jp.card = k) (hv : 0 < VV lam H Jp) :
    ∑ c ∈ (Finset.Icc 1 N).filter (IsProdCard lam H Jp m),
      ((m.factorial : ℝ) ^ k / (VV lam H Jp) ^ m) *
        ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
  classical
  have h := prodCard_sum_inv_le (H := H) (lam := lam) (m := m) (N := N) hH hk
  change (m.factorial : ℝ) ^ k *
    ∑ c ∈ (Finset.Icc 1 N).filter (IsProdCard lam H Jp m), (1 : ℝ) / c ≤ (VV lam H Jp) ^ m at h
  have hpoint {c : ℕ} (hc : IsProdCard lam H Jp m c) :
      ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤ (1 : ℝ) / c := by
    have hs := (prodcard_members hH hc).1
    calc ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
           ≤ ∏ p ∈ c.primeFactors, (1 : ℝ) / p := by
             refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
             exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
               (by linarith)
      _ = (1 : ℝ) / c := by
        simp only [one_div, Finset.prod_inv_distrib]
        apply congrArg (fun x : ℝ => x⁻¹)
        exact (Nat.cast_prod (R := ℝ) id c.primeFactors).symm.trans
          (congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hs))
  rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_one (pow_pos hv _)]
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ hc => hpoint (Finset.mem_filter.mp hc).2) (by positivity)).trans h


end

end KcThm26.CM

end

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.P1.
section

/-! Block B-Min-A, part 1: forked from ChowlaRelativeMomentContraction (MomentParams). -/

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

structure MomentParams where
  lam : ℕ → ℝ
  Jn : ℕ
  Rn : ℕ
  A : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  H : ℕ
  Jp : Finset ℕ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ
  s : ℝ
  t : ℝ
  r : ℝ

namespace MomentParams

open Classical

variable (P : MomentParams)

def R : ℕ := P.Rn
def κ : ℝ := ((P.Jn + 1).factorial : ℝ) ^ P.k / VV P.lam P.H P.Jp ^ (P.Jn + 1)
def level : ℝ := LL P.H ^ P.A
def active : Finset ℕ := AY P.lam P.H P.Jp P.Y
def cset : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (IsProdCard P.lam P.H P.Jp (P.Jn + 1))
def divisors (c : ℕ) := c.divisors.filter (fun b => b ∈ P.active ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)
def cofactors (c : ℕ) := (P.divisors c).image (fun b => c / b)
def productsOn (I : Finset ℕ) := (Finset.Icc 1 P.H).filter (IsActiveProd P.lam P.H I)
def logScale (i : ℕ) := sc P.lam i

def exceptional (c : ℕ) (r : ℝ) (I : Finset ℕ) (i T : ℕ) : Prop :=
  ∃ d₁ ∈ P.cofactors c, ∃ d₂ ∈ P.cofactors c,
    ∃ Z₁ ∈ P.productsOn (I.erase i), ∃ Z₂ ∈ P.productsOn (I.erase i),
      d₁ * Z₁ ≠ d₂ * Z₂ ∧
      distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (T : ℝ) * r) <
        100 * Real.exp (-P.logScale i)

def good (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ P.divisors c, ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I ∈ P.Jp.powerset, ∀ hI : I.Nonempty,
    let i := I.max' hI
    ∑ T ∈ (P.productsOn (P.Jp \ I)).filter (P.exceptional c r I i),
      (1 : ℝ) / ((T : ℝ) * VV P.lam P.H (P.Jp \ I)) ≤ Real.exp (-(P.logScale i) / 4))

def wbox : Finset Point :=
  let W := Wbd P.D P.Y
  (Finset.Icc (-W) W ×ˢ Finset.Icc (-W) W).filter
    (fun w => Int.gcd w.1 w.2 = 1 ∧ 1 ≤ P.s * tau P.r w ∧ P.s * tau P.r w ≤ 16 ∧
      1 ≤ P.t * tau P.r w - (P.H / (((P.D * P.Y * P.M : ℕ) : ℝ) * P.N₀ * P.s)) * w.2 ∧
      P.t * tau P.r w - (P.H / (((P.D * P.Y * P.M : ℕ) : ℝ) * P.N₀ * P.s)) * w.2 ≤ 2)

def states := (P.wbox ×ˢ P.cset).filter (fun u => P.good u.2 (rrel P.r u.1))
def primes := P.states.biUnion (fun u => u.2.primeFactors)

def allowed (u v : Vertex) : Prop :=
  let d := Nat.gcd u.2 v.2
  u.2 / d ∈ P.active ∧ v.2 / d ∈ P.active ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ det u.1 v.1

def edge (u v : Vertex) : ℂ :=
  let d := Nat.gcd u.2 v.2
  let b := u.2 / d
  let a := v.2 / d
  (((1 : ℝ) / (((P.Jn + 1 : ℝ) ^ P.k) * VV P.lam P.H P.Jp) * (P.D / (d : ℝ)) *
    P.η (a / (P.Y : ℝ)) * P.η (b / (P.Y : ℝ))) : ℂ) *
    Hrel P.ψ P.level P.Y ((-det u.1 v.1) / (d : ℤ)) a b

def closedWalk {n : ℕ} (γ : Fin (n + 1) → Vertex) : Prop :=
  (γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧ ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)

def moment (n : ℕ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter (fun γ =>
    (γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧
    (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ),
      (P.κ : ℂ) * (∏ p ∈ pathPrimes γ, (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ)

local instance primeFact (q : P.primes) : Fact q.val.Prime := by
  obtain ⟨u, _, h⟩ := Finset.mem_biUnion.mp q.property
  exact ⟨Nat.prime_of_mem_primeFactors h⟩

def density {n : ℕ} (γ : Fin (n + 1) → Vertex) := liftDensity (fun i : P.primes => i.val) γ

theorem state_props {u : Vertex} (hu : u ∈ P.states) :
    Int.gcd u.1.1 u.1.2 = 1 ∧ u.2 ≠ 0 ∧ u.1 ∈ P.wbox ∧ u.2 ∈ P.cset ∧ P.good u.2 (rrel P.r u.1) := by
  obtain ⟨hbox, hg⟩ := Finset.mem_filter.mp hu
  obtain ⟨hw, hc⟩ := Finset.mem_product.mp hbox
  have hprim := (Finset.mem_filter.mp hw).2.1
  have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  exact ⟨hprim, by omega, hw, hc, hg⟩

theorem moment_transfer (n : ℕ) :
    P.moment n =
      ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter P.closedWalk,
        (P.κ : ℂ) * (P.density γ : ℂ) *
          ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) := by
  classical
  unfold moment
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hv (j) := P.state_props (Fintype.mem_piFinset.mp hγ j)
  have hcov (p : ℕ) (hp : p ∈ pathPrimes γ) : ∃ q : P.primes, q.val = p := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    exact ⟨⟨p, Finset.mem_biUnion.mpr ⟨γ j, Fintype.mem_piFinset.mp hγ j, hj⟩⟩, rfl⟩
  rw [density, path_density_eq_frozen _ Subtype.val_injective γ (fun j => (hv j).1)
    (fun j => (hv j).2.1) hcov]
  by_cases hc : P.closedWalk γ
  · obtain ⟨h₀, hn, he⟩ := hc
    by_cases ha : agreeLines γ <;> simp [closedWalk, h₀, hn, he, ha, Complex.ofReal_prod]
  · have h : ¬ ((γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧
        (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ) :=
      fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right h, ite_eq_right hc]

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC


namespace MomentParams

open Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Memory := (q : P.primes) → Option (Option (ZMod q.val))

def vacuum : P.Memory := fun _ => none

def flag (u : Vertex) := primeFlags (fun q : P.primes => q.val) u.1 u.2

def lineTransition (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) : ℝ :=
  ∏ q, lineStep (P.flag u q) (z q) (P.flag v q) (t q)

def initialWeight (u : Vertex) : ℝ := ∏ q, activeWeight (P.flag u q)

def endWeight (t : P.Memory) : ℝ := ∏ q, if t q = none then 1 else 0

def projectedEdge (u v : Vertex) := if P.allowed u v then P.edge u v else 0

def positionIndicator (u : Vertex) : ℂ := if u.1 = (1, 0) then 1 else 0

def transfer (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) : ℂ :=
  P.projectedEdge u v * (P.lineTransition u z v t : ℂ)

def startWeight (u : Vertex) : ℂ := (P.κ : ℂ) * (P.initialWeight u : ℂ) * positionIndicator u

def finishWeight (u : Vertex) (t : P.Memory) : ℂ := positionIndicator u * (P.endWeight t : ℂ)

theorem endWeight_indicator (t : P.Memory) : P.endWeight t = if t = P.vacuum then 1 else 0 := by
  unfold endWeight
  rw [Fintype.prod_ite_zero]
  by_cases he : t = P.vacuum
  · subst t
    simp [vacuum]
  · have hn : ¬∀ q, t q = none := fun h => he (funext h)
    rw [ite_eq_right hn, ite_eq_right he]

theorem transfer_on_path {n : ℕ} (γ : Fin (n + 1) → Vertex) :
    P.startWeight (γ 0) * propagate P.transfer (P.finishWeight (γ (Fin.last n)))
      (List.ofFn (fun j : Fin n => γ j.succ)) (γ 0) P.vacuum =
      if P.closedWalk γ then (P.κ : ℂ) * (P.density γ : ℂ) *
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) else 0 := by
  let xs := List.ofFn (fun j : Fin n => γ j.succ)
  have hL : P.density γ = P.initialWeight (γ 0) *
      propagate P.lineTransition P.endWeight xs (γ 0) P.vacuum := by
    unfold density liftDensity
    change _ * propagate _ _ _ _ _ = _ * _
    congr 1
    have he : List.ofFn (fun j : Fin n => P.flag (γ j.succ)) = xs.map P.flag := by
      rw [List.map_ofFn]
      rfl
    change propagate _ _ (List.ofFn fun j : Fin n => P.flag (γ j.succ)) (P.flag (γ 0)) P.vacuum = _
    rw [he]
    exact propagate_map P.flag _ _ xs (γ 0) P.vacuum
  have he : (∏ j : Fin n, P.projectedEdge (γ j.castSucc) (γ j.succ)) =
      if ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ) then
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) else 0 := by
        by_cases h : ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)
        · rw [ite_eq_left h]
          exact Finset.prod_congr rfl fun j _ => ite_eq_left (h j)
        · rw [ite_eq_right h]
          obtain ⟨j, hj⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  change P.startWeight (γ 0) * propagate
    (fun u z v t => P.projectedEdge u v * (P.lineTransition u z v t : ℂ))
    (fun t => positionIndicator (γ (Fin.last n)) * (P.endWeight t : ℂ))
    (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum = _
  rw [propagate_boundary_scalar, propagate_scalar, edgeProduct_fin, he]
  have hcast := propagate_hom Complex.ofRealHom P.lineTransition P.endWeight xs (γ 0) P.vacuum
  change ((propagate P.lineTransition P.endWeight xs (γ 0) P.vacuum : ℝ) : ℂ) =
    propagate (fun u z v t => (P.lineTransition u z v t : ℂ)) (fun t => (P.endWeight t : ℂ))
      (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum at hcast
  rw [← hcast, hL]
  simp only [startWeight, closedWalk, positionIndicator, Complex.ofReal_mul]
  by_cases h₀ : (γ 0).1 = (1, 0) <;> by_cases hn : (γ (Fin.last n)).1 = (1, 0) <;>
    by_cases ha : ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ) <;>
    simp [h₀, hn, ha]
  ring

theorem matrix_moment (n : ℕ) :
    P.moment n = ∑ x : P.states, P.startWeight x *
      kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t)
        (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  rw [P.moment_transfer, Finset.sum_filter]
  simp_rw [← P.transfer_on_path]
  rw [sum_subtype_paths]
  let K := fun (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) => P.transfer u.val z v.val t
  let b := fun (u : P.states) t => P.finishWeight u.val t
  let a := fun (u : P.states) => P.startWeight u.val
  convert (sum_walk_operator K a b n P.vacuum) using 1
  apply Finset.sum_congr rfl
  intro γ _
  apply congrArg (P.startWeight (γ 0).val * ·)
  have he : List.ofFn (fun j : Fin n => (γ j.succ).val) =
      (List.ofFn (fun j : Fin n => γ j.succ)).map Subtype.val := by
    rw [List.map_ofFn]
    rfl
  rw [he]
  exact propagate_map Subtype.val P.transfer _ _ _ _

theorem active_card {H k a : ℕ} {lam : ℕ → ℝ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hJ : Jp.card = k) (ha : IsActiveProd lam H Jp a) : a.primeFactors.card = k := by
  obtain ⟨f, hf, rfl⟩ := ha
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro i hi j hj h
    by_contra hne
    have hpi := (hf i hi).2.2
    rw [h] at hpi
    exact ADPARAMS_inInt_disjoint hH hne hpi (hf j hj).2.2
  rw [(ADPARAMS_sqfree_prod _ _ (fun j hj => (hf j hj).1) hinj).2.1,
    Finset.card_image_of_injOn hinj, hJ]

def support (z : P.Memory) := Finset.univ.filter (fun q => z q ≠ none)

theorem support_vacuum : P.support P.vacuum = ∅ := by simp [support, vacuum]

theorem support_step {u v : Vertex} {z t : P.Memory} (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    (h : P.transfer u z v t ≠ 0) : (P.support t).card ≤ (P.support z).card + P.k := by
  classical
  have hloc : P.lineTransition u z v t ≠ 0 := by
    intro he
    apply h
    simp [transfer, he]
  have hA : P.allowed u v := by
    by_contra h'
    apply h
    simp [transfer, projectedEdge, h']
  let d := Nat.gcd u.2 v.2
  let b := u.2 / d
  have hbc : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b ∈ P.active := hA.1
  have hbn : b ≠ 0 := fun he => (P.state_props hu).2.1 (by simpa [he] using hbc.symm)
  have hcard : b.primeFactors.card = P.k :=
    active_card hH hJ (Finset.mem_filter.mp hb).2
  have hm : Set.MapsTo (fun q : P.primes => q.val)
      (P.support t \ P.support z : Finset _) (b.primeFactors : Set ℕ) := by
    intro q hq
    obtain ⟨ht, hz⟩ := Finset.mem_sdiff.mp hq
    have ht' : t q ≠ none := (Finset.mem_filter.mp ht).2
    have hz' : z q = none := by simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] using hz
    have hq' := Finset.prod_ne_zero_iff.mp hloc q (Finset.mem_univ _)
    change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq'
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp ht'
    rw [hz', hl] at hq'
    by_cases huq : q.val ∣ u.2 <;> by_cases hvq : q.val ∣ v.2
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
    · have hd : ¬ q.val ∣ d := fun hh => hvq (hh.trans (Nat.gcd_dvd_right _ _))
      have hup : q.val ∣ b * d := hbc ▸ huq
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, ((P.primeFact q).out.dvd_mul.mp hup).resolve_right hd, hbn⟩
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
  have hh := Finset.card_le_card_of_injOn _ hm Subtype.val_injective.injOn
  rw [hcard] at hh
  calc (P.support t).card ≤ ((P.support t \ P.support z) ∪ P.support z).card := by
         apply Finset.card_le_card
         intro q hq
         by_cases hq' : q ∈ P.support z
         · exact Finset.mem_union_right _ hq'
         · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hq'⟩)
    _ ≤ _ := by have := Finset.card_union_le (P.support t \ P.support z) (P.support z); omega

def restricted (m : ℕ) (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) : ℂ :=
  if (P.support z).card ≤ m ∧ (P.support t).card ≤ m then P.transfer u.val z v.val t else 0

theorem restrict_iter (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (m n : ℕ) (u : P.states)
    (z : P.Memory) (b : P.states → P.Memory → ℂ) (hn : (P.support z).card + P.k * n ≤ m) :
    kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t) b n u z =
      kernelIter (P.restricted m) b n u z := by
  exact restrict_kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t)
    (fun z => (P.support z).card) P.k (fun u _ _ _ he => P.support_step hH hJ u.property he)
    b m n u z hn

theorem bounded_matrix_moment (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.moment n = ∑ x : P.states, P.startWeight x *
      kernelIter (P.restricted (P.k * n)) (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  rw [P.matrix_moment]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.restrict_iter hH hJ (P.k * n) n x P.vacuum _ (by simp [P.support_vacuum])]

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section


end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC

namespace MomentParams

open Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Space := ↥P.states × P.Memory

def weight (x : P.Space) : ℝ := P.κ * ∏ q, lineMass (P.flag x.1.val q) (x.2 q)

def boundary (x : P.Space) : ℂ := P.finishWeight x.1.val x.2

def matrix (m : ℕ) (x y : P.Space) : ℂ := P.restricted m x.1 x.2 y.1 y.2

theorem weight_nonneg (x : P.Space) : 0 ≤ P.weight x := by
  have hv : 0 ≤ VV P.lam P.H P.Jp := Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  apply mul_nonneg
  · dsimp only [κ]
    positivity
  · exact Finset.prod_nonneg (fun _ _ => by unfold lineMass atom; split <;> positivity)

theorem vacuum_weight (u : P.states) :
    P.weight (u, P.vacuum) = P.κ * P.initialWeight u.val := by
  unfold weight initialWeight
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  simp [lineMass, vacuum, activeWeight]

theorem boundary_eq (u : P.states) (z : P.Memory) :
    P.boundary (u, z) = if u.val.1 = (1, 0) ∧ z = P.vacuum then 1 else 0 := by
  simp only [boundary, finishWeight, positionIndicator, endWeight_indicator]
  split_ifs <;> simp_all

theorem initialWeight_eq (u : P.states) :
    P.initialWeight u.val = ∏ p ∈ u.val.2.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
  let T := Finset.univ.filter (fun q : P.primes => q.val ∣ u.val.2)
  have he : T.image Subtype.val = u.val.2.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, (Finset.mem_filter.mp hq).2, (P.state_props u.property).2.1⟩
    · intro hp
      have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨u.val, u.property, hp⟩
      exact Finset.mem_image.mpr ⟨⟨p, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.dvd_of_mem_primeFactors hp⟩, rfl⟩
  rw [← he, Finset.prod_image Subtype.val_injective.injOn, Finset.prod_filter]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h : q.val ∣ u.val.2 <;> simp [flag, primeFlags, h, activeWeight, prime_line_mass]

theorem boundary_energy (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hv : 0 < VV P.lam P.H P.Jp) :
    energy P.weight P.boundary ≤ 1 := by
  let T := Finset.univ.filter (fun u : P.states => u.val.1 = (1, 0))
  let g := fun c : ℕ => P.κ * ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
  have hroot : energy P.weight P.boundary = ∑ u ∈ T, g u.val.2 := by
    unfold energy
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single P.vacuum]
    · rw [P.vacuum_weight, P.initialWeight_eq, P.boundary_eq]
      change P.κ * _ * _ = if u.val.1 = (1, 0) then P.κ * _ else 0
      by_cases h : u.val.1 = (1, 0) <;> simp [h]
    · intro z _ hz
      rw [P.boundary_eq, ite_eq_right (fun hh => hz hh.2)]
      simp
    · simp
  have hinj : Set.InjOn (fun u : P.states => u.val.2) (T : Set _) := by
    intro u hu v hv he
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) he
  have hsub : T.image (fun u : P.states => u.val.2) ⊆ P.cset := by
    intro c hc
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    exact (P.state_props u.property).2.2.2.1
  have hgn (c : ℕ) : 0 ≤ g c := by
    unfold g κ
    positivity
  rw [hroot, ← Finset.sum_image hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hgn c)).trans
    (initial_mass_le_one hH hJ hv)

theorem moment_pairing (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.moment n = pairing P.weight P.boundary ((matVec (P.matrix (P.k * n)))^[n] P.boundary) := by
  rw [P.bounded_matrix_moment hH hJ, pairing, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single P.vacuum]
  · rw [P.vacuum_weight, P.boundary_eq, kernelIter_eq_matVec]
    change (P.κ : ℂ) * (P.initialWeight u.val : ℂ) * positionIndicator u.val * _ = _
    let v := (matVec (P.matrix (P.k * n)))^[n] P.boundary (u, P.vacuum)
    change (P.κ : ℂ) * (P.initialWeight u.val : ℂ) * positionIndicator u.val * v =
      ((P.κ * P.initialWeight u.val : ℝ) : ℂ) *
        (star (if u.val.1 = (1, 0) ∧ P.vacuum = P.vacuum then (1 : ℂ) else 0) * v)
    by_cases h : u.val.1 = (1, 0) <;> simp [positionIndicator, h]
  · intro z _ hz
    simp [P.boundary_eq, hz]
  · simp

theorem moment_bound_of_contraction (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hv : 0 < VV P.lam P.H P.Jp) (E : ℝ) (n : ℕ)
    (h : weightedBound P.weight (P.matrix (P.k * n)) (LL P.H ^ (-E))) :
    ‖P.moment n‖ ≤ LL P.H ^ (-(n : ℝ) * E) := by
  have hL := (VJ_one_lt_log_of_four_le hH).le
  have hpos : 0 < LL P.H := lt_of_lt_of_le zero_lt_one hL
  rw [P.moment_pairing hH hJ]
  have hB := (pairing_iterate_bound (P.weight_nonneg) (Real.rpow_pos_of_pos hpos _).le h P.boundary n).trans
    (mul_le_mul_of_nonneg_left (P.boundary_energy hH hJ hv) (pow_nonneg (Real.rpow_pos_of_pos hpos _).le n))
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, show -E * (n : ℝ) = -(n : ℝ) * E by ring] at hB
  exact hB

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

def factors (lam : ℕ → ℝ) (H : ℕ) (I : Finset ℕ) (a : ℕ) : ℕ → ℕ :=
  if h : IsActiveProd lam H I a then h.choose else fun _ => 1

theorem factors_spec {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (h : IsActiveProd lam H I a) :
    (∀ i ∈ I, inIntP lam H i (factors lam H I a i)) ∧ a = ∏ i ∈ I, factors lam H I a i := by
  simpa only [factors, dite_eq_left h] using h.choose_spec

theorem factor_dvd {lam : ℕ → ℝ} {H a i : ℕ} {I : Finset ℕ} (ha : IsActiveProd lam H I a)
    (hi : i ∈ I) : factors lam H I a i ∣ a := by
  calc factors lam H I a i ∣ ∏ j ∈ I, factors lam H I a j := Finset.dvd_prod_of_mem _ hi
    _ = a := (factors_spec ha).2.symm

theorem factors_inj {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd lam H I a) :
    Set.InjOn (factors lam H I a) (I : Set ℕ) := by
  intro i hi j hj hh
  by_contra hne
  have h := ((factors_spec ha).1 i hi).2.2
  rw [hh] at h
  exact ADPARAMS_inInt_disjoint hH hne h ((factors_spec ha).1 j hj).2.2

theorem factors_image {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd lam H I a) :
    a.primeFactors = I.image (factors lam H I a) := by
  calc a.primeFactors = (∏ j ∈ I, factors lam H I a j).primeFactors := congrArg Nat.primeFactors (factors_spec ha).2
    _ = _ := (ADPARAMS_sqfree_prod _ _ (fun i hi => ((factors_spec ha).1 i hi).1) (factors_inj hH ha)).2.1

theorem prodcard_quotient {H c b m : ℕ} {lam : ℕ → ℝ} {I : Finset ℕ} (hH : 4 ≤ H)
    (hc : IsProdCard lam H I (m + 1) c) (hb : IsActiveProd lam H I b) (hbc : b ∣ c) :
    IsProdCard lam H I m (c / b) ∧ Nat.Coprime b (c / b) := by
  obtain ⟨hsq, hmem, hprod⟩ := prodcard_members hH hc
  let f := factors lam H I b
  have hf := factors_spec hb
  let S := members lam H c
  have hfm (i : ℕ) (hi : i ∈ I) : f i ∈ S i := by
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(hf.1 i hi).1, (factor_dvd hb hi).trans hbc, hsq.ne_zero⟩, hf.1 i hi⟩
  have he : b * (∏ i ∈ I, ∏ p ∈ (S i).erase (f i), p) = c := by
    conv_lhs => lhs; rw [hf.2]
    rw [← Finset.prod_mul_distrib, hprod]
    exact Finset.prod_congr rfl (fun i hi => Finset.mul_prod_erase (S i) id (hfm i hi))
  have hbpos : 0 < b := by
    calc 0 < ∏ i ∈ I, f i := Finset.prod_pos (fun i hi => (hf.1 i hi).1.pos)
      _ = b := hf.2.symm
  have hmul := Nat.mul_div_cancel' hbc
  refine ⟨⟨fun i => (S i).erase (f i), fun i hi => ?_, ?_⟩, ?_⟩
  · obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp (hmem i hi)
    refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs, ?_⟩
    rw [Finset.card_erase_of_mem (hfm i hi), show (S i).card = m + 1 from hcard]
    omega
  · apply Nat.eq_of_mul_eq_mul_left hbpos
    exact hmul.trans he.symm
  · rw [← hmul] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1

namespace MomentParams

variable (P : MomentParams)

theorem product_mass (I : Finset ℕ) :
    ∑ T ∈ P.productsOn I, (1 : ℝ) / T ≤ VV P.lam P.H I := by
  let f := factors P.lam P.H I
  let F (T : ℕ) (j : ℕ) (_ : j ∈ I) := f T j
  let S := I.pi (fun j => Pj P.lam P.H j)
  let w := fun g : (j : ℕ) → j ∈ I → ℕ => ∏ j : I, (1 : ℝ) / g j.val j.property
  have hm {T} (h : T ∈ P.productsOn I) : IsActiveProd P.lam P.H I T := (Finset.mem_filter.mp h).2
  have hi : Set.InjOn F (P.productsOn I : Set ℕ) := by
    intro T h U h' he
    exact ((factors_spec (hm h)).2.trans (Finset.prod_congr rfl
      (fun j hj => congrFun (congrFun he j) hj))).trans (factors_spec (hm h')).2.symm
  have hsub : (P.productsOn I).image F ⊆ S := by
    intro g hg
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hTlo, hThi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hT).1
    refine Finset.mem_pi.mpr fun j hj => ?_
    have h := (factors_spec (hm hT)).1 j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1.one_le,
      (Nat.le_of_dvd (by omega) (factor_dvd (hm hT) hj)).trans hThi⟩, h⟩
  calc ∑ T ∈ P.productsOn I, (1 : ℝ) / T = ∑ T ∈ P.productsOn I, w (F T) := by
         refine Finset.sum_congr rfl fun T hT => ?_
         simp only [w, F, f, one_div, Finset.prod_inv_distrib]
         apply congrArg (fun x : ℝ => x⁻¹)
         have hf : T = ∏ j : I, factors P.lam P.H I T j.val := by
           rw [Finset.prod_coe_sort I (factors P.lam P.H I T)]
           exact (factors_spec (hm hT)).2
         exact_mod_cast hf
    _ = ∑ g ∈ (P.productsOn I).image F, w g := (Finset.sum_image hi).symm
    _ ≤ ∑ g ∈ S, w g := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold w; positivity)
    _ = VV P.lam P.H I := by
      unfold S w VV Vj
      rw [Finset.prod_sum]
      apply Finset.sum_congr rfl
      intro g _
      rfl

theorem normalized_product_mass (I : Finset ℕ) (hv : 0 < VV P.lam P.H I) :
    ∑ T ∈ P.productsOn I, (1 : ℝ) / ((T : ℝ) * VV P.lam P.H I) ≤ 1 := by
  simp only [div_mul_eq_div_div, ← Finset.sum_div]
  exact (div_le_one hv).mpr (P.product_mass I)

theorem admissible_divisor {u v : Vertex} (hu : u ∈ P.states) (ha : P.allowed u v) :
    let d := u.2.gcd v.2
    u.2 / d ∈ P.divisors u.2 ∧ d ∈ P.cofactors u.2 := by
  let d := u.2.gcd v.2
  let b := u.2 / d
  have hd : d ∣ u.2 := Nat.gcd_dvd_left _ _
  have hb : b ∣ u.2 := Nat.div_dvd_of_dvd hd
  have h := (P.state_props hu).2.1
  have he : u.2 / b = d := Nat.div_div_self hd h
  have hh : b ∈ P.divisors u.2 := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hb, h⟩, ha.1, he ▸ ha.2.2.1, he ▸ ha.2.2.2.1⟩
  exact ⟨hh, Finset.mem_image.mpr ⟨b, hh, he⟩⟩

theorem allowed_symm {u v : Vertex} (ha : P.allowed u v) : P.allowed v u := by
  unfold allowed at ha ⊢
  rw [Nat.gcd_comm]
  refine ⟨ha.2.1, ha.1, ha.2.2.1, ha.2.2.2.1, ?_⟩
  rw [show det v.1 u.1 = -det u.1 v.1 by unfold det; ring]
  exact dvd_neg.mpr ha.2.2.2.2

theorem state_good_block {u : Vertex} (hu : u ∈ P.states) {b : ℕ} (hb : b ∈ P.divisors u.2)
    {v : Point} (hdv : ((u.2 / b : ℕ) : ℤ) ∣ det u.1 v) :
    u.1 ∈ Wgood P.H P.M P.N₀ P.Y P.D (u.2 / b) P.s P.t P.r v := by
  obtain ⟨_, _, hw, _, hgood⟩ := P.state_props hu
  obtain ⟨hbox, hu', h₁, h₂, h₃, h₄⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hbox, hu', h₁, h₂, h₃, h₄, hdv, hgood.1 b hb⟩

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC


namespace MomentParams

open Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def exits (u v : Vertex) := Finset.univ.filter (fun q : P.primes => q.val ∣ u.2 ∧ ¬q.val ∣ v.2)

def births (u : Vertex) (z : P.Memory) (v : Vertex) :=
  Finset.univ.filter (fun q : P.primes => ¬q.val ∣ u.2 ∧ q.val ∣ v.2 ∧ z q = none)

def returns (u : Vertex) (z : P.Memory) (v : Vertex) :=
  Finset.univ.filter (fun q : P.primes => ¬q.val ∣ u.2 ∧ q.val ∣ v.2 ∧ z q ≠ none)

theorem sum_lineTransition (u : Vertex) (z : P.Memory) (v : Vertex) :
    ∑ t, |P.lineTransition u z v t| = ∏ q, lineRow (P.flag u q) (z q) (P.flag v q) := by
  unfold lineTransition lineRow
  simp_rw [Finset.abs_prod]
  exact (Fintype.prod_sum (fun (q : P.primes) (t : Option (Option (ZMod q.val))) =>
    |lineStep (P.flag u q) (z q) (P.flag v q) t|)).symm

theorem lineRow_bound (u : Vertex) (z : P.Memory) (v : Vertex) :
    ∑ t, |P.lineTransition u z v t| ≤ (3 : ℝ) ^ (P.exits u v).card *
      ∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1) := by
  rw [P.sum_lineTransition]
  refine (Finset.prod_le_prod₀ (fun q _ => lineRow_nonneg _ _ _) (fun q _ => lineRow_bounded (P.flag u q) (z q) (P.flag v q))).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · rw [← Finset.prod_const, exits, Finset.prod_filter]
    exact Finset.prod_congr rfl (fun q _ => by
      by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;> simp [flag, primeFlags, hu, hv])
  · rw [births, Finset.prod_filter]
    exact Finset.prod_congr rfl (fun q _ => by
      by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;> simp [flag, primeFlags, hu, hv, prime_line_mass])

theorem exits_card_le {u v : Vertex} (hu : u ∈ P.states) (ha : P.allowed u v)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) : (P.exits u v).card ≤ P.k := by
  let d := u.2.gcd v.2
  let b := u.2 / d
  have he : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b ∈ P.active := ha.1
  have hbn : b ≠ 0 := fun h => (P.state_props hu).2.1 (by simpa [h] using he.symm)
  have hcard := active_card hH hJ (Finset.mem_filter.mp hb).2
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun q : P.primes => q.val) _ Subtype.val_injective.injOn
  intro q hq
  obtain ⟨hp, hn⟩ := (Finset.mem_filter.mp hq).2
  have hd : ¬q.val ∣ d := fun hh => hn (hh.trans (Nat.gcd_dvd_right _ _))
  have hh : q.val ∣ b * d := he ▸ hp
  exact Nat.mem_primeFactors.mpr ⟨Fact.out, ((P.primeFact q).out.dvd_mul.mp hh).resolve_right hd, hbn⟩

theorem positive_return_of_change {u v : Vertex} {z t : P.Memory}
    (hz : z ≠ t) (h : P.lineTransition u z v t ≠ 0) :
    (P.returns u z v).Nonempty ∨ (P.returns v t u).Nonempty := by
  have hne : ∃ q, z q ≠ t q := by
    by_contra! hg
    exact hz (funext hg)
  obtain ⟨q, hq⟩ := hne
  have hq' := Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _)
  change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq'
  by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2
  · cases h₁ : z q <;> cases h₂ : t q <;> simp [flag, primeFlags, hu, hv, h₁, h₂, lineStep] at hq hq'
  · right
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, ?_⟩⟩
    intro ht
    cases h₁ : z q <;> simp [flag, primeFlags, hu, hv, h₁, ht, lineStep] at hq hq'
  · left
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, ?_⟩⟩
    intro hz'
    cases h₁ : t q <;> simp [flag, primeFlags, hu, hv, h₁, hz', lineStep] at hq hq'
  · simp [flag, primeFlags, hu, hv, lineStep, hq] at hq'

end MomentParams

end

end KcThm26.CM

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def divisor (u v : Vertex) := u.2.gcd v.2
def incoming (u v : Vertex) := v.2 / divisor u v
def departing (u v : Vertex) := u.2 / divisor u v

def atPrime (z : P.Memory) (p : ℕ) : Option (Option (ZMod p)) :=
  if h : p ∈ P.primes then z ⟨p, h⟩ else none

def incomingFactor (u v : Vertex) : ℕ → ℕ := factors P.lam P.H P.Jp (incoming u v)

def returnIndices (u : Vertex) (z : P.Memory) (v : Vertex) : Finset ℕ :=
  P.Jp.filter (fun i => P.atPrime z (P.incomingFactor u v i) ≠ none)

def partProd (u v : Vertex) (I : Finset ℕ) := ∏ i ∈ I, P.incomingFactor u v i

theorem allowed_arithmetic {u v : Vertex} (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v) :
    IsActiveProd P.lam P.H P.Jp (incoming u v) ∧
      IsProdCard P.lam P.H P.Jp (P.Jn) (divisor u v) ∧
      Nat.Coprime (incoming u v) u.2 ∧
      v.2 = incoming u v * divisor u v ∧ u.2 = departing u v * divisor u v := by
  let d := divisor u v
  let a := incoming u v
  let b := departing u v
  have hd₁ : d ∣ u.2 := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ v.2 := Nat.gcd_dvd_right _ _
  have hb : b ∈ P.active := ha.1
  have ha' : a ∈ P.active := ha.2.1
  have hac := (Finset.mem_filter.mp ha').2
  have hbmul : b * d = u.2 := Nat.div_mul_cancel hd₁
  have hamul : a * d = v.2 := Nat.div_mul_cancel hd₂
  have hp := (P.state_props hv).2.1
  have hpos : 0 < u.2.gcd v.2 := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props hu).2.1)
  have hcop : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hpos).symm
  have h := prodcard_quotient hH (Finset.mem_filter.mp (P.state_props hv).2.2.2.1).2 hac
    (Nat.div_dvd_of_dvd hd₂)
  change IsProdCard P.lam P.H P.Jp (P.Jn) (v.2 / a) ∧ Nat.Coprime a (v.2 / a) at h
  rw [show v.2 / a = d from Nat.div_div_self hd₂ hp] at h
  refine ⟨hac, h.1, ?_, hamul.symm, hbmul.symm⟩
  rw [← hbmul]
  exact Nat.coprime_mul_iff_right.mpr ⟨hcop, h.2⟩

theorem part_mem {u v : Vertex} (ha : P.allowed u v) (hYH : 4 * P.Y ≤ P.H)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) : P.partProd u v I ∈ P.productsOn I := by
  let a := incoming u v
  have ha' : a ∈ P.active := ha.2.1
  obtain ⟨hIcc, h⟩ := Finset.mem_filter.mp ha'
  have hf := (factors_spec h).1
  have he := (factors_spec h).2
  have hd : P.partProd u v I ∣ a := by
    calc P.partProd u v I ∣ ∏ i ∈ P.Jp, P.incomingFactor u v i :=
           Finset.prod_dvd_prod_of_subset _ _ _ hI
      _ = a := he.symm
  have hap : 0 < a := by
    calc 0 < ∏ j ∈ P.Jp, P.incomingFactor u v j := Finset.prod_pos (fun j hj => (hf j hj).1.pos)
      _ = a := he.symm
  have hTpos : 0 < P.partProd u v I :=
    Finset.prod_pos (fun i hi => (hf i (hI hi)).1.pos)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hTpos, (Nat.le_of_dvd hap hd).trans
    ((Finset.mem_Icc.mp hIcc).2.trans hYH)⟩, P.incomingFactor u v, fun i hi => hf i (hI hi), rfl⟩

theorem split_product {u v : Vertex} (ha : P.allowed u v) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) {i : ℕ} (hi : i ∈ I) :
    v.2 = P.incomingFactor u v i * (divisor u v * P.partProd u v (I.erase i) *
      P.partProd u v (P.Jp \ I)) := by
  have h : IsActiveProd P.lam P.H P.Jp (incoming u v) := (Finset.mem_filter.mp ha.2.1).2
  have he := (factors_spec h).2
  have hd : incoming u v * divisor u v = v.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [← hd]
  conv_lhs => lhs; rw [he]
  change (∏ j ∈ P.Jp, P.incomingFactor u v j) * _ = _
  rw [← Finset.prod_sdiff hI, ← Finset.mul_prod_erase I (P.incomingFactor u v) hi]
  unfold partProd
  ring

def rawDet (u v : Vertex) := det u.1 v.1 = (v.2 : ℤ) - u.2

theorem good_return_fiber {u : Vertex} {z : P.Memory} (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H)
    (hu : u ∈ P.states) (hs : 0 < P.s) {I : Finset ℕ} {i p T : ℕ} [Fact p.Prime]
    (hi : i ∈ I) (hI : I ⊆ P.Jp) (hp : 16 ≤ p) (hbad : ¬P.exceptional u.2 (rrel P.r u.1) I i T)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ P.allowed u v ∧ rawDet u v ∧
      P.incomingFactor u v i = p ∧ P.partProd u v (P.Jp \ I) = T ∧
      P.atPrime z p = some (line p v.1)) : S.card ≤ 1 := by
  obtain he | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  have h₀ := hS v₀ hv₀
  have ha₀ := P.allowed_arithmetic hH hu h₀.1 h₀.2.1
  have hact := (factors_spec ha₀.1).1 i (hI hi)
  have hpd := factor_dvd ha₀.1 (hI hi)
  change inIntP P.lam P.H i (P.incomingFactor u v₀ i) at hact
  change P.incomingFactor u v₀ i ∣ incoming u v₀ at hpd
  rw [h₀.2.2.2.1] at hact hpd
  have hpc : ¬p ∣ u.2 := fun h => hact.1.not_dvd_one (ha₀.2.2.1 ▸ Nat.dvd_gcd hpd h)
  have hbox {u : Vertex} (hu : u ∈ P.states) : P.s * tau P.r u.1 ∈ Set.Icc (1 : ℝ) 16 :=
    ⟨(Finset.mem_filter.mp (P.state_props hu).2.2.1).2.2.1,
      (Finset.mem_filter.mp (P.state_props hu).2.2.1).2.2.2.1⟩
  apply raw_target_fiber_card (p := p) (c := u.2) (Tf := T) hs (P.state_props hu).1 (hbox hu)
    hpc hact.2.2.1 hp S (divisor u) (fun v => P.partProd u v (I.erase i))
  · intro v hv
    obtain ⟨hvs, ha, hr, hf, ht, _⟩ := hS v hv
    have hh := P.split_product ha hI hi
    rw [hf, ht] at hh
    exact ⟨hbox hvs, hh, hr⟩
  · intro v hv v' hv'
    have hv'₁ := hS v hv
    have hv'₂ := hS v' hv'
    apply (line_eq_iff (P.state_props hv'₁.1).1 (P.state_props hv'₂.1).1).mp
    exact Option.some.inj (hv'₁.2.2.2.2.2.symm.trans hv'₂.2.2.2.2.2)
  · intro v hv v' hv' hn
    apply le_of_not_gt
    intro he
    have h₁ := (hS v hv).2.1
    have h₂ := (hS v' hv').2.1
    exact hbad ⟨_, (P.admissible_divisor hu h₁).2, _, (P.admissible_divisor hu h₂).2,
      _, P.part_mem h₁ hYH ((Finset.erase_subset _ _).trans hI),
      _, P.part_mem h₂ hYH ((Finset.erase_subset _ _).trans hI), hn, he⟩

theorem births_mass_le {u v : Vertex} (z : P.Memory) (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v) :
    (∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1)) ≤
      1 / (P.partProd u v (P.Jp \ P.returnIndices u z v) : ℝ) := by
  let I := P.Jp \ P.returnIndices u z v
  let f := P.incomingFactor u v
  let a := incoming u v
  have hh := P.allowed_arithmetic hH hu hv ha
  have hf := factors_spec hh.1
  have he : (P.births u z v).image Subtype.val = I.image f := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨huq, hvq, hz⟩ := (Finset.mem_filter.mp hq).2
      have hpd : ¬q.val ∣ divisor u v := fun hm => huq (hm.trans (Nat.gcd_dvd_left _ _))
      rw [hh.2.2.2.1] at hvq
      have hqa : q.val ∣ a := ((P.primeFact q).out.dvd_mul.mp hvq).resolve_right hpd
      have han : a ≠ 0 := fun h => (P.state_props hv).2.1 (by simpa [show incoming u v = 0 from h] using hh.2.2.2.1)
      have hmem := Nat.mem_primeFactors.mpr ⟨(P.primeFact q).out, hqa, han⟩
      rw [factors_image hH hh.1] at hmem
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      change f i = q.val at he
      refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, ?_⟩, he⟩
      intro h
      have hn := (Finset.mem_filter.mp h).2
      change P.atPrime z (f i) ≠ none at hn
      rw [he, atPrime, dite_eq_left q.property] at hn
      exact hn hz
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hj := (Finset.mem_sdiff.mp hi).1
      have hfd : f i ∣ a := factor_dvd hh.1 hj
      have hpf := (hf.1 i hj).1
      have hfv : f i ∣ v.2 := hh.2.2.2.1 ▸ hfd.trans (dvd_mul_right _ _)
      have hfu : ¬f i ∣ u.2 := fun h => hpf.not_dvd_one (hh.2.2.1 ▸ Nat.dvd_gcd hfd h)
      have hq : f i ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv,
        Nat.mem_primeFactors.mpr ⟨hpf, hfv, (P.state_props hv).2.1⟩⟩
      have hnone : P.atPrime z (f i) = none := by
        by_contra hn
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hj, hn⟩)
      rw [atPrime, dite_eq_left hq] at hnone
      exact Finset.mem_image.mpr ⟨⟨_, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu, hfv, hnone⟩, rfl⟩
  let g := fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 1)
  change (∏ q ∈ P.births u z v, g q.val) ≤ _
  have hfI : Set.InjOn f (I : Set ℕ) := (factors_inj hH hh.1).mono (Finset.sdiff_subset : I ⊆ P.Jp)
  rw [← Finset.prod_image (f := g) Subtype.val_injective.injOn, he, Finset.prod_image hfI]
  calc ∏ i ∈ I, g (f i) ≤ ∏ i ∈ I, (1 : ℝ) / (f i : ℝ) := by
         apply Finset.prod_le_prod₀ (fun _ _ => by unfold g; positivity)
         intro i hi
         exact one_div_le_one_div_of_le (by exact_mod_cast (hf.1 i (Finset.mem_sdiff.mp hi).1).1.pos)
           (by linarith)
    _ = _ := by simp only [partProd, Nat.cast_prod, one_div, Finset.prod_inv_distrib]; rfl

end MomentParams

end

end KcThm26.CM

end
