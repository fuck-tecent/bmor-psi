import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.RMCGeneric

/- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.Base.
Source SHA256 4b29aa658f28442cc4cf7ba8a673078724599b44c9722c04b3b7cce8f604c1c5; Git blob 16676a80e8d5b832a5fe99a9e9aee02421640efc.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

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

end SourcePart001

