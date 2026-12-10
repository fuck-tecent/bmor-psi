import Mathlib
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Cor114Core
import Conjectures.Goldbach.KcShiftLem123ExceptionalShiftsRareV2

/-!
# Large-shift primes with small radical: eight distinct prime factors

Proves `Conjectures.Goldbach.KcShiftLargeShiftSmallRadical` directly from
`KcShiftCor114Proof.cor114_main`, `KcShiftThm113Proof.thm113_main`,
`KcShiftLem123V2Aux`, and `KcLem72Hunt`.
-/

noncomputable section

open scoped BigOperators
open Filter Finset

namespace KcShiftSmallRadAux

private lemma squarefree_prod_primes (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hpp : Nat.Prime p := hp p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hqs => ?_
      have hqp : Nat.Prime q := hp q (Finset.mem_insert_of_mem hqs)
      have hne : p ≠ q := fun heq => hps (heq ▸ hqs)
      exact (Nat.coprime_primes hpp hqp).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih fun q hq => hp q (Finset.mem_insert_of_mem hq)⟩

private lemma S_ge_one (N : ℤ) :
    1 ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have hT := KcLem72Hunt.twin_convergence.2
  unfold KcLem72Hunt.twin at hT
  have hf : 1 ≤ ∏ p ∈ N.natAbs.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hh : 2 < (p : ℝ) := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith only [hh])]
      linarith only [hh]
    · exact le_refl 1
  have hm := mul_le_mul hT hf (by norm_num) (by linarith only [hT])
  nlinarith only [hm]

private lemma ev_small_rad (B C₁ : ℝ) (hB : 2 ≤ B) :
    let M : ℝ := ((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3
    ∀ᶠ x : ℝ in atTop,
      let L := Real.log x
      Real.exp 4 ≤ x ∧
      C₁ * L ^ (-(1 / 16 : ℝ)) ≤ 1 / 10 ∧
      4 * L ^ (M + 2 * (7 : ℝ) ^ (7 : ℕ) * B) < x := by
  intro M
  have h1 : ∀ᶠ L : ℝ in atTop, C₁ * L ^ (-(1 / 16 : ℝ)) ≤ 1 / 10 := by
    have ht : Tendsto (fun L : ℝ => C₁ * L ^ (-(1 / 16 : ℝ))) atTop (nhds (C₁ * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).const_mul C₁
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with L hL
    linarith only [hL]
  have h2 : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ (M + 2 * (7 : ℝ) ^ (7 : ℕ) * B) < x := by
    have ho := (isLittleO_log_rpow_rpow_atTop (M + 2 * (7 : ℝ) ^ (7 : ℕ) * B) one_pos).bound
      (show (0 : ℝ) < 1 / 8 by norm_num)
    filter_upwards [ho, eventually_ge_atTop (Real.exp 4)] with x hx hxe
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe
    have hL4 : 4 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hL0 : 0 < Real.log x := by linarith only [hL4]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.rpow_one,
      Real.norm_of_nonneg hx0.le] at hx
    have h4 : 4 * (Real.log x) ^ (M + 2 * (7 : ℝ) ^ (7 : ℕ) * B) ≤ 4 * (1 / 8 * x) :=
      mul_le_mul_of_nonneg_left hx (by norm_num)
    exact lt_of_le_of_lt h4 (by linarith only [hx0])
  filter_upwards [eventually_ge_atTop (Real.exp 4), Real.tendsto_log_atTop.eventually h1, h2]
    with x hxe hC hP
  exact ⟨hxe, hC, hP⟩

private lemma log2_pow7_gt : (76 / 1000 : ℝ) < (Real.log 2) ^ (7 : ℕ) := by
  have h1 : (693 / 1000 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith only [h]
  have h2 : (693 / 1000 : ℝ) ^ (7 : ℕ) < (Real.log 2) ^ (7 : ℕ) :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h3 : (76 / 1000 : ℝ) < (693 / 1000 : ℝ) ^ (7 : ℕ) := by norm_num
  linarith only [h2, h3]

end KcShiftSmallRadAux

theorem Conjectures.Goldbach.KcShiftLargeShiftSmallRadical : (∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 < A → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 2000 → (∏ p ∈ N.natAbs.primeFactors, (p : ℝ)) ≤ (Real.log x) ^ A → ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ x / 2 < (p : ℝ) ∧ ∃ a q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ) ∧ Squarefree a ∧ a.primeFactors.card = 7 ∧ ¬ (q ∣ a) ∧ ∀ r ∈ a.primeFactors, (r : ℝ) < (Real.log x) ^ C) (Classical.decPred _) (Finset.range (Nat.floor x + 1))).card : ℝ) ≥ x / (40 * (Real.log x) ^ 2)) := by
  classical
  obtain ⟨B₆, hB₆, ζ, hζ99, _hζ1, A₀, _hA₀, hCor⟩ :=
    KcShiftCor114Proof.cor114_main 7 (le_refl 7) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B₆', hB₆', ζ', hζ99', _hζ1', A₀', _hA₀', hThm⟩ :=
    KcShiftThm113Proof.thm113_main 0 (1 / 8) le_rfl (by norm_num) 7 (by norm_num)
  let B : ℝ := max B₆ B₆'
  have hB2 : 2 ≤ B := le_trans hB₆ (le_max_left B₆ B₆')
  let C : ℝ := 2 * (7 : ℝ) ^ (7 : ℕ) * B + 1
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨C₁, _hC₁, x₁, hx₁3, hC114⟩ := hCor B (le_max_left B₆ B₆')
  obtain ⟨_, _, x₂, _hx₂3, _, hThmMass⟩ := hThm B (le_max_right B₆ B₆')
  obtain ⟨x₃, _hx₃2, hMass⟩ := hThmMass (1 / 10) (by norm_num)
  obtain ⟨x_z, _hx_z, hth_z⟩ := Conjectures.Goldbach.KcShiftLem123V2Aux.threshold ζ (by linarith only [hζ99])
  obtain ⟨x_z', _hx_z', hth_z'⟩ := Conjectures.Goldbach.KcShiftLem123V2Aux.threshold ζ' (by linarith only [hζ99'])
  obtain ⟨x_ev, hx_ev⟩ := eventually_atTop.mp (KcShiftSmallRadAux.ev_small_rad B C₁ hB2)
  let x₀ : ℝ := max (max (max x₁ x₃) (max x_z x_z')) x_ev
  have hx₀3 : 3 ≤ x₀ := le_trans hx₁3 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨C, hC0, fun _A _hA => ⟨x₀, hx₀3, ?_⟩⟩
  intro x hx N hN hNe hN2000 _hrad
  have hx₁ : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx₃ : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hxz : x_z ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hxz' : x_z' ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hxev : x_ev ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxe4, hC1_le, hPexp⟩ := hx_ev x hxev
  set L : ℝ := Real.log x with hLdef
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hL4 : 4 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hxe4
  have hL1 : 1 < L := by linarith only [hL4]
  have hL0 : 0 < L := by linarith only [hL4]
  have hnb : ¬ (∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧
      (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧
        1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧
      ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ N.natAbs * κ) := by
    rintro ⟨d, inst, χ, hprim, hd, ⟨s₀, hz, hnear, _⟩, _⟩
    exact Conjectures.Goldbach.KcShiftLem123V2Aux.badImpossible (hth_z x hxz) d χ hprim hd s₀ hz hnear
  have hnb' : ¬ (∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧
      (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧
        1 - 2 * (Real.log x) ^ (-ζ') * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧
      ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀' ∧ d ∣ N.natAbs * κ) := by
    rintro ⟨d, inst, χ, hprim, hd, ⟨s₀, hz, hnear, _⟩, _⟩
    exact Conjectures.Goldbach.KcShiftLem123V2Aux.badImpossible (hth_z' x hxz') d χ hprim hd s₀ hz hnear
  have hcnt := (hC114 x hx₁ N hN hNe hN2000 hnb).1 (x / 2) (by linarith only [hN2000]) le_rfl
  have hm := hMass x hx₃ N hN hNe hN2000 hnb'
  dsimp only at hcnt hm
  set mult7 := fun a : ℕ => ∃ f : Fin 7 → ℕ, (∀ i : Fin 7, Nat.Prime (f i)) ∧
    (∀ i : Fin 7, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
      (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin 7, f i
  set M : ℝ := ((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3
  set mset7 := @Finset.filter ℕ mult7 (Classical.decPred mult7) (Finset.range (Nat.ceil (L ^ M) + 1))
  set msetN7 := mset7.filter (fun a => Nat.Coprime a N.natAbs)
  set SN : ℝ := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
  set Mx : ℝ := ∑ a ∈ msetN7,
    SN * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) / (a : ℝ)
  have hSN1 : 1 ≤ SN := KcShiftSmallRadAux.S_ge_one N
  have hMx_lo : (9 / 10 : ℝ) * (Real.log 2) ^ (7 : ℕ) ≤ Mx := by
    have h1 := (abs_le.mp hm).1
    have hlog2_nn : 0 ≤ (Real.log 2) ^ (7 : ℕ) := pow_nonneg (Real.log_nonneg (by norm_num)) 7
    nlinarith only [h1, hSN1, hlog2_nn]
  have hMx_pos : 0 < Mx := lt_of_lt_of_le (by have := KcShiftSmallRadAux.log2_pow7_gt; linarith only [this]) hMx_lo
  set cntP7 := @Finset.filter ℕ
    (fun p : ℕ => Nat.Prime p ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
      ∃ a ∈ msetN7, ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
    (Classical.decPred _) (Finset.range (Nat.floor x + 1))
  have hcnt_lo : x / (40 * L ^ 2) ≤ (cntP7.card : ℝ) := by
    have h1 : (1 - C₁ * L ^ (-(1 / 16 : ℝ))) * (Mx * (x / 2) / L ^ 2) ≤ (cntP7.card : ℝ) := by
      have hlo := (abs_le.mp hcnt).1
      have he1 : Mx * (x - x / 2) / L ^ 2 = Mx * (x / 2) / L ^ 2 := by ring
      have he2 : C₁ * L ^ (-(1 / 8 / 2 : ℝ)) * Mx * (x - x / 2) / L ^ 2 =
          (C₁ * L ^ (-(1 / 16 : ℝ))) * (Mx * (x / 2) / L ^ 2) := by
        rw [show (-(1 / 8 / 2 : ℝ)) = -(1 / 16 : ℝ) by norm_num]; ring
      linarith only [hlo, he1, he2]
    have h2 : (9 / 10 : ℝ) * (Mx * (x / 2) / L ^ 2) ≤ (cntP7.card : ℝ) := by
      have hmain_nn : 0 ≤ Mx * (x / 2) / L ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right (show (9 / 10 : ℝ) ≤ 1 - C₁ * L ^ (-(1 / 16 : ℝ)) by
        linarith only [hC1_le]) hmain_nn
      exact hmul.trans h1
    have h3 : (1 / 40 : ℝ) * (x / L ^ 2) ≤ (9 / 10 : ℝ) * (Mx * (x / 2) / L ^ 2) := by
      have hlog7 := KcShiftSmallRadAux.log2_pow7_gt
      have hc : (1 / 40 : ℝ) ≤ (9 / 10 : ℝ) * ((9 / 10 : ℝ) * (Real.log 2) ^ (7 : ℕ)) * (1 / 2) := by
        linarith only [hlog7]
      have hcoef : (1 / 40 : ℝ) ≤ (9 / 10 : ℝ) * Mx * (1 / 2) := by linarith only [hc, hMx_lo]
      have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ x / L ^ 2 by positivity)
      have heq : (9 / 10 : ℝ) * Mx * (1 / 2) * (x / L ^ 2) = (9 / 10 : ℝ) * (Mx * (x / 2) / L ^ 2) := by ring
      linarith only [hmul, heq]
    have heq40 : x / (40 * L ^ 2) = (1 / 40 : ℝ) * (x / L ^ 2) := by ring
    linarith only [h2, h3, heq40]
  have hsub : cntP7 ⊆ @Finset.filter ℕ
      (fun p : ℕ => Nat.Prime p ∧ x / 2 < (p : ℝ) ∧
        ∃ a q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ) ∧
          Squarefree a ∧ a.primeFactors.card = 7 ∧ ¬ (q ∣ a) ∧
          ∀ r ∈ a.primeFactors, (r : ℝ) < L ^ C)
      (Classical.decPred _) (Finset.range (Nat.floor x + 1)) := by
    intro p hp
    obtain ⟨hR, hpP, hpx2, _hpx, a, haN, q, hqP, hEq⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp
    have ham : a ∈ mset7 := (Finset.mem_filter.mp haN).1
    obtain ⟨f, hfp, hfI, ha_eq⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ham).2
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hneN : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hneN with hlt | hlt
      · have h7 : (7 : ℝ) ^ ((i : ℕ) + 1) ≤ (7 : ℝ) ^ (j : ℕ) :=
          pow_le_pow_right₀ (by norm_num) hlt
        rw [pow_succ] at h7
        have hpos7 : (0 : ℝ) < (7 : ℝ) ^ (i : ℕ) := by positivity
        have hexp : 2 * (7 : ℝ) ^ (i : ℕ) * B ≤ (7 : ℝ) ^ (j : ℕ) * B := by nlinarith only [h7, hpos7, hB2]
        have hrp := Real.rpow_le_rpow_of_exponent_le hL1.le hexp
        have hfi := (hfI i).2
        have hfj := (hfI j).1
        rw [hij] at hfi
        linarith only [hfi, hfj, hrp]
      · have h7 : (7 : ℝ) ^ ((j : ℕ) + 1) ≤ (7 : ℝ) ^ (i : ℕ) :=
          pow_le_pow_right₀ (by norm_num) hlt
        rw [pow_succ] at h7
        have hpos7 : (0 : ℝ) < (7 : ℝ) ^ (j : ℕ) := by positivity
        have hexp : 2 * (7 : ℝ) ^ (j : ℕ) * B ≤ (7 : ℝ) ^ (i : ℕ) * B := by nlinarith only [h7, hpos7, hB2]
        have hrp := Real.rpow_le_rpow_of_exponent_le hL1.le hexp
        have hfj := (hfI j).2
        have hfi := (hfI i).1
        rw [hij] at hfi
        linarith only [hfi, hfj, hrp]
    have hpf : a.primeFactors = Finset.univ.image f := by
      rw [ha_eq]; exact KcLem72Hunt.primeFactors_prod_fin f hfinj hfp
    have hcard7 : a.primeFactors.card = 7 := by
      rw [hpf, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hsqf : Squarefree a := by
      have hpi : ∏ i : Fin 7, f i = ∏ r ∈ Finset.univ.image f, r := by
        rw [Finset.prod_image (fun i _ j _ h => hfinj h)]
      rw [ha_eq, hpi]
      exact KcShiftSmallRadAux.squarefree_prod_primes _ fun r hr => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
        exact hfp i
    have hr_le : ∀ r ∈ a.primeFactors, (r : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (7 : ℕ) * B) := by
      intro r hr
      rw [hpf] at hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      have h7ik : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (7 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt i.isLt)
      have hle : L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ≤ L ^ (2 * (7 : ℝ) ^ (7 : ℕ) * B) :=
        Real.rpow_le_rpow_of_exponent_le hL1.le (by nlinarith only [h7ik, hB2])
      exact (hfI i).2.trans hle
    have hr_ltC : ∀ r ∈ a.primeFactors, (r : ℝ) < L ^ C := by
      intro r hr
      exact lt_of_le_of_lt (hr_le r hr)
        (Real.rpow_lt_rpow_of_exponent_lt hL1 (by dsimp [C]; linarith))
    have haM : (a : ℝ) ≤ L ^ M := by
      rw [ha_eq, Nat.cast_prod]
      calc ∏ i : Fin 7, ((f i : ℕ) : ℝ)
          ≤ ∏ i : Fin 7, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hfI i).2)
        _ = L ^ (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
        _ = L ^ M := by
            congr 1; dsimp [M]
            rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) 7,
              ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
            ring
    have hq_not_dvd : ¬ (q ∣ a) := by
      intro hqdvd
      have ha_ne : a ≠ 0 := by
        rw [ha_eq]; exact Finset.prod_ne_zero_iff.mpr fun i _ => (hfp i).ne_zero
      have hq_mem : q ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqdvd, ha_ne⟩
      have hq_le : (q : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (7 : ℕ) * B) := hr_le q hq_mem
      have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast hEq
      have hNabs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      have hN_hi : (N : ℝ) ≤ (N.natAbs : ℝ) := by rw [← hNabs]; exact le_abs_self _
      have haq_gt : x / 4 < (a : ℝ) * (q : ℝ) := by linarith only [hEqR, hpx2, hN_hi, hN2000, hx0]
      have haq_le : (a : ℝ) * (q : ℝ) ≤ L ^ (M + 2 * (7 : ℝ) ^ (7 : ℕ) * B) := by
        rw [Real.rpow_add hL0]
        exact mul_le_mul haM hq_le (Nat.cast_nonneg q) (Real.rpow_nonneg hL0.le M)
      linarith only [haq_gt, haq_le, hPexp]
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨hR, hpP, hpx2, a, q, hqP, hEq, hsqf, hcard7, hq_not_dvd, hr_ltC⟩
  have hcard_le : (cntP7.card : ℝ) ≤ ((@Finset.filter ℕ
      (fun p : ℕ => Nat.Prime p ∧ x / 2 < (p : ℝ) ∧
        ∃ a q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ) ∧
          Squarefree a ∧ a.primeFactors.card = 7 ∧ ¬ (q ∣ a) ∧
          ∀ r ∈ a.primeFactors, (r : ℝ) < (Real.log x) ^ C)
      (Classical.decPred _) (Finset.range (Nat.floor x + 1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcnt_lo.trans hcard_le
