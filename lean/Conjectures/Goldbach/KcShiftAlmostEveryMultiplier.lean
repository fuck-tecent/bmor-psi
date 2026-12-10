import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier

/-!
# Almost every multiplier satisfies the unweighted Hardy--Littlewood asymptotic

Formalizes Corollary 1.5 (with Theorem 1.17(ii)) of Karalis--Cleveland (fixed-shift paper v4)
for every `k ≥ 7` and `0 < γ ≤ 1` with `γ < (k - 6) / 4`: using the first conjunct of
`Cor73Sharp` from `Conjectures.Goldbach.KcShiftSevenPrimeMultiplier`, the multiplier-set
cardinality bound via `RhSchoenfeldPsi` + `ExplicitPsiSubTheta`, and cutoff comparison between
the weighted count `Rw` and the unweighted count `cnt`.
-/

namespace KcShiftAlmostEveryProof

open Finset Filter

private noncomputable def theta (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private lemma theta_input (y : ℝ) (hy : (73.2 : ℝ) ≤ y) : |theta y - y| ≤
    Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2 * y ^ (1 / 3 : ℝ) * Real.log y := by
  have hz (z : ℂ) (hz : 1 / 2 < z.re) (hz₁ : z ≠ 1) : riemannZeta z ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) z hz (Or.inr hz₁))
  let ψ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
  have hψ : |ψ - y| ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi hz y hy
  have hpow := Conjectures.Goldbach.ExplicitPsiSubTheta y (by linarith)
  change 0 ≤ ψ - theta y ∧ ψ - theta y ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y at hpow
  have hgap : |theta y - ψ| ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
    rw [abs_of_nonpos (show theta y - ψ ≤ 0 by linarith [hpow.1])]
    linarith only [hpow.2]
  exact (abs_sub_le (theta y) ψ y).trans (by linarith only [hgap, hψ])

private lemma eventually_theta_error :
    ∃ T : ℝ, 100 ≤ T ∧ ∀ y : ℝ, T ≤ y → |theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
  have hlog : ∀ᶠ y : ℝ in atTop, (Real.log y) ^ 2 ≤ (1 / 10 : ℝ) * y ^ (1 / 4 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 10), eventually_ge_atTop (1 : ℝ)] with y hy h1
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log y)),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] using hy
  have ht : ∀ᶠ y : ℝ in atTop, (100 : ℝ) ≤ y ∧ |theta y - y| ≤ y ^ (3 / 4 : ℝ) := by
    filter_upwards [hlog, eventually_ge_atTop (100 : ℝ)] with y hpow h100
    have h73 : (73.2 : ℝ) ≤ y := by linarith
    have h1 : 1 ≤ y := by linarith
    have hy : 0 < y := by linarith
    have hL : 1 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy]
      have := Real.exp_one_lt_d9
      linarith
    have hL2 : 1 ≤ (Real.log y) ^ 2 := by nlinarith
    have hLy : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      norm_num at h; exact h
    have h13 : y ^ (1 / 3 : ℝ) ≤ Real.sqrt y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    let J := Real.sqrt y * (Real.log y) ^ 2
    have hb₁ : J / (8 * Real.pi) ≤ J := div_le_self (by dsimp [J]; positivity) hpi
    have hb₂ : Real.log 4 * Real.sqrt y ≤ 3 * J := by
      exact mul_le_mul hlog4 (le_mul_of_one_le_right (Real.sqrt_nonneg _) hL2)
        (Real.sqrt_nonneg _) (by norm_num)
    have hb₃ : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * J := by
      dsimp [J]
      calc 2 * y ^ (1 / 3 : ℝ) * Real.log y = 2 * (y ^ (1 / 3 : ℝ) * Real.log y) := by ring
        _ ≤ 2 * (Real.sqrt y * (Real.log y) ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul h13 hLy (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
    have hle : 6 * J ≤ y ^ (3 / 4 : ℝ) := by
      calc 6 * J ≤ 10 * J := mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [J]; positivity)
        _ = Real.sqrt y * (10 * (Real.log y) ^ 2) := by dsimp [J]; ring
        _ ≤ Real.sqrt y * y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = y ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    refine ⟨h100, (theta_input y h73).trans ?_⟩
    dsimp [J] at hb₁ hb₂ hb₃ hle
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp ht
  exact ⟨max 100 T, le_max_left _ _, fun y hy => (hT y ((le_max_right _ _).trans hy)).2⟩

lemma band_card_lower : ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ y : ℝ, T₀ ≤ y →
    let Pf := (Finset.Icc 1 (Nat.ceil (y ^ 2))).filter
      (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2)
    y ^ 2 ≤ 2 * Real.log (y ^ 2) * (Pf.card : ℝ) := by
  obtain ⟨T, hT100, hTheta⟩ := eventually_theta_error
  refine ⟨max T 100, le_max_right _ _, ?_⟩
  intro y hy Pf
  have hyT : T ≤ y := le_trans (le_max_left _ _) hy
  have hy100 : 100 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hy2T : T ≤ y ^ 2 := by nlinarith
  have hth1 := hTheta y hyT
  have hth2 := hTheta (y ^ 2) hy2T
  have hsub : (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by nlinarith))⟩, hp.2⟩
  have hPf_eq : Pf = (Finset.Icc 1 ⌊y ^ 2⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [Pf, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpP, hlo, hhi⟩
      refine ⟨⟨⟨hp1, Nat.le_floor hhi⟩, hpP⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      exact not_le.mpr hlo ((Nat.le_floor_iff hy0.le).mp hle)
    · rintro ⟨⟨⟨hp1, hle2⟩, hpP⟩, hnot⟩
      have hhi : (p : ℝ) ≤ y ^ 2 := (Nat.le_floor_iff (by positivity)).mp hle2
      have hlo : y < (p : ℝ) := by
        by_contra h
        push Not at h
        exact hnot ⟨⟨hp1, Nat.le_floor h⟩, hpP⟩
      refine ⟨⟨hp1, ?_⟩, hpP, hlo, hhi⟩
      exact_mod_cast hhi.trans (Nat.le_ceil _)
  have hsum_eq : ∑ p ∈ Pf, Real.log (p : ℝ) = theta (y ^ 2) - theta y := by
    unfold theta
    rw [hPf_eq]
    linarith [Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub]
  have hsum_le : ∑ p ∈ Pf, Real.log (p : ℝ) ≤ (Pf.card : ℝ) * Real.log (y ^ 2) := by
    calc ∑ p ∈ Pf, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Pf, Real.log (y ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h := (mem_filter.mp hp).2
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h.1.pos
          exact Real.log_le_log hp0 h.2.2
      _ = (Pf.card : ℝ) * Real.log (y ^ 2) := by simp
  have hy34_le : y ^ (3 / 4 : ℝ) ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hy2_34_le : (y ^ 2) ^ (3 / 4 : ℝ) ≤ y ^ 2 / 4 := by
    have heq : (y ^ 2) ^ (3 / 4 : ℝ) = y ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
      congr 1; push_cast; norm_num
    rw [heq]
    have hsqrt : 4 ≤ y ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have : Real.sqrt (16 : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
      have h4 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hmul : 4 * y ^ (3 / 2 : ℝ) ≤ y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hy0.le _)
    have hadd : y ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) = y ^ 2 := by
      rw [← Real.rpow_add hy0, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by push_cast; norm_num, Real.rpow_natCast]
    linarith
  have hdiff_ge : y ^ 2 / 2 ≤ theta (y ^ 2) - theta y := by
    have h1 := (abs_le.mp hth1).2
    have h2 := (abs_le.mp hth2).1
    nlinarith
  linarith

lemma mset_card_lower {k : ℕ} {B : ℝ} (hB : 2 ≤ B) :
    ∃ x_c : ℝ, Real.exp 4 ≤ x_c ∧ ∀ x : ℝ, x_c ≤ x →
      let L := Real.log x
      let mult := fun (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
        (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
          (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i
      let mset := @Finset.filter ℕ mult (Classical.decPred mult)
        (Finset.range (Nat.ceil (L ^ (((7 : ℝ) ^ k - 1) * B / 3)) + 1))
      L ^ (((7 : ℝ) ^ k - 1) * B / 3) ≤
        (∏ i : Fin k, (4 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k * (mset.card : ℝ) := by
  classical
  obtain ⟨T₀, hT₀, hband⟩ := band_card_lower
  refine ⟨max (Real.exp 4) (Real.exp T₀), le_max_left _ _, ?_⟩
  intro x hx L mult mset
  have hxe4 : Real.exp 4 ≤ x := le_trans (le_max_left _ _) hx
  have hxeT : Real.exp T₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hLT : T₀ ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hxeT
  have hL4 : 4 ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hxe4
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let Pi : Fin k → Finset ℕ := fun i =>
    (Finset.Icc 1 (Nat.ceil (L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)))).filter
      (fun p : ℕ => Nat.Prime p ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
        (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B))
  have hmemPi : ∀ (i : Fin k) (p : ℕ), p ∈ Pi i ↔ Nat.Prime p ∧
      L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧ (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i p
    simp only [Pi, mem_filter, mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      exact ⟨⟨h.1.one_le, Nat.cast_le.mp (h.2.2.trans (Nat.le_ceil _))⟩, h⟩
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pi i) (Pi j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemPi i p).mp hpi
    have hj := (hmemPi j p).mp hpj
    have hgap : ∀ a b : ℕ, a < b → 2 * (7 : ℝ) ^ a * B ≤ (7 : ℝ) ^ b * B := by
      intro a b hab
      have hp : (7 : ℝ) ^ (a + 1) ≤ (7 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
      rw [pow_succ] at hp
      have : (0 : ℝ) < (7 : ℝ) ^ a := by positivity
      nlinarith
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith [hi.2.2, hj.2.1]
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith [hj.2.2, hi.2.1]
  have hsub : (Fintype.piFinset Pi).image (fun f => ∏ i : Fin k, f i) ⊆ mset := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
    have hfi := fun i => (hmemPi i (f i)).mp (Fintype.mem_piFinset.mp hf i)
    simp only [mset, mult, mem_filter, mem_range]
    refine ⟨?_, f, fun i => (hfi i).1, fun i => (hfi i).2, rfl⟩
    apply Nat.lt_succ_of_le
    have hb : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin k, ((f i : ℕ) : ℝ) ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfi i).2.2)
        _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
        _ = L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
            congr 1
            rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
              ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
            ring
    exact_mod_cast hb.trans (Nat.le_ceil _)
  have hprodinj : Set.InjOn (fun f : Fin k → ℕ => ∏ i : Fin k, f i) (Fintype.piFinset Pi : Set (Fin k → ℕ)) := by
    intro f hf f' hf' heq
    have hmemf : ∀ i, f i ∈ Pi i := Fintype.mem_piFinset.mp hf
    have hmemf' : ∀ i, f' i ∈ Pi i := Fintype.mem_piFinset.mp hf'
    have hinj := KcLem72Hunt.pi_injective Pi hdisj f hmemf
    have hinj' := KcLem72Hunt.pi_injective Pi hdisj f' hmemf'
    have hpf := KcLem72Hunt.primeFactors_prod_fin f hinj (fun i => ((hmemPi i (f i)).mp (hmemf i)).1)
    have hpf' := KcLem72Hunt.primeFactors_prod_fin f' hinj' (fun i => ((hmemPi i (f' i)).mp (hmemf' i)).1)
    dsimp only at heq
    have himg : Finset.univ.image f = Finset.univ.image f' := by rw [← hpf, ← hpf', heq]
    funext i
    have hmi : f i ∈ Finset.univ.image f' := by
      rw [← himg]; exact mem_image_of_mem f (mem_univ i)
    obtain ⟨j, -, hj⟩ := mem_image.mp hmi
    by_cases hij : i = j
    · subst hij; exact hj.symm
    · exfalso
      have h1 := hmemf i
      have h2 := hmemf' j
      rw [hj] at h2
      exact Finset.disjoint_left.mp (hdisj i j hij) h1 h2
  have hcard_ge : (∏ i : Fin k, ((Pi i).card : ℝ)) ≤ (mset.card : ℝ) := by
    have hnat : ∏ i : Fin k, (Pi i).card ≤ mset.card := by
      calc ∏ i : Fin k, (Pi i).card = (Fintype.piFinset Pi).card := (Fintype.card_piFinset Pi).symm
        _ = ((Fintype.piFinset Pi).image (fun f => ∏ i : Fin k, f i)).card :=
            (Finset.card_image_of_injOn hprodinj).symm
        _ ≤ mset.card := Finset.card_le_card hsub
    exact_mod_cast hnat
  have hband_i : ∀ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) ≤
      (4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) := by
    intro i
    let y := L ^ ((7 : ℝ) ^ (i : ℕ) * B)
    have hexp_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) * B := by
      have : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith
    have hyT : T₀ ≤ y := by
      have : L ≤ y := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hexp_ge1
      linarith
    have hy2 : y ^ 2 = L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      dsimp [y]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL0.le]
      congr 1; push_cast; ring
    have hb := hband y hyT
    dsimp only at hb
    rw [hy2] at hb
    have hlog_eq : Real.log (L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) =
        2 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L := Real.log_rpow hL0 _
    rw [hlog_eq] at hb
    have hEq : 2 * (2 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) =
        (4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ) := by ring
    linarith
  have hprod_lo : L ^ (((7 : ℝ) ^ k - 1) * B / 3) ≤
      ∏ i : Fin k, ((4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ)) := by
    have hlhs : L ^ (((7 : ℝ) ^ k - 1) * B / 3) = ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      rw [← Real.rpow_sum_of_pos hL0]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
        ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
      ring
    rw [hlhs]
    exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg hL0.le _) (fun i _ => hband_i i)
  have hprod_rw : ∏ i : Fin k, ((4 * (7 : ℝ) ^ (i : ℕ) * B * Real.log L) * ((Pi i).card : ℝ)) =
      (∏ i : Fin k, (4 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k *
        (∏ i : Fin k, ((Pi i).card : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hpref_nn : 0 ≤ (∏ i : Fin k, (4 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k := by
    have h1 : 0 ≤ ∏ i : Fin k, (4 * (7 : ℝ) ^ (i : ℕ) * B) :=
      Finset.prod_nonneg fun i _ => by positivity
    positivity
  calc L ^ (((7 : ℝ) ^ k - 1) * B / 3)
      ≤ (∏ i : Fin k, (4 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k *
          (∏ i : Fin k, ((Pi i).card : ℝ)) := by rwa [← hprod_rw]
    _ ≤ (∏ i : Fin k, (4 * (7 : ℝ) ^ (i : ℕ) * B)) * (Real.log L) ^ k * (mset.card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_ge hpref_nn

lemma Sa_ge_one (N : ℤ) (a : ℕ) :
    (1 : ℝ) ≤ (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) *
      (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have hT := KcLem72Hunt.twin_convergence.2
  unfold KcLem72Hunt.twin at hT
  have hpf_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ ∏ p ∈ n.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    intro n
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hh : 2 < (p : ℝ) := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]
      linarith
    · exact le_rfl
  have hS1 : (1 : ℝ) ≤ 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    have hm := mul_le_mul hT (hpf_ge1 N.natAbs) (by norm_num) (by linarith)
    linarith
  have ha1 := hpf_ge1 a
  nlinarith

lemma cnt_lo_card_le {x u₀ : ℝ} {N : ℤ} {a : ℕ} (ha : 1 ≤ a) (hu₀ : 0 ≤ u₀) :
    (((@Finset.filter ℕ
      (fun p : ℕ => (p : ℝ) < u₀) (Classical.decPred _)
      (@Finset.filter ℕ
        (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1)))).card) : ℝ) ≤
      (u₀ + (N.natAbs : ℝ)) / (a : ℝ) + 1 := by
  classical
  let S := @Finset.filter ℕ
    (fun p : ℕ => (p : ℝ) < u₀) (Classical.decPred _)
    (@Finset.filter ℕ
      (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
      (Classical.decPred _) (Finset.range (Nat.floor x + 1)))
  let Q := Finset.range (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) + 1)
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hsub : S ⊆ Q.image (fun q : ℕ => ((a : ℤ) * (q : ℤ) + N).toNat) := by
    intro p hp
    simp only [S, mem_filter] at hp
    obtain ⟨⟨_, _, q, _, hEq⟩, hplt⟩ := hp
    rw [mem_image]
    refine ⟨q, ?_, ?_⟩
    · rw [mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ ha0]
      have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast hEq
      have hNle : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← habs]; exact neg_le_abs _
      linarith [hplt]
    · have hpZ : (a : ℤ) * (q : ℤ) + N = (p : ℤ) := by omega
      rw [hpZ]; exact Int.toNat_natCast p
  have hcard : S.card ≤ Q.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  have hcardR : (S.card : ℝ) ≤ (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfl : (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) : ℝ) ≤ (u₀ + (N.natAbs : ℝ)) / (a : ℝ) :=
    Nat.floor_le (by positivity)
  linarith

lemma Rw_between_cnt_hi {x u₀ M δ_log : ℝ} {N : ℤ} {a : ℕ}
    (hx : Real.exp 4 ≤ x) (ha1 : 1 ≤ a) (haM : (a : ℝ) ≤ (Real.log x) ^ M)
    (hM0 : 0 ≤ M) (hu₀_eq : u₀ = x / (Real.log x) ^ 3)
    (hN_small : (N.natAbs : ℝ) ≤ u₀ / 2)
    (hL_large : 2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧ Real.log 2 ≤ Real.log (Real.log x))
    (hδ_eq : δ_log = (M + 8) * Real.log (Real.log x) / Real.log x)
    (hδ_half : δ_log ≤ 1 / 2) :
    let L := Real.log x
    let cnt_hi := @Finset.filter ℕ
      (fun p : ℕ => u₀ ≤ (p : ℝ)) (Classical.decPred _)
      (@Finset.filter ℕ
        (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1)))
    let Rw_hi := ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
    (1 - δ_log) * L ^ 2 * (cnt_hi.card : ℝ) ≤ Rw_hi ∧
      Rw_hi ≤ (1 + δ_log) * L ^ 2 * (cnt_hi.card : ℝ) := by
  classical
  intro L cnt_hi Rw_hi
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx
  have hL4 : 4 ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 < L := by linarith
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hu₀_pos : 0 < u₀ := by rw [hu₀_eq]; positivity
  -- Show Rw_hi = ∑ p ∈ cnt_hi, (inner sum over q)
  have hsub_rng : cnt_hi ⊆ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1) := by
    intro p hp
    simp only [cnt_hi, mem_filter] at hp
    have h1 := hp.1.1
    rw [mem_range] at h1 ⊢
    have hfl : Nat.floor x ≤ Nat.floor (x + (N.natAbs : ℝ)) :=
      Nat.floor_mono (by linarith [Nat.cast_nonneg (α := ℝ) N.natAbs])
    omega
  have hRw_eq : Rw_hi = ∑ p ∈ cnt_hi,
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0 := by
    dsimp only [Rw_hi]
    symm
    refine Finset.sum_subset hsub_rng ?_
    intro p _ hp_not
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro hcond
    apply hp_not
    simp only [cnt_hi, mem_filter, mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hcond.2.2.2.1), hcond.1, ⟨q, hcond.2.1, hcond.2.2.2.2⟩⟩,
      hcond.2.2.1⟩
  have hterm_bounds : ∀ p ∈ cnt_hi,
      (1 - δ_log) * L ^ 2 ≤
        (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ∧
      (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
        (1 + δ_log) * L ^ 2 := by
    intro p hp
    simp only [cnt_hi, mem_filter] at hp
    obtain ⟨⟨hp_rng, hpP, q₀, hq₀P, hEq⟩, hp_lo⟩ := hp
    have hp_hi : (p : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Nat.lt_succ_iff.mp (mem_range.mp hp_rng))
    have hq₀_mem : q₀ ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1) := by
      rw [mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q₀ : ℝ) := by exact_mod_cast hEq
      have hNle : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← habs]; exact neg_le_abs _
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hq0nn : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg _
      nlinarith only [hEqR, hNle, hp_hi, ha1R, hq0nn]
    have hsum_single : (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) = Real.log (p : ℝ) * Real.log (q₀ : ℝ) := by
      rw [Finset.sum_eq_single q₀]
      · rw [ite_eq_left ⟨hpP, hq₀P, hp_lo, hp_hi, hEq⟩]
      · intro q _ hqne
        rw [ite_eq_right]
        intro hc
        have heq_a : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := hc.2.2.2.2.symm.trans hEq
        have hqq : q = q₀ := by
          have := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast (by omega : a ≠ 0)) heq_a
          exact_mod_cast this
        exact hqne hqq
      · intro hnot; exact absurd hq₀_mem hnot
    rw [hsum_single]
    -- Bound log p
    have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le hu₀_pos hp_lo
    have hlogp_hi : Real.log (p : ℝ) ≤ L := Real.log_le_log hp_pos hp_hi
    have hlogp_lo : L - 3 * Real.log L ≤ Real.log (p : ℝ) := by
      have h1 : Real.log u₀ ≤ Real.log (p : ℝ) := Real.log_le_log hu₀_pos hp_lo
      have h2 : Real.log u₀ = L - 3 * Real.log L := by
        rw [hu₀_eq, Real.log_div hx0.ne' (by positivity), Real.log_pow]
        push_cast; rfl
      linarith
    -- Bound log q₀
    have hq₀_pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀P.pos
    have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q₀ : ℝ) := by exact_mod_cast hEq
    have hN_hi : (N : ℝ) ≤ (N.natAbs : ℝ) := by
      have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]; exact le_abs_self _
    have hN_lo : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
      have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]; exact neg_le_abs _
    have hq₀_hi : (q₀ : ℝ) ≤ 2 * x := by
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hq0nn : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg _
      have hu₀_le_x : u₀ ≤ x := by
        rw [hu₀_eq]
        have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith only [hL4])
        exact div_le_self hx0.le hL3
      nlinarith only [hEqR, hN_lo, hp_hi, ha1R, hq0nn, hN_small, hu₀_le_x]
    have hq₀_lo : x / (2 * L ^ (M + 3)) ≤ (q₀ : ℝ) := by
      have hpN : u₀ / 2 ≤ (a : ℝ) * (q₀ : ℝ) := by linarith only [hEqR, hN_hi, hN_small, hp_lo]
      have hLM3 : L ^ (M + 3) = L ^ M * L ^ (3 : ℕ) := by
        rw [Real.rpow_add hL0, Real.rpow_ofNat]
      have hdiv : u₀ / (2 * (a : ℝ)) ≤ (q₀ : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hpN]
      have hcmp : x / (2 * L ^ (M + 3)) ≤ u₀ / (2 * (a : ℝ)) := by
        rw [hu₀_eq, div_div, hLM3]
        have hEq1 : 2 * (L ^ M * L ^ (3 : ℕ)) = L ^ (3 : ℕ) * (2 * L ^ M) := by ring
        rw [hEq1]
        exact div_le_div_of_nonneg_left hx0.le (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haM (by norm_num)) (by positivity))
      linarith only [hdiv, hcmp]
    have hlogq_hi : Real.log (q₀ : ℝ) ≤ L + Real.log 2 := by
      have h1 : Real.log (q₀ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hq₀_pos hq₀_hi
      rw [Real.log_mul (by norm_num) hx0.ne'] at h1
      linarith
    have hlogq_lo : L - (M + 4) * Real.log L ≤ Real.log (q₀ : ℝ) := by
      have h1 : Real.log (x / (2 * L ^ (M + 3))) ≤ Real.log (q₀ : ℝ) :=
        Real.log_le_log (by positivity) hq₀_lo
      rw [Real.log_div hx0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hL0] at h1
      linarith [hL_large.2.2]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₀P.one_le)
    have hδL : δ_log * L = (M + 8) * Real.log L := by
      rw [hδ_eq, div_mul_cancel₀ _ hL0.ne']
    have hL_ge_log : 0 ≤ L - 3 * Real.log L := by
      have : (M + 8) * Real.log L ≤ L / 2 := by nlinarith only [hδL, hδ_half, hL0]
      nlinarith only [this, hM0, hL_large.2.1, hL0]
    have hL_ge_logq : 0 ≤ L - (M + 4) * Real.log L := by
      have : (M + 8) * Real.log L ≤ L / 2 := by nlinarith only [hδL, hδ_half, hL0]
      nlinarith only [this, hM0, hL_large.2.1, hL0]
    constructor
    · have hmul := mul_le_mul hlogp_lo hlogq_lo hL_ge_logq hlogp_nn
      have hpos_prod : 0 ≤ 3 * (M + 4) * (Real.log L) ^ 2 := by positivity
      have hdiff : (L - 3 * Real.log L) * (L - (M + 4) * Real.log L) =
          L ^ 2 - (M + 7) * L * Real.log L + 3 * (M + 4) * (Real.log L) ^ 2 := by ring
      have htarget : (1 - δ_log) * L ^ 2 = L ^ 2 - (M + 8) * L * Real.log L := by
        have : δ_log * L ^ 2 = (δ_log * L) * L := by ring
        rw [sub_mul, one_mul, this, hδL]; ring
      nlinarith only [hmul, hpos_prod, hdiff, htarget, hL0, hL_large.2.1]
    · have hmul := mul_le_mul hlogp_hi hlogq_hi hlogq_nn hL0.le
      have htarget : (1 + δ_log) * L ^ 2 = L ^ 2 + (M + 8) * L * Real.log L := by
        have : δ_log * L ^ 2 = (δ_log * L) * L := by ring
        rw [add_mul, one_mul, this, hδL]; ring
      have hlogL1' : 1 ≤ Real.log L := hL_large.2.1
      have hlog2L' : Real.log 2 ≤ Real.log L := hL_large.2.2
      have hM_mul : 0 ≤ M * (L * Real.log L) := by positivity
      have hLlogL : L * Real.log 2 ≤ L * Real.log L := mul_le_mul_of_nonneg_left hlog2L' hL0.le
      have hLlogL_nn : 0 ≤ L * Real.log L := by positivity
      linarith only [hmul, htarget, hM_mul, hLlogL, hLlogL_nn,
        show L * (L + Real.log 2) = L ^ 2 + L * Real.log 2 by ring,
        show (M + 8) * L * Real.log L = M * (L * Real.log L) + 8 * (L * Real.log L) by ring]
  rw [hRw_eq]
  constructor
  · calc (1 - δ_log) * L ^ 2 * (cnt_hi.card : ℝ)
        = ∑ _p ∈ cnt_hi, (1 - δ_log) * L ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp => (hterm_bounds p hp).1
  · calc _ ≤ ∑ _p ∈ cnt_hi, (1 + δ_log) * L ^ 2 := Finset.sum_le_sum fun p hp => (hterm_bounds p hp).2
      _ = (1 + δ_log) * L ^ 2 * (cnt_hi.card : ℝ) := by simp [mul_comm]

end KcShiftAlmostEveryProof

set_option maxHeartbeats 1200000 in
open Filter in
theorem Conjectures.Goldbach.KcShiftAlmostEveryMultiplier : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let cnt := fun (x : ℝ) (N : ℤ) (a : ℕ) => @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) (Classical.decPred _) (Finset.range (Nat.floor x + 1)); ∀ k : ℕ, 7 ≤ k → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → γ < ((k : ℝ) - 6) / 4 → ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B → ∀ N : ℤ, N ≠ 0 → Even N → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∃ E : Finset ℕ, E ⊆ mset k B x ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧ ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * ((mset k B x).card : ℝ)) ∧ ∀ a ∈ mset k B x, a ∉ E → |(((cnt x N a).card : ℝ)) - Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2)| ≤ C * (Real.log x) ^ (-(γ / 2)) * Sa N a * x / ((a : ℝ) * (Real.log x) ^ 2)) := by
  classical
  intro mult mset S Sa cnt k hk γ hγ0 hγ1 hγk
  let δ : ℝ := ((k : ℝ) - 6) / 4 - γ
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hk7R : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let ε : ℝ := min (1 / 1000) (δ / (10 * (k : ℝ) + 20))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ0 (by linarith))
  have hε_small : ε ≤ 1 / 1000 := min_le_left _ _
  have hε_δ : ε ≤ δ / (10 * (k : ℝ) + 20) := min_le_right _ _
  let θ₂ : ℝ := ε
  let ζ : ℝ := 1 - ε
  let ι : ℝ := 1 - 3 * ε
  let ϱ : ℝ := 1 - (3 / 2) * ε
  let Cpar : ℝ := ε
  let Epar : ℝ := 5 + 2 * γ + δ
  let B₀ : ℝ := KcShiftSharp.B071S θ₂ ζ ι ϱ Cpar Epar k
  let B₁ : ℝ := max 2 B₀
  refine ⟨B₁, le_max_left 2 B₀, ?_⟩
  intro B hB N hN hNe
  have hB2 : 2 ≤ B := le_trans (le_max_left 2 B₀) hB
  have hB₀B : B₀ ≤ B := le_trans (le_max_right 2 B₀) hB
  have hθ₂0 : 0 < θ₂ := hε0
  have hθ₂h : θ₂ < 1 / 2 := by dsimp [θ₂]; linarith
  have hθ₂ζ : θ₂ < ζ := by dsimp [θ₂, ζ]; linarith
  have hζ1 : ζ < 1 := by dsimp [ζ]; linarith
  have hι0 : 0 < ι := by dsimp [ι]; linarith
  have hθιϱ : θ₂ + ι < ϱ := by dsimp [θ₂, ι, ϱ]; linarith
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp [θ₂, ϱ]; linarith
  have hCp0 : 0 < Cpar := hε0
  have hEp0 : 0 < Epar := by dsimp [Epar]; linarith
  have hF_eq : Epar + 4 * Cpar - 2 * ζ = 3 + 2 * γ + δ + 6 * ε := by
    dsimp [Epar, Cpar, ζ]; ring
  have hF0 : Epar + 4 * Cpar - 2 * ζ > 0 := by rw [hF_eq]; linarith
  have h3k12 : (3 * (k : ℝ) + 12) * ε < 2 * δ := by
    have hden : 0 < 10 * (k : ℝ) + 20 := by linarith
    have h1 : (10 * (k : ℝ) + 20) * ε ≤ δ := (le_div_iff₀ hden).mp hε_δ |> fun h => by linarith
    nlinarith only [h1, hε0, hδ0, hk7R]
  have h2F : 2 * (Epar + 4 * Cpar - 2 * ζ) < ι * (k : ℝ) := by
    rw [hF_eq]
    have hδ_def : 4 * γ + 4 * δ = (k : ℝ) - 6 := by dsimp [δ]; ring
    dsimp [ι]
    nlinarith only [hδ_def, h3k12, hδ0]
  have hFϱ : (Epar + 4 * Cpar - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    have hF_gt_ϱ : ϱ < Epar + 4 * Cpar - 2 * ζ := by rw [hF_eq]; dsimp [ϱ]; linarith
    linarith only [h2F, hF_gt_ϱ]
  obtain ⟨C₀, hC₀, x₁, hx₁3, hCor73⟩ := KcShiftSharp.cor73Sharp
    θ₂ ζ ι ϱ hθ₂0 hθ₂h hθ₂ζ hζ1 hι0 hθιϱ hϱ1 Cpar Epar hCp0 hEp0 hF0 k (by omega) h2F hFϱ
    (γ + 1) (by linarith) N hN hNe
  obtain ⟨x_c, hx_c4, hcard_lo⟩ := KcShiftAlmostEveryProof.mset_card_lower (k := k) hB2
  let M : ℝ := ((7 : ℝ) ^ k - 1) * B / 3
  have h7k_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hM0 : 0 ≤ M := by dsimp [M]; nlinarith only [h7k_ge1, hB2]
  let K_scl : ℝ := (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 + 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_scl_pos : 0 < K_scl := by
    dsimp [K_scl]
    have hnum : 0 ≤ ((7 : ℝ) ^ k - 1) * B / 6 := by nlinarith only [h7k_ge1, hB2]
    have hdiv : 0 ≤ (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 := div_nonneg hnum hlog2_pos.le
    linarith only [hdiv]
  have h7km1_pos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * B := by
    have : (0 : ℝ) < (7 : ℝ) ^ (k - 1) := by positivity
    nlinarith only [this, hB2]
  -- Eventual bounds on L
  have hev_lamk : ∀ᶠ L : ℝ in atTop, (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ L ^ θ₂ := by
    have h := (isLittleO_log_rpow_atTop hθ₂0).bound
      (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * B) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith only [hL1]
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hmul := mul_le_mul_of_nonneg_left hL h7km1_pos.le
    have hcan : (7 : ℝ) ^ (k - 1) * B * (1 / ((7 : ℝ) ^ (k - 1) * B) * L ^ θ₂) = L ^ θ₂ := by
      field_simp [h7km1_pos.ne']
    linarith only [hmul, hcan]
  have hev_err1 : ∀ᶠ L : ℝ in atTop,
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) ≤ 1 / 2 := by
    have ht := (KcShiftSevenPrimeMultiplierProof.rpow_neg_mul_log_sq_tendsto
      (show (0 : ℝ) < δ / 2 + ε by linarith)).const_mul (C₀ * K_scl)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with L hL
    linarith only [hL]
  have hev_err2 : ∀ᶠ L : ℝ in atTop, C₀ * L ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    have ht : Tendsto (fun L : ℝ => C₀ * L ^ (-(1 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop one_pos).const_mul C₀
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with L hL
    exact hL.le
  have hev_δlog : ∀ᶠ L : ℝ in atTop,
      (M + 8) * Real.log L / L ≤ (1 / 4 : ℝ) * L ^ (-(γ / 2)) := by
    have hsub : 0 < 1 - γ / 2 := by linarith
    have h := (isLittleO_log_rpow_atTop hsub).bound
      (show (0 : ℝ) < (1 / 4 : ℝ) / (M + 8) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith only [hL1]
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hM8 : 0 < M + 8 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hL hM8.le
    have hcan : (M + 8) * ((1 / 4 : ℝ) / (M + 8) * L ^ (1 - γ / 2)) = (1 / 4 : ℝ) * L ^ (1 - γ / 2) := by
      field_simp [hM8.ne']
    rw [hcan] at hmul
    rw [div_le_iff₀ hL0]
    have hpow : (1 / 4 : ℝ) * L ^ (-(γ / 2)) * L = (1 / 4 : ℝ) * L ^ (1 - γ / 2) := by
      have h1 : L ^ (-(γ / 2)) * L = L ^ (1 - γ / 2) := by
        rw [show L ^ (-(γ / 2)) * L = L ^ (-(γ / 2)) * L ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hL0]
        congr 1; ring
      linarith [show (1 / 4 : ℝ) * L ^ (-(γ / 2)) * L = (1 / 4 : ℝ) * (L ^ (-(γ / 2)) * L) by ring, h1]
    linarith only [hmul, hpow]
  have hev_Lgam : ∀ᶠ L : ℝ in atTop, L ^ (-(γ / 2)) ≤ 1 / 4 ∧ 6 / L ≤ L ^ (-(γ / 2)) := by
    have h1 : Tendsto (fun L : ℝ => L ^ (-(γ / 2))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h2 : Tendsto (fun L : ℝ => 6 * L ^ (-(1 - γ / 2))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - γ / 2 by linarith)).const_mul 6
    filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop (1 : ℝ)] with L hL1 hL2 hLge1
    have hL0 : 0 < L := by linarith
    refine ⟨hL1.le, ?_⟩
    have hpow : 6 / L = (6 * L ^ (-(1 - γ / 2))) * L ^ (-(γ / 2)) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_add hL0]
      have : -(1 - γ / 2) + -(γ / 2) = -(1 : ℝ) := by ring
      rw [this, Real.rpow_neg_one]
    rw [hpow]
    have hnn := Real.rpow_nonneg hL0.le (-(γ / 2))
    nlinarith only [hL2, hnn]
  have hev_L : ∀ᶠ L : ℝ in atTop,
      Real.exp 1 ≤ L ∧ (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ L ^ θ₂ ∧
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) ≤ 1 / 2 ∧
      C₀ * L ^ (-(1 : ℝ)) ≤ 1 / 2 ∧
      (M + 8) * Real.log L / L ≤ (1 / 4 : ℝ) * L ^ (-(γ / 2)) ∧
      L ^ (-(γ / 2)) ≤ 1 / 4 ∧ 6 / L ≤ L ^ (-(γ / 2)) :=
    (eventually_ge_atTop (Real.exp 1)).and (hev_lamk.and (hev_err1.and (hev_err2.and (hev_δlog.and hev_Lgam))))
  have hev_Lx := Real.tendsto_log_atTop.eventually hev_L
  -- Eventual bounds on x: |N| ≤ x/(2 L^3) and 2 L^(M+3) ≤ x
  have hev_xsmall : ∀ᶠ x : ℝ in atTop,
      (N.natAbs : ℝ) ≤ (x / (Real.log x) ^ 3) / 2 ∧
      2 * (Real.log x) ^ (M + 3) ≤ x := by
    have h1 := (KcShiftSevenPrimeMultiplierProof.log_rpow_div_self_tendsto 3).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * ((N.natAbs : ℝ) + 1)) by positivity))
    have h2 := (KcShiftSevenPrimeMultiplierProof.log_rpow_div_self_tendsto (M + 3)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h1, h2, eventually_ge_atTop (Real.exp 4)] with x hx1 hx2 hxe4
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
    have hL4 : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe4
    have hL0 : 0 < Real.log x := by linarith
    constructor
    · have hlt := (div_lt_iff₀ hx0).mp hx1
      rw [Real.rpow_ofNat] at hlt
      have hmul : (2 * ((N.natAbs : ℝ) + 1)) * (Real.log x) ^ 3 < x := by
        have hpos : (0 : ℝ) < 2 * ((N.natAbs : ℝ) + 1) := by positivity
        have h3 := mul_lt_mul_of_pos_left hlt hpos
        have hcan : 2 * ((N.natAbs : ℝ) + 1) * (1 / (2 * ((N.natAbs : ℝ) + 1)) * x) = x := by
          field_simp [hpos.ne']
        linarith only [h3, hcan]
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith only [hmul, show (0 : ℝ) < (Real.log x) ^ 3 by positivity]
    · have hlt := (div_lt_iff₀ hx0).mp hx2
      linarith only [hlt]
  obtain ⟨x₃, hx₃⟩ := eventually_atTop.mp (hev_Lx.and hev_xsmall)
  let K_card : ℝ := ∏ i : Fin k, (4 * (7 : ℝ) ^ (i : ℕ) * B)
  have hK_card_pos : 0 < K_card := Finset.prod_pos fun i _ => by positivity
  let C : ℝ := max 10 K_card
  let x₀ : ℝ := max (max x₁ x_c) (max x₃ (Real.exp 4))
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) (le_max_left _ _), x₀, ?_, ?_⟩
  · have hx₁_le : x₁ ≤ x₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith only [hx₁3, hx₁_le]
  intro x hx
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxc : x_c ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxe4 : Real.exp 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hxe2 : Real.exp 2 ≤ x := le_trans (Real.exp_le_exp.mpr (by norm_num)) hxe4
  obtain ⟨⟨hLe1, hlamk_le, herr1, herr2, hδlog_le, hLgam_q, h6L_le⟩, hN_small, h2LM3⟩ := hx₃ x hx3
  let L : ℝ := Real.log x
  have hL4 : 4 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hxe4
  have hL0 : 0 < L := by linarith only [hL4]
  have hlogL1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hLe1
  let u₀ : ℝ := x / L ^ 3
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  have hu₀_le_x : u₀ ≤ x := by
    dsimp [u₀]; exact div_le_self hxpos.le (one_le_pow₀ (by linarith only [hL4]))
  let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
  have hlam1 : B₀ * Real.log L ≤ lam 1 := by
    dsimp [lam]; simp only [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right hB₀B (by linarith only [hlogL1])
  have hlamk : lam k ≤ L ^ θ₂ := hlamk_le
  have hlam_step : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1) := by
    intro i hi1 hik
    dsimp [lam]
    have hi_eq : (7 : ℝ) ^ i = 7 * (7 : ℝ) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [pow_succ']
    rw [hi_eq]; exact le_of_eq (by ring)
  have hAset_eq := KcShiftSevenPrimeMultiplierProof.mset_eq_Aset (k := k) (by omega) hB2 hxe2
  have hcor := (hCor73 x hx1 lam hlam1 hlamk hlam_step).1 (fun _ => u₀) (fun _ => x)
    (fun _ _ => ⟨hu₀_pos.le, hu₀_le_x, le_rfl⟩)
  dsimp only at hcor hAset_eq
  rw [hAset_eq] at hcor
  -- Bound RHS of hcor by x * L^(-γ)
  have hScl_le : ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) ≤ K_scl * Real.log L := by
    have hsum_eq : ∑ i ∈ Finset.Icc 1 k, lam i = (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L := by
      have hfactor : ∑ i ∈ Finset.Icc 1 k, lam i =
          (∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp [lam]; ring
      rw [hfactor, KcShiftSevenPrimeMultiplierProof.sum_seven_pow_Icc]; ring
    rw [hsum_eq]; dsimp [K_scl]
    have h1 : (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L / Real.log 2 =
        (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 * Real.log L := by ring
    rw [h1]; nlinarith only [hlogL1]
  have hexp_eq : (5 / 2 : ℝ) - Cpar - Epar / 2 = -γ + -(δ / 2 + ε) := by
    dsimp [Cpar, Epar]; ring
  have hLpow1 : L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) = L ^ (-γ) * L ^ (-(δ / 2 + ε)) := by
    rw [hexp_eq, Real.rpow_add hL0]
  have hLpow2 : L ^ (-(γ + 1)) = L ^ (-γ) * L ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  let Rw := fun (a : ℕ) (u v : ℝ) =>
    ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
  have hL1_bound : ∑ a ∈ mset k B x, |Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)| ≤ x * L ^ (-γ) := by
    have hterm1 : ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
        L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) * Real.log L ≤
        x * L ^ (-γ) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) := by
      rw [hLpow1]
      have hnn : 0 ≤ x * (L ^ (-γ) * L ^ (-(δ / 2 + ε))) * Real.log L := by positivity
      calc ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
              (L ^ (-γ) * L ^ (-(δ / 2 + ε))) * Real.log L
          = ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) *
              (x * (L ^ (-γ) * L ^ (-(δ / 2 + ε))) * Real.log L) := by ring
        _ ≤ (K_scl * Real.log L) * (x * (L ^ (-γ) * L ^ (-(δ / 2 + ε))) * Real.log L) :=
            mul_le_mul_of_nonneg_right hScl_le hnn
        _ = x * L ^ (-γ) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) := by ring
    have hterm2 : x * L ^ (-(γ + 1)) = x * L ^ (-γ) * L ^ (-(1 : ℝ)) := by rw [hLpow2]; ring
    have hcomb : C₀ * (((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
          L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) * Real.log L + x * L ^ (-(γ + 1))) ≤
        x * L ^ (-γ) * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) + C₀ * L ^ (-(1 : ℝ))) := by
      have hadd := add_le_add hterm1 hterm2.le
      have hmul := mul_le_mul_of_nonneg_left hadd hC₀.le
      have hring : C₀ * (x * L ^ (-γ) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) +
            x * L ^ (-γ) * L ^ (-(1 : ℝ))) =
          x * L ^ (-γ) * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) +
            C₀ * L ^ (-(1 : ℝ))) := by ring
      exact hmul.trans_eq hring
    have hsum_le1 : C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) + C₀ * L ^ (-(1 : ℝ)) ≤ 1 := by
      linarith only [herr1, herr2]
    have hfinal := mul_le_mul_of_nonneg_left hsum_le1 (show 0 ≤ x * L ^ (-γ) by positivity)
    rw [mul_one] at hfinal
    exact le_trans hcor (le_trans hcomb hfinal)
  -- Define exceptional set E
  let E : Finset ℕ := (mset k B x).filter
    (fun a => L ^ (-(γ / 2)) * (Sa N a * x / (a : ℝ)) < |Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)|)
  have hE_sub : E ⊆ mset k B x := Finset.filter_subset _ _
  -- Helper: every a ∈ mset satisfies 1 ≤ a and a ≤ L^M
  have hmset_bounds : ∀ a ∈ mset k B x, 1 ≤ a ∧ (a : ℝ) ≤ L ^ M := by
    intro a ha
    obtain ⟨f, hfp, hfI, rfl⟩ := (Finset.mem_filter.mp ha).2
    refine ⟨Finset.one_le_prod fun i _ => (hfp i).one_le, ?_⟩
    rw [Nat.cast_prod]
    calc ∏ i : Fin k, ((f i : ℕ) : ℝ)
        ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfI i).2)
      _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
      _ = L ^ M := by
          congr 1; dsimp [M]
          rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
            ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
          ring
  -- Bound 1: ∑_{a ∈ E} 1/a ≤ L^(-(γ/2))
  have hE_recip : ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤ L ^ (-(γ / 2)) := by
    have hmarkov : L ^ (-(γ / 2)) * x * (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ x * L ^ (-γ) := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ E, L ^ (-(γ / 2)) * x * (1 / (a : ℝ))
          ≤ ∑ a ∈ E, |Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)| := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hlt := (Finset.mem_filter.mp ha).2
            have hSa1 : (1 : ℝ) ≤ Sa N a := KcShiftAlmostEveryProof.Sa_ge_one N a
            have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (hmset_bounds a (hE_sub ha)).1
            have hcmp : L ^ (-(γ / 2)) * x * (1 / (a : ℝ)) ≤
                L ^ (-(γ / 2)) * (Sa N a * x / (a : ℝ)) := by
              have h1 : x * (1 / (a : ℝ)) ≤ Sa N a * x / (a : ℝ) := by
                have : x * (1 / (a : ℝ)) = 1 * (x / (a : ℝ)) := by ring
                have : Sa N a * x / (a : ℝ) = Sa N a * (x / (a : ℝ)) := by ring
                nlinarith only [hSa1, show 0 ≤ x / (a : ℝ) by positivity, ‹x * (1 / (a : ℝ)) = _›, ‹Sa N a * x / (a : ℝ) = _›]
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
            linarith only [hcmp, hlt]
        _ ≤ ∑ a ∈ mset k B x, |Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => abs_nonneg _)
        _ ≤ x * L ^ (-γ) := hL1_bound
    have hpos : 0 < L ^ (-(γ / 2)) * x := by positivity
    have hmul_eq : L ^ (-(γ / 2)) * x * L ^ (-(γ / 2)) = x * L ^ (-γ) := by
      have hpow : L ^ (-(γ / 2)) * L ^ (-(γ / 2)) = L ^ (-γ) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      calc L ^ (-(γ / 2)) * x * L ^ (-(γ / 2))
          = x * (L ^ (-(γ / 2)) * L ^ (-(γ / 2))) := by ring
        _ = x * L ^ (-γ) := by rw [hpow]
    nlinarith only [hmarkov, hpos, hmul_eq]
  -- Bound 2: E.card ≤ K_card * (log L)^k * L^(-(γ/2)) * (mset k B x).card
  have hE_card : (E.card : ℝ) ≤ K_card * (Real.log L) ^ k * L ^ (-(γ / 2)) * ((mset k B x).card : ℝ) := by
    have hcard_div : (E.card : ℝ) / L ^ M ≤ ∑ a ∈ E, (1 : ℝ) / (a : ℝ) := by
      calc (E.card : ℝ) / L ^ M = ∑ _a ∈ E, (1 : ℝ) / L ^ M := by simp [div_eq_mul_inv]
        _ ≤ ∑ a ∈ E, (1 : ℝ) / (a : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hb := hmset_bounds a (hE_sub ha)
            exact one_div_le_one_div_of_le (by exact_mod_cast hb.1) hb.2
    have hLM_pos : 0 < L ^ M := Real.rpow_pos_of_pos hL0 M
    have hE_le_LM : (E.card : ℝ) ≤ L ^ M * L ^ (-(γ / 2)) := by
      have h1 := le_trans hcard_div hE_recip
      have h2 := (div_le_iff₀ hLM_pos).mp h1
      linarith only [h2]
    have hclo := hcard_lo x hxc
    dsimp only at hclo
    have hstep := mul_le_mul_of_nonneg_right hclo (Real.rpow_nonneg hL0.le (-(γ / 2)))
    have hring : K_card * (Real.log L) ^ k * ((mset k B x).card : ℝ) * L ^ (-(γ / 2)) =
        K_card * (Real.log L) ^ k * L ^ (-(γ / 2)) * ((mset k B x).card : ℝ) := by ring
    exact le_trans hE_le_LM (by linarith only [hstep, hring])
  refine ⟨E, hE_sub, ?_, ?_, ?_⟩
  · have h1C : (1 : ℝ) ≤ C := le_trans (by norm_num) (le_max_left _ _)
    have hnn : 0 ≤ L ^ (-(γ / 2)) := Real.rpow_nonneg hL0.le _
    nlinarith only [hE_recip, h1C, hnn]
  · have hKC : K_card ≤ C := le_max_right _ _
    have hnn : 0 ≤ (Real.log L) ^ k * L ^ (-(γ / 2)) * ((mset k B x).card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hKC hnn
    linarith only [hE_card, hmul]
  · intro a ha haE
    have hnot_lt : |Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)| ≤
        L ^ (-(γ / 2)) * (Sa N a * x / (a : ℝ)) := by
      by_contra hlt
      push Not at hlt
      exact haE (Finset.mem_filter.mpr ⟨ha, hlt⟩)
    obtain ⟨ha1, haM⟩ := hmset_bounds a ha
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hSa1 : (1 : ℝ) ≤ Sa N a := KcShiftAlmostEveryProof.Sa_ge_one N a
    -- Split cnt x N a into cnt_lo (< u₀) and cnt_hi (≥ u₀)
    let cnt_lo := @Finset.filter ℕ (fun p : ℕ => (p : ℝ) < u₀) (Classical.decPred _) (cnt x N a)
    let cnt_hi := @Finset.filter ℕ (fun p : ℕ => u₀ ≤ (p : ℝ)) (Classical.decPred _) (cnt x N a)
    have hcard_split : ((cnt x N a).card : ℝ) = (cnt_lo.card : ℝ) + (cnt_hi.card : ℝ) := by
      have hunion : cnt_lo ∪ cnt_hi = cnt x N a := by
        ext p; simp only [cnt_lo, cnt_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_ge (p : ℝ) u₀ with hlt | hge
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hge⟩
      have hdisj : Disjoint cnt_lo cnt_hi := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [cnt_lo, cnt_hi, Finset.mem_filter] at h1 h2
        linarith [h1.2, h2.2]
      have hnat : (cnt x N a).card = cnt_lo.card + cnt_hi.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      exact_mod_cast hnat
    -- Bound cnt_lo.card
    have hlo_bound : (cnt_lo.card : ℝ) ≤ 3 * (Sa N a * x / ((a : ℝ) * L ^ 2)) / L := by
      have h1 := KcShiftAlmostEveryProof.cnt_lo_card_le (x := x) (N := N) ha1 hu₀_pos.le
      have ha_le_u₀ : (a : ℝ) ≤ u₀ := by
        have hM3 : L ^ (M + 3) = L ^ M * L ^ (3 : ℕ) := by rw [Real.rpow_add hL0, Real.rpow_ofNat]
        rw [show u₀ = x / L ^ 3 from rfl, le_div_iff₀ (by positivity)]
        have : (a : ℝ) * L ^ 3 ≤ L ^ M * L ^ 3 :=
          mul_le_mul_of_nonneg_right haM (by positivity)
        linarith only [this, hM3, h2LM3, show (0 : ℝ) < L ^ (M + 3) by positivity]
      have hdiv1 : (1 : ℝ) ≤ u₀ / (a : ℝ) := (one_le_div ha0).mpr ha_le_u₀
      have h2 : (u₀ + (N.natAbs : ℝ)) / (a : ℝ) + 1 ≤ 3 * (u₀ / (a : ℝ)) := by
        have : (u₀ + (N.natAbs : ℝ)) / (a : ℝ) ≤ (2 * u₀) / (a : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hN_small, hu₀_pos]) ha0.le
        have : (2 * u₀) / (a : ℝ) = 2 * (u₀ / (a : ℝ)) := by ring
        linarith only [hdiv1, ‹(u₀ + (N.natAbs : ℝ)) / (a : ℝ) ≤ _›, ‹(2 * u₀) / (a : ℝ) = _›]
      have h3 : u₀ / (a : ℝ) = (x / ((a : ℝ) * L ^ 2)) / L := by
        dsimp [u₀]; field_simp [ha0.ne', hL0.ne']
      have h4 : x / ((a : ℝ) * L ^ 2) ≤ Sa N a * x / ((a : ℝ) * L ^ 2) := by
        have hnn : 0 ≤ x / ((a : ℝ) * L ^ 2) := by positivity
        have hEq : Sa N a * x / ((a : ℝ) * L ^ 2) = Sa N a * (x / ((a : ℝ) * L ^ 2)) := by ring
        nlinarith only [hSa1, hnn, hEq]
      have h1' : (cnt_lo.card : ℝ) ≤ (u₀ + (N.natAbs : ℝ)) / (a : ℝ) + 1 := h1
      have h5 := div_le_div_of_nonneg_right h4 hL0.le
      have hring : 3 * ((Sa N a * x / ((a : ℝ) * L ^ 2)) / L) =
          3 * (Sa N a * x / ((a : ℝ) * L ^ 2)) / L := by ring
      linarith only [h1', h2, h3, h5, hring]
    -- Compare Rw a u₀ x with L^2 * cnt_hi.card
    let δ_log : ℝ := (M + 8) * Real.log L / L
    have hδ_half : δ_log ≤ 1 / 2 := by
      have : δ_log ≤ (1 / 4 : ℝ) * L ^ (-(γ / 2)) := hδlog_le
      linarith only [this, hLgam_q]
    have hlog2_le : Real.log 2 ≤ Real.log L := by
      have := Real.log_two_lt_d9; linarith only [this, hlogL1]
    have hRw_cmp := KcShiftAlmostEveryProof.Rw_between_cnt_hi (x := x) (N := N)
      hxe4 ha1 haM hM0 rfl hN_small ⟨by linarith only [hL4], hlogL1, hlog2_le⟩
      rfl hδ_half
    dsimp only at hRw_cmp
    -- Main term M_main := Sa N a * x / ((a : ℝ) * L ^ 2)
    let M_main : ℝ := Sa N a * x / ((a : ℝ) * L ^ 2)
    have hM_main_pos : 0 < M_main := by dsimp [M_main]; positivity
    have hL2_pos : 0 < L ^ 2 := by positivity
    have hM_L2 : M_main * L ^ 2 = Sa N a * x / (a : ℝ) := by
      dsimp [M_main]; field_simp [ha0.ne', hL0.ne']
    -- Bound |Rw a u₀ x - M_main * L^2| ≤ (L^(-(γ/2)) + 1/L^3) * M_main * L^2 ≤ 2 * L^(-(γ/2)) * M_main * L^2
    have hu₀_err : Sa N a * u₀ / (a : ℝ) ≤ (1 / L) * (M_main * L ^ 2) := by
      rw [hM_L2]; dsimp [u₀]
      have hL3 : L ≤ L ^ 3 := by
        have h1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL4]
        nlinarith only [h1, hL4]
      have h1 : x / L ^ 3 ≤ x / L := div_le_div_of_nonneg_left hxpos.le hL0 hL3
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Sa N a / (a : ℝ) by positivity)
      have hEq1 : Sa N a / (a : ℝ) * (x / L ^ 3) = Sa N a * (x / L ^ 3) / (a : ℝ) := by ring
      have hEq2 : Sa N a / (a : ℝ) * (x / L) = 1 / L * (Sa N a * x / (a : ℝ)) := by ring
      linarith only [h2, hEq1, hEq2]
    have h1L_le : 1 / L ≤ L ^ (-(γ / 2)) := by
      have h6' : 6 / L ≤ L ^ (-(γ / 2)) := h6L_le
      have h16 : 1 / L ≤ 6 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
      linarith only [h6', h16]
    have hRw_err : |Rw a u₀ x - M_main * L ^ 2| ≤ 2 * L ^ (-(γ / 2)) * (M_main * L ^ 2) := by
      have hsplit : Rw a u₀ x - M_main * L ^ 2 =
          (Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)) - Sa N a * u₀ / (a : ℝ) := by
        rw [hM_L2]; ring
      rw [hsplit]
      have htri : |(Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)) - Sa N a * u₀ / (a : ℝ)| ≤
          |Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)| + |Sa N a * u₀ / (a : ℝ)| := by
        simpa [sub_eq_add_neg, abs_neg] using
          abs_add_le (Rw a u₀ x - Sa N a * (x - u₀) / (a : ℝ)) (-(Sa N a * u₀ / (a : ℝ)))
      have habs_u₀ : |Sa N a * u₀ / (a : ℝ)| = Sa N a * u₀ / (a : ℝ) :=
        abs_of_nonneg (by positivity)
      rw [habs_u₀] at htri
      rw [← hM_L2] at hnot_lt
      have h3 : (1 / L) * (M_main * L ^ 2) ≤ L ^ (-(γ / 2)) * (M_main * L ^ 2) :=
        mul_le_mul_of_nonneg_right h1L_le (by positivity)
      linarith only [htri, hnot_lt, hu₀_err, h3]
    -- Convert Rw_err to cnt_hi error!
    have hη_nn : 0 ≤ L ^ (-(γ / 2)) := Real.rpow_nonneg hL0.le _
    have hδ_nn : 0 ≤ δ_log := by dsimp [δ_log]; positivity
    have hcnt_hi_lo : (1 - 3 * L ^ (-(γ / 2))) * M_main ≤ (cnt_hi.card : ℝ) := by
      have h1 : (1 - 2 * L ^ (-(γ / 2))) * (M_main * L ^ 2) ≤ Rw a u₀ x := by
        have := (abs_le.mp hRw_err).1; linarith only [this]
      have h2 : (1 - 2 * L ^ (-(γ / 2))) * (M_main * L ^ 2) ≤ (1 + δ_log) * L ^ 2 * (cnt_hi.card : ℝ) :=
        le_trans h1 hRw_cmp.2
      have h3 : (1 - 2 * L ^ (-(γ / 2))) * M_main ≤ (1 + δ_log) * (cnt_hi.card : ℝ) := by
        have : (1 - 2 * L ^ (-(γ / 2))) * M_main * L ^ 2 ≤ (1 + δ_log) * (cnt_hi.card : ℝ) * L ^ 2 := by
          linarith only [h2]
        exact le_of_mul_le_mul_right this hL2_pos
      have h4 : (1 - 3 * L ^ (-(γ / 2))) * (1 + δ_log) ≤ 1 - 2 * L ^ (-(γ / 2)) := by
        have hδ4 : δ_log ≤ (1 / 4 : ℝ) * L ^ (-(γ / 2)) := hδlog_le
        have hLq' : L ^ (-(γ / 2)) ≤ 1 / 4 := hLgam_q
        nlinarith only [hδ4, hδ_nn, hη_nn, hLq']
      have h5 : (1 - 3 * L ^ (-(γ / 2))) * (1 + δ_log) * M_main ≤ (1 + δ_log) * (cnt_hi.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right h4 hM_main_pos.le) h3
      have h6 : (1 + δ_log) * ((1 - 3 * L ^ (-(γ / 2))) * M_main) ≤ (1 + δ_log) * (cnt_hi.card : ℝ) := by
        linarith only [h5]
      exact le_of_mul_le_mul_left h6 (by linarith only [hδ_nn])
    have hcnt_hi_hi : (cnt_hi.card : ℝ) ≤ (1 + 6 * L ^ (-(γ / 2))) * M_main := by
      have h1 : Rw a u₀ x ≤ (1 + 2 * L ^ (-(γ / 2))) * (M_main * L ^ 2) := by
        have := (abs_le.mp hRw_err).2; linarith only [this]
      have h2 : (1 - δ_log) * L ^ 2 * (cnt_hi.card : ℝ) ≤ (1 + 2 * L ^ (-(γ / 2))) * (M_main * L ^ 2) :=
        le_trans hRw_cmp.1 h1
      have h3 : (1 - δ_log) * (cnt_hi.card : ℝ) ≤ (1 + 2 * L ^ (-(γ / 2))) * M_main := by
        have : (1 - δ_log) * (cnt_hi.card : ℝ) * L ^ 2 ≤ (1 + 2 * L ^ (-(γ / 2))) * M_main * L ^ 2 := by
          linarith only [h2]
        exact le_of_mul_le_mul_right this hL2_pos
      have h4 : 1 + 2 * L ^ (-(γ / 2)) ≤ (1 - δ_log) * (1 + 6 * L ^ (-(γ / 2))) := by
        have hδ4 : δ_log ≤ (1 / 4 : ℝ) * L ^ (-(γ / 2)) := hδlog_le
        have hLq' : L ^ (-(γ / 2)) ≤ 1 / 4 := hLgam_q
        nlinarith only [hδ4, hδ_nn, hη_nn, hLq']
      have h5 : (1 - δ_log) * (cnt_hi.card : ℝ) ≤ (1 - δ_log) * ((1 + 6 * L ^ (-(γ / 2))) * M_main) := by
        have := mul_le_mul_of_nonneg_right h4 hM_main_pos.le
        linarith only [h3, this]
      exact le_of_mul_le_mul_left h5 (by linarith only [hδ_half])
    -- Combine cnt_lo and cnt_hi
    have hlo_nn : 0 ≤ (cnt_lo.card : ℝ) := Nat.cast_nonneg _
    have hlo_le2 : (cnt_lo.card : ℝ) ≤ L ^ (-(γ / 2)) * M_main := by
      have h1 : 3 * M_main / L = (3 / L) * M_main := by ring
      have h2 : 3 / L ≤ L ^ (-(γ / 2)) := by
        have h6' : 6 / L ≤ L ^ (-(γ / 2)) := h6L_le
        have h36 : 3 / L ≤ 6 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
        linarith only [h6', h36]
      have h3 := mul_le_mul_of_nonneg_right h2 hM_main_pos.le
      linarith only [hlo_bound, h1, h3]
    have hcnt_abs : |((cnt x N a).card : ℝ) - M_main| ≤ 7 * L ^ (-(γ / 2)) * M_main := by
      rw [abs_le, hcard_split]
      constructor <;> nlinarith only [hcnt_hi_lo, hcnt_hi_hi, hlo_nn, hlo_le2, hM_main_pos, hη_nn]
    have h7C : (7 : ℝ) ≤ C := le_trans (by norm_num) (le_max_left _ _)
    have hEq_rhs : C * L ^ (-(γ / 2)) * Sa N a * x / ((a : ℝ) * L ^ 2) =
        C * L ^ (-(γ / 2)) * M_main := by dsimp [M_main]; ring
    rw [hEq_rhs]
    have hmul := mul_le_mul_of_nonneg_right h7C (show 0 ≤ L ^ (-(γ / 2)) * M_main by positivity)
    linarith only [hcnt_abs, hmul]
