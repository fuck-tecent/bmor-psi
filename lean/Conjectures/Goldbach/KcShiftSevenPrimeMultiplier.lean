import Mathlib
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Cor73Sharp

/-!
# Primes `p` with `p + h = a q` for a product `a` of seven distinct small primes

Formalizes Corollary 1.2 combined with Theorem 1.17(i) of Karalis--Cleveland (fixed-shift
paper v4): using the sharp Type-II bilinear estimate (`Cor73Sharp`) valid whenever
`2 * F < ι * k` and `F + ϱ < ι * k`, we take `k = 7` and pair the weighted count over
`p ∈ [x / 2, x]` with the multiplier mass lower bound (`KcShiftLem72MultiplierMass`).
-/

namespace KcShiftSevenPrimeMultiplierProof

open Finset Filter

lemma prod_primeFactors_of_sqfree {a : ℕ} (ha : a ≠ 0) (hsq : Squarefree a) :
    ∏ p ∈ a.primeFactors, p = a := by
  have h1 := Nat.prod_primeFactors_pow_factorization ha
  conv_rhs => rw [h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hle := (Nat.squarefree_iff_factorization_le_one ha).mp hsq p
  have hpos : 0 < a.factorization p := Nat.Prime.factorization_pos_of_dvd
    (Nat.prime_of_mem_primeFactors hp) ha (Nat.dvd_of_mem_primeFactors hp)
  have heq : a.factorization p = 1 := by omega
  rw [heq, pow_one]

lemma squarefree_prod_primes {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : (f a).Prime := hp a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) :=
      hinj.mono (fun _ hx => Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      have hne : f a ≠ f i := fun h =>
        ha (hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) h ▸ hi)
      exact (Nat.coprime_primes hpa (hps i hi)).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, ih hps hinjs⟩

lemma sum_seven_pow_Icc (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) = ((7 : ℝ) ^ k - 1) / 6 := by
  have h1 : ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) = ∑ j ∈ Finset.range k, (7 : ℝ) ^ j := by
    refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.add_sub_cancel j 1⟩
    · intro i _
      rfl
  rw [h1, geom_sum_eq (by norm_num)]
  ring

/-- Equality between the product-representation set `mset k B x` and the `Aset` of `Cor73Sharp`
for the geometric window schedule `lam i = 7 ^ (i - 1) * B * log (log x)`. -/
theorem mset_eq_Aset {k : ℕ} (hk : 1 ≤ k) {B x : ℝ} (hB : 2 ≤ B) (hx : Real.exp 2 ≤ x) :
    let L := Real.log x
    let lam := fun i : ℕ => (7 : ℝ) ^ (i - 1) * B * Real.log L
    let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1
    let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA
    let mult := fun a : ℕ => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
      (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
        (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i
    let mset := @Finset.filter ℕ mult (Classical.decPred mult)
      (Finset.range (Nat.ceil (L ^ (((7 : ℝ) ^ k - 1) * B / 3)) + 1))
    Aset = mset := by
  classical
  intro L lam P inA Aset mult mset
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hL2 : 2 ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hxpos]
    exact hx
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hexp_lo : ∀ i : Fin k, Real.exp (lam ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    rw [Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hexp_hi : ∀ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) = L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    rw [Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hsum_lam : 2 * ∑ i ∈ Finset.Icc 1 k, lam i = (((7 : ℝ) ^ k - 1) * B / 3) * Real.log L := by
    have hfactor : ∑ i ∈ Finset.Icc 1 k, lam i =
        (∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [lam]; ring
    rw [hfactor, sum_seven_pow_Icc]
    ring
  have hexp_sum : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) = L ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
    rw [hsum_lam, Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hlam_le_k : ∀ i : Fin k, lam ((i : ℕ) + 1) ≤ lam k := by
    intro i
    simp only [lam, Nat.add_sub_cancel]
    have hpow : (7 : ℝ) ^ (i : ℕ) ≤ (7 : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : (7 : ℝ) ^ (i : ℕ) * B ≤ (7 : ℝ) ^ (k - 1) * B :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    exact mul_le_mul_of_nonneg_right hmul hlogL0
  have hmemP : ∀ (i : Fin k) (ℓ : ℕ), ℓ ∈ P i ↔
      Nat.Prime ℓ ∧ L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i ℓ
    simp only [P, Finset.mem_filter, Finset.mem_Icc, hexp_lo i, hexp_hi i]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨⟨h.1.one_le, ?_⟩, h⟩
      have h1 : (ℓ : ℝ) ≤ Real.exp (2 * lam k) := by
        calc (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := h.2.2
          _ = Real.exp (2 * lam ((i : ℕ) + 1)) := (hexp_hi i).symm
          _ ≤ Real.exp (2 * lam k) := Real.exp_le_exp.mpr (by linarith [hlam_le_k i])
      exact_mod_cast h1.trans (Nat.le_ceil _)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemP i p).mp hpi
    have hj := (hmemP j p).mp hpj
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
  ext a
  simp only [Aset, mset, inA, mult, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
    hexp_sum]
  constructor
  · rintro ⟨⟨ha1, hale⟩, hsq, hcard, huniq⟩
    refine ⟨Nat.lt_succ_of_le hale, ?_⟩
    have hex : ∀ i : Fin k, ∃ p : ℕ, a.primeFactors.filter (fun ℓ => ℓ ∈ P i) = {p} :=
      fun i => Finset.card_eq_one.mp (huniq i)
    choose f hf using hex
    have hfin : ∀ i : Fin k, f i ∈ a.primeFactors ∧ f i ∈ P i := by
      intro i
      have hm : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by
        rw [hf i]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.mp hm
    have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f (fun i => (hfin i).2)
    have hsub : Finset.univ.image f ⊆ a.primeFactors := by
      intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact (hfin i).1
    have hcard_eq : a.primeFactors.card ≤ (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
    have himg : Finset.univ.image f = a.primeFactors :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq
    have haeq : a = ∏ i : Fin k, f i := by
      rw [← prod_primeFactors_of_sqfree (by omega) hsq, ← himg,
        Finset.prod_image (fun i _ j _ h => hinj h)]
    exact ⟨f, fun i => ((hmemP i (f i)).mp (hfin i).2).1,
      fun i => ((hmemP i (f i)).mp (hfin i).2).2, haeq⟩
  · rintro ⟨halt, f, hfp, hfI, rfl⟩
    have hfP : ∀ i : Fin k, f i ∈ P i := fun i => (hmemP i (f i)).mpr ⟨hfp i, hfI i⟩
    have hinj : Function.Injective f := KcLem72Hunt.pi_injective P hdisj f hfP
    have hpf : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f :=
      KcLem72Hunt.primeFactors_prod_fin f hinj hfp
    refine ⟨⟨?_, Nat.lt_succ_iff.mp halt⟩, ?_, ?_, ?_⟩
    · exact Finset.one_le_prod fun i _ => (hfp i).one_le
    · exact squarefree_prod_primes Finset.univ f (fun i _ => hfp i) (hinj.injOn)
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      have hfeq : (∏ j : Fin k, f j).primeFactors.filter (fun ℓ => ℓ ∈ P i) = {f i} := by
        rw [hpf]
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hpi⟩
          by_contra hne
          have hji : j ≠ i := fun h => hne (by rw [h])
          exact Finset.disjoint_left.mp (hdisj j i hji) (hfP j) hpi
        · rintro rfl
          exact ⟨⟨i, rfl⟩, hfP i⟩
      rw [hfeq, Finset.card_singleton]

lemma rpow_neg_mul_log_sq_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℝ => (Real.log L) ^ 2 * L ^ (-α)) atTop (nhds 0) := by
  have h1 : Tendsto (fun L : ℝ => Real.log L / L ^ (α / 2)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < α / 2 by linarith)).tendsto_div_nhds_zero
    exact h
  have h2 : Tendsto (fun L : ℝ => (Real.log L / L ^ (α / 2)) ^ 2) atTop (nhds (0 ^ 2)) :=
    h1.pow 2
  rw [zero_pow (by norm_num)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [div_pow, ← Real.rpow_natCast (L ^ (α / 2)) 2, ← Real.rpow_mul hL.le,
    show α / 2 * ((2 : ℕ) : ℝ) = α by push_cast; ring, div_eq_mul_inv,
    ← Real.rpow_neg hL.le]

lemma log_rpow_div_self_tendsto (C : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ C / x) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop C one_pos).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [Real.rpow_one]

end KcShiftSevenPrimeMultiplierProof

set_option maxHeartbeats 800000 in
open Filter in
theorem Conjectures.Goldbach.KcShiftSevenPrimeMultiplier : (∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℤ, h ≠ 0 → Even h → ∀ X : ℕ, ∃ p a q : ℕ, X < p ∧ Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + h = (a : ℤ) * (q : ℤ) ∧ Squarefree a ∧ a.primeFactors.card = 7 ∧ ¬ (q ∣ a) ∧ (a : ℝ) ≤ (Real.log (p : ℝ)) ^ C) := by
  classical
  let θ₂ : ℝ := 1 / 1000
  let ζ : ℝ := 999 / 1000
  let ι : ℝ := 98 / 100
  let ϱ : ℝ := 99 / 100
  let Cpar : ℝ := 1 / 100
  let Epar : ℝ := 53 / 10
  let B₀ : ℝ := KcShiftSharp.B071S θ₂ ζ ι ϱ Cpar Epar 7
  let B : ℝ := max 2 B₀
  have hB2 : 2 ≤ B := le_max_left 2 B₀
  have hB₀B : B₀ ≤ B := le_max_right 2 B₀
  let C_exp : ℝ := 2 * (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3)
  have hC_exp_nonneg : 0 ≤ C_exp := by dsimp [C_exp]; linarith
  refine ⟨C_exp, hC_exp_nonneg, ?_⟩
  intro h hh hhe X
  let N : ℤ := -h
  have hN : N ≠ 0 := neg_ne_zero.mpr hh
  have hNe : Even N := Even.neg hhe
  have hθ₂0 : 0 < θ₂ := by dsimp [θ₂]; norm_num
  have hθ₂h : θ₂ < 1 / 2 := by dsimp [θ₂]; norm_num
  have hθ₂ζ : θ₂ < ζ := by dsimp [θ₂, ζ]; norm_num
  have hζ1 : ζ < 1 := by dsimp [ζ]; norm_num
  have hι0 : 0 < ι := by dsimp [ι]; norm_num
  have hθιϱ : θ₂ + ι < ϱ := by dsimp [θ₂, ι, ϱ]; norm_num
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp [θ₂, ϱ]; norm_num
  have hCp0 : 0 < Cpar := by dsimp [Cpar]; norm_num
  have hEp0 : 0 < Epar := by dsimp [Epar]; norm_num
  have hF0 : Epar + 4 * Cpar - 2 * ζ > 0 := by dsimp [Epar, Cpar, ζ]; norm_num
  have h2F : 2 * (Epar + 4 * Cpar - 2 * ζ) < ι * ((7 : ℕ) : ℝ) := by
    dsimp [Epar, Cpar, ζ, ι]; norm_num
  have hFϱ : (Epar + 4 * Cpar - 2 * ζ) + ϱ < ι * ((7 : ℕ) : ℝ) := by
    dsimp [Epar, Cpar, ζ, ι, ϱ]; norm_num
  obtain ⟨C₀, hC₀, x₁, _, hCor73⟩ := KcShiftSharp.cor73Sharp
    θ₂ ζ ι ϱ hθ₂0 hθ₂h hθ₂ζ hζ1 hι0 hθιϱ hϱ1 Cpar Epar hCp0 hEp0 hF0 7 (by omega) h2F hFϱ
    1 one_pos N hN hNe
  obtain ⟨Cm, _, x₂, _, hMass⟩ := Conjectures.Goldbach.KcShiftLem72MultiplierMass
    7 (by omega) B hB2 N hN hNe
  -- Eventually in x, all asymptotic inequalities hold
  let K_scl : ℝ := (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) / Real.log 2 + 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_scl_pos : 0 < K_scl := by dsimp [K_scl]; positivity
  have hev_lam7 : ∀ᶠ L : ℝ in Filter.atTop, (7 : ℝ) ^ 6 * B * Real.log L ≤ L ^ θ₂ := by
    have h := (isLittleO_log_rpow_atTop hθ₂0).bound
      (show (0 : ℝ) < 1 / ((7 : ℝ) ^ 6 * B) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hpos : (0 : ℝ) < (7 : ℝ) ^ 6 * B := by positivity
    have hmul := mul_le_mul_of_nonneg_left hL hpos.le
    have hcan : (7 : ℝ) ^ 6 * B * (1 / ((7 : ℝ) ^ 6 * B) * L ^ θ₂) = L ^ θ₂ := by
      field_simp [hpos.ne']
    linarith
  have hev_err1 : ∀ᶠ L : ℝ in Filter.atTop,
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(4 / 25 : ℝ)))) < 1 / 512 := by
    have ht := (KcShiftSevenPrimeMultiplierProof.rpow_neg_mul_log_sq_tendsto
      (show (0 : ℝ) < 4 / 25 by norm_num)).const_mul (C₀ * K_scl)
    rw [mul_zero] at ht
    have hlt := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 512 by norm_num))
    filter_upwards [hlt] with L hL
    linarith
  have hev_err2 : ∀ᶠ L : ℝ in Filter.atTop, C₀ * L ^ (-(1 : ℝ)) < 1 / 512 := by
    have ht : Filter.Tendsto (fun L : ℝ => C₀ * L ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L : ℝ => L ^ (-(1 : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop one_pos
      simpa using h1.const_mul C₀
    exact ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 512 by norm_num))
  have hev_L : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 1 ≤ L ∧ (7 : ℝ) ^ 6 * B * Real.log L ≤ L ^ θ₂ ∧
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(4 / 25 : ℝ)))) < 1 / 512 ∧
      C₀ * L ^ (-(1 : ℝ)) < 1 / 512 :=
    (eventually_ge_atTop (Real.exp 1)).and (hev_lam7.and (hev_err1.and hev_err2))
  have hev_Lx : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 1 ≤ Real.log x ∧ (7 : ℝ) ^ 6 * B * Real.log (Real.log x) ≤ (Real.log x) ^ θ₂ ∧
      C₀ * (K_scl * ((Real.log (Real.log x)) ^ 2 * (Real.log x) ^ (-(4 / 25 : ℝ)))) < 1 / 512 ∧
      C₀ * (Real.log x) ^ (-(1 : ℝ)) < 1 / 512 :=
    Real.tendsto_log_atTop.eventually hev_L
  have hev_small_a : ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ C_exp + (N.natAbs : ℝ) < x / 2 := by
    have h1 := (KcShiftSevenPrimeMultiplierProof.log_rpow_div_self_tendsto C_exp).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
    filter_upwards [h1, eventually_ge_atTop (4 * ((N.natAbs : ℝ) + 1))] with x hx1 hx2
    have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) N.natAbs]
    have hmul : (Real.log x) ^ C_exp < x / 4 := by
      have := (div_lt_iff₀ hx0).mp hx1
      linarith
    linarith
  have hev_all :=
    (eventually_ge_atTop (max (max x₁ x₂) (max (Real.exp 4) (2 * ((X : ℝ) + 1))))).and
      (hev_Lx.and hev_small_a)
  obtain ⟨x, hx_base, ⟨hLe1, hlam7_le, herr1, herr2⟩, hsmall_a⟩ := hev_all.exists
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_base
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx_base
  have hxe4 : Real.exp 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx_base
  have hxX : 2 * ((X : ℝ) + 1) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx_base
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hxe2 : Real.exp 2 ≤ x := le_trans (Real.exp_le_exp.mpr (by norm_num)) hxe4
  let L : ℝ := Real.log x
  have hL4 : 4 ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hxpos]; exact hxe4
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLe1
  let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
  have hlam1 : B₀ * Real.log L ≤ lam 1 := by
    dsimp [lam]
    simp only [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right hB₀B (by linarith)
  have hlam7 : lam 7 ≤ L ^ θ₂ := hlam7_le
  have hlam_step : ∀ i : ℕ, 1 ≤ i → i < 7 → 7 * lam i ≤ lam (i + 1) := by
    intro i hi1 hi7
    dsimp [lam]
    have hi_eq : (7 : ℝ) ^ i = 7 * (7 : ℝ) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [pow_succ']
    rw [hi_eq]
    exact le_of_eq (by ring)
  have hAset_eq := KcShiftSevenPrimeMultiplierProof.mset_eq_Aset (k := 7) (by omega) hB2 hxe2
  have hcor := (hCor73 x hx1 lam hlam1 hlam7 hlam_step).2 (x / 2) x (by linarith) (by linarith) le_rfl
  have hmass := (hMass x hx2).2.2.1
  -- Rewrite Aset to mset in hcor
  dsimp only at hcor hmass hAset_eq
  rw [hAset_eq] at hcor
  -- Bound Scl ≤ K_scl * Real.log L
  have hScl_le : ((∑ i ∈ Finset.Icc 1 7, lam i) / Real.log 2 + 3) ≤ K_scl * Real.log L := by
    have hsum_eq : ∑ i ∈ Finset.Icc 1 7, lam i =
        (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) * Real.log L := by
      have hfactor : ∑ i ∈ Finset.Icc 1 7, lam i =
          (∑ i ∈ Finset.Icc 1 7, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [lam]; ring
      rw [hfactor, KcShiftSevenPrimeMultiplierProof.sum_seven_pow_Icc]
      ring
    rw [hsum_eq]
    dsimp [K_scl]
    have h1 : (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) * Real.log L / Real.log 2 =
        (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 6) / Real.log 2 * Real.log L := by ring
    rw [h1]
    nlinarith
  -- Bound RHS of hcor < x / 256
  have hexp_eq : (5 / 2 : ℝ) - Cpar - Epar / 2 = -(4 / 25 : ℝ) := by
    dsimp [Cpar, Epar]; norm_num
  rw [hexp_eq] at hcor
  have hrhs_lt : C₀ * (((∑ i ∈ Finset.Icc 1 7, lam i) / Real.log 2 + 3) * x *
        L ^ (-(4 / 25 : ℝ)) * Real.log L + x * L ^ (-(1 : ℝ))) < x / 256 := by
    have hterm1 : ((∑ i ∈ Finset.Icc 1 7, lam i) / Real.log 2 + 3) * x *
        L ^ (-(4 / 25 : ℝ)) * Real.log L ≤
        x * (K_scl * ((Real.log L) ^ 2 * L ^ (-(4 / 25 : ℝ)))) := by
      have hnn : 0 ≤ x * L ^ (-(4 / 25 : ℝ)) * Real.log L := by positivity
      calc ((∑ i ∈ Finset.Icc 1 7, lam i) / Real.log 2 + 3) * x * L ^ (-(4 / 25 : ℝ)) * Real.log L
          = ((∑ i ∈ Finset.Icc 1 7, lam i) / Real.log 2 + 3) * (x * L ^ (-(4 / 25 : ℝ)) * Real.log L) := by ring
        _ ≤ (K_scl * Real.log L) * (x * L ^ (-(4 / 25 : ℝ)) * Real.log L) :=
            mul_le_mul_of_nonneg_right hScl_le hnn
        _ = x * (K_scl * ((Real.log L) ^ 2 * L ^ (-(4 / 25 : ℝ)))) := by ring
    have h1 : C₀ * (((∑ i ∈ Finset.Icc 1 7, lam i) / Real.log 2 + 3) * x *
          L ^ (-(4 / 25 : ℝ)) * Real.log L + x * L ^ (-(1 : ℝ))) ≤
        x * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(4 / 25 : ℝ)))) + C₀ * L ^ (-(1 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hterm1 (x * L ^ (-(1 : ℝ)))) hC₀.le
      linarith
    have h2 : C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(4 / 25 : ℝ)))) + C₀ * L ^ (-(1 : ℝ)) < 1 / 256 := by
      linarith
    have h3 : x * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(4 / 25 : ℝ)))) + C₀ * L ^ (-(1 : ℝ))) <
        x * (1 / 256) := mul_lt_mul_of_pos_left h2 hxpos
    linarith
  -- Main term is ≥ x / 256
  have hmain_ge : x / 256 ≤ (x - x / 2) *
      ∑ a ∈ @Finset.filter ℕ
        (fun a => ∃ f : Fin 7 → ℕ, (∀ i : Fin 7, Nat.Prime (f i)) ∧
          (∀ i : Fin 7, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
            (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin 7, f i)
        (Classical.decPred _)
        (Finset.range (Nat.ceil (L ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3)) + 1)),
      (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
        (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) / (a : ℝ) := by
    have h27 : (2 : ℝ) ^ (-((7 : ℕ) : ℝ)) = 1 / 128 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      norm_num
    rw [h27] at hmass
    have hhalf : x - x / 2 = x / 2 := by ring
    rw [hhalf]
    have hmul := mul_le_mul_of_nonneg_left hmass (show (0 : ℝ) ≤ x / 2 by linarith only [hxpos])
    linarith only [hmul]
  -- Therefore the weighted prime-pair sum is strictly positive!
  have hsum_pos : 0 < ∑ a ∈ @Finset.filter ℕ
      (fun a => ∃ f : Fin 7 → ℕ, (∀ i : Fin 7, Nat.Prime (f i)) ∧
        (∀ i : Fin 7, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
          (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin 7, f i)
      (Classical.decPred _)
      (Finset.range (Nat.ceil (L ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3)) + 1)),
      ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ x / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
              (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0 := by
    have hlo := (abs_le.mp hcor).1
    linarith
  -- Extract a nonzero term (a, p, q)
  obtain ⟨a, ha_mem, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  obtain ⟨p, _, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_ne
  obtain ⟨q, _, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
  have hcond : Nat.Prime p ∧ Nat.Prime q ∧ x / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
      (p : ℤ) - N = (a : ℤ) * (q : ℤ) := by
    by_contra hc
    simp [hc] at hq_ne
  obtain ⟨hp_prime, hq_prime, hp_lo, _, heq_int⟩ := hcond
  have ha_Aset : a ∈ (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 7, lam i)))).filter
      (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = 7 ∧
        ∀ i : Fin 7, (a.primeFactors.filter (fun ℓ => ℓ ∈
          (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam 7)))).filter
            (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
              (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1))))).card = 1) := by
    rw [hAset_eq]; exact ha_mem
  have ha_sq : Squarefree a := (Finset.mem_filter.mp ha_Aset).2.1
  have ha_card : a.primeFactors.card = 7 := (Finset.mem_filter.mp ha_Aset).2.2.1
  have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_Aset).1).1
  have ha_bound : (a : ℝ) ≤ L ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3) := by
    obtain ⟨f, _, hfI, rfl⟩ := (Finset.mem_filter.mp ha_mem).2
    rw [Nat.cast_prod]
    calc ∏ i : Fin 7, ((f i : ℕ) : ℝ)
        ≤ ∏ i : Fin 7, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfI i).2)
      _ = L ^ (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
      _ = L ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3) := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) 7,
            ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
          ring
  have hph_eq : (p : ℤ) + h = (a : ℤ) * (q : ℤ) := by
    dsimp [N] at heq_int
    linarith
  have hXp : X < p := by
    have : (X : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast this
  have hq_not_dvd : ¬ (q ∣ a) := by
    intro hdvd
    have hqa : q ≤ a := Nat.le_of_dvd (by omega) hdvd
    have haq_le : (a : ℝ) * (q : ℝ) ≤ (a : ℝ) ^ 2 := by
      have hqaR : (q : ℝ) ≤ (a : ℝ) := by exact_mod_cast hqa
      nlinarith only [hqaR, Nat.cast_nonneg (α := ℝ) a]
    have ha2_le : (a : ℝ) ^ 2 ≤ L ^ C_exp := by
      calc (a : ℝ) ^ 2 ≤ (L ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) ha_bound 2
        _ = L ^ C_exp := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL0.le]
            congr 1; dsimp [C_exp]; push_cast; ring
    have hphR : (p : ℝ) + (h : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast hph_eq
    have hh_abs : -(N.natAbs : ℝ) ≤ (h : ℝ) := by
      have : |h| = (N.natAbs : ℤ) := by dsimp [N]; rw [Int.natAbs_neg, Int.natCast_natAbs]
      have h1 : -|h| ≤ h := neg_abs_le h
      rw [this] at h1
      exact_mod_cast h1
    linarith only [haq_le, ha2_le, hphR, hh_abs, hp_lo, hsmall_a]
  have ha_logp : (a : ℝ) ≤ (Real.log (p : ℝ)) ^ C_exp := by
    have hlogp_lo : L / 2 ≤ Real.log (p : ℝ) := by
      have h1 : Real.log (x / 2) ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith only [hxpos]) hp_lo
      rw [Real.log_div hxpos.ne' (by norm_num)] at h1
      have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      linarith only [h1, hl2, hL4]
    have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith only [hlogp_lo, hL4]
    have hL_le_sq : L ≤ (Real.log (p : ℝ)) ^ 2 := by nlinarith only [hlogp_lo, hL4]
    have hpow_nonneg : 0 ≤ ((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3 := by linarith only [hB2]
    calc (a : ℝ) ≤ L ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3) := ha_bound
      _ ≤ ((Real.log (p : ℝ)) ^ 2) ^ (((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3) :=
          Real.rpow_le_rpow hL0.le hL_le_sq hpow_nonneg
      _ = (Real.log (p : ℝ)) ^ C_exp := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogp_pos.le]
          congr 1
  exact ⟨p, a, q, hXp, hp_prime, hq_prime, hph_eq, ha_sq, ha_card, hq_not_dvd, ha_logp⟩
