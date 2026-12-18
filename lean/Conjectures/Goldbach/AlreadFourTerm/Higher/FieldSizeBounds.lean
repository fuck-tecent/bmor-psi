import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.Elimination
import Conjectures.Goldbach.AlreadFourTerm.Higher.FunctionFields


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M27428 -/
section
noncomputable section
namespace Arithmetic.V.v801307
open NumberField Module

variable {K : Type} [Field K] [NumberField K]

private lemma w163429 (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _

private lemma w038942 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r

private lemma w551970 (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using w038942 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1)) hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (w163429 w _) (w038942 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (w163429 w _) (w038942 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (w163429 w _) (pow_nonneg (le_max_of_le_left (w163429 w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)

private lemma w135958 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩

private lemma w601407 (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ)
    (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) : max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (w163429 w _) (w038942 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact w551970 w a c n g (hg ▸ Ideal.mem_span_singleton_self g)

private lemma w964307 (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with hIdef
  have hCEq_3 : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  obtain ⟨n, hn, g, hg⟩ := w135958 I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hCEq_3 n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have hcKImpl : (c : K) ≠ 0 := by exact_mod_cast hc
  have hToNatEq : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero hToNatEq (pow_ne_zero _ hcKImpl)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (w163429 w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ hcKImpl, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, w601407 w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.hasFiniteMulSupport hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n =
      ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hNBound_5 : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hUnivGtGood_2 : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hNormNeNormNeZeroIff_3 : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have hcqImpl : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) =
      ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hNormNeNormNeZeroIff_3), ← hgq, ← hcqImpl, ← map_pow (Algebra.norm ℚ) (c : K) n, ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hcKImpl)]
  rw [hq] at hP
  push_cast at hP
  have hSumMemRange : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 :=
    finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg hSumMemRange (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  field_simp

theorem w074125 (x : K) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 K, (y : K) = n * x) ∧ Real.log n ≤ finrank ℚ K * AbcStatement.ht x ∧
      ∀ w : InfinitePlace K, Real.log (max 1 (w x)) ≤ finrank ℚ K * AbcStatement.ht x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb0Aux : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hxe : algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b = (a : K) / (b : K) := rfl
  rw [hxe]
  set I : Ideal (𝓞 K) := Ideal.span {a, b} with hIdef
  have w577920 : b ∈ I := Ideal.subset_span (by simp)
  have haI : a ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 w577920)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hb0Aux hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mem_bot] at w577920
    exact hb0Aux w577920
  have hfin : (∏ᶠ w : FinitePlace K, max (w ((a : K) / b)) 1) = (Ideal.absNorm B : ℝ) := by
    have h1 := w964307 a b hb0Aux
    have h2 : |((Algebra.norm ℤ b : ℤ) : ℝ)| = (Ideal.absNorm I : ℝ) * (Ideal.absNorm B : ℝ) := by
      rw [← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    rw [h2, mul_comm (Ideal.absNorm I : ℝ)] at h1
    exact mul_right_cancel₀ (by exact_mod_cast hI0) h1
  have hpos : ∀ v : InfinitePlace K, 0 < max (v ((a : K) / b)) 1 ^ v.mult :=
    fun v => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  have hinf : 0 < ∏ v : InfinitePlace K, max (v ((a : K) / b)) 1 ^ v.mult :=
    Finset.prod_pos fun v _ => hpos v
  have hLogEq_63 : Real.log (∏ v : InfinitePlace K, max (v ((a : K) / b)) 1 ^ v.mult) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) := by
    rw [Real.log_prod (fun v _ => (hpos v).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have hB' : (0 : ℝ) < Ideal.absNorm B := by exact_mod_cast Nat.pos_of_ne_zero hB0
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hRkE : (finrank ℚ K : ℝ) * AbcStatement.ht ((a : K) / b) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) +
        Real.log (Ideal.absNorm B : ℝ) := by
    have e1 : (finrank ℚ K : ℝ) * AbcStatement.ht ((a : K) / b) = Height.logHeight₁ ((a : K) / b) := by
      unfold AbcStatement.ht; field_simp
    rw [e1, Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq, hfin, Real.log_mul hinf.ne' hB'.ne',
      hLogEq_63]
  have hS0 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have w894817 : 0 ≤ Real.log (Ideal.absNorm B : ℝ) := Real.log_natCast_nonneg _
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, fun w => ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 K) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) haI
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 K) K) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : K) * (b : K) = (Ideal.absNorm B : K) * (a : K) at e
    have hValueEqZero_18 : (b : K) ≠ 0 := by exact_mod_cast hb0Aux
    field_simp
    linear_combination e
  · have h1 : (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) ≤
        ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
      Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w ((a : K) / b))) ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) InfinitePlace.one_le_mult
    linarith

end Arithmetic.V.v801307
end
end

/- P.M46901 -/
section
noncomputable section
namespace Arithmetic.V.v801307.v633830
open APF.PPM.WCP MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem w076270 {Q : psIdl K dep} {γ γ' : ℝ} (hQ : Q ∈ smDep p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ smDep p dep K ω γ' := by
  rw [smDep, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show idlEqP p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem w667025 {c m m' : ℕ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ smDep p dep K ω ((m' * c : ℕ) : ℝ) :=
  w076270 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem w738152 {c m m' : ℕ} {Q R : psIdl K dep} (hQ : Q ∈ smDep p dep K ω ((m * c : ℕ) : ℝ))
    (hR : R ∈ smDep p dep K ω ((m' * c : ℕ) : ℝ)) : Q * R ∈ smDep p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  w076270 (mulDep hQ hR) (le_of_eq (by push_cast; ring))

theorem w063315 {c m : ℕ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω ((m * c : ℕ) : ℝ)) (N : ℕ) :
    Q ^ N ∈ smDep p dep K ω ((N * m * c : ℕ) : ℝ) :=
  w076270 (powDep hQ N) (le_of_eq (by push_cast; ring))

theorem w058366 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → psIdl K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ smDep p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ smDep p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
      simpa using powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
    simpa using h1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact w738152 (hf i (mem_insert_self i s)) (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Arithmetic.V.v801307.v633830

namespace Arithmetic.V.v801307
open APF.PPM.WCP MvPolynomial Finset Arithmetic.submoduleMatrix.v542217 Arithmetic.V.v801307.v633830

theorem w497665 : w389789 := by
  intro d a c G
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + G i + d * G i)) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg hallAux F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + G i + d * G i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : MatCoeffCarrier K n ι, y ∈ smDep p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ smDep p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → MatCoeffCarrier K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a := ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have w520554 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i => by
    calc ∑ _i' ∈ univ.erase i, G i * 1 ≤ ∑ _i' : Fin d, G i * 1 := sum_le_sum_of_subset (erase_subset _ _)
      _ = d * G i := by simp
  have w012153 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      smDep p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    w058366 _ (fun i' => w i' ^ G i) (fun _ => G i * 1)
      fun i' _ => w063315 (u _ (hallAux i').2.2.2.1) (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d), B j' i ∈ smDep p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact w667025 (w738152 (w063315 (u _ (hallAux i).2.1) (a + G i)) (w012153 i))
        (Nat.add_le_add (Nat.mul_one _).le (w520554 i))
    · exact w667025 (w063315 (u _ (hallAux i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i => by
    rw [hS]; exact single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have w944894 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have w637631 : ∀ j' : ℕ, F j' ∈ smDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := fun j' => by
    rw [hF, hS]
    exact w738152 (u _ hg) (w058366 univ _ _ fun i _ => hfac j' i)
  refine ⟨w667025 (w637631 _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + G j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ G j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have w913280 : B j j = h j ^ a := by rw [hB]; simp
  have w296010 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have w068587 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have subfieldAux_128 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), w913280, hR]; ring
  have hAddEqPow_3 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), w296010, hR, prod_congr rfl w068587]; ring
  have w476156 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have w465604 : R ∈ smDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact w667025 (w738152 (u _ hg) (w058366 _ _ _ fun i _ => hfac j i)) (by omega)
  have w939007 : W ∈ smDep p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]; exact w667025 (w012153 j) ((w520554 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (w738152 (u _ (hallAux j).2.2.1) (u _ (hallAux j).1))
      (w738152 (u _ (hallAux j).2.2.2.1) (u _ (hallAux j).2.2.2.2.1))
  have hNS : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hPtSmBd : (∏ i, w i) ^ G j ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have w806241 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (hallAux j).2.2.2.2.2))
  have eReal_10 : R * h j ^ a ∈ T := by rw [← subfieldAux_128]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hgeom := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hAddEqPow_3]; linear_combination (-(R * W)) * hgeom
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul w806241 ?_) ?_
  ·
    have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        smDep p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hiN := mem_range.1 hi
      exact w667025 (w738152 (w063315 (u _ (hallAux j).2.1) i) (w063315 hxm _))
        (by omega)
    exact w667025 (w738152 (w738152 w465604 w939007) hsum) (by omega)
  ·
    rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) * ((N.choose m : ℕ) : MatCoeffCarrier K n ι)) =
      N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      w738152 (u _ (hallAux j).2.2.2.1) (u _ (hallAux j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul eReal_10 ?_
      exact w667025 (w738152 (w738152 (w738152 w939007
        (w063315 (u _ (hallAux j).2.2.1) _)) (w063315 (u _ (hallAux j).1) r)) (w063315 hwv _))
        (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
        (w j ^ G j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← w476156]
      refine Submodule.mul_mem_mul hPtSmBd ?_
      have intermediateFieldAdjoin_53 : t j * h j ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        w738152 (u _ (hallAux j).2.2.1) (u _ (hallAux j).1)
      exact w667025 (w738152 (w738152 (w738152 w465604 (w063315 intermediateFieldAdjoin_53 m))
        (w063315 (u _ (hallAux j).2.2.2.1) s)) (w063315 (u _ (hallAux j).2.2.2.2.1) _))
        (by omega)

end Arithmetic.V.v801307
end
end

/- P.M76262 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

def w347241 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : inrE fun _ : σ => n) : inrE fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem w082368 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (w347241 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : inrE fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : inrE fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem w705017 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ) (a : ProjH fun _ : σ => n) :
    idlEqP p ω (Finsupp.mapDomain (w347241 n e) a) = idlEqP p (ω ∘ e) a := by
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : inrE fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * natBd p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem w164061 {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (inrE fun _ : σ => n) R} {b : ProjH fun _ : ι => n}
    (hb : b ∈ (rename (w347241 n e) A).support) : ∃ a ∈ A.support, b = Finsupp.mapDomain (w347241 n e) a := by
  classical
  rw [support_rename_of_injective (w082368 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem w701161 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatCoeffCarrier K n σ}
    (hA : A ∈ smDep p _ K (ω ∘ e) γ) : rename (w347241 n e) A ∈ smDep p _ K ω γ := by
  refine depIffSupp.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w164061 he hb
  rw [w705017]
  exact depIffSupp.1 hA a ha

theorem w550806 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatCoeffCarrier K n σ}
    (hA : A ∈ smDep3 p _ K (ω ∘ e) γ) : rename (w347241 n e) A ∈ smDep3 p _ K ω γ := by
  refine depIffSupp3.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w164061 he hb
  rw [w705017]
  exact depIffSupp3.1 hA a ha

omit [Fact p.Prime] in
theorem w932967 {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (w347241 n e) ((aevalId p (fun _ : σ => n) R s).coeff j) = (aevalId p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem w619889 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((aevalId p (fun _ : σ => n) R s).coeff j) = (aevalId p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem w626043 (e : σ → ι) : pull p K n e = rename (w347241 n e) := by
  refine algHom_ext fun v => ?_
  have hvAux : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [aevalId, WittVector.coeff_mk, hvAux, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem mvPolyEq_32 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : Pt p ι S) (A : MatCoeffCarrier K n σ) :
    ev K _ x (rename (w347241 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem w084816 {κ : Type} (e : σ → ι) (r : Pt p κ (MatCoeffCarrier K n σ)) (F : MatCoeffCarrier K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i => WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def w593535 (e : σ → ι) : psIdl (MatCoeffCarrier K n σ) (fun _ : σ => n) →+* psIdl (MatCoeffCarrier K n ι) (fun _ : ι => n) :=
  (rename (R := MatCoeffCarrier K n ι) (w347241 n e)).toRingHom.comp (MvPolynomial.map (rename (R := K) (w347241 n e)).toRingHom)

theorem w440039 (e : σ → ι) (A : MatCoeffCarrier K n σ) :
    isRelBind p _ K (rename (w347241 n e) A) = w593535 K e (isRelBind p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (w593535 K e) (Pt.map (C : MatCoeffCarrier K n σ →+* psIdl (MatCoeffCarrier K n σ) (fun _ : σ => n))
      (aevalId p (fun _ : σ => n) K) s) = Pt.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) (fun _ : ι => n))
      (aevalId p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [Pt.map, WittVector.map_coeff, w593535, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, w932967]
  have h₂ : ∀ s : σ, WittVector.map (w593535 K e) (aevalId p (fun _ : σ => n) (MatCoeffCarrier K n σ) s) =
      aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, w593535, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [w619889, w932967]
  have key : (isRelBind p (fun _ : ι => n) K).toRingHom.comp (rename (w347241 n e)).toRingHom =
      (w593535 K e).comp (isRelBind p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [w593535, isRelBind, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, isRelBind, ev, aeval_X]
      rw [← WittVector.map_coeff (w593535 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem w635461 {e : σ → ι} (he : Function.Injective e) (I : ProjH fun _ : σ => n) (A : MatCoeffCarrier K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (w347241 n e) I) (pull p K n e A) := by
  rw [w626043]
  show rename (w347241 n e) ((isRelBind p _ K A).coeff I) = (isRelBind p _ K (rename (w347241 n e) A)).coeff _
  rw [w440039]
  simp only [w593535, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (w082368 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem w312490 [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h) := by
  rw [w626043]
  have key : (rename (w347241 n e)).comp (grpOver p (fun _ : σ => n) K) = (grpOver p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, grpOver, aeval_X, rename_X, map_pow, w932967]
  exact DFunLike.congr_fun key h

theorem w933498 {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : Pt p κ (MatCoeffCarrier K n σ))
    (r' : Pt p κ' (MatCoeffCarrier K n ι)) (k : ℕ) (heAux : Function.Injective e')
    (hr : ∀ i, Arithmetic.submoduleMatrix.Core.w647678 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (Arithmetic.sm15 p K n k r).map (pull p K n e).toLinearMap ≤ Arithmetic.sm15 p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (w347241 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact w550806 p K heAux 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact w701161 p K heAux 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [mvPolyEq_32, w084816]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end Arithmetic.submoduleMatrix.ConstSaturation

theorem Arithmetic.submoduleMatrix.ConstSaturation.w572395 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.submoduleMatrix.v542217.w455595 p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (w347241 n e) I, ?_, fun A => w635461 p K he I A⟩,
    fun S _ _ x A => by rw [w626043]; exact mvPolyEq_32 p K e x A, fun h => w312490 p K e h,
    fun e' r r' k heAux hr => w933498 p K e e' r r' k heAux hr⟩
  · rw [w626043]
    exact w701161 p K he τ γ hA
  · rw [w705017, Pi.one_comp]
end
end

/- P.M23685 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open AbcStatement NumberField Height MvPolynomial Module

namespace w003633

variable {F : Type} [Field F] [NumberField F]

private lemma w556068 (n : ℕ) :
    logHeight₁ (n : F) ≤ n * (finrank ℚ F * Real.log 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h := logHeight₁_add_le (n : F) 1
    rw [logHeight₁_one, totalWeight_eq_finrank] at h
    have h2 : (0 : ℝ) ≤ finrank ℚ F * Real.log 2 := by positivity
    nlinarith

private lemma w160270 (m : ℤ) :
    logHeight₁ (m : F) ≤ m.natAbs * (finrank ℚ F * Real.log 2) := by
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.natAbs_natCast, Int.cast_natCast]
    exact w556068 _
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, logHeight₁_neg]
    exact w556068 _

private lemma w797177 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m hm => ?_
  exact Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private lemma w240756 {ι : Type} [Fintype ι] (w : ι → F) {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : BddDegA g P) :
    logHeight₁ (aeval w P) ≤ finrank ℚ F * 2 ^ (g + 1) + 2 ^ g * g * ∑ l, logHeight₁ (w l) := by
  have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
  have diffExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ ∑ l, logHeight₁ (w l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hcard : (P.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast w797177 hP
  rw [aeval_def, eval₂_eq']
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank]
  have htermA : ∀ m ∈ P.support, logHeight₁ ((algebraMap ℤ F) (P.coeff m) * ∏ l, w l ^ m l) ≤
      (P.coeff m).natAbs * (finrank ℚ F * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
    intro m hm
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [eq_intCast]
    refine add_le_add (w160270 _) ?_
    refine (logHeight₁_prod_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [logHeight₁_pow]
    have hml : m l ≤ g := by
      have h1 : m l ≤ m.degree := Finsupp.le_degree l m
      have h2 : m.degree ≤ P.totalDegree := le_totalDegree hm
      exact h1.trans (h2.trans hP.1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hml) (zero_le_logHeight₁ _)
  have hsum := Finset.sum_le_sum htermA
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcoefA : (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hP.2
  have w846386 : Real.log (P.support.card : ℝ) ≤ 2 ^ g := by
    rcases Nat.eq_zero_or_pos P.support.card with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; positivity
    · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast h)).trans (by linarith)
  have e1 : (finrank ℚ F : ℝ) * Real.log (P.support.card) ≤ finrank ℚ F * 2 ^ g :=
    mul_le_mul_of_nonneg_left w846386 hd
  have e2 : (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) * (finrank ℚ F * Real.log 2) ≤ 2 ^ g * finrank ℚ F := by
    have : finrank ℚ F * Real.log 2 ≤ finrank ℚ F := by nlinarith
    calc _ ≤ 2 ^ g * (finrank ℚ F * Real.log 2) := mul_le_mul_of_nonneg_right hcoefA (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have e3A : (P.support.card : ℝ) * (g * ∑ l, logHeight₁ (w l)) ≤ 2 ^ g * g * ∑ l, logHeight₁ (w l) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have e4 : (finrank ℚ F : ℝ) * 2 ^ (g + 1) = finrank ℚ F * 2 ^ g + 2 ^ g * finrank ℚ F := by ring
  linarith

private lemma w155481 {ι : Type} [Fintype ι] (w : ι → F) (x : F) {g : ℕ} (hq : w913216 g w x) :
    ht x ≤ (2 ^ (g + 1) * ((g : ℝ) + 2)) * (1 + ∑ l, ht (w l)) := by
  obtain ⟨a, b, ha, hb, hb0Aux, hx⟩ := hq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hx' : x = aeval w a * (aeval w b)⁻¹ := by
    rw [← hx, mul_comm (aeval w b) x, mul_assoc, mul_inv_cancel₀ hb0Aux, mul_one]
  have hmul := logHeight₁_mul_le (aeval w a) (aeval w b)⁻¹
  rw [logHeight₁_inv, ← hx'] at hmul
  have hA := w240756 w ha
  have hB := w240756 w hb
  have hL : 0 ≤ ∑ l, logHeight₁ (w l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hp : (0 : ℝ) ≤ 2 ^ g := by positivity
  have key : logHeight₁ x ≤ (2 ^ (g + 1) * ((g : ℝ) + 2)) * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have e1 : (2 : ℝ) ^ (g + 1) = 2 * 2 ^ g := by ring
    rw [e1] at hA hB ⊢
    have e2 : 0 ≤ 2 ^ g * (finrank ℚ F : ℝ) := by positivity
    have e3A : 0 ≤ 2 ^ g * (∑ l, logHeight₁ (w l)) := by positivity
    have e4 : 0 ≤ 2 ^ g * (g : ℝ) * (finrank ℚ F : ℝ) := by positivity
    nlinarith
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd]
  have e5 : 2 ^ (g + 1) * ((g : ℝ) + 2) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F =
      2 ^ (g + 1) * ((g : ℝ) + 2) * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    field_simp
  rw [e5]
  exact key

private lemma w016201 {G : ℕ → ℕ} (hG : ValH G) (k y : ℕ) : y ≤ G^[k] y := by
  induction k generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih (G y))
    exact (Nat.le_add_right y 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 y))

private lemma w230112 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 2 ^ (g + 1) * (g + 2) ≤ G' g := by
  have h1 : 2 ^ (g + 1) * (g + 2) ≤ (g + 2) ^ (g + 2) := by
    rw [pow_succ (g + 2) (g + 1)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have h2 : G g ≤ G^[99] g := by
    rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
    exact w016201 hL.1 98 (G g)
  exact h1.trans ((hL.1.2 g).trans (h2.trans (hL.2 g)))

end w003633

open w003633 in
theorem w140429 : w003633 := by
  intro G G' hL g F ι _ _ _ w x hq
  have hS : 0 ≤ 1 + ∑ l, ht (w l) := by
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) =>
      div_nonneg (zero_le_logHeight₁ (w l)) (Nat.cast_nonneg (finrank ℚ F))
    unfold ht; linarith
  refine (w155481 w x hq).trans (mul_le_mul_of_nonneg_right ?_ hS)
  exact_mod_cast w230112 hL g

end Arithmetic.V.w618655
end
end

/- P.M07426 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial Module

namespace w826350

theorem w936188 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (x : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

theorem w795965 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation ℚ K K) (i : ν) : ∑ l, D (x l) * aeval x (pderiv l (ρ i)) = 0 := by
  have h := w936188 D x (ρ i)
  rw [hρ i, map_zero] at h
  simpa only [mul_comm] using h.symm

theorem w782416 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (hdetAux : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) (D : Derivation ℚ K K)
    (hD : ∀ t, D (x (.inl t)) = 0) (j : ν) : D (x (.inr j)) = 0 := by
  have hvAux : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (fun j => D (x (.inr j))) = 0 := by
    funext i
    have h := w795965 hρ D i
    rw [Fintype.sum_sum_type] at h
    simp only [hD, zero_mul, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetAux hvAux) j

theorem w896019 {K ι : Type} [Field K] [CharZero K] {v : ι → K}
    (hvAux : IsTranscendenceBasis ℚ v) : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hvAux

theorem w714854 (w241891 : w866641) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hgen : gen x = ⊤)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hdetAux : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    refine IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin ℚ (Set.range x))
  obtain ⟨u, hsuAux, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range (x ∘ .inl))
    (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Fintype u := ((Set.finite_range x).subset hut).fintype
  let e := (Fintype.equivFin u).symm
  obtain ⟨D, -, w432260⟩ := w241891 K ⊥ _ _ (w896019 (hu.comp_equiv e))
  have hus : u ⊆ Set.range (x ∘ .inl) := by
    intro z hz
    by_contra hzs
    set i := e.symm ⟨z, hz⟩
    have h0 : ∀ t, D i (x (.inl t)) = 0 := by
      intro t
      have hm : x (.inl t) ∈ u := hsuAux ⟨t, rfl⟩
      have h := w432260 i (e.symm ⟨_, hm⟩)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      rw [h, ite_eq_right_iff]
      intro hij
      exact (hzs ⟨t, by simpa [i] using congrArg Subtype.val (e.symm.injective hij).symm⟩).elim
    obtain ⟨l, rfl⟩ := hut hz
    have hl : D i (x l) = 0 := by
      cases l with
      | inl t => exact h0 t
      | inr j => exact w782416 hρ hdetAux (D i) h0 j
    have h1 := w432260 i i
    simp only [Function.comp_apply, i, Equiv.apply_symm_apply, ite_true] at h1
    exact zero_ne_one (hl.symm.trans h1)
  have hb := hu.isAlgebraic
  rw [Subtype.range_coe, Set.Subset.antisymm hus hsuAux] at hb
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, hb⟩

end w826350

open w826350 in
theorem w595493 : w826350 := by
  intro w241891 w251088 σ ν K _ _ _ _ _ _ ρ x hgen hρ hdetAux hind
  have htbAux := w896019 (w714854 w241891 hgen hρ hdetAux hind)
  let e := (Fintype.equivFin σ).symm
  obtain ⟨D, -, w432260⟩ := w241891 K ⊥ _ _ (htbAux.comp_equiv e)
  let φ : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun d t => d (x (.inl t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun d hd => w251088 K ⊥ K _ _ htbAux d ?_ fun t => congrFun hd t
    intro z hz
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact d.map_algebraMap q
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨∑ t, f t • D (e.symm t), funext fun s => ?_⟩
    have h := fun t => w432260 (e.symm t) (e.symm s)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, e.symm.injective.eq_iff] at h
    simp [φ, h]
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  have hb : ∀ s, φ (b s) = Pi.single s 1 := fun s => by
    simp only [b, Basis.coe_ofEquivFun]
    exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).apply_symm_apply _
  refine ⟨b, hρ, hdetAux, fun s t => ?_, fun s i => w795965 hρ (b s) i⟩
  have h := congrFun (hb s) t
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
  simpa only [eq_comm] using h

end Arithmetic.V.w618655.Field
end
end

/- P.M84488 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open AbcStatement NumberField Height MvPolynomial Module

namespace w907043

theorem w424165 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem w933051 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 3 * b ≤ G b := by
  have h1 : 3 * b ≤ (b + 2) ^ 2 := by nlinarith
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 b))

theorem w659456 {G G' : ℕ → ℕ} (hL : Lift G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) : G^[n] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (w424165 hL.1) hn b).trans (hL.2 b)

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hdegAux, hsum⟩, htRank⟩ := hx
  exact ⟨H, hH, ⟨hdegAux.trans hg, hsum.trans (Nat.pow_le_pow_right (by omega) hg)⟩, htRank⟩

theorem w002415 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp [MvPolynomial.support_one, Nat.one_le_two_pow]

theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : ι → A)
    (p : MvPolynomial ι ℤ) : φ (aeval v p) = aeval (fun l => φ (v l)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem w557432 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic.V.PtA.val, hx]

theorem algMap2 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [w557432 z hx, w557432 z hx', w557432 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

theorem w921950 {ι K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {w : ι → K} (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  let v : ι → z.A := fun l => ⟨w l, hw l⟩
  have he : aeval w p = z.A.subtype (aeval v p) := by
    rw [mvP7]
    rfl
  refine ⟨he ▸ (aeval v p).2, ?_⟩
  have hvAux : (fun l => z.val (w l)) = fun l => z.φ (v l) := funext fun l => w557432 z (hw l)
  rw [hvAux, ← mvP7, w557432 z (he ▸ (aeval v p).2)]
  congr 1
  exact Subtype.ext he

end w907043

open w907043 in
theorem w144316 : w907043 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw w430589 hgen
  obtain ⟨w520223, w788139, hwa⟩ := hw
  have hq : ∀ f ∈ S, w913216 (G g) w f := fun f hf =>
    hS.2.2.2.2.1 E g ι w f ⟨w520223, w788139, hwa⟩ (w430589.2 f hf) (hgen f hf)
  choose! num den hnd using hq
  have w839725 : g ≤ G g := w424165 hL.1 g
  have hG1Aux : G g ≤ G' g := w659456 hL (n := 1) (by omega) g
  have hG2Aux : G (G g) ≤ G' g := w659456 hL (n := 2) (by omega) g
  refine ⟨S ∪ Finset.univ.image w ∪ S.image fun f => (aeval w (den f))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have h1 := Finset.card_union_le (S ∪ Finset.univ.image w) (S.image fun f => (aeval w (den f))⁻¹)
    have h2 := Finset.card_union_le S (Finset.univ.image w)
    have h3 : (Finset.univ.image w).card ≤ g := Finset.card_image_le.trans (by simpa using w788139)
    have h4 : (S.image fun f => (aeval w (den f))⁻¹).card ≤ g := Finset.card_image_le.trans w430589.1
    have h5 := w933051 hL.1 g
    have h6Aux := w430589.1
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨f, hf, rfl⟩
    · exact w968506 (w839725.trans hG1Aux) (w430589.2 x hx)
    · exact w968506 (w839725.trans hG1Aux) (hwa l)
    · obtain ⟨-, hb, hNeA, -⟩ := hnd f hf
      refine w968506 hG2Aux ((hS.2.1 E (G g) ι).1 w _ (fun l => w968506 w839725 (hwa l)) ?_)
      exact ⟨1, den f, w002415 _, hb, hNeA, by rw [map_one, mul_inv_cancel₀ hNeA]⟩
  · intro F _ _ z hz f hf
    have w056385 : ∀ l, w l ∈ z.A := fun l => hz _ (by simp)
    have hfA : f ∈ z.A := hz _ (by simp [hf])
    have w050955 : (aeval w (den f))⁻¹ ∈ z.A := hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
    obtain ⟨ha, hb, hNeA, heq⟩ := hnd f hf
    obtain ⟨w203463, hbv⟩ := w921950 z w056385 (den f)
    obtain ⟨-, hav⟩ := w921950 z w056385 (num f)
    have honeA : z.val (aeval w (den f)) * z.val (aeval w (den f))⁻¹ = 1 := by
      rw [← algMap2 z w203463 w050955, mul_inv_cancel₀ hNeA, w557432 z z.A.one_mem]
      exact map_one z.φ
    have hne' : aeval (fun l => z.val (w l)) (den f) ≠ 0 := hbv ▸ left_ne_zero_of_mul_eq_one honeA
    have heq' : aeval (fun l => z.val (w l)) (den f) * z.val f = aeval (fun l => z.val (w l)) (num f) := by
      rw [← hbv, ← hav, ← algMap2 z w203463 hfA, heq]
    have hRkE := hQ (G g) F ι (fun l => z.val (w l)) (z.val f) ⟨num f, den f, ha, hb, hne', heq'⟩
    have hsum : 0 ≤ 1 + ∑ l, ht (z.val (w l)) := add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => valNonneg2 _)
    exact hRkE.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG2Aux) hsum)

end Arithmetic.V.w618655.Field
end
end

/- P.M67125 -/
section
noncomputable section
namespace Arithmetic.V.w972680
open MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)

variable {A R : Type} [CommRing A] [CommRing R]

private theorem w377777Aux67125 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    g (w021680 c x f) = w021680 (g ∘ c) (g ∘ x) f := by
  unfold w021680
  rw [MvPolynomial.map_eval₂Hom, show g.comp (Int.castRingHom A) = Int.castRingHom R from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom R) y f) (funext fun i => by cases i <;> rfl)

private theorem w417466Aux67125 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (Θ : A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : g (w930919 c x Θ a) = w930919 (g ∘ c) (g ∘ x) (g Θ) a := by
  unfold w930919
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (w377777Aux67125 g c x)

private theorem w914350 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (g : A → R) (v : Φ → A) (β : B) :
    𝓜.arg (g ∘ v) β = g ∘ 𝓜.arg v β := by
  funext o
  cases o <;> rfl

private theorem w850464 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (e : Φ) (g : A →+* R) {c : γ → A}
    {T : Fin s → A} {Θ : A} {v : Φ → A} (h : v359278 𝓜 e c T Θ v) :
    v359278 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun f => ?_, fun i => ?_, ?_, fun β hβ => ?_⟩
  · simpa [w417466Aux67125] using congrArg g h₁
  · simpa using congrArg g (h₂ f)
  · simpa using congrArg g (h₃ i)
  · simpa using congrArg g h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [w914350, w377777Aux67125] using congrArg g k₁
    · simpa [w914350, w377777Aux67125] using congrArg g k₂
    · simpa [w914350, w377777Aux67125] using congrArg g k₃
    · simpa using congrArg g k₄

private theorem w688622 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (e : Φ) (g : A →+* R)
    (hg : Function.Injective g) {c : γ → A} {T : Fin s → A} {Θ : A} {v : Φ → A}
    (h : v359278 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v)) : v359278 𝓜 e c T Θ v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hg ?_, fun f => hg ?_, fun i => hg ?_, hg ?_, fun β hβ => ?_⟩
  · simpa [w417466Aux67125] using h₁
  · simpa using h₂ f
  · simpa using h₃ i
  · simpa [map_prod] using h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨hg ?_, hg ?_, hg ?_, hg ?_⟩
    · simpa [w914350, w377777Aux67125] using k₁
    · simpa [w914350, w377777Aux67125] using k₂
    · simpa [w914350, w377777Aux67125] using k₃
    · simpa using k₄

theorem w148485 : w427214 := by
  intro K S γ Φ B _ _ s 𝓜 e c T ϑ v c' T' Θ v' hsatAux hidAux
  let φ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* K := (aeval (w159130 c T ϑ v)).toRingHom
  let ψ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* S := (aeval (w159130 c' T' Θ v')).toRingHom
  let φ' := RingHom.kerLift φ
  let ψ' := Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp => hsatAux p hp
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  let ctbleAlgNums : γ → _ := fun g => q (X (.inl (.inl g)))
  let w794137 : Fin s → _ := fun i => q (X (.inl (.inr i)))
  let w449281 := q (X (.inr none))
  let w082472 : Φ → _ := fun f => q (X (.inr (some f)))
  have w125346 : ∀ p, φ' (q p) = φ p := fun p => RingHom.kerLift_mk φ p
  have w216979 : ∀ p, ψ' (q p) = ψ p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hQ : v359278 𝓜 e ctbleAlgNums w794137 w449281 w082472 := by
    refine w688622 𝓜 e φ' (RingHom.kerLift_injective φ) ?_
    have hc : φ' ∘ ctbleAlgNums = c := funext fun g => by
      show φ' (q (X (.inl (.inl g)))) = c g
      rw [w125346]
      exact aeval_X _ _
    have hT : φ' ∘ w794137 = T := funext fun i => by
      show φ' (q (X (.inl (.inr i)))) = T i
      rw [w125346]
      exact aeval_X _ _
    have hΘ : φ' w449281 = ϑ := by
      show φ' (q (X (.inr none))) = ϑ
      rw [w125346]
      exact aeval_X _ _
    have hvAux : φ' ∘ w082472 = v := funext fun f => by
      show φ' (q (X (.inr (some f)))) = v f
      rw [w125346]
      exact aeval_X _ _
    rw [hc, hT, hΘ, hvAux]
    exact hidAux
  have hc : ψ' ∘ ctbleAlgNums = c' := funext fun g => by
    show ψ' (q (X (.inl (.inl g)))) = c' g
    rw [w216979]
    exact aeval_X _ _
  have hT : ψ' ∘ w794137 = T' := funext fun i => by
    show ψ' (q (X (.inl (.inr i)))) = T' i
    rw [w216979]
    exact aeval_X _ _
  have hΘ : ψ' w449281 = Θ := by
    show ψ' (q (X (.inr none))) = Θ
    rw [w216979]
    exact aeval_X _ _
  have hvAux : ψ' ∘ w082472 = v' := funext fun f => by
    show ψ' (q (X (.inr (some f)))) = v' f
    rw [w216979]
    exact aeval_X _ _
  have := w850464 𝓜 e ψ' hQ
  rwa [hc, hT, hΘ, hvAux] at this

end Arithmetic.V.w972680
end
end

/- P.M66212 -/
section
noncomputable section
namespace Arithmetic.V.w972680

open Matrix

def w020237 {K : Type} {s : ℕ} (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s)) (k : ℕ) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

theorem w202053 {K : Type} [Field K] {s : ℕ} (A M : Matrix (Fin s) (Fin s) K)
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) : ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra hNeA
  have h : ∀ j, (A.updateCol k fun a => M a j).det = 0 := fun j => by
    by_contra hj
    exact hNeA ⟨j, hj⟩
  have mulLeAdd : ∀ j, (A.adjugate * M) k j = 0 := by
    intro j
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hzeroA := det_eq_zero_of_row_eq_zero k mulLeAdd
  rw [det_mul, det_adjugate] at hzeroA
  exact mul_ne_zero (pow_ne_zero _ hA) hM hzeroA

theorem w848802 {K : Type} [CommRing K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (k i : Fin s)
    (hik : i ≠ k) (v : Fin s → K) (hvAux : ∀ a, A a i = v a) : (A.updateCol k v).det = 0 :=
  det_zero_of_column_eq hik fun a => by rw [updateCol_ne hik, updateCol_self, hvAux]

theorem w160958 {K : Type} [Field K] {s : ℕ} (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (w020237 M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    have hN' : w020237 M N 1 0 = N := by
      ext a i
      simp [w020237]
    rw [hN']
    exact hN
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (Nat.le_of_succ_le hk)
    let kkA : Fin s := ⟨k, Nat.lt_of_succ_le hk⟩
    have hkkImpl : (kkA : ℕ) = k := rfl
    obtain ⟨j, hj⟩ := w202053 (w020237 M N π k) M (hπ k le_rfl) hM kkA
    obtain ⟨m, hm⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have hmkImpl : k ≤ (m : ℕ) := by
      by_contra hle
      have hlt : (m : ℕ) < k := by omega
      apply hj
      refine w848802 _ kkA m (fun h => ?_) _ fun a => ?_
      · have := congrArg Fin.val h
        omega
      · simp [w020237, hlt, hm]
    have hValIff : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap kkA m) i = π i := by
      intro i hi
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        have := congrArg Fin.val h
        omega
      · intro h
        have := congrArg Fin.val h
        omega
    refine ⟨π * Equiv.swap kkA m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · have heq : w020237 M N (π * Equiv.swap kkA m) k' = w020237 M N π k' := by
        ext a i
        simp only [w020237, of_apply]
        split_ifs with h
        · rw [hValIff i (by omega)]
        · rfl
      rw [heq]
      exact hπ k' (by omega)
    · have heq : w020237 M N (π * Equiv.swap kkA m) (k + 1) =
          (w020237 M N π k).updateCol kkA fun a => M a j := by
        ext a i
        by_cases hi : i = kkA
        · subst hi
          simp [w020237, hkkImpl, hm]
        · rw [updateCol_ne hi]
          simp only [w020237, of_apply]
          have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, show (i : ℕ) < k + 1 by omega, hValIff i hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      rw [heq]
      exact hj

theorem w383526 : w573061 := by
  intro K _ s M N hM hN
  obtain ⟨π, hπ⟩ := w160958 M N hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  change (w020237 M N π k).det ≠ 0
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · have heq : w020237 M N π k = w020237 M N π s := by
      ext a i
      simp [w020237, lt_trans i.isLt hk]
    rw [heq]
    exact hπ s le_rfl

end Arithmetic.V.w972680
end
end

/- P.M06292 -/
section
noncomputable section
namespace Arithmetic.V.w972680
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def w705601 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, w021680 c x dl * v f = w930919 c x Θ (el f)) →
      w021680 c x dl ^ N * aeval (w159130 c x Θ v) g = w930919 c x Θ a

theorem w439840 (n : ℤ) : w705601 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [w930919, Polynomial.eval₂_C]; simp [w021680]⟩

theorem w746926 (n : (γ ⊕ ι) ⊕ Option Φ) : w705601 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [w159130, w930919, w021680]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [w159130, w930919]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hvAux => by simpa [w159130] using hvAux f⟩

theorem w759813 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : w705601 dl el g) (hh : w705601 dl el h) :
    w705601 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hvAux => ?_⟩
  have h1 := ha S c x Θ v hvAux
  have h2 := hb S c x Θ v hvAux
  simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem w228091 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : w705601 dl el g) (hh : w705601 dl el h) :
    w705601 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hvAux => ?_⟩
  have h1 := ha S c x Θ v hvAux
  have h2 := hb S c x Θ v hvAux
  simp only [w930919, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem w010183 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : w705601 dl el g :=
  MvPolynomial.induction_on g (w439840 dl el) (fun _ _ => w759813 dl el)
    (fun _ n hp => w228091 dl el hp (w746926 dl el n))

theorem w129216 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : w930919 c x Θ W = 0) :
    w930919 c x Θ (Polynomial.modByMonic a W) = w930919 c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem w163438 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, w021680 c x (r.coeff k) = 0) : w930919 c x Θ r = 0 := by
  have hmapAux : r.map (w021680 c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [w930919, ← Polynomial.eval_map, hmapAux, Polynomial.eval_zero]

theorem w723419 : w123252 := by
  unfold w123252 w094771
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hminAux hValuePos_4 hvAux hrel hunit hΘ hv' g hg
  rw [v064536, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := w010183 dl el g
  have hK := ha K c x ϑ v hvAux
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : w930919 c x ϑ (Polynomial.modByMonic a W) = 0 := (w129216 c x ϑ a W hValuePos_4).trans hK.symm
  have hcoefA := hminAux (Polynomial.modByMonic a W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : w930919 c' x' Θ (Polynomial.modByMonic a W) = 0 := w163438 c' x' Θ _ fun k => hrel _ (hcoefA k)
  rw [w129216 c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end Arithmetic.V.w972680
end
end

/- P.M30394 -/
section
noncomputable section
namespace Arithmetic.V.w972680
open MvPolynomial

theorem w252738 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def w029517 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem w242304 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x f = (w029517 γ ι f).eval₂ (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : w021680 c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (w029517 γ ι).toRingHom := by
    apply w252738
    intro i
    cases i <;> simp [w021680, w029517]
  exact RingHom.congr_fun h f

theorem w864393 : w556898 := by
  unfold w556898
  intro K _ _ κ γ ι c x hc hx S _ c' x' hsatAux f hf
  set F := w029517 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply w252738
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← w242304]
    exact hf
  have hmapAux : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) hmapAux
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [w242304, eval₂_eq_eval_map, ← hF]
  have hzeroA : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using hsatAux _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [hzeroA, map_zero]

end Arithmetic.V.w972680
end
end

/- P.M66370 -/
section
noncomputable section
namespace Arithmetic.V.v801307
open NumberField Module AbcStatement
open Arithmetic.modularCard (varLocalHeight logDiscr)

section Laws
variable {F : Type} [Field F] [NumberField F]

private lemma w137327 (bGt : w291650) (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1

private lemma w608365 (bGt : w291650) (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 :=
  ((bGt F).2 x y).2.1

private lemma w500956 (bGt : w291650) (x : 𝓞 F) (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.1 hx

private lemma w763320 (bGt : w291650) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL

private lemma arithmeticEqLog (bGt : w291650) (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n

private lemma w214858 (bGt : w291650) : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [intHt]

private lemma w690860 (bGt : w291650) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    varLocalHeight (k : 𝓞 F) ≤ (⌈intHt k⌉₊ : ℝ) * L := by
  rw [arithmeticEqLog bGt]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma w121775 (bGt : w291650) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : varLocalHeight A ≤ N₁ * L)
    (h₂ : varLocalHeight B ≤ N₂ * L) (hL : 1 ≤ L) : varLocalHeight (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (w608365 bGt A B).trans ?_
  have w610809 : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w312446 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (varLocalHeight A) (varLocalHeight B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith

private lemma w073378 (bGt : w291650) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : varLocalHeight A ≤ N * L) (h₂ : varLocalHeight B ≤ L) :
    varLocalHeight (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (w137327 bGt A B).trans ?_
  push_cast
  linarith

end Laws

section Substitution
variable {γ α R : Type} [CommRing R]

private lemma w540975 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold Arithmetic.V.v801307.specialize
  simp

private lemma w790639 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold Arithmetic.V.v801307.specialize
  simp

private lemma w005718 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold Arithmetic.V.v801307.specialize
  simp

private lemma w199405 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold Arithmetic.V.v801307.specialize
  simp

private lemma w208885 (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp

private lemma w435152 (c : γ → R) (x : α → R) (k : ℤ) :
    w021680 c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [Arithmetic.V.w021680]

private lemma w351897 (c : γ → R) (x : α → R) (g : γ) :
    w021680 c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [Arithmetic.V.w021680]

private lemma w979899 (c : γ → R) (x : α → R) (l : α) :
    w021680 c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [Arithmetic.V.w021680]

end Substitution

theorem w875375 (bGt : w291650) : w798085 := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈intHt k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [w540975, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [w540975, MvPolynomial.coeff_C]
        split_ifs
        · exact w690860 bGt k hL
        · rw [w214858 bGt]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [w435152]
        exact w690860 bGt k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [w790639]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [w790639, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact w121775 bGt ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact w121775 bGt ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [w005718]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [w005718, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact w073378 bGt ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, w351897]
          exact w073378 bGt ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [w199405]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (w208885 l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [w199405, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [w214858 bGt]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, w979899]
          exact w073378 bGt ((hs F c L hL hc).2 x hx) (hx l)

theorem w392772 (bGt : w291650) (w226454 : w802908) : w041269 := by
  intro F _ _ I hI t ht
  classical
  have hd0Aux : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have inlInr : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hNpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero inlInr
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have w811978 : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 hd0Aux.le)
  have w035229 : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have hXPos : (0 : ℝ) < X := by linarith
  have hXLeMax : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have w375126 : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) w035229
    rwa [Real.log_exp] at this
  have w665745 : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log hXPos hXLeMax
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have hprodA : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have e3A : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => e3A w), Finset.sum_sub_distrib, ← Finset.sum_mul, w098827, w811978, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log hNpos]
  obtain ⟨u, hIntegerEq_2, hu0, hubAux⟩ :=
    w226454 F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) hprodA.ge
  have hKMem3 : (u : F) ≠ 0 := by exact_mod_cast hu0
  have w075072 : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr hKMem3
  have hupAux : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ logDiscr F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (w075072 w) (hubAux w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← w500956 bGt u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 hIntegerEq_2)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hNeA : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hNeA) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold intHt
    exact Real.log_le_log hNpos (hle.trans (le_max_right _ _))
  have w822548 : X ≠ 0 := by exact_mod_cast hXPos.ne'
  have hClBallMem : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact w822548 (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have w595197 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul hXPos.ne' (w075072 w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have hA0Aux : 0 ≤ logDiscr F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have w703266 : ∀ w, e w ≤ logDiscr F + Real.log 2 := by
    intro w
    rw [he, w595197]
    linarith [hupAux w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, w595197]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      w098827]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left w375126 hd0Aux.le
      rwa [w811978] at this
    rw [hD] at h1
    linarith
  have hlowAux : ∀ w, -((finrank ℚ F : ℝ) * (logDiscr F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (logDiscr F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w703266 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) hA0Aux)
    rw [← Finset.sum_mul, w098827] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (logDiscr F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases w865760 : 0 ≤ e w
    · linarith [mul_nonneg hd0Aux.le hA0Aux]
    · have w042932 := not_le.mp w865760
      nlinarith
  have hLog3 : Real.log 2 ≤ logDiscr F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ hIntegerEq_2, mul_ne_zero hClBallMem hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := hlowAux w
    nlinarith
  · have := w703266 w
    nlinarith

theorem w053685 (bGt : w291650) : w452771 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy diffExp hw using fun i => w074125 (x i)
  choose y₀ hy₀ using hy
  have hRkE : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => hRkE j) (Finset.mem_univ i)
  have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hNpos : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have w587115 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => diffExp i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, hNpos, w587115,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two hd0Aux) (Finset.sum_nonneg fun j _ => hRkE j)
  rw [w763320 bGt _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have w425738 : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast hNpos
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr w587115
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) hd0Aux)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul w425738 hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf

theorem w162168 : w145351 := fun bGt => ⟨w392772 bGt, w875375 bGt, w053685 bGt⟩

end Arithmetic.V.v801307
end
end

/- P.M64442 -/
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height

private lemma w433212 {t : ℝ} (ht : 0 ≤ t) : Real.log t ≤ Real.log (max t 1) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (le_max_right _ _)
  · exact Real.log_le_log h (le_max_left _ _)

private lemma w497234 {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.mulSupport fun w : FinitePlace F => max (w x) 1).Finite := by
  by_cases hx : x = 0
  · refine Set.finite_empty.subset ?_
    intro w hw
    simp [hx] at hw
  · refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h, max_self]

private lemma w509563 {α : Type} {f g : α → ℝ} (hg : (Function.support g).Finite) (h0 : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x ≤ g x) : ∑ᶠ x, f x ≤ ∑ᶠ x, g x := by
  by_cases hf : (Function.support f).Finite
  · exact finsum_le_finsum hf hg h
  · rw [finsum_of_infinite_support hf]
    exact finsum_nonneg h0

set_option maxHeartbeats 350000 in
theorem w729029 : w472291 := by
  intro F B τ _ _ _ j u a b
  classical
  set S : Finset (FinitePlace F) := Finset.univ.biUnion fun β => (w497234 (j β)).toFinset with hS
  have hsupp : ∀ β, (Function.mulSupport fun w : FinitePlace F => max (w (j β)) 1) ⊆ S := by
    intro β w hw
    rw [hS, Finset.coe_biUnion]
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.Finite.coe_toFinset]
    exact ⟨β, hw⟩
  have hpos : ∀ t : ℝ, 0 ≤ Real.log (max t 1) := fun t => Real.log_nonneg (le_max_right _ _)
  have hRkE : ∀ β, logHeight₁ (j β) = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max (v (j β)) 1) +
      ∑ w ∈ S, Real.log (max (w (j β)) 1) := by
    intro β
    have h1 : logHeight₁ (j β) = Real.log (mulHeight₁ (j β)) := rfl
    rw [h1, NumberField.mulHeight₁_eq, finprod_eq_prod_of_mulSupport_subset _ (hsupp β),
      Real.log_mul (Finset.prod_pos fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _).ne'
        (Finset.prod_pos fun w _ => zero_lt_one.trans_le (le_max_right _ _)).ne',
      Real.log_prod (fun v _ => (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _).ne'),
      Real.log_prod (fun w _ => (zero_lt_one.trans_le (le_max_right _ _)).ne')]
    simp only [Real.log_pow]
  simp only [hRkE, Finset.sum_add_distrib]
  unfold w449595
  apply add_le_add
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (w433212 (v.1.nonneg _)).trans
      (Finset.single_le_sum (fun β _ => hpos (v (j β))) (Finset.mem_univ (a v)))
  · rw [Finset.sum_comm]
    have hsub : (Function.support fun w : FinitePlace F => ∑ β, Real.log (max (w (j β)) 1)) ⊆ S := by
      intro w hw
      by_contra w945463
      apply hw
      refine Finset.sum_eq_zero fun β _ => ?_
      have honeA : max (w (j β)) 1 = 1 := by
        by_contra hNeA
        exact w945463 (hsupp β hNeA)
      rw [honeA, Real.log_one]
    rw [← finsum_eq_sum_of_support_subset (fun w : FinitePlace F => ∑ β, Real.log (max (w (j β)) 1)) hsub]
    refine w509563 (S.finite_toSet.subset hsub) (fun w => Finset.sum_nonneg fun β _ => hpos (w (j β))) ?_
    intro w
    refine (sub_le_self _ ?_).trans ((w433212 (w.1.nonneg _)).trans
      (Finset.single_le_sum (fun β _ => hpos (w (j β))) (Finset.mem_univ (b w))))
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

end Arithmetic.V.CharZeroH
end
end

/- P.M59062 -/
section

end

/- P.M84519 -/
section

end

/- P.M94781 -/
section

end

/- P.M49770 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.V.v801307.w468141
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.w249689

section grpPrimes2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def w299630 (m : ℕ) (l : ι) : inrE fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem w068503 (m : ℕ) (l : ι) :
    (aevalId p (fun _ : ι => m + 1) K l).coeff 0 = X (w299630 m l) := by
  simp only [aevalId, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem w075015 (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (w299630 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, w068503, Nat.add_sub_cancel]

theorem w296909 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natBd p (w299630 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natBd, w299630, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem w125452 (m : ℕ) {κ : Type} (r : Pt p κ (psIdl K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ sm15 p K (m + 1) k r := by
  have hd : idlEqP p (1 : κ → ℝ)
      (Finsupp.single (w299630 m i) (p ^ m)) = 1 := by
    rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
    exact w296909 m 1 i
  have hs : ∀ a ∈ (X (w299630 m i) ^ p ^ m :
      psIdl K fun _ : κ => m + 1).support, a = Finsupp.single (w299630 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (w299630 m i) ^ p ^ m, Submodule.mem_inf.2 ⟨depIffSupp3.2 fun a ha => ?_, depIffSupp.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (w299630 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

set_option maxHeartbeats 1800000 in
theorem w094907 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ smDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine depIffSupp.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWt.bMonomial
    (φ := grpOver p (fun _ : ι => m + 1) K) (Q := F)
    (f := fun l => w299630 m l) (e := fun _ => p ^ m)
    (fun l => w075015 m l) hb
  have hw : idlEqP p τ (FinsuppWt.up (fun l => w299630 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    FinsuppWt.finsupp9 (f := fun l => w299630 m l) (e := fun _ => p ^ m)
      (w := τ) (w' := fun v => τ v.1.1 * natBd p v) (fun l => w296909 (p := p) m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end grpPrimes2

section frobenius
variable {p : ℕ} [Fact p.Prime]

def w280455 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem w567809 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    w280455 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem w244309 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    w280455 (psIdl K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => m + 1) K (y l)) P) =
      grpOver p (fun _ : ι => m + 1) K (rename y (map (w280455 K m) P)) := by
  have h : (w280455 (psIdl K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aevalId p (fun _ : ι => m + 1) K (y l)) =
      (grpOver p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (w280455 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, w567809, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, grpOver, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', w567809, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, grpOver, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem w372345 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    w445050 p K (m + 1) (β := β) den = grpOver p _ K (rename Sum.inl (map (w280455 K m) den)) := by
  rw [← w244309 m Sum.inl den, w567809, w445050, w092630, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem w264736 {α β : Type} (n : ℕ) (a : α) : w397321 p K n (β := β) a = grpOver p _ K (X (.inl a)) := by
  rw [w397321, grpOver, aeval_X]

theorem w342021 {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    grpOver p (fun _ : ι => m + 1) K (rename (y q) (map (w280455 K m) (Rel q))) ∈
      sm15 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← w244309, w567809]
  exact w125452 m _ k q hk

theorem w889084 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem depMembership_4 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ smDep p _ K τ (τ l) := by
  have h := w094907 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w751216 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem w634049 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (aevalId p (fun _ : σ => n) K l) = aevalId p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (aevalId p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact depEqCoeff _ _
  · simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem w003238 {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, w751216]
  · funext l
    exact w634049 n e (y l)
end pull

section sm82
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prodMemDep {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → psIdl K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ smDep p dep K ω (b i)) : ∏ i ∈ S, f i ∈ smDep p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact depMembership_2 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulDep (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w207868 {ι' : Type} {M : Submodule K (psIdl K dep)} (S : Finset ι') (f g : ι' → psIdl K dep) {c s : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ smDep p dep K 1 c) (hg : ∀ i ∈ S, g i ∈ smDep p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * smDep p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * smDep p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hf' : ∀ i ∈ S, f i ∈ smDep p dep K 1 c := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ smDep p dep K 1 c := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ S, f i - g i ∈ M * smDep p dep K 1 s := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have w044020 : ∏ i ∈ S, g i ∈ smDep p dep K 1 (S.card * c) := by
      have := prodMemDep S g (fun _ => c) hg'
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i := by ring
    rw [e]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem ?_ ?_
    · refine w500730 le_rfl ?_ (w413573 (ih hf' hg' hfg') (hf j (Finset.mem_insert_self j S)))
      push_cast
      linarith
    · refine w500730 le_rfl ?_ (w413573 (hfg j (Finset.mem_insert_self j S)) w044020)
      push_cast
      linarith

theorem powMemDep_3 {M : Submodule K (psIdl K dep)} {x y : psIdl K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ smDep p dep K 1 c)
    (hy : y ∈ smDep p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * smDep p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine w896042 ?_ (mulDep (powDep hx i) (powDep hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

theorem w407040 {M : Submodule K (psIdl K dep)} {y : psIdl K dep} {s t : ℝ} (hy : y ∈ M * smDep p dep K 1 s) :
    Submodule.span K {y} * smDep p dep K 1 t ≤ M * smDep p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (w413573 hy hb)

theorem w077582 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → psIdl K dep) (j : ι') (y : psIdl K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  have h1 : ∀ y' : psIdl K dep,
      ∏ i, g i * Function.update z j y' i = g j * y' * ∏ i ∈ Finset.univ.erase j, g i * z i := by
    intro y'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1 y, h1 1]
  ring

theorem w991433 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (psIdl K dep))
    (N Z : Submodule K (psIdl K dep)) (g : ι' → psIdl K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ smDep p dep K 1 c₁) (hg : ∀ i, g i ∈ smDep p dep K 1 c₂)
    (hZImpl : ∀ q : ι' → psIdl K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → psIdl K dep, (∀ i, z i ∈ smDep p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * smDep p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * smDep p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine w375598 (by simpa using hA) (Submodule.mem_sup_left (hZImpl z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ w055033 hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ smDep p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prodMemDep Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine mulDep (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact depMembership_2 hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * smDep p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * smDep p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (w055033 j (Finset.mem_insert_self j S)) (fun v hvAux b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 hvAux
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * smDep p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← w077582]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact w055033 i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine w500730 le_rfl ?_ (w413573 h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * smDep p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            w500730 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine w500730 le_rfl ?_ (w413573 h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← w077582, Function.update_eq_self]
    rw [e]
    exact key

theorem w397001 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (psIdl K dep))
    (N Z : Submodule K (psIdl K dep)) (g z : ι' → psIdl K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ smDep p dep K 1 c₁) (hg : ∀ i, g i ∈ smDep p dep K 1 c₂)
    (hZImpl : ∀ q : ι' → psIdl K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * smDep p dep K 1 c) (hz₁ : ∀ i, z i ∈ smDep p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * smDep p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := w991433 V N Z g hc hc₁ hc₂ hV hg hZImpl Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine w500730 le_rfl (le_of_eq ?_) h
  ring
end sm82

end Arithmetic.V.v801307.w468141
end
end

/- P.M85885 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.Core

def w024467 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = w092630 p K (aevalId p (fun _ : α ⊕ β => n) K) (F l)

def w017432 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β))
  (k θ a : ℕ) (P : MatCoeffCarrier K n (α ⊕ β)), w580950 p K n den num T k θ → P ∈ smDep p _ K 1 k →
  (∀ k' : ℕ, w500834 n k θ a ≤ k' → w313231 p K n T θ a P ≤ smDep p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ smDep p _ K τ γ →
    w313231 p K n T θ a P ≤ smDep p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def w197960 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β)) (P R : MatCoeffCarrier K n (α ⊕ β)) (u₀ : α),
  w024467 → v483322 → Arithmetic.submoduleMatrix.w249689.v176865 → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → w445050 p K n (β := β) den ≠ 0 → w580950 p K n den num T k θ →
  P ∈ smDep p _ K 1 k → R ∈ smDep p _ K 1 k → w138053 p K n den num (P - w397321 p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, w553117 n k θ a ≤ E → w450973 n k θ a + k * E ≤ k' →
  ∀ X ∈ w313231 p K n T θ a P, ∃ B ∈ smDep p _ K 1 k', w397321 p K n (β := β) u₀ ^ a * B ∈ smDep p _ K 1 k' ∧
    w445050 p K n (β := β) den ^ E * (X - w397321 p K n (β := β) u₀ ^ a * B) ∈
      sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k'

def w841411 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β)) (P : MatCoeffCarrier K n (α ⊕ β)) (Q : MatCoeffCarrier K n σ) (γ : ℝ)
  (A : MatCoeffCarrier K n α) (j : ℕ), w024467 → v483322 → Arithmetic.submoduleMatrix.w249689.v176865 → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → w445050 p K n (β := β) den ≠ 0 →
  w580950 p K n den num T k θ → P ∈ smDep p _ K 1 k → j ≤ k → Q ∈ smDep2 p _ K 1 γ → γ ≤ k → A ∈ smDep p _ K 1 k →
  w138053 p K n den num (w445050 p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, w771857 n k θ a ≤ E → w692957 n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : ProjH fun _ : σ => n, idlEqP p 1 I ≤ (θ : ℝ) - 1 →
    w445050 p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (w313231 p K n T θ a P ⊔ sm15 p K n k₂ (rel p K n den num)) * smDep p _ K 1 k₁

def w493294 : Prop := ∀ s n k θ a κ : ℕ, PrimeCharPCond_46 (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (MatCoeffCarrier K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : MatCoeffCarrier K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → w455595 p K n →
  Q ≠ 0 → Q ∈ smDep2 p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : ProjH fun _ : σ => n, idlEqP p 1 I ≤ (θ : ℝ) - 1 →
    w445050 p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * smDep p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    w445050 p K n (β := β) den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * smDep p _ K 1 k₂

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M30125 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w257557
open NumberField Module AbcStatement Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.v801307.w220312 Arithmetic.V.v801307.w206212 Arithmetic.V.v801307.w162509

variable {F : Type} [Field F] [NumberField F]

theorem w658724 (X : ℝ) : ∑ v : InfinitePlace F, (v.mult : ℝ) * X = finrank ℚ F * X := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem w375759 (hP : w041269) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : Real.log (Ideal.absNorm I) ≤ ∑ v, v.mult * t v) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ v : InfinitePlace F, Real.exp (t v - 2 * finrank ℚ F * logDiscr F) ≤ v (u : F) ∧
      v (u : F) ≤ Real.exp (t v + 2 * finrank ℚ F * logDiscr F) := by
  obtain ⟨u, hu, hu0, hb⟩ := hP F I hI t ht
  have w752010 : (u : F) ≠ 0 := by exact_mod_cast hu0
  exact ⟨u, hu, hu0, fun v => w825331 w752010 (hb v)⟩

theorem w910651 {φ : Type} [Fintype φ] (A : ℕ) (y n β : φ → F) (v : InfinitePlace F) (f₀ : φ)
    (Y T δ B : ℝ) (hβ : ∀ f, β f ≠ 0)
    (hy0 : Real.exp (Y - δ) ≤ v (y f₀)) (hn0Aux : Real.exp (T - δ) ≤ v (n f₀))
    (hy : ∀ f ≠ f₀, v (y f) ≤ Real.exp δ) (hn : ∀ f, v (n f) ≤ Real.exp (T + δ))
    (hB : ∀ f, v (β f) ≤ Real.exp B) (hBi : ∀ f, v (β f)⁻¹ ≤ Real.exp B)
    (hY : Y = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ)) :
    0 < v (∑ f, y f * n f ^ A / β f) ∧ Y - δ + A * (T - δ) - Real.log 2 ≤
      Real.log (v (∑ f, y f * n f ^ A / β f)) + Real.log (v (β f₀)) := by
  have : Nonempty φ := ⟨f₀⟩
  have hcard : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos
  have pβ : ∀ f, 0 < v (β f) := fun f => InfinitePlace.pos_iff.mpr (hβ f)
  set c := Y - δ + A * (T - δ) + Real.log (v (β f₀))⁻¹ with hc
  have w940164 : Real.exp c = Real.exp (Y - δ) * Real.exp (T - δ) ^ A * (v (β f₀))⁻¹ := by
    rw [hc, Real.exp_add, Real.exp_add, Real.exp_log (inv_pos.mpr (pβ f₀)), Real.exp_nat_mul]
  have htermA : ∀ f, v (y f * n f ^ A / β f) = v (y f) * v (n f) ^ A * (v (β f))⁻¹ := fun f => by
    rw [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  have h0 : Real.exp c ≤ v (y f₀ * n f₀ ^ A / β f₀) := by
    rw [w940164, htermA]
    have h1 : Real.exp (T - δ) ^ A ≤ v (n f₀) ^ A := pow_le_pow_left₀ (Real.exp_pos _).le hn0Aux A
    have h2 : 0 ≤ (v (β f₀))⁻¹ := (inv_pos.mpr (pβ f₀)).le
    gcongr
  have h1 : ∀ f ≠ f₀, v (y f * n f ^ A / β f) ≤ Real.exp c / (2 * Fintype.card φ) := fun f hf => by
    have hupAux : v (y f * n f ^ A / β f) ≤ Real.exp (δ + A * (T + δ) + B) := by
      rw [htermA, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      have e1 : v (n f) ^ A ≤ Real.exp (T + δ) ^ A := pow_le_pow_left₀ (apply_nonneg _ _) (hn f) A
      have e2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact hBi f
      have e3A := hy f hf
      gcongr
    have hlowAux : Real.exp (δ + A * (T + δ) + B) ≤ Real.exp c / (2 * Fintype.card φ) := by
      have filter54 : Real.exp (-B) ≤ (v (β f₀))⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (pβ f₀) (hB f₀)
      have e : Real.exp (δ + A * (T + δ) + B) * (2 * Fintype.card φ) =
          Real.exp (Y - δ) * Real.exp (T - δ) ^ A * Real.exp (-B) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_log (by positivity : (0 : ℝ) < 2 * Fintype.card φ), ← Real.exp_add]
        congr 1; rw [hY]; ring
      rw [le_div_iff₀ (by positivity), e, w940164]
      gcongr
    exact hupAux.trans hlowAux
  have hsum := w203496 v (fun f => y f * n f ^ A / β f) f₀ c h0 h1
  have hpos : 0 < Real.exp c / 2 := by positivity
  have diffExp := Real.log_le_log hpos hsum
  rw [Real.log_div (Real.exp_pos c).ne' two_ne_zero, Real.log_exp] at diffExp
  have hli : Real.log (v (β f₀))⁻¹ = - Real.log (v (β f₀)) := Real.log_inv _
  rw [hc, hli] at diffExp
  exact ⟨hpos.trans_le hsum, by linarith⟩

end Arithmetic.V.v801307.w257557
end
end

/- P.M85113 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.w972680
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x :=
  let ⟨H, hH, hb, hx⟩ := h
  ⟨H, hH, w586498 hb hg, hx⟩

private theorem w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : w739731 e r t) (he : e ≤ e') : w739731 e' r t :=
  let ⟨H, hH, hdegAux, hRkE, htRank⟩ := h
  ⟨H, hH, hdegAux.trans he, hRkE, htRank⟩

private theorem w984947 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : BinGauss γ s Φ B}
    {g g' : ℕ} (h : w674945 g 𝓜) (hg : g ≤ g') : w674945 g' 𝓜 :=
  ⟨h.1.trans hg, w586498 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => w586498 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => w586498 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => w586498 (h.2.2.2.2 β) hg⟩

private theorem w002415 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem w914967 {G : ℕ → ℕ} (hG : ValH G) (m : ℕ) : (m + 2) ^ 2 ≤ G m :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)

private theorem w424165 {G : ℕ → ℕ} (hG : ValH G) (m : ℕ) : m ≤ G m :=
  le_trans (by nlinarith) (w914967 hG m)

private theorem w496146 {G : ℕ → ℕ} (hG : ValH G) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact w424165 hG _)

private theorem w616064 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (w496146 hL.1 hk b).trans (hL.2 b)

private theorem v077529 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (Sum.elim c x) f = w021680 c x f := rfl

private theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private theorem w083857 {a ρ x J : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (ha : 1 ≤ a * ρ) (h : a * x ≤ J) :
    x ≤ ρ * J :=
  calc x ≤ (a * ρ) * x := le_mul_of_one_le_left hx ha
    _ = ρ * (a * x) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left h hρ

set_option maxHeartbeats 1800000 in
theorem w338706 : w090488 := by
  intro G G' hL bGt model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB w981180 hξ
  classical
  have hG := hL.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, ext2, w140698, hvs, elimPos, hcomplete, hdl, hW, w298783, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB w981180 hξ
  choose node perm hπ using hfr
  let E : w198150 := w198150.mk X.K τ y hS.indep
  have w786086 : CardAbs.w353828 G := bGt.1
  have w129731 : CardAbs.v801307 G := bGt.2.1
  let A₁ : Finset X.K := Finset.univ.image c
  let A₂ : Finset X.K := Finset.univ.image X.T
  let A₃ : Finset X.K := {ϑ, (w021680 c X.T 𝓜.dl)⁻¹}
  let A₄ : Finset X.K := Finset.univ.image v
  let w004780 : Finset X.K := Finset.univ.image fun p : B × Fin X.s => ξ p.1 p.2
  let w270243 : Finset X.K := Finset.univ.image fun β => w693344 X.D (ξ β)
  let 𝒢 : Finset X.K := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ w004780 ∪ w270243
  have hN : ∀ k ≤ 3, G^[k] g ≤ G^[3] g := fun k hk => w496146 hG hk g
  have inlInr := hN 0 (by norm_num)
  have hN1 := hN 1 (by norm_num)
  have hN2 := hN 2 (by norm_num)
  simp only [Function.iterate_zero, id, Function.iterate_one] at inlInr hN1
  have hinv : w854558 (G (G g)) y (w021680 c X.T 𝓜.dl)⁻¹ := by
    refine (w129731 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, w002415 _, ext2.2.1, by rw [v077529]; exact hdl, ?_⟩
    · rcases l with j | i
      · exact w968506 (hS.size.1 j) (w424165 hG g)
      · exact w968506 (hS.size.2.2 i) (w424165 hG g)
    · rw [v077529, v077529, map_one, mul_inv_cancel₀ hdl]
  have w083319 : ∀ β, w854558 (G^[3] g) y (w693344 X.D (ξ β)) := by
    intro β
    have hu := hvs (𝓜.primrecGtUnpair2 (node β))
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases w314014 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · rw [eq_inv_of_mul_eq_one_right h1]
      exact w968506 (w786086 E (G g) _ _ hu hu).2.2.2.1 (by simpa using hN2)
    · have h2 : w693344 X.D (ξ β) = -(v (𝓜.primrecGtUnpair2 (node β)))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h1, neg_neg]
      have hi := (w786086 E (G g) _ _ hu hu).2.2.2.1
      rw [h2]
      simpa using (w786086 E (G (G g)) _ _ hi hi).2.2.1
  have hsize : ∀ x ∈ 𝒢, w854558 (G^[3] g) y x := by
    intro x hx
    simp only [𝒢, A₁, A₂, A₃, A₄, w004780, w270243, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((((⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨f, rfl⟩) | ⟨p, rfl⟩) | ⟨β, rfl⟩)
    · exact w968506 (hS.size.1 j) inlInr
    · exact w968506 (hS.size.2.2 i) inlInr
    · exact w968506 w140698 hN1
    · exact w968506 hinv (by simpa using hN2)
    · exact w968506 (hvs f) hN1
    · exact w968506 (w981180 p.1 p.2) inlInr
    · exact w083319 β
  have hcard : 𝒢.card ≤ G^[3] g := by
    have e₁ : A₁.card ≤ card γ := Finset.card_image_le.trans Finset.card_univ.le
    have e₂ : A₂.card ≤ X.s := Finset.card_image_le.trans (by simp)
    have e₃ : A₃.card ≤ 2 := Finset.card_le_two
    have e₄ : A₄.card ≤ card Φ := Finset.card_image_le.trans Finset.card_univ.le
    have e₅ : w004780.card ≤ card B * X.s := Finset.card_image_le.trans (by simp)
    have e₆ : w270243.card ≤ card B := Finset.card_image_le.trans Finset.card_univ.le
    have u₁ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ w004780) w270243
    have lamSm := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) w004780
    have u₃ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
    have u₄ := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u₅ := Finset.card_union_le A₁ A₂
    have hΦ : card Φ ≤ G g := by have := ext2.1; omega
    have hγ : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hBs : card B * X.s ≤ G g * G g :=
      Nat.mul_le_mul (hB.trans (w424165 hG g)) (hsg.trans (w424165 hG g))
    have w839725 := w424165 hG g
    have hsq := w914967 hG (G g)
    have h3 : G (G g) ≤ G^[3] g := by simpa using hN2
    have : (card γ + X.s) + 2 + card Φ + card B * X.s + card B ≤ (G g + 2) ^ 2 := by nlinarith
    show (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ w004780 ∪ w270243).card ≤ _
    omega
  refine ⟨𝒢, ⟨hcard.trans (w616064 hL (by norm_num) g),
    fun x hx => w968506 (hsize x hx) (w616064 hL (by norm_num) g)⟩, ?_⟩
  intro g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc hcJ hMulEqMulLeMulOfNonnegRight a b hsum
  have w567135 : (g₁ : ℝ) ≤ G g₁ := by exact_mod_cast w424165 hG g₁
  have hValueNonneg : 0 < δ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hLe_2 : 1 ≤ (G g₁ : ℝ) * δ := hδ.trans (mul_le_mul_of_nonneg_right w567135 hValueNonneg.le)
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (v064536 c) (G g₁) δ C hs elimPos hcomplete
    (w984947 ext2 (hG.1 hg₁)) hLe_2 (hC.trans w567135)
  have hr0 : 0 < r := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hr' : 1 ≤ ((G g₁ + g₂ : ℕ) : ℝ) * r := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    exact_mod_cast Nat.le_add_left g₂ (G g₁)
  obtain ⟨ρ, hρ, hF'⟩ := hF (finrank ℚ F) (G g₁ + g₂) r (by omega) hr'
  have hbig : G (G g₁ + g₂) ≤ G' g₂ := by
    have h12 : g₁ ≤ g₂ := by omega
    have hsq := w914967 hG (G g₂)
    have hle : G g₁ + g₂ ≤ G (G g₂) := by
      have := hG.1 h12
      have := w424165 hG g₂
      nlinarith
    have h3 := w616064 hL (k := 3) (by norm_num) g₂
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h3
    exact (hG.1 hle).trans h3
  have kAux : 0 < ρ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg (G (G g₁ + g₂)) : (0 : ℝ) ≤ _)]
  have w405464 : 1 ≤ (G' g₂ : ℝ) * ρ :=
    hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) kAux.le)
  have hmem : ∀ x ∈ 𝒢, x ∈ z.A := hA
  have hc : ∀ j, c j ∈ z.A := fun j => hmem _ (by simp [𝒢, A₁])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hmem _ (by simp [𝒢, A₂])
  have hValuePos_4 : ϑ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have w983910 : (w021680 c X.T 𝓜.dl)⁻¹ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have hvAux : ∀ f, v f ∈ z.A := fun f => hmem _ (by simp [𝒢, A₄])
  have w569935 : ∀ β, w693344 X.D (ξ β) ∈ z.A := fun β => hmem _ (by simp [𝒢, w270243])
  obtain ⟨w906454, w730721⟩ := w647016 z c X.T hc hT 𝓜.dl
  have w703458 : w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← w730721]
    intro h0
    have h1 := algMap2 z w906454 w983910
    rw [mul_inv_cancel₀ hdl, valEqOne, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hsatAux : w094771 (v064536 c) (z.val ∘ c) := by
    intro f hf
    rw [← (w921950 z c hc f).2, (RingHom.mem_ker).1 hf, valEqZero2]
  have hW' : w930919 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (w385043 z c X.T hc hT ϑ hValuePos_4 𝓜.W).2, hW, valEqZero2]
  have w785962 : ∀ f, w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      w930919 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← w730721, ← (w385043 z c X.T hc hT ϑ hValuePos_4 (𝓜.el f)).2, ← w298783 f, Function.comp_apply,
      algMap2 z w906454 (hvAux f)]
  have hj : ∀ β, (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = z.val (w693344 X.D (ξ β)) ∨
      (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = -z.val (w693344 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases w314014 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← algMap2 z (hvAux _) (w569935 β), h1, valEqOne]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← v286949 z (w569935 β), ← algMap2 z (hvAux _) (neg_mem (w569935 β)), h1, valEqOne]
  have hw : ∀ (p : AbsoluteValue F ℝ) β,
      p (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := by
    intro p β
    rcases hj β with h | h <;> rw [h]
    exact p.map_neg _
  have w488747 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := fun p β => hw p.1 β
  have w404716 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair2 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := fun p β => hw p.1 β
  have hcondImpl : ∀ (p : FinitePlace F) β,
      (∃ i, p (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, p (z.val (ξ β i)) ≠ 1 := by
    intro p β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : w449595 (fun β => (z.val (v (𝓜.primrecGtUnpair2 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold w449595
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [w488747]
    · refine finsum_congr fun p => ?_
      simp only [Function.comp_apply]
      rw [w404716]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hcondImpl p (b p)).1 h1) h2
      · exact absurd ((hcondImpl p (b p)).2 h2) h1
      · rfl
  have w331450 : 1 + Real.log |(discr F : ℝ)| ≤ ρ * J :=
    w083857 kAux.le (by linarith [w564298 F]) w405464 hdisc
  have hrel := hF' F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) w331450 hsatAux
    (fun j => w083857 kAux.le (valNonneg2 _) w405464 (hcJ j)) (hMulEqMulLeMulOfNonnegRight _ (by simp [𝒢, A₃]))
    (fun f => hMulEqMulLeMulOfNonnegRight _ (by simp [𝒢, A₄])) w703458 hW' w785962 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)
  refine w652693 hrel (he.trans ?_)
  have h2 := w616064 hL (k := 2) (by norm_num) g₁
  simpa using h2

end Arithmetic.V.w618655.Field
end
end

/- P.M53042 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open Arithmetic.V.w972680
open Fintype (card)

private theorem w507320 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem w483115 (X : v386368) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (o : Option (B × Fin X.s)) (i : Fin X.s) :
    w572544 X ξ π o i = X.T i ∨ ∃ b j, w572544 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · simp only [w572544, w522685, Function.comp_apply]
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem w142569 (X : v386368) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (hs : 0 < X.s) (o : Option (B × Fin X.s)) (hNeA : o ≠ none) :
    w881430 (w272374 o) < w881430 o ∧
      ∀ i ≠ w748560 hs o, w572544 X ξ π (w272374 o) i = w572544 X ξ π o i := by
  rcases o with _ | ⟨b, k⟩
  · exact absurd rfl hNeA
  · by_cases hk : (k : ℕ) = 0
    · have hp : w272374 (some (b, k)) = none := ite_eq_left hk
      rw [hp]
      refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
      show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
      rw [ite_eq_right hlt]
    · have hp : w272374 (some (b, k)) =
          some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
      rw [hp]
      refine ⟨?_, fun i hi => ?_⟩
      · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
        omega
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
        show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
          if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        by_cases h : (i : ℕ) < (k : ℕ) + 1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem w314193 : w355578 := by
  intro w046266 X hs B _ ξ hξ
  have hT : w693344 X.D X.T ≠ 0 := by
    intro h
    have h1 := w858267 X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => w046266 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, w693344 X.D (w572544 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show w693344 X.D (w522685 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [w041782]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, w572544 X ξ π, none, w272374, w881430, w748560 hs,
    w507320 B X.s, w483115 X ξ π, rfl, w858267 X,
    fun o => ⟨hη o, w110889 (hη o), ?_⟩, rfl, w142569 X ξ π hs, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end Arithmetic.V.w618655.Field
end
end

/- P.M81269 -/
section

end

/- P.M41922 -/
section

end
