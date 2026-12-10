import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaTargetMobiusRate.MertensPnt
import Conjectures.Goldbach.KcOmegaTargetMobiusRate.VaughanSplit
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeICharZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeIBoundsZ

/-!
# Complex Type II Bilinear Engine and Full Typical-Shift Asymptotic for `z_c^{Ω(u)}`

Adapts the GRH major/minor-arc Type II bilinear engine directly to unit-circle complex weights
`F_J(v) = 1_{hit J, avoid Avoid}(v) * z_c^{Ω(v)}` (`‖z_c‖ = 1`), combines it with
`VaughanSplit.vaughan_rough_sum_decomp`, `TypeIBoundsZ.{typeI_T1_J_asymp, typeI_T2_J_bound,
typeII_Sbot_J_bound}`, and proves `typical_vonMangoldt_z_asymp`.
-/

namespace KcOmegaTargetModmV2.TypeIIZ

open Finset ArithmeticFunction KcOmegaTargetMobiusRate.MertensPnt
  KcOmegaTargetMobiusRate.VaughanSplit
open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.TypeICharZ
open KcOmegaTargetModmV2.TypeIBoundsZ
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-- Number of prime factors (with multiplicity) on any product `a ∈ ChowlaMinor.prodSet P`. -/
lemma cardFactors_prodSet {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {a : ℕ} (ha : a ∈ ChowlaMinor.prodSet P) :
    ArithmeticFunction.cardFactors a = k := by
  rcases Finset.mem_image.mp ha with ⟨f, hf, rfl⟩
  have hf_mem : ∀ i : Fin k, f i ∈ P.pool i := Fintype.mem_piFinset.mp hf
  have hgen : ∀ s : Finset (Fin k),
      ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hpr : (f i).Prime := P.prime_mem i (f i) (hf_mem i)
      have hne_prod : (∏ j ∈ s, f j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => (P.prime_mem j (f j) (hf_mem j)).ne_zero
      rw [ArithmeticFunction.cardFactors_mul hpr.ne_zero hne_prod,
        ArithmeticFunction.cardFactors_apply_prime hpr, ih]
      ring
  simpa only [Finset.card_univ, Fintype.card_fin] using hgen Finset.univ

/-- Unified factorization of `F_J_val N J Avoid z_c` for any unit-circle `z_c : ℂ` (`‖z_c‖ = 1`),
deduced directly from the `build_pool_data_of_3k` factorization for `liouville`. -/
lemma unified_pool_factorization_z {N k : ℕ}
    (P : GoldbachQuasiRh.PrimePoolData k) (J Avoid J_ram : Finset ℕ)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (hFac_liou :
      let F_J_l : ℕ → ℂ := fun v =>
        if (∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ v) ∧
           ((∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v))
        then ((ArithmeticFunction.liouville v : ℤ) : ℂ) else 0
      let F_q_l : ℕ → ℂ := fun q =>
        if (∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ q) ∧
           ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q) ∧
            (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q))
        then ((-1 : ℂ) ^ k) * ((ArithmeticFunction.liouville q : ℤ) : ℂ) else 0
      (∀ v, ‖F_J_l v‖ ≤ 1) ∧ (∀ q, ‖F_q_l q‖ ≤ 1) ∧
      (∀ v, F_J_l v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
      (∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J_l (a * q) = F_q_l q))
    (z_c : ℂ) (hz_c : ‖z_c‖ = 1) :
    let F_J : ℕ → ℂ := F_J_val N J Avoid z_c
    let F_q : ℕ → ℂ := fun q =>
      if (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q)
      then z_c ^ k * z_c ^ ArithmeticFunction.cardFactors q else 0
    (∀ v, ‖F_J v‖ ≤ 1) ∧
    (∀ q, ‖F_q q‖ ≤ 1) ∧
    (∀ v, F_J v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
    (∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J (a * q) = F_q q) := by
  intro F_J F_q
  have hliou_ne : ∀ v : ℕ, v ≠ 0 → ((ArithmeticFunction.liouville v : ℤ) : ℂ) ≠ 0 := fun v hv =>
    Int.cast_ne_zero.mpr (ArithmeticFunction.liouville_ne_zero hv)
  refine ⟨norm_F_J_val_le_one hz_c.le, ?_, ?_, ?_⟩
  · intro q
    dsimp only [F_q]
    split_ifs
    · rw [norm_mul, norm_pow, norm_pow, hz_c, one_pow, one_pow, mul_one]
    · simp
  · intro v hv i
    by_cases hv0 : v = 0
    · subst hv0
      have hfilt : (P.pool i).filter (fun p => p ∣ 0) = P.pool i := by
        ext p; simp
      rw [hfilt]
      refine Finset.card_pos.mpr ?_
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hV0 := P.V_pos i
      have hV_zero : P.V i = 0 := by rw [hV_eq i, hempty]; simp
      linarith
    · dsimp only [F_J, F_J_val] at hv
      have hpred : (∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v) := by
        by_contra hnot
        rw [ite_eq_right hnot] at hv
        exact hv rfl
      refine hFac_liou.2.2.1 v ?_ i
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, ite_eq_left hpred]
      exact hliou_ne v hv0
  · intro a ha q hq hcop
    have ha_ne : a ≠ 0 := by
      rcases Finset.mem_image.mp ha with ⟨f, hf, rfl⟩
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        (P.prime_mem i (f i) (Fintype.mem_piFinset.mp hf i)).ne_zero
    have hq_ne : q ≠ 0 := by omega
    have haq_ne : a * q ≠ 0 := mul_ne_zero ha_ne hq_ne
    have hEq_l := hFac_liou.2.2.2 a ha q hq hcop
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and] at hEq_l
    have hpred_iff :
        ((∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j (a * q)) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j (a * q))) ↔
        ((∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q) ∧
         (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q)) := by
      constructor
      · intro h1
        by_contra h2
        rw [ite_eq_left h1, ite_eq_right h2] at hEq_l
        exact hliou_ne (a * q) haq_ne hEq_l
      · intro h2
        by_contra h1
        rw [ite_eq_right h1, ite_eq_left h2] at hEq_l
        have hne : ((-1 : ℂ) ^ k) * ((ArithmeticFunction.liouville q : ℤ) : ℂ) ≠ 0 :=
          mul_ne_zero (pow_ne_zero k (by norm_num)) (hliou_ne q hq_ne)
        exact hne hEq_l.symm
    dsimp only [F_J, F_J_val, F_q]
    by_cases h2 : (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q)
    · rw [ite_eq_left (hpred_iff.mpr h2), ite_eq_left h2,
        ArithmeticFunction.cardFactors_mul ha_ne hq_ne, cardFactors_prodSet P ha, pow_add]
    · rw [ite_eq_right (mt hpred_iff.mp h2), ite_eq_right h2]

/-- Complex version of `VaughanSplit.vaughan_rough_sum_decomp`, obtained by applying the real
decomposition to `Re` and `Im` parts. -/
lemma vaughan_rough_sum_decomp_C {N W z : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W) (F : ℕ → ℂ) :
    let α₀ : ℕ → ℝ := fun m =>
      if m.Coprime N ∧ ChowlaCore.isRough z m then (ArithmeticFunction.moebius m : ℝ) else 0
    let β₀ : ℕ → ℝ := fun u =>
      if u.Coprime N ∧ ChowlaCore.isRough z u then
        ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r
      else 0
    (∑ n ∈ (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n),
      (ArithmeticFunction.vonMangoldt n : ℂ) * F (N - n)) =
    (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
      (ArithmeticFunction.moebius d : ℂ) *
        ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
          (Real.log (c : ℝ) : ℂ) * F (N - d * c)) -
    (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
      ∑ r ∈ (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ ChowlaCore.isRough z r),
        (((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
            (fun c => c.Coprime N ∧ ChowlaCore.isRough z c), F (N - (d * r) * c)) +
    (∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
      (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)) := by
  intro α₀ β₀
  have hre := vaughan_rough_sum_decomp (N := N) (W := W) (z := z) hN hW (fun v => (F v).re)
  have him := vaughan_rough_sum_decomp (N := N) (W := W) (z := z) hN hW (fun v => (F v).im)
  dsimp only at hre him
  apply Complex.ext
  · simp only [← Complex.ofReal_mul, Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero]
    exact hre
  · simp only [← Complex.ofReal_mul, Complex.add_im, Complex.sub_im, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero]
    exact him

/-- Telescoping upper bound on a subset of adjacent differences of a monotone sequence. -/
private lemma sum_chain_diff_le_local (lo hi : ℕ → ℕ) (hstep : ∀ b, lo b ≤ hi b)
    (hchain : ∀ b, hi b = lo (b + 1)) (S : Finset ℕ) (K M : ℕ)
    (hS : S ⊆ Finset.range K) (hhi : ∀ b ∈ S, hi b ≤ M) :
    ∑ b ∈ S, ((hi b - lo b : ℕ) : ℝ) ≤ (M : ℝ) := by
  have hnat : ∀ n : ℕ, ∀ T : Finset ℕ, T ⊆ Finset.range n → (∀ b ∈ T, hi b ≤ M) →
      ∑ b ∈ T, (hi b - lo b) ≤ M := by
    intro n
    induction n with
    | zero => intro T hT _; simp [Finset.subset_empty.mp (by simpa using hT)]
    | succ n ih =>
      intro T hT hM
      by_cases hmem : n ∈ T
      · have hTe : T.erase n ⊆ Finset.range n := fun b hb => by
          have := Finset.mem_range.mp (hT (Finset.mem_of_mem_erase hb))
          have hne := (Finset.mem_erase.mp hb).1
          exact Finset.mem_range.mpr (by omega)
        have hhi_e : ∀ b ∈ T.erase n, hi b ≤ lo n := by
          intro b hb
          have hlt : b < n := Finset.mem_range.mp (hTe hb)
          have hmono : ∀ d : ℕ, hi b ≤ lo (b + 1 + d) := by
            intro d; induction d with
            | zero => rw [add_zero, hchain b]
            | succ d ihd =>
              have := hstep (b + 1 + d)
              have := hchain (b + 1 + d)
              rw [← add_assoc]; omega
          have heq : b + 1 + (n - (b + 1)) = n := by omega
          simpa only [heq] using hmono (n - (b + 1))
        have hsub_sum : ∑ b ∈ T.erase n, (hi b - lo b) ≤ lo n := by
          clear hM
          -- Induction with M := lo n
          have hgen : ∀ m : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.range m → (∀ b ∈ U, hi b ≤ lo m) →
              ∑ b ∈ U, (hi b - lo b) ≤ lo m := by
            intro m; induction m with
            | zero => intro U hU _; simp [Finset.subset_empty.mp (by simpa using hU)]
            | succ m ihm =>
              intro U hU hUm
              have hle_m : lo m ≤ lo (m + 1) := by rw [← hchain m]; exact hstep m
              by_cases hmU : m ∈ U
              · have hUe : U.erase m ⊆ Finset.range m := fun b hb => by
                  have := Finset.mem_range.mp (hU (Finset.mem_of_mem_erase hb))
                  have hne := (Finset.mem_erase.mp hb).1
                  exact Finset.mem_range.mpr (by omega)
                have hhi_em : ∀ b ∈ U.erase m, hi b ≤ lo m := fun b hb => by
                  have hlt : b < m := Finset.mem_range.mp (hUe hb)
                  have hm2 : ∀ d : ℕ, hi b ≤ lo (b + 1 + d) := by
                    intro d; induction d with
                    | zero => rw [add_zero, hchain b]
                    | succ d ihd => have := hstep (b + 1 + d); have := hchain (b + 1 + d); rw [← add_assoc]; omega
                  have heq : b + 1 + (m - (b + 1)) = m := by omega
                  simpa only [heq] using hm2 (m - (b + 1))
                have hprev := ihm (U.erase m) hUe hhi_em
                rw [← Finset.add_sum_erase U _ hmU]
                have := hUm m hmU; have := hstep m; omega
              · have hUsub : U ⊆ Finset.range m := fun b hb => by
                  have := Finset.mem_range.mp (hU hb)
                  have hne : b ≠ m := fun h => hmU (h ▸ hb)
                  exact Finset.mem_range.mpr (by omega)
                have hhi_m : ∀ b ∈ U, hi b ≤ lo m := fun b hb => by
                  have hlt : b < m := Finset.mem_range.mp (hUsub hb)
                  have hm2 : ∀ d : ℕ, hi b ≤ lo (b + 1 + d) := by
                    intro d; induction d with
                    | zero => rw [add_zero, hchain b]
                    | succ d ihd => have := hstep (b + 1 + d); have := hchain (b + 1 + d); rw [← add_assoc]; omega
                  have heq : b + 1 + (m - (b + 1)) = m := by omega
                  simpa only [heq] using hm2 (m - (b + 1))
                exact (ihm U hUsub hhi_m).trans hle_m
          exact hgen n (T.erase n) hTe hhi_e
        rw [← Finset.add_sum_erase T _ hmem]
        have := hM n hmem; have := hstep n; omega
      · have hTsub : T ⊆ Finset.range n := fun b hb => by
          have := Finset.mem_range.mp (hT hb)
          have hne : b ≠ n := fun h => hmem (h ▸ hb)
          exact Finset.mem_range.mpr (by omega)
        exact ih T hTsub hM
  have h1 := hnat K S hS hhi
  rw [← Nat.cast_sum]; exact_mod_cast h1

/-- Complex boundary-strip bound `‖S_bdry‖` for Type II geometric slicing. -/
private lemma typeII_bdry_bound_C {N W K : ℕ} {κ L : ℝ}
    (hN : 100 ≤ N) (hW4 : 4 ≤ W) (hLpos : 0 < L)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hκW : 2 / (W : ℝ) ≤ κ)
    (α₀ β₀ : ℕ → ℝ) (hα₀ : ∀ m, |α₀ m| ≤ 1) (hβ₀ : ∀ u, u < N → |β₀ u| ≤ L)
    (F : ℕ → ℂ) (hF : ∀ v, ‖F v‖ ≤ 1) :
    let pt : ℕ → ℕ := ChowlaBoxRamare.geomPt W κ
    let Ib : ℕ → Finset ℕ := fun b => (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N)
    let Ub : ℕ → ℕ := fun b => (N - 1) / pt (b + 1)
    ‖∑ b ∈ Finset.range K, ∑ u ∈ Ib b,
      ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖ ≤
      9 * L * (N : ℝ) * κ ^ 2 * (K : ℝ) + 4 * L * (N : ℝ) / (W : ℝ) := by
  intro pt Ib Ub
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt_mono : ∀ a b, a ≤ b → pt a ≤ pt b := fun a b hab => ChowlaBoxRamare.geomPt_mono hκ0.le hab
  have hpt_ge_W : ∀ b, W ≤ pt b := fun b => by
    have := hpt_mono 0 b (Nat.zero_le b); dsimp only [pt] at this; rwa [ChowlaBoxRamare.geomPt_zero] at this
  let lo : ℕ → ℕ := fun b => min (pt b) (N - 1)
  let hi : ℕ → ℕ := fun b => min (pt (b + 1)) (N - 1)
  have hIb_card_eq : ∀ b, (Ib b).card = hi b - lo b := fun b => by
    have hEq : Ib b = Finset.Ioc (lo b) (hi b) := by
      ext u; simp only [Ib, lo, hi, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]; omega
    rw [hEq, Nat.card_Ioc]
  have hper_b : ∀ b ∈ Finset.range K,
      ‖∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖ ≤
      if pt b < N / W then 9 * L * (N : ℝ) * κ ^ 2 + 2 * L * ((hi b - lo b : ℕ) : ℝ) else 0 := by
    intro b _
    by_cases hpt_lt : pt b < N / W
    · rw [ite_eq_left hpt_lt]
      have hptb_pos : (0 : ℝ) < (pt b : ℝ) := Nat.cast_pos.mpr (by have := hpt_ge_W b; omega)
      have hpt_3k : (pt (b + 1) : ℝ) ≤ (1 + 3 * κ) * (pt b : ℝ) :=
        ChowlaBoxRamare.geomPt_succ_le_three_mul hW4 hκ0 hκ1 hκW b
      have hIb_le_3k : ((Ib b).card : ℝ) ≤ 3 * κ * (pt b : ℝ) := by
        have h1 : (Ib b).card ≤ pt (b + 1) - pt b :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Nat.card_Ioc _ _)
        have h2 : ((pt (b + 1) - pt b : ℕ) : ℝ) = (pt (b + 1) : ℝ) - (pt b : ℝ) :=
          Nat.cast_sub (hpt_mono b (b + 1) (Nat.le_succ b))
        have h3 : ((Ib b).card : ℝ) ≤ (pt (b + 1) : ℝ) - (pt b : ℝ) := by rw [← h2]; exact_mod_cast h1
        linarith
      have hper_u : ∀ u ∈ Ib b,
          ‖∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖ ≤
          L * (3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2) := by
        intro u hu
        have hu_lt_N : u < N := (Finset.mem_filter.mp hu).2
        have hu_gt : pt b < u := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
        have hcard_m : ((Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card : ℝ) ≤
            3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2 := by
          have hle_diff : (Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card ≤ (N - 1) / u - Ub b := by
            rw [Nat.card_Ioc]; exact Nat.sub_le_sub_left (le_max_right W (Ub b)) _
          have hdiv_hi : (((N - 1) / u : ℕ) : ℝ) ≤ (N : ℝ) / (pt b : ℝ) := by
            rw [le_div_iff₀ hptb_pos]
            have h1 : ((N - 1) / u) * pt b ≤ ((N - 1) / u) * u := Nat.mul_le_mul_left _ hu_gt.le
            have h2 : ((N - 1) / u) * u ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) u
            exact_mod_cast h1.trans (h2.trans (Nat.sub_le N 1))
          have hUb_lo : (N : ℝ) / ((1 + 3 * κ) * (pt b : ℝ)) - 2 ≤ (Ub b : ℝ) := by
            have hpt1_pos : (0 : ℝ) < (pt (b + 1) : ℝ) := Nat.cast_pos.mpr (by have := hpt_ge_W (b + 1); omega)
            have h1 : ((N - 1 : ℕ) : ℝ) / (pt (b + 1) : ℝ) - 1 < (Ub b : ℝ) := by
              have hdiv_mod := Nat.div_add_mod (N - 1) (pt (b + 1))
              have hmod_lt : (((N - 1) % pt (b + 1) : ℕ) : ℝ) < (pt (b + 1) : ℝ) := by
                exact_mod_cast Nat.mod_lt (N - 1) (by have := hpt_ge_W (b + 1); omega)
              have hcast : ((N - 1 : ℕ) : ℝ) = (pt (b + 1) : ℝ) * (Ub b : ℝ) + (((N - 1) % pt (b + 1) : ℕ) : ℝ) := by
                exact_mod_cast hdiv_mod.symm
              have h2 : ((N - 1 : ℕ) : ℝ) / (pt (b + 1) : ℝ) = (Ub b : ℝ) + (((N - 1) % pt (b + 1) : ℕ) : ℝ) / (pt (b + 1) : ℝ) := by
                rw [hcast]; field_simp [hpt1_pos.ne']
              have h3 : (((N - 1) % pt (b + 1) : ℕ) : ℝ) / (pt (b + 1) : ℝ) < 1 := (div_lt_one hpt1_pos).mpr hmod_lt
              linarith
            have h2 : (N : ℝ) / (pt (b + 1) : ℝ) - 1 ≤ ((N - 1 : ℕ) : ℝ) / (pt (b + 1) : ℝ) := by
              have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hcast, sub_div]
              have : 1 / (pt (b + 1) : ℝ) ≤ 1 := by
                rw [div_le_one hpt1_pos]; exact_mod_cast (by have := hpt_ge_W (b + 1); omega : 1 ≤ pt (b + 1))
              linarith
            have h3 : (N : ℝ) / ((1 + 3 * κ) * (pt b : ℝ)) ≤ (N : ℝ) / (pt (b + 1) : ℝ) :=
              div_le_div_of_nonneg_left hNpos.le hpt1_pos hpt_3k
            linarith
          have hdiff_frac : (N : ℝ) / (pt b : ℝ) - (N : ℝ) / ((1 + 3 * κ) * (pt b : ℝ)) ≤
              3 * κ * ((N : ℝ) / (pt b : ℝ)) := by
            have h1pos : 0 < 1 + 3 * κ := by linarith
            have heq : (N : ℝ) / (pt b : ℝ) - (N : ℝ) / ((1 + 3 * κ) * (pt b : ℝ)) =
                (3 * κ / (1 + 3 * κ)) * ((N : ℝ) / (pt b : ℝ)) := by field_simp [hptb_pos.ne', h1pos.ne']; ring
            rw [heq]; exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith)) (by positivity)
          by_cases hle : Ub b ≤ (N - 1) / u
          · have hcast : (((N - 1) / u - Ub b : ℕ) : ℝ) = (((N - 1) / u : ℕ) : ℝ) - (Ub b : ℝ) := Nat.cast_sub hle
            have hsub : ((Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card : ℝ) ≤ (((N - 1) / u : ℕ) : ℝ) - (Ub b : ℝ) := by
              rw [← hcast]; exact_mod_cast hle_diff
            linarith
          · have : (N - 1) / u - Ub b = 0 := by omega
            have h0 : (Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card = 0 := by omega
            rw [h0, Nat.cast_zero]; positivity
        calc ‖∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖
            ≤ ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), ‖(α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), L := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
              have h1 : |α₀ m| * |β₀ u| ≤ L :=
                (mul_le_mul (hα₀ m) (hβ₀ u hu_lt_N) (abs_nonneg _) zero_le_one).trans_eq (one_mul L)
              exact (mul_le_mul h1 (hF _) (norm_nonneg _) hLpos.le).trans_eq (mul_one L)
          _ = ((Finset.Ioc (max W (Ub b)) ((N - 1) / u)).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2) * L := mul_le_mul_of_nonneg_right hcard_m hLpos.le
          _ = L * (3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2) := mul_comm _ _
      calc ‖∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖
          ≤ ∑ u ∈ Ib b, ‖∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _u ∈ Ib b, L * (3 * κ * ((N : ℝ) / (pt b : ℝ)) + 2) := Finset.sum_le_sum hper_u
        _ = ((Ib b).card : ℝ) * (L * (3 * κ * ((N : ℝ) / (pt b : ℝ)))) + 2 * L * ((Ib b).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (3 * κ * (pt b : ℝ)) * (L * (3 * κ * ((N : ℝ) / (pt b : ℝ)))) + 2 * L * ((hi b - lo b : ℕ) : ℝ) := by
            have hIb_hi : ((hi b - lo b : ℕ) : ℝ) ≤ 3 * κ * (pt b : ℝ) := by rwa [← hIb_card_eq b]
            rw [hIb_card_eq b]
            exact add_le_add (mul_le_mul_of_nonneg_right hIb_hi (by positivity)) le_rfl
        _ = 9 * L * (N : ℝ) * κ ^ 2 + 2 * L * ((hi b - lo b : ℕ) : ℝ) := by field_simp [hptb_pos.ne']; ring
    · rw [ite_eq_right hpt_lt]
      have hzero : ∀ u ∈ Ib b,
          ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u) = 0 := by
        intro u hu
        have hu_gt : pt b < u := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
        have hdiv_le : (N - 1) / u ≤ W := by
          have h1 : N / W ≤ pt b := Nat.le_of_not_lt hpt_lt
          have h2 : N < (N / W + 1) * W := by
            have := Nat.div_add_mod N W; have := Nat.mod_lt N (by omega : 0 < W); nlinarith
          have h3 : N ≤ u * W := by
            have : N / W + 1 ≤ u := by omega
            have : (N / W + 1) * W ≤ u * W := Nat.mul_le_mul_right W this; omega
          exact Nat.div_le_of_le_mul ((Nat.sub_le N 1).trans h3)
        have hempty : Finset.Ioc (max W (Ub b)) ((N - 1) / u) = ∅ := by
          ext m; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
          have := le_max_left W (Ub b); omega
        rw [hempty, Finset.sum_empty]
      rw [Finset.sum_eq_zero hzero, norm_zero]
  set S_small := (Finset.range K).filter (fun b => pt b < N / W)
  have hhi_max : ∀ b ∈ S_small, hi b ≤ 2 * (N / W) := fun b hb => by
    have hlt : pt b < N / W := (Finset.mem_filter.mp hb).2
    have h2 : pt (b + 1) ≤ 2 * pt b := ChowlaBoxRamare.geomPt_succ_le_two_mul hW4 hκ0.le (by linarith) b
    exact (min_le_left _ _).trans (by omega)
  have hsum_hi : ∑ b ∈ S_small, ((hi b - lo b : ℕ) : ℝ) ≤ 2 * ((N : ℝ) / (W : ℝ)) := by
    have h1 := sum_chain_diff_le_local lo hi
      (fun b => min_le_min_right (N - 1) (hpt_mono b (b + 1) (Nat.le_succ b)))
      (fun _ => rfl) S_small K (2 * (N / W)) (Finset.filter_subset _ _) hhi_max
    refine h1.trans ?_
    have hdiv : ((N / W : ℕ) : ℝ) ≤ (N : ℝ) / (W : ℝ) := by
      rw [le_div_iff₀ hWpos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N W)
    push_cast; linarith
  calc ‖∑ b ∈ Finset.range K, ∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u),
          (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖
      ≤ ∑ b ∈ Finset.range K, ‖∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u),
          (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.range K, if pt b < N / W then
          9 * L * (N : ℝ) * κ ^ 2 + 2 * L * ((hi b - lo b : ℕ) : ℝ) else 0 := Finset.sum_le_sum hper_b
    _ = ∑ b ∈ S_small, (9 * L * (N : ℝ) * κ ^ 2 + 2 * L * ((hi b - lo b : ℕ) : ℝ)) := by rw [← Finset.sum_filter]
    _ = (S_small.card : ℝ) * (9 * L * (N : ℝ) * κ ^ 2) + 2 * L * ∑ b ∈ S_small, ((hi b - lo b : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (K : ℝ) * (9 * L * (N : ℝ) * κ ^ 2) + 2 * L * (2 * ((N : ℝ) / (W : ℝ))) := by
        have hcard : (S_small.card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range K)
        exact add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity))
          (mul_le_mul_of_nonneg_left hsum_hi (by positivity))
    _ = 9 * L * (N : ℝ) * κ ^ 2 * (K : ℝ) + 4 * L * (N : ℝ) / (W : ℝ) := by ring

/-- Complex interior dyadic-box bound `‖S_box‖` via `ChowlaLiouvilleTop.typeII_single_dyadic_box_bound`. -/
private lemma typeII_box_bound_C {A0 A_pos : ℝ} {N z W K k : ℕ} {κ : ℝ}
    (hN : 100 ≤ N) (hW4 : 4 ≤ W) (hApos : 0 < A_pos) (hL4 : 4 ≤ Real.log (N : ℝ))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (hz_eq : z = ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - (1 / 8 : ℝ) / 16))⌋₊)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_bd : ∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime N ∧ Real.exp ((Real.log (N : ℝ)) ^ ((1 / 8 : ℝ) / 8)) < (p : ℝ) ∧ p ^ 2 ≤ W)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (N : ℝ)) ^ ((1 / 8 : ℝ) / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * Real.log (N : ℝ)⌋₊ + 1))
    (F_J F_q : ℕ → ℂ)
    (hFJ_bd : ∀ v, ‖F_J v‖ ≤ 1) (hFq_bd : ∀ q, ‖F_q q‖ ≤ 1)
    (hF_supp : ∀ v, F_J v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card)
    (hF_fac : ∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J (a * q) = F_q q)
    (hMaj :
      let L : ℝ := Real.log (N : ℝ)
      ∀ (M N' : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W ≤ M → W ≤ N' → M * N' ≤ N →
        (∀ u ∈ Finset.Ioc N' (2 * N'), ‖β u‖ ≤ L ^ (1 : ℝ)) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), β u ≠ 0 → u.Coprime N) →
        j ∈ Finset.Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMajor.majSum P N M N' z j A0 L β‖ ≤ (N : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin :
      let L : ℝ := Real.log (N : ℝ)
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime N then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m
      ∀ (M N' : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W ≤ M → W ≤ N' → M * N' ≤ N →
        (N : ℝ) / L ^ (A_pos + 5) ≤ ((M * N' : ℕ) : ℝ) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), ‖β u‖ ≤ L ^ (1 : ℝ)) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), β u ≠ 0 → u.Coprime N) →
        j ∈ Finset.Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMinor.minorSum P N M N' α β j A0 L‖ ≤ ((M * N' : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (N : ℝ)
    let pt : ℕ → ℕ := ChowlaBoxRamare.geomPt W κ
    let Ib : ℕ → Finset ℕ := fun b => (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N)
    let Ub : ℕ → ℕ := fun b => (N - 1) / pt (b + 1)
    let T_b : ℕ → ℕ := fun b => if W ≤ Ub b then Nat.log 2 (Ub b / W) else 0
    let u_seq : ℕ → ℕ → ℕ := fun b t => Ub b / 2 ^ t
    let α₀ : ℕ → ℝ := fun m => if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0
    let β₀ : ℕ → ℝ := fun u => if u.Coprime N ∧ ChowlaCore.isRough z u then
      ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0
    ‖∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
      ∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
        ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)‖ ≤
      (K : ℝ) * (2 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (N : ℝ) * L ^ (-A_pos / 2) +
         8 * (k : ℝ) * L * (N : ℝ) / Real.exp (L ^ ((1 / 8 : ℝ) / 8)) +
         (N : ℝ) * L ^ (1 - A_pos - 5)) := by
  intro L pt Ib Ub T_b u_seq α₀ β₀
  have hLpos : 0 < L := by linarith
  have hW1 : 1 ≤ W := by omega
  have hpt_mono : ∀ a b, a ≤ b → pt a ≤ pt b := fun a b hab => ChowlaBoxRamare.geomPt_mono hκ0.le hab
  have hpt_ge_W : ∀ b, W ≤ pt b := fun b => by
    have := hpt_mono 0 b (Nat.zero_le b); dsimp only [pt] at this; rwa [ChowlaBoxRamare.geomPt_zero] at this
  have hβ₀_bd : ∀ u, u < N → |β₀ u| ≤ L := fun u hu => by
    dsimp only [β₀]; split_ifs with hc
    · have hu1 : 1 ≤ u := hc.2.1
      have hnn : 0 ≤ ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      rw [abs_of_nonneg hnn]
      calc _ ≤ ∑ r ∈ u.divisors, ArithmeticFunction.vonMangoldt r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log (u : ℝ) := ArithmeticFunction.vonMangoldt_sum
        _ ≤ L := Real.log_le_log (Nat.cast_pos.mpr hu1) (by exact_mod_cast hu.le)
    · simp [hLpos.le]
  set boxBd : ℝ :=
    6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (N : ℝ) * L ^ (-A_pos / 2) +
    8 * (k : ℝ) * L * (N : ℝ) / Real.exp (L ^ ((1 / 8 : ℝ) / 8)) +
    (N : ℝ) * L ^ (1 - A_pos - 5)
  have hboxBd_nn : 0 ≤ boxBd := by dsimp [boxBd]; positivity
  have hTb_le : ∀ b, (T_b b : ℝ) ≤ 2 * L := fun b => by
    dsimp only [T_b]; split_ifs
    · have hle : Ub b / W ≤ N := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le N 1))
      have hlog_le : Nat.log 2 (Ub b / W) ≤ Nat.log 2 N := Nat.log_mono_right hle
      have h2pow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
      rw [Real.log_pow] at hlog
      have h2 := log_two_gt_half
      have hN2 : (Nat.log 2 N : ℝ) ≤ 2 * L := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
      exact (Nat.cast_le.mpr hlog_le).trans hN2
    · simp; positivity
  have hper_bt : ∀ b ∈ Finset.range K, ∀ t ∈ Finset.range (T_b b),
      ‖∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
        ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)‖ ≤ boxBd := by
    intro b _ t ht
    have ht_lt : t < T_b b := Finset.mem_range.mp ht
    have hd := (ChowlaLiouvilleTop.dyadic_halving_decomp W (Ub b) hW1 (fun _ => (0 : ℂ))).1 t ht_lt
    set M_t := u_seq b (t + 1)
    set N_b := pt b
    have hMt_ge_W : W ≤ M_t := hd.1
    have h2Mt_le : 2 * M_t ≤ Ub b := hd.2
    have hNb_ge_W : W ≤ N_b := hpt_ge_W b
    have hMN_le : M_t * N_b ≤ N := by
      have h1 : M_t * N_b ≤ Ub b * pt (b + 1) := Nat.mul_le_mul (by omega) (hpt_mono b (b + 1) (Nat.le_succ b))
      have h2 : Ub b * pt (b + 1) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (pt (b + 1))
      omega
    let β_b : ℕ → ℂ := fun u => if u ∈ Ib b then (β₀ u : ℂ) else 0
    have hβ_bd : ∀ u ∈ Finset.Ioc N_b (2 * N_b), ‖β_b u‖ ≤ L ^ (1 : ℝ) := by
      intro u _; rw [Real.rpow_one]; dsimp only [β_b]; split_ifs with huIb
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact hβ₀_bd u (Finset.mem_filter.mp huIb).2
      · simp [hLpos.le]
    have hβ_cop : ∀ u ∈ Finset.Ioc N_b (2 * N_b), β_b u ≠ 0 → u.Coprime N := by
      intro u _ hne; dsimp only [β_b] at hne; split_ifs at hne
      · dsimp only [β₀] at hne; by_contra hnc; simp [hnc] at hne
      · exact (hne rfl).elim
    have hmn_lt : ∀ m ∈ Finset.Ioc M_t (2 * M_t), ∀ u ∈ Finset.Ioc N_b (2 * N_b), β_b u ≠ 0 → m * u < N := by
      intro m hm u _ hne; dsimp only [β_b] at hne
      by_cases huIb : u ∈ Ib b
      · have hm_le : m ≤ Ub b := (Finset.mem_Ioc.mp hm).2.trans h2Mt_le
        have hu_le : u ≤ pt (b + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp huIb).1).2
        have h1 : m * u ≤ Ub b * pt (b + 1) := Nat.mul_le_mul hm_le hu_le
        have h2 : Ub b * pt (b + 1) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (pt (b + 1))
        omega
      · rw [ite_eq_right huIb] at hne; exact (hne rfl).elim
    have hbox_C := ChowlaLiouvilleTop.typeII_single_dyadic_box_bound
      (ε := 1 / 8) (A0 := A0) (A_pos := A_pos) (C_beta := 1)
      (H := N) (h := N) (M := M_t) (N := N_b) (k := k)
      (by norm_num) hN (by omega) (by omega) (by omega) hMN_le hApos (by norm_num) P hV_bd
      (fun i p hp => ⟨(hpool_hi i p hp).1, (hpool_hi i p hp).2.1, (hpool_hi i p hp).2.2.trans hMt_ge_W⟩)
      hpMin4 ha_lt β_b F_J F_q hβ_bd hmn_lt hFJ_bd hFq_bd hF_supp hF_fac
      (fun j hj => by rw [← hz_eq]; exact hMaj M_t N_b β_b j hMt_ge_W hNb_ge_W hMN_le hβ_bd hβ_cop hj)
      (fun hMN_big j hj => by rw [← hz_eq]; exact hMin M_t N_b β_b j hMt_ge_W hNb_ge_W hMN_le hMN_big hβ_bd hβ_cop hj)
    dsimp only at hbox_C
    rw [← hz_eq, Real.rpow_one] at hbox_C
    have hsum_eq :
        (∑ m ∈ Finset.Ioc M_t (2 * M_t), ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) =
        ∑ m ∈ Finset.Ioc M_t (2 * M_t), ∑ u ∈ Finset.Ioc N_b (2 * N_b),
          ((if m.Coprime N then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
            GoldbachQuasiRh.q25 z m) * β_b u * F_J (N - m * u) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hα_eq : (α₀ m : ℂ) =
          (if m.Coprime N then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
            GoldbachQuasiRh.q25 z m := by
        dsimp only [α₀, ChowlaCore.isRough, GoldbachQuasiRh.q25]
        by_cases h1 : m.Coprime N
        · by_cases h2 : ∀ p ∈ m.primeFactors, z < p
          · simp only [eq_true h1, eq_true hm1, eq_true h2, and_self, ↓reduceIte, one_mul, mul_one]; push_cast; rfl
          · simp only [eq_true h1, eq_true hm1, eq_false h2, and_false, ↓reduceIte, mul_zero, Complex.ofReal_zero]
        · simp only [eq_false h1, false_and, ↓reduceIte, zero_mul, Complex.ofReal_zero]
      have hIb_sub : Ib b ⊆ Finset.Ioc N_b (2 * N_b) := by
        intro u hu
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1 with ⟨hlo, hhi⟩
        have h2 : pt (b + 1) ≤ 2 * pt b := ChowlaBoxRamare.geomPt_succ_le_two_mul hW4 hκ0.le (by linarith) b
        exact Finset.mem_Ioc.mpr ⟨hlo, hhi.trans h2⟩
      rw [← Finset.sum_subset hIb_sub]
      · refine Finset.sum_congr rfl fun u hu => by rw [hα_eq]; dsimp only [β_b]; rw [ite_eq_left hu]
      · intro u _ hunot; dsimp only [β_b]; rw [ite_eq_right hunot]; ring
    rw [hsum_eq]; exact hbox_C
  calc ‖∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
          ∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
            ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)‖
      ≤ ∑ b ∈ Finset.range K, ‖∑ t ∈ Finset.range (T_b b),
          ∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
            ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
          ‖∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
            ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.range K, ∑ _t ∈ Finset.range (T_b b), boxBd :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun t ht => hper_bt b hb t ht
    _ = ∑ b ∈ Finset.range K, (T_b b : ℝ) * boxBd := by simp
    _ ≤ ∑ _b ∈ Finset.range K, (2 * L) * boxBd :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hTb_le b) hboxBd_nn
    _ = (K : ℝ) * (2 * L) * boxBd := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Complex odd-singleton bound `‖S_odd‖ ≤ 2 * L^2 * N / W`. -/
private lemma typeII_odd_bound_C {N W K : ℕ} {κ : ℝ}
    (hN : 100 ≤ N) (hW4 : 4 ≤ W) (hL4 : 4 ≤ Real.log (N : ℝ)) (hκ0 : 0 < κ)
    (α₀ β₀ : ℕ → ℝ) (hα₀ : ∀ m, |α₀ m| ≤ 1) (hβ₀ : ∀ u, u < N → |β₀ u| ≤ Real.log (N : ℝ))
    (F : ℕ → ℂ) (hF : ∀ v, ‖F v‖ ≤ 1) :
    let L : ℝ := Real.log (N : ℝ)
    let pt : ℕ → ℕ := ChowlaBoxRamare.geomPt W κ
    let Ib : ℕ → Finset ℕ := fun b => (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N)
    let Ub : ℕ → ℕ := fun b => (N - 1) / pt (b + 1)
    let T_b : ℕ → ℕ := fun b => if W ≤ Ub b then Nat.log 2 (Ub b / W) else 0
    let u_seq : ℕ → ℕ → ℕ := fun b t => Ub b / 2 ^ t
    ‖∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
      if Odd (u_seq b t) then ∑ u ∈ Ib b, (α₀ (u_seq b t) : ℂ) * (β₀ u : ℂ) * F (N - u_seq b t * u) else 0‖ ≤
      2 * L ^ 2 * (N : ℝ) / (W : ℝ) := by
  intro L pt Ib Ub T_b u_seq
  have hLpos : 0 < L := by linarith
  have hW1 : 1 ≤ W := by omega
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt_mono : ∀ a b, a ≤ b → pt a ≤ pt b := fun a b hab => ChowlaBoxRamare.geomPt_mono hκ0.le hab
  let lo : ℕ → ℕ := fun b => min (pt b) (N - 1)
  let hi : ℕ → ℕ := fun b => min (pt (b + 1)) (N - 1)
  have hIb_card_eq : ∀ b, (Ib b).card = hi b - lo b := fun b => by
    have hEq : Ib b = Finset.Ioc (lo b) (hi b) := by
      ext u; simp only [Ib, lo, hi, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]; omega
    rw [hEq, Nat.card_Ioc]
  have hTb_le : ∀ b, (T_b b : ℝ) ≤ 2 * L := fun b => by
    dsimp only [T_b]; split_ifs
    · have hle : Ub b / W ≤ N := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le N 1))
      have hlog_le : Nat.log 2 (Ub b / W) ≤ Nat.log 2 N := Nat.log_mono_right hle
      have h2pow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
      rw [Real.log_pow] at hlog
      have h2 := log_two_gt_half
      have hN2 : (Nat.log 2 N : ℝ) ≤ 2 * L := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
      exact (Nat.cast_le.mpr hlog_le).trans hN2
    · simp; positivity
  set S_act := (Finset.range K).filter (fun b => W ≤ Ub b)
  have hhi_max : ∀ b ∈ S_act, hi b ≤ N / W := fun b hb => by
    have hWUb : W ≤ Ub b := (Finset.mem_filter.mp hb).2
    have h1 : W * pt (b + 1) ≤ Ub b * pt (b + 1) := Nat.mul_le_mul_right _ hWUb
    have h2 : Ub b * pt (b + 1) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (pt (b + 1))
    have h3 : pt (b + 1) ≤ N / W := (Nat.le_div_iff_mul_le hW1).mpr (by rw [mul_comm]; omega)
    exact (min_le_left _ _).trans h3
  have hsum_hi : ∑ b ∈ S_act, ((hi b - lo b : ℕ) : ℝ) ≤ (N : ℝ) / (W : ℝ) := by
    have h1 := sum_chain_diff_le_local lo hi
      (fun b => min_le_min_right (N - 1) (hpt_mono b (b + 1) (Nat.le_succ b)))
      (fun _ => rfl) S_act K (N / W) (Finset.filter_subset _ _) hhi_max
    refine h1.trans ?_
    rw [le_div_iff₀ hWpos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N W)
  have hper_b : ∀ b ∈ Finset.range K,
      ‖∑ t ∈ Finset.range (T_b b),
        if Odd (u_seq b t) then ∑ u ∈ Ib b, (α₀ (u_seq b t) : ℂ) * (β₀ u : ℂ) * F (N - u_seq b t * u) else 0‖ ≤
      if W ≤ Ub b then (2 * L ^ 2) * ((hi b - lo b : ℕ) : ℝ) else 0 := by
    intro b _
    by_cases hWUb : W ≤ Ub b
    · rw [ite_eq_left hWUb]
      have hper_t : ∀ t ∈ Finset.range (T_b b),
          ‖if Odd (u_seq b t) then ∑ u ∈ Ib b, (α₀ (u_seq b t) : ℂ) * (β₀ u : ℂ) * F (N - u_seq b t * u) else 0‖ ≤
          L * ((Ib b).card : ℝ) := by
        intro t _; split_ifs
        · calc _ ≤ ∑ u ∈ Ib b, ‖(α₀ (u_seq b t) : ℂ) * (β₀ u : ℂ) * F (N - u_seq b t * u)‖ := norm_sum_le _ _
            _ ≤ ∑ _u ∈ Ib b, L := Finset.sum_le_sum fun u hu => by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                have h1 : |α₀ (u_seq b t)| * |β₀ u| ≤ L :=
                  (mul_le_mul (hα₀ _) (hβ₀ u (Finset.mem_filter.mp hu).2) (abs_nonneg _) zero_le_one).trans_eq (one_mul L)
                exact (mul_le_mul h1 (hF _) (norm_nonneg _) hLpos.le).trans_eq (mul_one L)
            _ = L * ((Ib b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        · simp; positivity
      calc _ ≤ ∑ t ∈ Finset.range (T_b b), ‖if Odd (u_seq b t) then
              ∑ u ∈ Ib b, (α₀ (u_seq b t) : ℂ) * (β₀ u : ℂ) * F (N - u_seq b t * u) else 0‖ := norm_sum_le _ _
        _ ≤ ∑ _t ∈ Finset.range (T_b b), L * ((Ib b).card : ℝ) := Finset.sum_le_sum hper_t
        _ = (T_b b : ℝ) * (L * ((Ib b).card : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * L) * (L * ((hi b - lo b : ℕ) : ℝ)) := by
            rw [hIb_card_eq b]; exact mul_le_mul_of_nonneg_right (hTb_le b) (by positivity)
        _ = (2 * L ^ 2) * ((hi b - lo b : ℕ) : ℝ) := by ring
    · rw [ite_eq_right hWUb]
      have h0 : T_b b = 0 := by simp [T_b, hWUb]
      rw [h0, Finset.range_zero, Finset.sum_empty, norm_zero]
  calc _ ≤ ∑ b ∈ Finset.range K, ‖∑ t ∈ Finset.range (T_b b),
          if Odd (u_seq b t) then ∑ u ∈ Ib b, (α₀ (u_seq b t) : ℂ) * (β₀ u : ℂ) * F (N - u_seq b t * u) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.range K, if W ≤ Ub b then (2 * L ^ 2) * ((hi b - lo b : ℕ) : ℝ) else 0 := Finset.sum_le_sum hper_b
    _ = ∑ b ∈ S_act, (2 * L ^ 2) * ((hi b - lo b : ℕ) : ℝ) := by rw [← Finset.sum_filter]
    _ = (2 * L ^ 2) * ∑ b ∈ S_act, ((hi b - lo b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * L ^ 2) * ((N : ℝ) / (W : ℝ)) := mul_le_mul_of_nonneg_left hsum_hi (by positivity)
    _ = 2 * L ^ 2 * (N : ℝ) / (W : ℝ) := by ring

/-- Complex bottom-remainder bound `‖S_bot‖` directly from per-block `hSbot`. -/
private lemma typeII_sbot_bound_C {N z W K : ℕ} {κ A_sbot : ℝ}
    (hW1 : 1 ≤ W) (hκ0 : 0 < κ) (F : ℕ → ℂ)
    (hSbot : ∀ (uT lo hi : ℕ), uT ≤ 2 * W → W ≤ lo → lo ≤ hi → uT * hi < N →
      let α₀ : ℕ → ℝ := fun m => if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0
      let β₀ : ℕ → ℝ := fun u => if u.Coprime N ∧ ChowlaCore.isRough z u then
        ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0
      ‖∑ m ∈ Finset.Ioc W uT, ∑ u ∈ Finset.Ioc lo hi, (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖ ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ A_sbot) :
    let pt : ℕ → ℕ := ChowlaBoxRamare.geomPt W κ
    let Ib : ℕ → Finset ℕ := fun b => (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N)
    let Ub : ℕ → ℕ := fun b => (N - 1) / pt (b + 1)
    let T_b : ℕ → ℕ := fun b => if W ≤ Ub b then Nat.log 2 (Ub b / W) else 0
    let u_seq : ℕ → ℕ → ℕ := fun b t => Ub b / 2 ^ t
    let α₀ : ℕ → ℝ := fun m => if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0
    let β₀ : ℕ → ℝ := fun u => if u.Coprime N ∧ ChowlaCore.isRough z u then
      ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0
    ‖∑ b ∈ Finset.range K, ∑ m ∈ Finset.Ioc W (u_seq b (T_b b)),
      ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖ ≤
      (K : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_sbot) := by
  intro pt Ib Ub T_b u_seq α₀ β₀
  have hpt_mono : ∀ a b, a ≤ b → pt a ≤ pt b := fun a b hab => ChowlaBoxRamare.geomPt_mono hκ0.le hab
  have hpt_ge_W : ∀ b, W ≤ pt b := fun b => by
    have := hpt_mono 0 b (Nat.zero_le b); dsimp only [pt] at this; rwa [ChowlaBoxRamare.geomPt_zero] at this
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b ∈ Finset.range K, ‖∑ m ∈ Finset.Ioc W (u_seq b (T_b b)), ∑ u ∈ Ib b,
          (α₀ m : ℂ) * (β₀ u : ℂ) * F (N - m * u)‖
      ≤ ∑ _b ∈ Finset.range K, ((N : ℝ) / (Real.log (N : ℝ)) ^ A_sbot) := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hgt : W < u_seq b (T_b b)
        · have hWUb : W ≤ Ub b := by
            by_contra hlt
            have h0 : T_b b = 0 := by simp [T_b, hlt]
            dsimp only [u_seq] at hgt; rw [h0, pow_zero, Nat.div_one] at hgt; omega
          have huT_le : u_seq b (T_b b) ≤ 2 * W :=
            ((ChowlaLiouvilleTop.dyadic_halving_decomp W (Ub b) hW1 (fun _ => (0 : ℂ))).2.1 hWUb).2.le
          have huT_Ub : u_seq b (T_b b) ≤ Ub b := Nat.div_le_self _ _
          have huT_hi : u_seq b (T_b b) * pt (b + 1) < N := by
            have h1 : u_seq b (T_b b) * pt (b + 1) ≤ Ub b * pt (b + 1) := Nat.mul_le_mul_right _ huT_Ub
            have h2 : Ub b * pt (b + 1) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (pt (b + 1))
            have hN1 : 1 ≤ N := by
              have h3 : W * pt (b + 1) ≤ Ub b * pt (b + 1) := Nat.mul_le_mul_right _ hWUb
              have h4 : 1 ≤ W * pt (b + 1) := Nat.mul_pos hW1 (by have := hpt_ge_W (b + 1); omega)
              omega
            omega
          have hIb_eq : Ib b = Finset.Ioc (pt b) (pt (b + 1)) := by
            ext u; simp only [Ib, Finset.mem_filter, Finset.mem_Ioc, and_iff_left_iff_imp]
            intro hu
            have h1 : pt (b + 1) ≤ u_seq b (T_b b) * pt (b + 1) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          rw [hIb_eq]
          exact hSbot (u_seq b (T_b b)) (pt b) (pt (b + 1)) huT_le (hpt_ge_W b) (hpt_mono b (b + 1) (Nat.le_succ b)) huT_hi
        · have hemp : Finset.Ioc W (u_seq b (T_b b)) = ∅ := Finset.Ioc_eq_empty hgt
          rw [hemp, Finset.sum_empty, norm_zero]
          by_cases hN0 : N = 0
          · subst hN0; simp
          · have hLnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hN0)
            exact div_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hLnn A_sbot)
    _ = (K : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_sbot) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Full complex Type II bilinear bound for a fixed `(J, Avoid)` pattern. -/
private lemma typeII_vaughan_z_bound {A0 A_pos A_box A_sbot : ℝ} {N z W k : ℕ}
    (hN : 100 ≤ N) (hW4 : 4 ≤ W) (hApos : 0 < A_pos) (hAbox : 1 ≤ A_box)
    (hL4 : 4 ≤ Real.log (N : ℝ)) (hκW : 2 / (W : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ A_box)
    (hz_eq : z = ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - (1 / 8 : ℝ) / 16))⌋₊)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_bd : ∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime N ∧ Real.exp ((Real.log (N : ℝ)) ^ ((1 / 8 : ℝ) / 8)) < (p : ℝ) ∧ p ^ 2 ≤ W)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (N : ℝ)) ^ ((1 / 8 : ℝ) / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * Real.log (N : ℝ)⌋₊ + 1))
    (F_J F_q : ℕ → ℂ)
    (hFJ_bd : ∀ v, ‖F_J v‖ ≤ 1) (hFq_bd : ∀ q, ‖F_q q‖ ≤ 1)
    (hF_supp : ∀ v, F_J v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card)
    (hF_fac : ∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F_J (a * q) = F_q q)
    (hSbot : ∀ (uT lo hi : ℕ), uT ≤ 2 * W → W ≤ lo → lo ≤ hi → uT * hi < N →
      let α₀ : ℕ → ℝ := fun m => if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0
      let β₀ : ℕ → ℝ := fun u => if u.Coprime N ∧ ChowlaCore.isRough z u then
        ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0
      ‖∑ m ∈ Finset.Ioc W uT, ∑ u ∈ Finset.Ioc lo hi, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)‖ ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ A_sbot)
    (hMaj :
      let L : ℝ := Real.log (N : ℝ)
      ∀ (M N' : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W ≤ M → W ≤ N' → M * N' ≤ N →
        (∀ u ∈ Finset.Ioc N' (2 * N'), ‖β u‖ ≤ L ^ (1 : ℝ)) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), β u ≠ 0 → u.Coprime N) →
        j ∈ Finset.Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMajor.majSum P N M N' z j A0 L β‖ ≤ (N : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin :
      let L : ℝ := Real.log (N : ℝ)
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime N then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m
      ∀ (M N' : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W ≤ M → W ≤ N' → M * N' ≤ N →
        (N : ℝ) / L ^ (A_pos + 5) ≤ ((M * N' : ℕ) : ℝ) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), ‖β u‖ ≤ L ^ (1 : ℝ)) →
        (∀ u ∈ Finset.Ioc N' (2 * N'), β u ≠ 0 → u.Coprime N) →
        j ∈ Finset.Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMinor.minorSum P N M N' α β j A0 L‖ ≤ ((M * N' : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (N : ℝ)
    let κ : ℝ := 1 / L ^ A_box
    let K : ℕ := ⌈L / Real.log (1 + κ)⌉₊ + 1
    let α₀ : ℕ → ℝ := fun m => if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0
    let β₀ : ℕ → ℝ := fun u => if u.Coprime N ∧ ChowlaCore.isRough z u then
      ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0
    ‖∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
      (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)‖ ≤
      (9 * L * (N : ℝ) * κ ^ 2 * (K : ℝ) + 4 * L * (N : ℝ) / (W : ℝ)) +
      ((K : ℝ) * (2 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (N : ℝ) * L ^ (-A_pos / 2) +
         8 * (k : ℝ) * L * (N : ℝ) / Real.exp (L ^ ((1 / 8 : ℝ) / 8)) +
         (N : ℝ) * L ^ (1 - A_pos - 5))) +
      (2 * L ^ 2 * (N : ℝ) / (W : ℝ)) +
      (K : ℝ) * ((N : ℝ) / L ^ A_sbot) := by
  intro L κ K α₀ β₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hW1 : 1 ≤ W := by omega
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 / 4 := by
    dsimp [κ]
    have h4 : (4 : ℝ) ≤ L ^ A_box :=
      (Real.rpow_one 4).symm.le.trans ((Real.rpow_le_rpow (by norm_num) hL4 zero_le_one).trans
        (Real.rpow_le_rpow_of_exponent_le hL1 hAbox))
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hα₀_bd : ∀ m, |α₀ m| ≤ 1 := fun m => by
    dsimp only [α₀]; split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    · simp
  have hβ₀_bd : ∀ u, u < N → |β₀ u| ≤ L := fun u hu => by
    dsimp only [β₀]; split_ifs with hc
    · have hu1 : 1 ≤ u := hc.2.1
      have hnn : 0 ≤ ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      rw [abs_of_nonneg hnn]
      calc _ ≤ ∑ r ∈ u.divisors, ArithmeticFunction.vonMangoldt r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log (u : ℝ) := ArithmeticFunction.vonMangoldt_sum
        _ ≤ L := Real.log_le_log (Nat.cast_pos.mpr hu1) (by exact_mod_cast hu.le)
    · simp [hLpos.le]
  let pt : ℕ → ℕ := ChowlaBoxRamare.geomPt W κ
  have hN_le_ptK : N - 1 ≤ pt K := by
    have hlog1 : 0 < Real.log (1 + κ) := Real.log_pos (by linarith)
    have hK_ge : L / Real.log (1 + κ) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (L / Real.log (1 + κ))]
    have hpow : (N : ℝ) ≤ (1 + κ) ^ K := by
      have h1 : L ≤ (K : ℝ) * Real.log (1 + κ) := (div_le_iff₀ hlog1).mp hK_ge
      calc (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
        _ ≤ Real.exp ((K : ℝ) * Real.log (1 + κ)) := Real.exp_le_exp.mpr h1
        _ = (1 + κ) ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    unfold pt ChowlaBoxRamare.geomPt
    refine Nat.le_floor ?_
    have hW1R : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    have h1 : (N : ℝ) ≤ (W : ℝ) * (1 + κ) ^ K := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) K]
    exact (show ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.sub_le N 1).trans h1
  let Ib : ℕ → Finset ℕ := fun b => (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N)
  let Ub : ℕ → ℕ := fun b => (N - 1) / pt (b + 1)
  let T_b : ℕ → ℕ := fun b => if W ≤ Ub b then Nat.log 2 (Ub b / W) else 0
  let u_seq : ℕ → ℕ → ℕ := fun b t => Ub b / 2 ^ t
  -- Exact complex decomposition into S_bdry + S_box + S_odd + S_bot
  have hdecomp :
      (∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
        (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) =
      (∑ b ∈ Finset.range K, ∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u),
        (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) +
      (∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
        ∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
          ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) +
      (∑ b ∈ Finset.range K, ∑ t ∈ Finset.range (T_b b),
        if Odd (u_seq b t) then ∑ u ∈ Ib b, (α₀ (u_seq b t) : ℂ) * (β₀ u : ℂ) * F_J (N - u_seq b t * u) else 0) +
      (∑ b ∈ Finset.range K, ∑ m ∈ Finset.Ioc W (u_seq b (T_b b)),
        ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) := by
    have hswap : (∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
          (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) =
        ∑ u ∈ Finset.Ioc W (N - 1), ∑ m ∈ Finset.Ioc W ((N - 1) / u),
          (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u) := by
      have hIoo : Finset.Ioo W N = Finset.Ioc W (N - 1) := by ext x; simp only [Finset.mem_Ioo, Finset.mem_Ioc]; omega
      rw [hIoo]
      simp_rw [Finset.sum_filter (s := Finset.Ioc W (N - 1))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      have hu_pos : 0 < u := by have := (Finset.mem_Ioc.mp hu).1; omega
      ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hWm, _⟩, hmu⟩; exact ⟨hWm, (Nat.le_div_iff_mul_le hu_pos).mpr (by omega)⟩
      · rintro ⟨hWm, hmdiv⟩
        have hmul : m * u ≤ N - 1 := (Nat.le_div_iff_mul_le hu_pos).mp hmdiv
        exact ⟨⟨hWm, le_trans (Nat.le_mul_of_pos_right m hu_pos) hmul⟩, by omega⟩
    rw [hswap]
    have hpart := ChowlaBoxRamare.Ioc_partition_geomPt hκ0.le hN_le_ptK
      (fun u => ∑ m ∈ Finset.Ioc W ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u))
    rw [hpart]
    have hfilt_Ib : ∀ b, (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u ≤ N - 1) = Ib b := fun b => by
      ext u; simp only [Ib, Finset.mem_filter, Finset.mem_Ioc]; omega
    have h1 : ∀ b ∈ Finset.range K,
        (∑ u ∈ (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u ≤ N - 1),
          ∑ m ∈ Finset.Ioc W ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) =
        (∑ u ∈ Ib b, ∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) +
        (∑ m ∈ Finset.Ioc W (Ub b), ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) := by
      intro b _
      rw [hfilt_Ib b]
      have hsp : ∀ u ∈ Ib b,
          (∑ m ∈ Finset.Ioc W ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) =
          (∑ m ∈ Finset.Ioc (max W (Ub b)) ((N - 1) / u), (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) +
          (∑ m ∈ Finset.Ioc W (Ub b), (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) := by
        intro u hu
        have hu_le : u ≤ pt (b + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).2
        have hu_pos : 0 < u := by
          have := ChowlaBoxRamare.geomPt_mono (W := W) hκ0.le (Nat.zero_le b)
          rw [ChowlaBoxRamare.geomPt_zero] at this
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1; omega
        have hUb_le : Ub b ≤ (N - 1) / u := Nat.div_le_div_left hu_le hu_pos
        by_cases hWUb : W ≤ Ub b
        · rw [max_eq_right hWUb, add_comm]
          have hdisj : Disjoint (Finset.Ioc W (Ub b)) (Finset.Ioc (Ub b) ((N - 1) / u)) :=
            Finset.disjoint_left.mpr fun m h1 h2 => by
              have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
          have hunion : Finset.Ioc W ((N - 1) / u) = Finset.Ioc W (Ub b) ∪ Finset.Ioc (Ub b) ((N - 1) / u) := by
            ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
          rw [hunion, Finset.sum_union hdisj]
        · rw [max_eq_left (by omega), Finset.Ioc_eq_empty_of_le (a := W) (b := Ub b) (by omega), Finset.sum_empty, add_zero]
      rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
      congr 1; exact Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have h2 : ∀ b ∈ Finset.range K,
        (∑ m ∈ Finset.Ioc W (Ub b), ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) =
        (∑ t ∈ Finset.range (T_b b), ∑ m ∈ Finset.Ioc (u_seq b (t + 1)) (2 * u_seq b (t + 1)),
          ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) +
        (∑ t ∈ Finset.range (T_b b), if Odd (u_seq b t) then
          ∑ u ∈ Ib b, (α₀ (u_seq b t) : ℂ) * (β₀ u : ℂ) * F_J (N - u_seq b t * u) else 0) +
        (∑ m ∈ Finset.Ioc W (u_seq b (T_b b)), ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u)) := by
      intro b _
      exact (ChowlaLiouvilleTop.dyadic_halving_decomp W (Ub b) hW1
        (fun m => ∑ u ∈ Ib b, (α₀ m : ℂ) * (β₀ u : ℂ) * F_J (N - m * u))).2.2
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  rw [hdecomp]
  have hb1 := typeII_bdry_bound_C (K := K) hN hW4 hLpos hκ0 hκ1 hκW α₀ β₀ hα₀_bd hβ₀_bd F_J hFJ_bd
  have hb2 := typeII_box_bound_C (A0 := A0) (A_pos := A_pos) (z := z) (K := K) hN hW4 hApos hL4 hκ0 hκ1 hz_eq
    P hV_bd hpool_hi hpMin4 ha_lt F_J F_q hFJ_bd hFq_bd hF_supp hF_fac hMaj hMin
  have hb3 := typeII_odd_bound_C (K := K) hN hW4 hL4 hκ0 α₀ β₀ hα₀_bd hβ₀_bd F_J hFJ_bd
  have hb4 := typeII_sbot_bound_C (z := z) (K := K) (A_sbot := A_sbot) hW1 hκ0 F_J hSbot
  dsimp only at hb1 hb2 hb3 hb4
  have htri : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d =>
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  exact (htri _ _ _ _).trans (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4)

/-- First half of `typeII_combine_real` (boundary, `W`-tail, and box major/minor polynomial terms). -/
private lemma typeII_combine_real_a {N L W K κ fl : ℝ} {k : ℕ}
    (hNpos : 0 < N) (hL10000 : 10000 ≤ L) (hW_ge_half : Real.exp (L / 40) / 2 ≤ W)
    (hκ_eq : κ = 1 / L ^ (25 : ℝ)) (hK_le : K ≤ 4 * L ^ (26 : ℝ)) (_hK_nn : 0 ≤ K)
    (hfl_nn : 0 ≤ fl) (hfl_le : fl ≤ 3 * L) (hL_3k : 4000 * (3 : ℝ) ^ k ≤ L)
    (hexp_40 : 1024 * L ^ (45 : ℝ) ≤ Real.exp (L / 40)) :
    (9 * L * N * κ ^ 2 * K + 4 * L * N / W) +
    K * (2 * L) * (6 * fl * (3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2)) +
    (2 * L ^ 2 * N / W) ≤ 4 * ((N / L ^ (15 : ℝ)) / 8) := by
  have hLpos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge_half
  set tgt : ℝ := N / L ^ (15 : ℝ)
  have hKL2 : K * (2 * L) ≤ 8 * L ^ (27 : ℝ) := by
    calc K * (2 * L) ≤ (4 * L ^ (26 : ℝ)) * (2 * L) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 8 * (L ^ (26 : ℝ) * L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 8 * L ^ (27 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
  have hNW : 4 * L ^ 2 * N / W ≤ tgt / 8 := by
    have h1 : 4 * L ^ 2 * N / W ≤ 8 * L ^ 2 * N / Real.exp (L / 40) := by
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 * L ^ 2 * N by positivity)
        (by positivity : 0 < Real.exp (L / 40) / 2) hW_ge_half
      exact hdiv.trans_eq (by ring)
    refine h1.trans ?_
    dsimp only [tgt]; rw [div_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hpow : L ^ 2 * L ^ (15 : ℝ) = L ^ (17 : ℝ) := by rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; norm_num
    have h64 : 64 * L ^ (17 : ℝ) ≤ Real.exp (L / 40) :=
      (mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by positivity) (by norm_num)).trans hexp_40
    have hmul := mul_le_mul_of_nonneg_left h64 hNpos.le
    calc 8 * L ^ 2 * N * (L ^ (15 : ℝ) * 8) = N * (64 * L ^ (17 : ℝ)) := by rw [← hpow]; ring
      _ ≤ N * Real.exp (L / 40) := hmul
  have h1 : 9 * L * N * κ ^ 2 * K ≤ tgt / 8 := by
    have hκ2 : κ ^ 2 = L ^ (-50 : ℝ) := by
      rw [hκ_eq, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_neg hLpos.le]; norm_num
    have ha : 9 * L * N * κ ^ 2 * K ≤ 36 * N * L ^ (-23 : ℝ) := by
      rw [hκ2]
      have hmul := mul_le_mul_of_nonneg_left hK_le (show (0 : ℝ) ≤ 9 * L * N * L ^ (-50 : ℝ) by positivity)
      have hpow : L * L ^ (-50 : ℝ) * L ^ (26 : ℝ) = L ^ (-23 : ℝ) := by
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
      calc 9 * L * N * L ^ (-50 : ℝ) * K ≤ 9 * L * N * L ^ (-50 : ℝ) * (4 * L ^ (26 : ℝ)) := hmul
        _ = 36 * N * L ^ (-23 : ℝ) := by rw [← hpow]; ring
    refine ha.trans ?_
    dsimp only [tgt]; rw [div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (-23 : ℝ) * L ^ (15 : ℝ) = L ^ (-8 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    have h288 : 288 * L ^ (-8 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
      exact (by linarith only [hL10000] : (288 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
    have hmul := mul_le_mul_of_nonneg_left h288 hNpos.le
    calc 36 * N * L ^ (-23 : ℝ) * (L ^ (15 : ℝ) * 8) = N * (288 * L ^ (-8 : ℝ)) := by rw [← hpow]; ring
      _ ≤ N * 1 := hmul
      _ = N := mul_one N
  have h2 : 4 * L * N / W ≤ tgt / 8 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hL1] : 4 * L ≤ 4 * L ^ 2) hNpos.le) hWpos.le).trans hNW
  have h3 : K * (2 * L) * (6 * fl * (3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2)) ≤ tgt / 8 := by
    have ha : K * (2 * L) * (6 * fl) ≤ 144 * L ^ (28 : ℝ) := by
      have h := mul_le_mul hKL2 (mul_le_mul_of_nonneg_left hfl_le (by norm_num : (0 : ℝ) ≤ 6)) (by positivity) (by positivity)
      have hpow : L ^ (27 : ℝ) * L = L ^ (28 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; norm_num
      calc K * (2 * L) * (6 * fl) ≤ (8 * L ^ (27 : ℝ)) * (6 * (3 * L)) := h
        _ = 144 * L ^ (28 : ℝ) := by rw [← hpow]; ring
    have hb : K * (2 * L) * (6 * fl * (3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2)) ≤
        144 * (3 : ℝ) ^ k * N * L ^ (-27 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ (3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2) by positivity)
      have hpow : L ^ (28 : ℝ) * L ^ (-(110 : ℝ) / 2) = L ^ (-27 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
      calc K * (2 * L) * (6 * fl * (3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2))
          = K * (2 * L) * (6 * fl) * ((3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2)) := by ring
        _ ≤ 144 * L ^ (28 : ℝ) * ((3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2)) := h
        _ = 144 * (3 : ℝ) ^ k * N * L ^ (-27 : ℝ) := by rw [← hpow]; ring
    refine hb.trans ?_
    dsimp only [tgt]; rw [div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (-27 : ℝ) * L ^ (15 : ℝ) = L ^ (-12 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    have hsm : 1152 * (3 : ℝ) ^ k * L ^ (-12 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
      calc 1152 * (3 : ℝ) ^ k ≤ 4000 * (3 : ℝ) ^ k := by nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k]
        _ ≤ L := hL_3k
        _ ≤ L ^ (12 : ℝ) := (Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left hsm hNpos.le
    calc 144 * (3 : ℝ) ^ k * N * L ^ (-27 : ℝ) * (L ^ (15 : ℝ) * 8) = N * (1152 * (3 : ℝ) ^ k * L ^ (-12 : ℝ)) := by rw [← hpow]; ring
      _ ≤ N * 1 := hmul
      _ = N := mul_one N
  have h6 : 2 * L ^ 2 * N / W ≤ tgt / 8 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hL1] : 2 * L ^ 2 ≤ 4 * L ^ 2) hNpos.le) hWpos.le).trans hNW
  linarith only [h1, h2, h3, h6]

/-- Second half of `typeII_combine_real` (exponential pool-min, small-box, and bottom-strip terms). -/
private lemma typeII_combine_real_b {N L K : ℝ} {k : ℕ}
    (hNpos : 0 < N) (hL10000 : 10000 ≤ L) (hK_le : K ≤ 4 * L ^ (26 : ℝ))
    (hexp_64 : (1024 * (k : ℝ) + 16) * L ^ (45 : ℝ) ≤ Real.exp (L ^ ((1 / 8 : ℝ) / 8))) :
    K * (2 * L) * (8 * (k : ℝ) * L * N / Real.exp (L ^ ((1 / 8 : ℝ) / 8))) +
    K * (2 * L) * (N * L ^ (1 - (110 : ℝ) - 5)) +
    K * (N / L ^ (45 : ℝ)) ≤ 3 * ((N / L ^ (15 : ℝ)) / 8) := by
  have hLpos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  set tgt : ℝ := N / L ^ (15 : ℝ)
  have hKL2 : K * (2 * L) ≤ 8 * L ^ (27 : ℝ) := by
    calc K * (2 * L) ≤ (4 * L ^ (26 : ℝ)) * (2 * L) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 8 * (L ^ (26 : ℝ) * L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 8 * L ^ (27 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
  have h4 : K * (2 * L) * (8 * (k : ℝ) * L * N / Real.exp (L ^ ((1 / 8 : ℝ) / 8))) ≤ tgt / 8 := by
    have ha : K * (2 * L) * (8 * (k : ℝ) * L) * (8 * L ^ (15 : ℝ)) ≤ Real.exp (L ^ ((1 / 8 : ℝ) / 8)) := by
      have hKL : K * (2 * L) * L * L ^ (15 : ℝ) ≤ 8 * L ^ (45 : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hKL2 (show (0 : ℝ) ≤ L * L ^ (15 : ℝ) by positivity)
        have hpow : L ^ (27 : ℝ) * (L * L ^ (15 : ℝ)) = L ^ (43 : ℝ) := by
          rw [← mul_assoc]; conv_lhs => arg 1; arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
        have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show (43 : ℝ) ≤ 45 by norm_num)
        calc K * (2 * L) * L * L ^ (15 : ℝ) = K * (2 * L) * (L * L ^ (15 : ℝ)) := by ring
          _ ≤ 8 * L ^ (27 : ℝ) * (L * L ^ (15 : ℝ)) := h
          _ = 8 * L ^ (43 : ℝ) := by rw [← hpow]; ring
          _ ≤ 8 * L ^ (45 : ℝ) := mul_le_mul_of_nonneg_left hle (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hKL (show (0 : ℝ) ≤ 64 * (k : ℝ) by positivity)
      have h512 : 512 * (k : ℝ) * L ^ (45 : ℝ) ≤ (1024 * (k : ℝ) + 16) * L ^ (45 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) k]) (Real.rpow_nonneg hLpos.le _)
      have h64_step : K * (2 * L) * (8 * (k : ℝ) * L) * (8 * L ^ (15 : ℝ)) ≤ 512 * (k : ℝ) * L ^ (45 : ℝ) :=
        calc K * (2 * L) * (8 * (k : ℝ) * L) * (8 * L ^ (15 : ℝ))
            = 64 * (k : ℝ) * (K * (2 * L) * L * L ^ (15 : ℝ)) := by ring
          _ ≤ 64 * (k : ℝ) * (8 * L ^ (45 : ℝ)) := hmul
          _ = 512 * (k : ℝ) * L ^ (45 : ℝ) := by ring
      exact h64_step.trans (h512.trans hexp_64)
    have heqL : K * (2 * L) * (8 * (k : ℝ) * L * N / Real.exp (L ^ ((1 / 8 : ℝ) / 8))) =
        (K * (2 * L) * (8 * (k : ℝ) * L * N)) / Real.exp (L ^ ((1 / 8 : ℝ) / 8)) := by ring
    have heqR : tgt / 8 = N / (L ^ (15 : ℝ) * 8) := by dsimp only [tgt]; rw [div_div]
    rw [heqL, heqR, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left ha hNpos.le
    calc K * (2 * L) * (8 * (k : ℝ) * L * N) * (L ^ (15 : ℝ) * 8)
        = N * (K * (2 * L) * (8 * (k : ℝ) * L) * (8 * L ^ (15 : ℝ))) := by ring
      _ ≤ N * Real.exp (L ^ ((1 / 8 : ℝ) / 8)) := hmul
  have h5 : K * (2 * L) * (N * L ^ (1 - (110 : ℝ) - 5)) ≤ tgt / 8 := by
    have ha : K * (2 * L) * (N * L ^ (1 - (110 : ℝ) - 5)) ≤ 8 * N * L ^ (-87 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hKL2 (show (0 : ℝ) ≤ N * L ^ (1 - (110 : ℝ) - 5) by positivity)
      have hpow : L ^ (27 : ℝ) * L ^ (1 - (110 : ℝ) - 5) = L ^ (-87 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
      calc K * (2 * L) * (N * L ^ (1 - (110 : ℝ) - 5)) ≤ 8 * L ^ (27 : ℝ) * (N * L ^ (1 - (110 : ℝ) - 5)) := h
        _ = 8 * N * L ^ (-87 : ℝ) := by rw [← hpow]; ring
    refine ha.trans ?_
    dsimp only [tgt]; rw [div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (-87 : ℝ) * L ^ (15 : ℝ) = L ^ (-72 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    have h64 : 64 * L ^ (-72 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
      exact (by linarith only [hL10000] : (64 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
    have hmul := mul_le_mul_of_nonneg_left h64 hNpos.le
    calc 8 * N * L ^ (-87 : ℝ) * (L ^ (15 : ℝ) * 8) = N * (64 * L ^ (-72 : ℝ)) := by rw [← hpow]; ring
      _ ≤ N * 1 := hmul
      _ = N := mul_one N
  have h7 : K * (N / L ^ (45 : ℝ)) ≤ tgt / 8 := by
    have ha : K * (N / L ^ (45 : ℝ)) ≤ 4 * N * L ^ (-19 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hK_le (show (0 : ℝ) ≤ N / L ^ (45 : ℝ) by positivity)
      have hpow : L ^ (26 : ℝ) / L ^ (45 : ℝ) = L ^ (-19 : ℝ) := by rw [← Real.rpow_sub hLpos]; norm_num
      calc K * (N / L ^ (45 : ℝ)) ≤ 4 * L ^ (26 : ℝ) * (N / L ^ (45 : ℝ)) := h
        _ = 4 * N * L ^ (-19 : ℝ) := by rw [← hpow]; ring
    refine ha.trans ?_
    dsimp only [tgt]; rw [div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (-19 : ℝ) * L ^ (15 : ℝ) = L ^ (-4 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    have h32 : 32 * L ^ (-4 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
      exact (by linarith only [hL10000] : (32 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
    have hmul := mul_le_mul_of_nonneg_left h32 hNpos.le
    calc 4 * N * L ^ (-19 : ℝ) * (L ^ (15 : ℝ) * 8) = N * (32 * L ^ (-4 : ℝ)) := by rw [← hpow]; ring
      _ ≤ N * 1 := hmul
      _ = N := mul_one N
  linarith only [h4, h5, h7]

/-- Pure real algebraic assembly of the 7 Type II error terms into `N / L ^ 15`. -/
private lemma typeII_combine_real {N L W K κ fl : ℝ} {k : ℕ}
    (hNpos : 0 < N) (hL10000 : 10000 ≤ L) (hW_ge_half : Real.exp (L / 40) / 2 ≤ W)
    (hκ_eq : κ = 1 / L ^ (25 : ℝ)) (hK_le : K ≤ 4 * L ^ (26 : ℝ)) (hK_nn : 0 ≤ K)
    (hfl_nn : 0 ≤ fl) (hfl_le : fl ≤ 3 * L) (hL_3k : 4000 * (3 : ℝ) ^ k ≤ L)
    (hexp_40 : 1024 * L ^ (45 : ℝ) ≤ Real.exp (L / 40))
    (hexp_64 : (1024 * (k : ℝ) + 16) * L ^ (45 : ℝ) ≤ Real.exp (L ^ ((1 / 8 : ℝ) / 8))) :
    (9 * L * N * κ ^ 2 * K + 4 * L * N / W) +
    (K * (2 * L) *
      (6 * fl * (3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2) +
       8 * (k : ℝ) * L * N / Real.exp (L ^ ((1 / 8 : ℝ) / 8)) +
       N * L ^ (1 - (110 : ℝ) - 5))) +
    (2 * L ^ 2 * N / W) + K * (N / L ^ (45 : ℝ)) ≤ N / L ^ (15 : ℝ) := by
  have ha := typeII_combine_real_a hNpos hL10000 hW_ge_half hκ_eq hK_le hK_nn hfl_nn hfl_le hL_3k hexp_40
  have hb := typeII_combine_real_b hNpos hL10000 hK_le hexp_64
  have htgt_nn : 0 ≤ N / L ^ (15 : ℝ) := div_nonneg hNpos.le (Real.rpow_nonneg (by linarith only [hL10000]) _)
  linarith only [ha, hb, htgt_nn,
    show K * (2 * L) *
      (6 * fl * (3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2) +
       8 * (k : ℝ) * L * N / Real.exp (L ^ ((1 / 8 : ℝ) / 8)) +
       N * L ^ (1 - (110 : ℝ) - 5)) =
      K * (2 * L) * (6 * fl * (3 : ℝ) ^ k * N * L ^ (-(110 : ℝ) / 2)) +
      K * (2 * L) * (8 * (k : ℝ) * L * N / Real.exp (L ^ ((1 / 8 : ℝ) / 8))) +
      K * (2 * L) * (N * L ^ (1 - (110 : ℝ) - 5)) by ring]

/-- Isolated per-pattern Type II bound helper to keep `typical_vonMangoldt_z_asymp` well below 200k heartbeats. -/
private lemma typeII_T3_J_bound_from_data {A0 : ℝ} {k N : ℕ} (hN100 : 100 ≤ N)
    (hL10000 : 10000 ≤ Real.log (N : ℝ))
    (hL_sqrt : 400 + 4 * (k : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ))
    (hL_3k : 4000 * (3 : ℝ) ^ k ≤ Real.log (N : ℝ))
    (hexp_40 : 1024 * (Real.log (N : ℝ)) ^ (45 : ℝ) ≤ Real.exp (Real.log (N : ℝ) / 40))
    (hexp_64 : (1024 * (k : ℝ) + 16) * (Real.log (N : ℝ)) ^ (45 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ ((1 / 8 : ℝ) / 8)))
    (hW_ge_half : Real.exp (Real.log (N : ℝ) / 40) / 2 ≤ (W_val N : ℝ))
    (hW4 : 4 ≤ W_val N) (hW_ge_50 : (N : ℝ) ^ (1 / 50 : ℝ) ≤ (W_val N : ℝ))
    (hκW : 2 / (W_val N : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ (25 : ℝ))
    (hK_le : ((⌈Real.log (N : ℝ) / Real.log (1 + 1 / (Real.log (N : ℝ)) ^ (25 : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤
      4 * (Real.log (N : ℝ)) ^ (26 : ℝ))
    (hpMin4 : 4 ≤ Real.exp ((Real.log (N : ℝ)) ^ ((1 / 8 : ℝ) / 8)))
    (hz_eq : z_val N = ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - (1 / 8 : ℝ) / 16))⌋₊)
    (z_c : ℂ) (_hz_c : ‖z_c‖ = 1) (J Avoid J_ram : Finset ℕ) (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_bd : ∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime N ∧
      Real.exp ((Real.log (N : ℝ)) ^ ((1 / 8 : ℝ) / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - (1 / 8 : ℝ) / 8)))
    (hFac : (∀ v : ℕ, ‖F_J_val N J Avoid z_c v‖ ≤ 1) ∧
      (∀ q : ℕ, ‖if (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q)
        then z_c ^ k * z_c ^ ArithmeticFunction.cardFactors q else 0‖ ≤ 1) ∧
      (∀ v : ℕ, F_J_val N J Avoid z_c v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
      (∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q →
        F_J_val N J Avoid z_c (a * q) =
          if (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q)
          then z_c ^ k * z_c ^ ArithmeticFunction.cardFactors q else 0))
    (hSb : ∀ uT lo hi : ℕ, uT ≤ 2 * W_val N → W_val N ≤ lo → lo ≤ hi → uT * hi < N →
      ‖∑ m ∈ Finset.Ioc (W_val N) uT, ∑ u ∈ Finset.Ioc lo hi,
          ((if m.Coprime N ∧ ChowlaCore.isRough (z_val N) m then (μ m : ℝ) else 0 : ℝ) : ℂ) *
          ((if u.Coprime N ∧ ChowlaCore.isRough (z_val N) u then
              ∑ r ∈ u.divisors.filter (fun r => W_val N < r), ArithmeticFunction.vonMangoldt r else 0 : ℝ) : ℂ) *
          F_J_val N J Avoid z_c (N - m * u)‖ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (45 : ℝ))
    (hMaj : ∀ (M N' : ℕ) (β : ℕ → ℂ) (j : ℤ), W_val N ≤ M → W_val N ≤ N' → M * N' ≤ N →
      (∀ u ∈ Finset.Ioc N' (2 * N'), ‖β u‖ ≤ (Real.log (N : ℝ)) ^ (1 : ℝ)) →
      (∀ u ∈ Finset.Ioc N' (2 * N'), β u ≠ 0 → u.Coprime N) →
      j ∈ Finset.Icc (-1 : ℤ) ((⌊2 * Real.log (N : ℝ)⌋₊ + 1 : ℕ) : ℤ) →
      ‖ChowlaMajor.majSum P N M N' (z_val N) j A0 (Real.log (N : ℝ)) β‖ ≤
        (N : ℝ) * (2 : ℝ) ^ j * (Real.log (N : ℝ)) ^ (-(110 : ℝ)))
    (hMin : let α : ℕ → ℂ := fun m => (if m.Coprime N then (1 : ℂ) else 0) * ((μ m : ℤ) : ℂ) * GoldbachQuasiRh.q25 (z_val N) m
      ∀ (M N' : ℕ) (β : ℕ → ℂ) (j : ℤ), W_val N ≤ M → W_val N ≤ N' → M * N' ≤ N →
      (N : ℝ) / (Real.log (N : ℝ)) ^ ((110 : ℝ) + 5) ≤ ((M * N' : ℕ) : ℝ) →
      (∀ u ∈ Finset.Ioc N' (2 * N'), ‖β u‖ ≤ (Real.log (N : ℝ)) ^ (1 : ℝ)) →
      (∀ u ∈ Finset.Ioc N' (2 * N'), β u ≠ 0 → u.Coprime N) →
      j ∈ Finset.Icc (-1 : ℤ) ((⌊2 * Real.log (N : ℝ)⌋₊ + 1 : ℕ) : ℤ) →
      ‖ChowlaMinor.minorSum P N M N' α β j A0 (Real.log (N : ℝ))‖ ≤
        ((M * N' : ℕ) : ℝ) * (2 : ℝ) ^ j * (Real.log (N : ℝ)) ^ (-(110 : ℝ))) :
    ‖∑ m ∈ Finset.Ioo (W_val N) N, ∑ u ∈ (Finset.Ioo (W_val N) N).filter (fun u => m * u < N),
        ((if m.Coprime N ∧ ChowlaCore.isRough (z_val N) m then (μ m : ℝ) else 0 : ℝ) : ℂ) *
        ((if u.Coprime N ∧ ChowlaCore.isRough (z_val N) u then
            ∑ r ∈ u.divisors.filter (fun r => W_val N < r), ArithmeticFunction.vonMangoldt r else 0 : ℝ) : ℂ) *
        F_J_val N J Avoid z_c (N - m * u)‖ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (15 : ℝ) := by
  set L : ℝ := Real.log (N : ℝ)
  set W : ℕ := W_val N
  set z : ℕ := z_val N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hp2_le_W : ∀ i : Fin k, ∀ p ∈ P.pool i, p ^ 2 ≤ W := fun i p hp => by
    have hpb := hpool i p hp
    have h1 : 2 * L ^ (1 / 2 - (1 / 8 : ℝ) / 8) ≤ L / 100 := by
      have h200 : (200 : ℝ) ≤ L ^ (1 / 2 + (1 / 8 : ℝ) / 8) :=
        (by linarith only [Nat.cast_nonneg (α := ℝ) k] : (200 : ℝ) ≤ 400 + 4 * (k : ℝ)).trans
          (hL_sqrt.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_left h200 (Real.rpow_nonneg hLpos.le (1 / 2 - (1 / 8 : ℝ) / 8))
      rw [← Real.rpow_add hLpos, show (1 / 2 - (1 / 8 : ℝ) / 8) + (1 / 2 + (1 / 8 : ℝ) / 8) = 1 by norm_num, Real.rpow_one] at hmul
      linarith only [hmul]
    have h2 : ((p ^ 2 : ℕ) : ℝ) ≤ (W : ℝ) := by
      push_cast
      have h100_50 : Real.exp (L / 100) ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
        rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith only [hL10000])
      calc (p : ℝ) ^ 2 ≤ (Real.exp (L ^ (1 / 2 - (1 / 8 : ℝ) / 8))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpb.2.2 2
        _ = Real.exp (2 * L ^ (1 / 2 - (1 / 8 : ℝ) / 8)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        _ ≤ Real.exp (L / 100) := Real.exp_le_exp.mpr h1
        _ ≤ (N : ℝ) ^ (1 / 50 : ℝ) := h100_50
        _ ≤ (W : ℝ) := hW_ge_50
    exact_mod_cast h2
  have ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * L⌋₊ + 1) := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨tup, htup, rfl⟩
    have hmem := Fintype.mem_piFinset.mp htup
    have hprod_R : ((∏ i : Fin k, tup i : ℕ) : ℝ) ≤ Real.exp (L / 2) := by
      rw [Nat.cast_prod]
      have hle : ∏ i : Fin k, (tup i : ℝ) ≤ ∏ _i : Fin k, Real.exp (L ^ (1 / 2 - (1 / 8 : ℝ) / 8)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hpool i (tup i) (hmem i)).2.2)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at hle
      refine hle.trans (Real.exp_le_exp.mpr ?_)
      have hk2 : 2 * (k : ℝ) ≤ L ^ (1 / 2 + (1 / 8 : ℝ) / 8) :=
        (by linarith only [Nat.cast_nonneg (α := ℝ) k] : 2 * (k : ℝ) ≤ 400 + 4 * (k : ℝ)).trans
          (hL_sqrt.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_left hk2 (Real.rpow_nonneg hLpos.le (1 / 2 - (1 / 8 : ℝ) / 8))
      rw [← Real.rpow_add hLpos, show (1 / 2 - (1 / 8 : ℝ) / 8) + (1 / 2 + (1 / 8 : ℝ) / 8) = 1 by norm_num, Real.rpow_one] at hmul
      linarith only [hmul]
    have h2pow : Real.exp (L / 2) < ((2 ^ (⌊2 * L⌋₊ + 1) : ℕ) : ℝ) := by
      push_cast
      have hfl : 2 * L < ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (2 * L)
      have h2 := log_two_gt_half
      calc Real.exp (L / 2) < Real.exp (((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr (by nlinarith only [hfl, h2, hLpos])
        _ = (2 : ℝ) ^ (⌊2 * L⌋₊ + 1) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact_mod_cast lt_of_le_of_lt hprod_R h2pow
  have hT3_raw := typeII_vaughan_z_bound (A0 := A0) (A_pos := 110) (A_box := 25) (A_sbot := 45)
    hN100 hW4 (by norm_num) (by norm_num) (by linarith only [hL10000]) hκW hz_eq P hV_bd
    (fun i p hp => ⟨(hpool i p hp).1, (hpool i p hp).2.1, hp2_le_W i p hp⟩) hpMin4 ha_lt
    (F_J_val N J Avoid z_c)
    (fun q => if (∀ j ∈ J \ J_ram, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j q)
      then z_c ^ k * z_c ^ ArithmeticFunction.cardFactors q else 0)
    hFac.1 hFac.2.1 hFac.2.2.1 hFac.2.2.2 hSb hMaj hMin
  dsimp only at hT3_raw
  exact hT3_raw.trans (typeII_combine_real hNpos hL10000 hW_ge_half rfl hK_le (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by push_cast; linarith only [hL10000, Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * L)])
    hL_3k hexp_40 hexp_64)

/-- Main theorem of `TypeIIZ`: under GRH, for `ε = 1 / 8`, the typical shifted `z`-rough coprime
von Mangoldt sum weighted by `z_c^{Ω(N - n)}` matches `∑_{u ≤ N-W-1, u ⊥ N, Even (N*u), typ u} S0 (N*u) * z_c^{Ω(u)}`
up to `O(N / (log N)^3)`, uniformly for all unit-circle `z_c` (`‖z_c‖ = 1`). -/
theorem typical_vonMangoldt_z_asymp (hGRH : Goldbach.GRH) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let B : ℕ := ChowlaPoolTypeI.poolB (1 / 8 : ℝ) N
      let z : ℕ := z_val N
      let W : ℕ := W_val N
      let typ : ℕ → Prop := fun v =>
        3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v)).card
      ∀ z_c : ℂ, ‖z_c‖ = 1 →
        ‖(∑ n ∈ (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * z_c ^ ArithmeticFunction.cardFactors (N - n)) -
          ∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ typ u),
            (S0 (N * u) : ℂ) * z_c ^ ArithmeticFunction.cardFactors u‖ ≤
          (N : ℝ) / L ^ 3 := by
  have hGRH_q : GoldbachQuasiRh.q7f (1 / 2 : ℝ) :=
    fun Q _ χ s _ hp hl hz => (hGRH Q χ s hp hl hz).le
  obtain ⟨k, hk1, A0, hA0, H_min, hHmin100, hMin_all⟩ :=
    ChowlaMinor.minor_arc_chowla_bound (ε := 1 / 8) (A_pos := 110) (C_alpha := 1) (C_beta := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨H_maj, _, hMaj_all⟩ :=
    ChowlaMajor.major_arc_chowla_bound hGRH_q (ε := 1 / 8) (A0 := A0) (C_beta := 1) (A_maj := 110)
      (by norm_num) (by norm_num) hA0 (by norm_num) (by norm_num) hk1
  obtain ⟨H_t1, _, hT1_all⟩ := typeI_T1_J_asymp hGRH k (A_tot := 15) (by norm_num)
  obtain ⟨H_t2, _, hT2_all⟩ := typeI_T2_J_bound hGRH k (A_tot := 15) (by norm_num)
  obtain ⟨H_sb, _, hSb_all⟩ := typeII_Sbot_J_bound hGRH k (A_tot := 45) (by norm_num)
  obtain ⟨H_m, _, hMertens_all⟩ := ChowlaPoolTypeI.poolH_mertens hGRH_q (ε := 1 / 8) (by norm_num)
  obtain ⟨L_e1, _, hLe1⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 1024 * (k : ℝ) + 16) (α := 45) (c := 1) (β := (1 / 8 : ℝ) / 8) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_e2, _, hLe2⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 1024) (α := 45) (c := 1 / 40) (β := 1) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_e3, _, hLe3⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := (2 : ℝ) ^ (3 * k)) (α := ((3 * k : ℕ) : ℝ)) (c := 1) (β := 1) (by positivity) (by norm_num) (by norm_num)
  let L_c : ℝ := max (max 10000 ((400 + 4 * (k : ℝ)) ^ 2)) (max (4000 * (3 : ℝ) ^ k) (Real.exp L_e3))
  let L₀ : ℝ := max (max L_e1 L_e2) (max L_c ((4 : ℝ) ^ (64 : ℝ)))
  let N₀ : ℕ := max (max (max H_min H_maj) (max H_t1 H_t2)) (max (max H_sb H_m) (⌈Real.exp L₀⌉₊ + 1))
  refine ⟨k, hk1, N₀, le_trans hHmin100 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun N hN => ?_⟩
  intro L B z W typ z_c hz_c
  have hN_min : H_min ≤ N := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hN
  have hN_maj : H_maj ≤ N := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hN
  have hN_t1 : H_t1 ≤ N := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hN
  have hN_t2 : H_t2 ≤ N := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hN
  have hN_sb : H_sb ≤ N := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hN
  have hN_m : H_m ≤ N := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hN
  have hN100 : 100 ≤ N := hHmin100.trans hN_min
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_eq_exp : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ N by
        have := (le_max_right (max H_sb H_m) _).trans ((le_max_right _ _).trans hN); omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h1
  have hL_c : L_c ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL10000 : 10000 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_c
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_eps8 : 4 ≤ L ^ ((1 / 8 : ℝ) / 8) := by
    have h1 : (4 : ℝ) ^ (64 : ℝ) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ (1 / 8 : ℝ) / 8 by norm_num)
    rw [← Real.rpow_mul (by norm_num), show (64 : ℝ) * ((1 / 8 : ℝ) / 8) = 1 by norm_num, Real.rpow_one] at h2; exact h2
  have hL_sqrt : 400 + 4 * (k : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    have h1 : (400 + 4 * (k : ℝ)) ^ 2 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_c
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
  have hL_3k : 4000 * (3 : ℝ) ^ k ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_c
  have hexp_40 : 1024 * L ^ (45 : ℝ) ≤ Real.exp (L / 40) := by
    have h := hLe2 L (((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge)
    rw [Real.rpow_one] at h; simpa only [show (1 / 40 : ℝ) * L = L / 40 by ring] using h
  have hexp_64 : (1024 * (k : ℝ) + 16) * L ^ (45 : ℝ) ≤ Real.exp (L ^ ((1 / 8 : ℝ) / 8)) := by
    have h := hLe1 L (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge)
    rwa [one_mul] at h
  have hW_rpow : (N : ℝ) ^ (1 / 40 : ℝ) = Real.exp (L / 40) := by rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hW_ge_half : Real.exp (L / 40) / 2 ≤ (W : ℝ) := by
    have hfl : Real.exp (L / 40) - 1 < (W : ℝ) := by
      rw [← hW_rpow]; dsimp only [W, W_val]; linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 40 : ℝ))]
    have h10 : 10 ≤ Real.exp (L / 40) := by
      have : (1 : ℝ) ≤ L ^ (45 : ℝ) := Real.one_le_rpow hL1 (by norm_num); linarith
    linarith
  have hW4 : 4 ≤ W := by
    have : (1 : ℝ) ≤ L ^ (45 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    exact_mod_cast (show (4 : ℝ) ≤ (W : ℝ) by linarith)
  have hW_ge_50 : (N : ℝ) ^ (1 / 50 : ℝ) ≤ (W : ℝ) := by
    rw [Real.rpow_def_of_pos hNpos, show L * (1 / 50 : ℝ) = L / 50 by ring]
    have h2 : (2 : ℝ) ≤ Real.exp (L / 200) :=
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
    have h3 : 2 * Real.exp (L / 50) ≤ Real.exp (L / 40) := by
      calc 2 * Real.exp (L / 50) ≤ Real.exp (L / 200) * Real.exp (L / 50) := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
        _ = Real.exp (L / 40) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  set κ : ℝ := 1 / L ^ (25 : ℝ)
  set K : ℕ := ⌈L / Real.log (1 + κ)⌉₊ + 1
  have hκW : 2 / (W : ℝ) ≤ κ := by
    dsimp only [κ]; rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Real.rpow_pos_of_pos hLpos _), one_mul]
    have h1 : L ^ (25 : ℝ) ≤ L ^ (45 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  have hK_le : (K : ℝ) ≤ 4 * L ^ (26 : ℝ) := by
    have hκ0 : 0 < κ := by dsimp [κ]; positivity
    have hκ1 : κ ≤ 1 := by dsimp [κ]; rw [div_le_one (Real.rpow_pos_of_pos hLpos _)]; exact Real.one_le_rpow hL1 (by norm_num)
    have hlog_ge : κ / 2 ≤ Real.log (1 + κ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + κ by linarith)
      have hpos : 0 < 1 + κ := by linarith
      have h2 : κ / 2 ≤ 1 - (1 + κ)⁻¹ := by
        rw [show 1 - (1 + κ)⁻¹ = κ / (1 + κ) by field_simp [hpos.ne']; ring]
        exact div_le_div_of_nonneg_left hκ0.le hpos (by linarith)
      exact h2.trans h1
    have hceil : (⌈L / Real.log (1 + κ)⌉₊ : ℝ) ≤ L / (κ / 2) + 1 := by
      have h1 := Nat.ceil_lt_add_one (div_nonneg hLpos.le (Real.log_nonneg (show (1 : ℝ) ≤ 1 + κ by linarith only [hκ0])))
      exact h1.le.trans (add_le_add (div_le_div_of_nonneg_left hLpos.le (by positivity) hlog_ge) le_rfl)
    have hdiv_eq : L / (κ / 2) = 2 * L ^ (26 : ℝ) := by
      dsimp only [κ]; rw [div_div_eq_mul_div, one_div, div_inv_eq_mul, show L ^ (26 : ℝ) = L ^ (25 : ℝ) * L by
        conv_rhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; norm_num]; ring
    have hL26 : 2 ≤ L ^ (26 : ℝ) := (by linarith : (2 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
    dsimp only [K]; push_cast; linarith
  have hpMin4 : 4 ≤ Real.exp (L ^ ((1 / 8 : ℝ) / 8)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    exact h4.trans (Real.exp_le_exp.mpr (by linarith))
  have hJ_card_le_L : (((Finset.range B).powersetCard (3 * k)).card : ℝ) ≤ L := by
    rw [Finset.card_powersetCard, Finset.card_range]
    have hchoose : (B.choose (3 * k) : ℝ) ≤ (B : ℝ) ^ (3 * k) := by exact_mod_cast Nat.choose_le_pow B (3 * k)
    have hB_le : (B : ℝ) ≤ 2 * Real.log L := by
      unfold B ChowlaPoolTypeI.poolB
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have h2 := log_two_gt_half
      have h1 : (1 / 2 - (1 / 8 : ℝ) / 4) * Real.log L / Real.log 2 ≤ 2 * Real.log L := by
        rw [div_le_iff₀ (by linarith only [h2])]; nlinarith only [hlogL, h2]
      exact (Nat.floor_le (by positivity)).trans h1
    have hlogL_ge : L_e3 ≤ Real.log L := by
      have h1 : Real.exp L_e3 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_c
      calc L_e3 = Real.log (Real.exp L_e3) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
    have h3 := hLe3 (Real.log L) hlogL_ge
    rw [one_mul, Real.rpow_one, Real.rpow_natCast, Real.exp_log hLpos] at h3
    calc (B.choose (3 * k) : ℝ) ≤ (B : ℝ) ^ (3 * k) := hchoose
      _ ≤ (2 * Real.log L) ^ (3 * k) := pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le (3 * k)
      _ = (2 : ℝ) ^ (3 * k) * (Real.log L) ^ (3 * k) := mul_pow _ _ _
      _ ≤ L := h3
  have hz_eq : z = ⌊Real.exp (L ^ (1 / 2 - (1 / 8 : ℝ) / 16))⌋₊ := by
    dsimp only [z, z_val, L]; norm_num
  -- Partition BOTH sums over `J ∈ (range B).powersetCard (3 * k)`
  have hpart_any : ∀ (S : Finset ℕ) (w : ℕ → ℂ) (g : ℕ → ℕ),
      (∑ x ∈ S.filter (fun x => typ (g x)), w x * z_c ^ ArithmeticFunction.cardFactors (g x)) =
      ∑ J ∈ (Finset.range B).powersetCard (3 * k),
        ∑ x ∈ S, w x * (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) J (g x)
          then z_c ^ ArithmeticFunction.cardFactors (g x) else 0) := by
    intro S w g
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hex := ChowlaCore.exists_unique_phiJ B (3 * k) (by omega) (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) (g x)
    by_cases ht : typ (g x)
    · rw [ite_eq_left ht]
      obtain ⟨J₀, hJ₀mem, hJ₀phi⟩ := hex.1.mp ht
      have huniq : ∀ J ∈ (Finset.range B).powersetCard (3 * k),
          (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) J (g x)
            then z_c ^ ArithmeticFunction.cardFactors (g x) else 0) =
          if J = J₀ then z_c ^ ArithmeticFunction.cardFactors (g x) else 0 := by
        intro J hJ
        by_cases hphi : ChowlaCore.phiJ (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) J (g x)
        · rw [ite_eq_left hphi, ite_eq_left (hex.2 J hJ J₀ hJ₀mem hphi hJ₀phi)]
        · rw [ite_eq_right hphi, ite_eq_right (fun (heq : J = J₀) => hphi (heq ▸ hJ₀phi))]
      rw [← Finset.mul_sum, Finset.sum_congr rfl huniq, Finset.sum_ite_eq', ite_eq_left hJ₀mem]
    · rw [ite_eq_right ht]
      symm; refine Finset.sum_eq_zero fun J hJ => ?_
      rw [ite_eq_right (fun hphi => ht (hex.1.mpr ⟨J, hJ, hphi⟩)), mul_zero]
  set S_base := (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n)
  set U_base := (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u))
  have hS_filt : (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n)) =
      S_base.filter (fun n => typ (N - n)) := by ext n; simp [S_base, and_assoc]
  have hU_filt : (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ typ u) =
      U_base.filter (fun u => typ u) := by ext u; simp [U_base, and_assoc]
  rw [hS_filt, hU_filt, hpart_any S_base (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (fun n => N - n),
    hpart_any U_base (fun u => (S0 (N * u) : ℂ)) (fun u => u), ← Finset.sum_sub_distrib]
  -- Per-`J` bound: `≤ 3 * (N / L^15)`
  have hper_J : ∀ J ∈ (Finset.range B).powersetCard (3 * k),
      ‖(∑ n ∈ S_base, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) J (N - n)
            then z_c ^ ArithmeticFunction.cardFactors (N - n) else 0)) -
        ∑ u ∈ U_base, (S0 (N * u) : ℂ) *
          (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) J u
            then z_c ^ ArithmeticFunction.cardFactors u else 0)‖ ≤
      3 * ((N : ℝ) / L ^ (15 : ℝ)) := by
    intro J hJ
    rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    set m_max := J.max' hJne
    set Avoid : Finset ℕ := (Finset.range m_max) \ J
    have hAvsub : Avoid ⊆ Finset.range B := fun j hj => by
      have hlt : j < m_max := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
      have hmB : m_max < B := Finset.mem_range.mp (hJsub (Finset.max'_mem J hJne))
      exact Finset.mem_range.mpr (by omega)
    have hDisj : Disjoint J Avoid := Finset.disjoint_sdiff
    have hphi_eq : ∀ v : ℕ,
        (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) J v
          then z_c ^ ArithmeticFunction.cardFactors v else 0) = F_J_val N J Avoid z_c v := fun v => by
      unfold F_J_val ChowlaCore.phiJ
      have hiff : ((∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v) ∧
          (∀ j, (∃ m ∈ J, j < m) → j ∉ J → ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v)) ↔
          ((∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v)) := by
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj => ?_⟩
          rcases Finset.mem_sdiff.mp hj with ⟨hjr, hjnot⟩
          exact h2 j ⟨m_max, Finset.max'_mem J hJne, Finset.mem_range.mp hjr⟩ hjnot
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun j ⟨m, hm, hjm⟩ hjnot => ?_⟩
          have hle : m ≤ m_max := Finset.le_max' J m hm
          exact h2 j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hjnot⟩)
      by_cases h : (∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v) ∧
          (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v)
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    have hcongr_S : (∑ n ∈ S_base, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) J (N - n)
            then z_c ^ ArithmeticFunction.cardFactors (N - n) else 0)) =
        ∑ n ∈ S_base, (ArithmeticFunction.vonMangoldt n : ℂ) * F_J_val N J Avoid z_c (N - n) :=
      Finset.sum_congr rfl fun n _ => by rw [hphi_eq]
    have hcongr_U : (∑ u ∈ U_base, (S0 (N * u) : ℂ) *
          (if ChowlaCore.phiJ (ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N) J u
            then z_c ^ ArithmeticFunction.cardFactors u else 0)) =
        ∑ u ∈ U_base, (S0 (N * u) : ℂ) * F_J_val N J Avoid z_c u :=
      Finset.sum_congr rfl fun u _ => by rw [hphi_eq]
    rw [hcongr_S, hcongr_U, vaughan_rough_sum_decomp_C (by omega) (by omega) (F_J_val N J Avoid z_c)]
    have hT1 := hT1_all N hN_t1 z_c hz_c.le J Avoid hJsub hJcard hAvsub
    have hT2 := hT2_all N hN_t2 z_c hz_c.le J Avoid hJsub hJcard hAvsub
    have hSb := hSb_all N hN_sb z_c hz_c.le J Avoid hJsub hJcard hAvsub
    obtain ⟨P, lam, J_ram, _, hV_eq, hV_bd, hpool, hlam_lo, hsep, hcard_lam, hlam_p, hFac_all⟩ :=
      ChowlaLiouvilleTop.build_pool_data_of_3k (ε := 1 / 8) (by norm_num) (by norm_num) (by omega) (dvd_refl N) hk1 J hJ
        (hMertens_all N hN_m)
    have hFac_liou := hFac_all ∅ (by simp) Avoid hDisj
    have hFac := unified_pool_factorization_z P J Avoid J_ram hV_eq hFac_liou z_c hz_c
    dsimp only at hFac
    have hh_lo_N : (N : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) ≤ (N : ℝ) :=
      mul_le_of_le_one_right hNpos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hLpos.le _)))
    have hT3 : ‖∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
          ((if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0 : ℝ) : ℂ) *
          ((if u.Coprime N ∧ ChowlaCore.isRough z u then
              ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0 : ℝ) : ℂ) *
          F_J_val N J Avoid z_c (N - m * u)‖ ≤ (N : ℝ) / L ^ (15 : ℝ) :=
      typeII_T3_J_bound_from_data (A0 := A0) hN100 hL10000 hL_sqrt hL_3k hexp_40 hexp_64 hW_ge_half hW4
        hW_ge_50 hκW hK_le hpMin4 hz_eq z_c hz_c J Avoid J_ram P hV_bd hpool hFac
        (fun uT lo hi huT hlo hlohi huThi => hSb uT lo hi huT hlo hlohi huThi)
        (fun M N' β j hMW hNW hMN hβ_bd hβ_cop _ => by
          change ‖ChowlaMajor.majSum P N M N' z j A0 L β‖ ≤ _
          rw [hz_eq]
          exact hMaj_all N N M N' P β j hN_maj (dvd_refl N) hh_lo_N (by omega) (by omega) hMN
            (hW_ge_50.trans (by exact_mod_cast hMW)) (hW_ge_50.trans (by exact_mod_cast hNW))
            hV_eq (fun i => (hV_bd i).1) hpool hβ_bd hβ_cop)
        (fun M N' β j hMW hNW hMN hMN_big hβ_bd hβ_cop _ => by
          change ‖ChowlaMinor.minorSum P N M N' _ β j A0 L‖ ≤ _
          have hq_eq : (fun m => (if m.Coprime N then (1 : ℂ) else 0) * ((μ m : ℤ) : ℂ) * GoldbachQuasiRh.q25 (z_val N) m) =
              (fun m => (if m.Coprime N then (1 : ℂ) else 0) * ((μ m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m) := rfl
          rw [hq_eq, hz_eq]
          exact hMin_all N N M N' P lam _ β j hN_min (dvd_refl N) hh_lo_N (by omega) (by omega)
            hMN_big (by omega) (hW_ge_50.trans (by exact_mod_cast hMW))
            (hW_ge_50.trans (by exact_mod_cast hNW)) hV_eq hV_bd hpool hlam_lo hsep hcard_lam hlam_p
            (fun m _ => by
              rw [norm_mul, norm_mul]
              have h1 : ‖if m.Coprime N then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
              have h2 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
              have h3 : ‖GoldbachQuasiRh.q25 ⌊Real.exp (L ^ (1 / 2 - (1 / 8 : ℝ) / 16))⌋₊ m‖ ≤ 1 := by
                unfold GoldbachQuasiRh.q25; split_ifs <;> simp
              exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
            (fun m _ hne => by
              have hcop : m.Coprime N := by by_contra hc; exact hne (by simp [hc])
              have hq : GoldbachQuasiRh.q25 ⌊Real.exp (L ^ (1 / 2 - (1 / 8 : ℝ) / 16))⌋₊ m ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
              unfold GoldbachQuasiRh.q25 at hq
              have hr : ∀ p ∈ m.primeFactors, ⌊Real.exp (L ^ (1 / 2 - (1 / 8 : ℝ) / 16))⌋₊ < p := by
                by_contra hnr; rw [ite_eq_right hnr] at hq; exact hq rfl
              exact ⟨hcop, hr⟩)
            hβ_bd hβ_cop)
    have htri : ∀ a b c m : ℂ, ‖(a - b + c) - m‖ ≤ ‖a - m‖ + ‖b‖ + ‖c‖ := fun a b c m => by
      have heq : (a - b + c) - m = ((a - m) - b) + c := by ring
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    exact (htri _ _ _ _).trans ((add_le_add (add_le_add hT1 hT2) hT3).trans_eq (by ring))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ J ∈ (Finset.range B).powersetCard (3 * k), ‖_‖
      ≤ ∑ _J ∈ (Finset.range B).powersetCard (3 * k), (3 * ((N : ℝ) / L ^ (15 : ℝ))) := Finset.sum_le_sum hper_J
    _ = (((Finset.range B).powersetCard (3 * k)).card : ℝ) * (3 * ((N : ℝ) / L ^ (15 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L * (3 * ((N : ℝ) / L ^ (15 : ℝ))) := mul_le_mul_of_nonneg_right hJ_card_le_L (by positivity)
    _ = 3 * ((N : ℝ) / L ^ (14 : ℝ)) := by
        have hpow : L ^ (15 : ℝ) = L * L ^ (14 : ℝ) := by
          conv_rhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; norm_num
        rw [hpow]; field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos (14 : ℝ)).ne']
    _ ≤ (N : ℝ) / L ^ 3 := by
        rw [← Real.rpow_natCast L 3, mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _)]
        have hpow : L ^ (14 : ℝ) = L ^ (11 : ℝ) * L ^ (3 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
        have h3 : (3 : ℝ) ≤ L ^ (11 : ℝ) :=
          (by linarith : (3 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
        rw [hpow]
        calc 3 * (N : ℝ) * L ^ (3 : ℝ) = (N : ℝ) * 3 * L ^ (3 : ℝ) := by ring
          _ ≤ (N : ℝ) * L ^ (11 : ℝ) * L ^ (3 : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hNpos.le) (by positivity)
          _ = (N : ℝ) * (L ^ (11 : ℝ) * L ^ (3 : ℝ)) := by ring

end

end KcOmegaTargetModmV2.TypeIIZ
