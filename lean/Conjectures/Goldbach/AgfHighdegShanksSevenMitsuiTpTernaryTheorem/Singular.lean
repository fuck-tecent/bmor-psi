import Mathlib
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SingularUnit
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Torus
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.Primes

/-! Uniform singular series lower bound `(1/20) ≤ (∑ r ∈ S, ram r ^ 3 * wave r (-z)).re`
for ALL targets `z : 𝓞 K7`! Because `2` is inert (`N((2)) = 8`) and `N(P) ≥ 7` for all
prime ideals `P` with at most 3 primes per norm, `∑ localCost P ≤ 3/5 < log 2` with huge margin. -/

open NumberField Finset CMGold CMGold.Ramanujan
open scoped Classical

noncomputable section

namespace Shanks7

private def localCost7 (P : Ideal (𝓞 K7)) : ℝ :=
  (1 / ((Ideal.absNorm P : ℝ) - 1)) ^ 2

private lemma moment_prime_pow7 {P : Ideal (𝓞 K7)} (hP : Prime P) {n : ℕ} (hn : n ≠ 0) :
    moment ((𝓞 K7) ⧸ (P ^ n)) ≤ 1 + localCost7 P := by
  have : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  have : Finite ((𝓞 K7) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP.ne_zero
  have : Finite ((𝓞 K7) ⧸ (P ^ n)) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n hP.ne_zero)
  have hle : P ^ n ≤ P := Ideal.pow_le_self hn
  have hunit : ∀ x : (𝓞 K7) ⧸ (P ^ n), IsUnit x ↔ Ideal.Quotient.factor hle x ≠ 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.isUnit_mk_pow_iff_notMem P hn, ne_eq,
      Ideal.Quotient.eq_zero_iff_mem]
  apply (moment_local _ (Ideal.Quotient.factor_surjective hle) hunit).trans_eq
  rw [localCost7, Ideal.absNorm_apply, Submodule.cardQuot_apply]

private lemma moment_unit7 {I : Ideal (𝓞 K7)} (hI : IsUnit I) :
    moment ((𝓞 K7) ⧸ I) ≤ 1 := by
  have : Subsingleton ((𝓞 K7) ⧸ I) := by
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]
    exact (Ideal.isUnit_iff.mp hI).symm ▸ Submodule.mem_top
  let _ := Fintype.ofFinite ((𝓞 K7) ⧸ I)
  apply (moment_le ((𝓞 K7) ⧸ I)).trans
  rw [Fintype.card_eq_one_iff.mpr ⟨0, fun _ => Subsingleton.elim _ _⟩,
    Fintype.card_eq_one_iff.mpr ⟨1, fun _ => Subsingleton.elim _ _⟩]
  norm_num

private lemma coprime_of_rel7 {I J : Ideal (𝓞 K7)} (h : IsRelPrime I J) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.isUnit_iff]
  exact h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right)

private lemma moment_coprime7 {I J : Ideal (𝓞 K7)} (h : IsRelPrime I J) (hI : I ≠ 0) (hJ : J ≠ 0) :
    moment ((𝓞 K7) ⧸ (I * J)) ≤ moment ((𝓞 K7) ⧸ I) * moment ((𝓞 K7) ⧸ J) := by
  have : Finite ((𝓞 K7) ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have : Finite ((𝓞 K7) ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  have : Finite ((𝓞 K7) ⧸ (I * J)) :=
    Ring.HasFiniteQuotients.finiteQuotient (mul_ne_zero hI hJ)
  let e := (Ideal.quotientMulEquivQuotientProd I J (coprime_of_rel7 h)).symm
  exact (moment_surj e.toRingHom e.surjective).trans (moment_prod _ _)

private theorem moment_ideal7 {I : Ideal (𝓞 K7)} (hI : I ≠ 0) :
    ∃ S : Finset (Ideal (𝓞 K7)), (∀ P ∈ S, Prime P ∧ P ∣ I) ∧
      moment ((𝓞 K7) ⧸ I) ≤ Real.exp (∑ P ∈ S, localCost7 P) := by
  let claim := fun J : Ideal (𝓞 K7) => J ≠ 0 →
    ∃ S : Finset (Ideal (𝓞 K7)), (∀ P ∈ S, Prime P ∧ P ∣ J) ∧
      moment ((𝓞 K7) ⧸ J) ≤ Real.exp (∑ P ∈ S, localCost7 P)
  have hunit {J : Ideal (𝓞 K7)} (hJ : IsUnit J) : claim J := by
    intro _
    exact ⟨∅, by simp, by simpa using moment_unit7 hJ⟩
  refine UniqueFactorizationMonoid.induction_on_coprime (P := claim) I
    (fun h => False.elim (h rfl)) (@hunit) ?_ ?_ hI
  · intro P k hP
    by_cases hk : k = 0
    · exact hunit (by rw [hk, pow_zero]; exact isUnit_one)
    intro _
    refine ⟨{P}, ?_, ?_⟩
    · intro T hT
      rw [mem_singleton] at hT
      subst T
      exact ⟨hP, dvd_pow_self P hk⟩
    · rw [sum_singleton]
      exact (moment_prime_pow7 hP hk).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
  · intro A B hab hA hB hne
    have ha : A ≠ 0 := left_ne_zero_of_mul hne
    have hb : B ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨S, hS, hSA⟩ := hA ha
    obtain ⟨T, hT, hTB⟩ := hB hb
    have hdis : Disjoint S T := disjoint_left.mpr fun P hs ht =>
      (hS P hs).1.not_isUnit (hab (hS P hs).2 (hT P ht).2)
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro P hp
      rcases mem_union.mp hp with hs | ht
      · exact ⟨(hS P hs).1, dvd_mul_of_dvd_left (hS P hs).2 B⟩
      · exact ⟨(hT P ht).1, dvd_mul_of_dvd_right (hT P ht).2 A⟩
    · have : Finite (𝓞 K7 ⧸ B) := Ideal.finiteQuotientOfFreeOfNeBot B hb
      rw [sum_union hdis, Real.exp_add]
      exact (moment_coprime7 hab ha hb).trans
        (mul_le_mul hSA hTB (moment_nonneg _) (Real.exp_pos _).le)

private lemma sum_inv_sq_tail (M : ℕ) :
    ∑ m ∈ Icc 7 M, (1 / ((m : ℝ) - 1)) ^ 2 ≤ 1 / 5 := by
  have haux : ∀ n : ℕ,
      (∑ m ∈ Icc 7 (n + 6), (1 / ((m : ℝ) - 1)) ^ 2) + 1 / ((n : ℝ) + 5) ≤ 1 / 5 := by
    intro n
    induction n with
    | zero =>
      have he : Icc 7 (0 + 6) = ∅ := by decide
      rw [he, Finset.sum_empty, zero_add]
      norm_num
    | succ n ih =>
      rw [show n.succ + 6 = (n + 6) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have h1 : (0 : ℝ) < (n : ℝ) + 5 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 6 := by positivity
      have hstep : (1 / (((n : ℝ) + 6 + 1) - 1)) ^ 2 + 1 / ((n : ℝ) + 1 + 5) ≤
          1 / ((n : ℝ) + 5) := by
        have ha : (n : ℝ) + 6 + 1 - 1 = (n : ℝ) + 6 := by ring
        have hb : (n : ℝ) + 1 + 5 = (n : ℝ) + 6 := by ring
        rw [ha, hb]
        field_simp
        nlinarith
      linarith
  have hle : ∑ m ∈ Icc 7 M, (1 / ((m : ℝ) - 1)) ^ 2 ≤
      ∑ m ∈ Icc 7 (M + 6), (1 / ((m : ℝ) - 1)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
      (fun _ _ _ => sq_nonneg _)
  have hpos : (0 : ℝ) ≤ 1 / ((M : ℝ) + 5) := by positivity
  linarith [haux M]

private lemma sum_localCost7 (S : Finset (Ideal (𝓞 K7))) (hS : ∀ P ∈ S, Prime P) :
    ∑ P ∈ S, localCost7 P ≤ 3 / 5 := by
  let M := S.sup (fun P => Ideal.absNorm P)
  have hmap : ∀ P ∈ S, Ideal.absNorm P ∈ Icc 7 M := by
    intro P hP
    exact mem_Icc.mpr ⟨absNorm_prime_ge_seven (hS P hP), le_sup (f := fun J => Ideal.absNorm J) hP⟩
  rw [← sum_fiberwise_of_maps_to (g := fun P => Ideal.absNorm P) (s := S) (t := Icc 7 M) hmap
    localCost7]
  calc
    _ ≤ ∑ m ∈ Icc 7 M, (3 : ℝ) * (1 / ((m : ℝ) - 1)) ^ 2 := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hc : (S.filter (fun P => Ideal.absNorm P = m)).card ≤ 3 := by
        refine le_trans (Finset.card_le_card ?_) (shanks_card_prime_le m)
        intro P hP
        obtain ⟨hPs, hPm⟩ := mem_filter.mp hP
        exact mem_filter.mpr ⟨mem_idealLayer.mpr ⟨(hS P hPs).ne_zero, hPm⟩, hS P hPs⟩
      calc
        _ = ∑ _P ∈ S.filter (fun P => Ideal.absNorm P = m), (1 / ((m : ℝ) - 1)) ^ 2 :=
          sum_congr rfl fun P hP => by rw [localCost7, (mem_filter.mp hP).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = 3 * ∑ m ∈ Icc 7 M, (1 / ((m : ℝ) - 1)) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 3 * (1 / 5) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail M) (by norm_num)
    _ = 3 / 5 := by norm_num

private lemma shanks_moment {I : Ideal (𝓞 K7)} (hI : I ≠ 0) :
    moment ((𝓞 K7) ⧸ I) ≤ 39 / 20 := by
  obtain ⟨S, hS, h⟩ := moment_ideal7 hI
  apply (h.trans (Real.exp_le_exp.mpr (sum_localCost7 S (fun P hP => (hS P hP).1)))).trans
  have hlog : (3 / 5 : ℝ) + 1 / 15 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log (by norm_num)] at he
  have h0 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / 15)) (Real.exp_pos (3 / 5)).le
  linarith

private def quotientChar7 (q : ℕ) (r : Fr K7) (hq : q • r = 0) :
    AddChar (QMod (q : 𝓞 K7)) ℂ where
  toFun := liftWave r q
  map_zero_eq_one' := by
    rw [← map_zero (qModMk (q : 𝓞 K7)), liftWave_mk hq, wave_zero]
  map_add_eq_mul' x y := by
    obtain ⟨a, rfl⟩ := qModMk_surjective _ x
    obtain ⟨b, rfl⟩ := qModMk_surjective _ y
    rw [← map_add, liftWave_mk hq, liftWave_mk hq, liftWave_mk hq, wave_add]

private lemma quotientChar7_inj {q : ℕ} {r s : Fr K7} (hr : q • r = 0) (hs : q • s = 0)
    (h : quotientChar7 q r hr = quotientChar7 q s hs) : r = s := by
  ext x
  have hw : wave r x = wave s x := by
    rw [← liftWave_mk hr, ← liftWave_mk hs]
    exact congrArg (fun f => f (qModMk (q : 𝓞 K7) x)) h
  apply AddCircle.injective_toCircle one_ne_zero
  exact Subtype.ext hw

private lemma mean_quotientChar7 {q : ℕ} (hpos : 0 < q) {r : Fr K7} (hq : q • r = 0) :
    unitMean (quotientChar7 q r hq) = ram r := by
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hq
  have hr := Nat.pos_of_dvd_of_pos hd hpos
  have : Finite (QMod (q : 𝓞 K7)) := finite_qMod (Nat.cast_ne_zero.mpr hpos.ne')
  have : Finite (QMod (addOrderOf r : 𝓞 K7)) := finite_qMod (Nat.cast_ne_zero.mpr hr.ne')
  have hd' : (addOrderOf r : 𝓞 K7) ∣ (q : 𝓞 K7) := Nat.cast_dvd_cast hd
  rw [ram, ← unitMean_map _ (qModMap_surjective hd')]
  apply congrArg unitMean
  funext x
  obtain ⟨a, rfl⟩ := qModMk_surjective _ x
  change liftWave r q (qModMk (q : 𝓞 K7) a) = liftWave r (addOrderOf r) (qModMap hd' (qModMk (q : 𝓞 K7) a))
  rw [liftWave_mk hq, qModMap_mk, liftWave_mk (addOrderOf_nsmul_eq_zero r)]

private lemma ram_moment_le7 {q : ℕ} (hq : 0 < q) (S : Finset (Fr K7)) (hS : ∀ r ∈ S, q • r = 0) :
    ∑ r ∈ S, ‖ram r‖ ^ 3 ≤ moment (QMod (q : 𝓞 K7)) := by
  have : Finite (QMod (q : 𝓞 K7)) := finite_qMod (Nat.cast_ne_zero.mpr hq.ne')
  let e := fun r : S => quotientChar7 q r.val (hS r.val r.property)
  have hi : Function.Injective e :=
    fun r s he => Subtype.ext (quotientChar7_inj (hS r.val r.property) (hS s.val s.property) he)
  rw [moment_eq, ← sum_attach]
  apply sum_injected _ _ _ (fun _ => by positivity) e hi.injOn
  intro r _
  dsimp only [e]
  rw [mean_quotientChar7 hq]

theorem ram_cube_sum_le7 (S : Finset (Fr K7)) (hord : ∀ r ∈ S, 0 < addOrderOf r) :
    ∑ r ∈ S, ‖ram r‖ ^ 3 ≤ (39 / 20 : ℝ) := by
  let q := ∏ r ∈ S, addOrderOf r
  have hq : 0 < q := prod_pos hord
  have hS (r : Fr K7) (hr : r ∈ S) : q • r = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_prod_of_mem addOrderOf hr)
  have hne : spanI (q : 𝓞 K7) ≠ 0 := mt spanI_eq_zero.mp (Nat.cast_ne_zero.mpr hq.ne')
  exact (ram_moment_le7 hq S hS).trans (shanks_moment hne)

theorem singular_norm_sub_one7 (S : Finset (Fr K7)) (hs : 0 ∈ S)
    (hord : ∀ r ∈ S, 0 < addOrderOf r) (z : 𝓞 K7) :
    ‖(∑ r ∈ S, (ram r) ^ 3 * wave r (-z)) - 1‖ ≤ (19 / 20 : ℝ) := by
  have h := ram_cube_sum_le7 S hord
  rw [← add_sum_erase _ _ hs, ram_zero, norm_one, one_pow] at h
  rw [← add_sum_erase _ _ hs, ram_zero, wave_zero_left, one_pow, one_mul, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  simp_rw [norm_mul, norm_pow, norm_wave, mul_one]
  linarith

/-- Uniform singular series lower bound `(1/20)` for EVERY `z : 𝓞 K7`. -/
theorem singular_lower7 (S : Finset (Fr K7)) (hs : 0 ∈ S)
    (hord : ∀ r ∈ S, 0 < addOrderOf r) (z : 𝓞 K7) :
    (1 / 20 : ℝ) ≤ (∑ r ∈ S, (ram r) ^ 3 * wave r (-z)).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (singular_norm_sub_one7 S hs hord z))).1
  rw [Complex.sub_re, Complex.one_re] at h
  linarith

end Shanks7
end
