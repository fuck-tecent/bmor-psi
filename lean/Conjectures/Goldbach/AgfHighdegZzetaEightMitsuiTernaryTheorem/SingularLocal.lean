import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SingularUnit
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloPrimes

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SingularLocal (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

namespace Ramanujan

open Finset
variable {K : Type} [Field K] [NumberField K]

def localCost (P : Ideal (𝓞 K)) : ℝ :=
  if Ideal.absNorm P = 2 then Real.log 2 else (1 / ((Ideal.absNorm P : ℝ) - 1))^2

lemma localCost_nonneg (P : Ideal (𝓞 K)) : 0 ≤ localCost P := by unfold localCost; split <;> positivity

lemma moment_prime_pow {P : Ideal (𝓞 K)} (hP : Prime P) {n : ℕ} (hn : n ≠ 0) :
    moment ((𝓞 K) ⧸ (P^n)) ≤ 1 + (1 / ((Ideal.absNorm P : ℝ) - 1))^2 := by
  have : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  have : Finite ((𝓞 K) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP.ne_zero
  have : Finite ((𝓞 K) ⧸ (P^n)) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n hP.ne_zero)
  have hle : P^n ≤ P := Ideal.pow_le_self hn
  have hunit : ∀ x : (𝓞 K) ⧸ (P^n), IsUnit x ↔ Ideal.Quotient.factor hle x ≠ 0 := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.isUnit_mk_pow_iff_notMem P hn, ne_eq,
      Ideal.Quotient.eq_zero_iff_mem]
  apply (moment_local _ (Ideal.Quotient.factor_surjective hle) hunit).trans_eq
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

omit [NumberField K] in
lemma moment_unit {I : Ideal (𝓞 K)} (hI : IsUnit I) :
    moment ((𝓞 K) ⧸ I) ≤ 1 := by
  have : Subsingleton ((𝓞 K) ⧸ I) := by
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]
    exact (Ideal.isUnit_iff.mp hI).symm ▸ Submodule.mem_top
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ I)
  apply (moment_le ((𝓞 K) ⧸ I)).trans
  rw [Fintype.card_eq_one_iff.mpr ⟨0,fun _ => Subsingleton.elim _ _⟩,
    Fintype.card_eq_one_iff.mpr ⟨1,fun _ => Subsingleton.elim _ _⟩]
  norm_num

lemma coprime_of_rel {I J : Ideal (𝓞 K)} (h : IsRelPrime I J) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.isUnit_iff]
  exact h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right)

lemma moment_coprime {I J : Ideal (𝓞 K)} (h : IsRelPrime I J) (hI : I ≠ 0) (hJ : J ≠ 0) :
    moment ((𝓞 K) ⧸ (I*J)) ≤ moment ((𝓞 K) ⧸ I) * moment ((𝓞 K) ⧸ J) := by
  have : Finite ((𝓞 K) ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have : Finite ((𝓞 K) ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  have : Finite ((𝓞 K) ⧸ (I*J)) :=
    Ring.HasFiniteQuotients.finiteQuotient (mul_ne_zero hI hJ)
  let e := (Ideal.quotientMulEquivQuotientProd I J (coprime_of_rel h)).symm
  exact (moment_surj e.toRingHom e.surjective).trans (moment_prod _ _)

/-- The product bound only sees distinct prime divisors of the modulus. -/
theorem moment_ideal {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    ∃ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, Prime P ∧ P ∣ I) ∧
      moment ((𝓞 K) ⧸ I) ≤ Real.exp (∑ P ∈ S, localCost P) := by
  let claim := fun J : Ideal (𝓞 K) => J ≠ 0 →
    ∃ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, Prime P ∧ P ∣ J) ∧
      moment ((𝓞 K) ⧸ J) ≤ Real.exp (∑ P ∈ S, localCost P)
  have hunit {J : Ideal (𝓞 K)} (hJ : IsUnit J) : claim J := by
    intro _
    exact ⟨∅, by simp, by simpa using moment_unit hJ⟩
  refine UniqueFactorizationMonoid.induction_on_coprime (P:=claim) I
    (fun h => False.elim (h rfl)) (@hunit) ?_ ?_ hI
  · intro P k hP
    by_cases hk : k = 0
    · exact hunit (by rw [hk,pow_zero]; exact isUnit_one)
    intro _
    refine ⟨{P},?_,?_⟩
    · intro T hT
      rw [mem_singleton] at hT
      subst T
      exact ⟨hP,dvd_pow_self P hk⟩
    · rw [sum_singleton]
      apply (moment_prime_pow hP hk).trans
      unfold localCost
      split
      · next he => rw [he, Real.exp_log (by norm_num)]; norm_num
      · rw [add_comm]; exact Real.add_one_le_exp _
  · intro A B hab hA hB hne
    have ha : A ≠ 0 := left_ne_zero_of_mul hne
    have hb : B ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨S,hS,hSA⟩ := hA ha
    obtain ⟨T,hT,hTB⟩ := hB hb
    have : Finite ((𝓞 K) ⧸ B) := Ring.HasFiniteQuotients.finiteQuotient hb
    have hdis : Disjoint S T := disjoint_left.mpr fun P hs ht =>
      (hS P hs).1.not_isUnit (hab (hS P hs).2 (hT P ht).2)
    refine ⟨S ∪ T,?_,?_⟩
    · intro P hp
      rcases mem_union.mp hp with hs|ht
      · exact ⟨(hS P hs).1,dvd_mul_of_dvd_left (hS P hs).2 B⟩
      · exact ⟨(hT P ht).1,dvd_mul_of_dvd_right (hT P ht).2 A⟩
    · rw [sum_union hdis, Real.exp_add]
      exact (moment_coprime hab ha hb).trans
        (mul_le_mul hSA hTB (moment_nonneg _) (Real.exp_pos _).le)

private lemma sum_inverse_sq (M : ℕ) :
    ∑ k ∈ Icc 1 M, (1 / (k:ℝ))^2 ≤ 7/4 := by
  have h (m : ℕ) :
      ∑ k ∈ Icc 1 (m+2), (1 / (k:ℝ))^2 + 1 / ((m:ℝ)+2) ≤ 7/4 := by
    induction m with
    | zero =>
      rw [sum_Icc_succ_top (by decide)]
      norm_num
    | succ m ih =>
      rw [show m.succ+2 = (m+2)+1 by omega, sum_Icc_succ_top (by omega)]
      push_cast
      have hstep : (1 / ((m:ℝ)+2+1))^2 + 1 / ((m:ℝ)+1+2) ≤ 1 / ((m:ℝ)+2) := by
        rw [show (m:ℝ)+1+2 = (m:ℝ)+2+1 by ring]
        field_simp
        linarith
      linarith
  apply le_trans _ (le_trans (le_add_of_nonneg_right (by positivity)) (h M))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
    (fun _ _ _ => sq_nonneg _)

section
variable {p : ℕ} [hp : Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]

private lemma ramified_cost (h8 : p = 8)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, Prime P) :
    ∑ P ∈ S.filter (fun P => Ideal.absNorm P = 2), localCost P ≤ Real.log 2 := by
  have hc : (S.filter (fun P => Ideal.absNorm P = 2)).card ≤ 1 := by
    apply card_le_one.mpr
    intro P hP Q hQ
    exact cyclo_prime_eq_of_absNorm p (hS P (mem_filter.mp hP).1) (hS Q (mem_filter.mp hQ).1)
      (mem_filter.mp hP).2 (mem_filter.mp hQ).2
  refine (sum_le_card_nsmul _ _ (Real.log 2) (fun P hP => ?_)).trans ?_
  · rw [localCost, if_pos (mem_filter.mp hP).2]
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)

private lemma unramified_cost (h8 : p = 8)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, Prime P) {k : ℕ} (hk : 0 < k) :
    ∑ P ∈ S.filter (fun P => Ideal.absNorm P = p*k+1), localCost P ≤
      1/16 * (1 / (k:ℝ))^2 := by
  have hc : (S.filter (fun P => Ideal.absNorm P = p*k+1)).card ≤ p.totient := by
    apply le_trans _ (cyclo_card_prime_le K p (p*k+1))
    refine card_le_card ?_
    intro P hP
    obtain ⟨hPs,hPm⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨mem_idealLayer.mpr ⟨(hS P hPs).ne_zero,hPm⟩, hS P hPs⟩
  have hne : p*k+1 ≠ 2 := by rw [h8]; omega
  refine (sum_le_card_nsmul _ _ ((1 / (((p*k+1:ℕ):ℝ) - 1))^2) (fun P hP => ?_)).trans ?_
  · rw [localCost, (mem_filter.mp hP).2, if_neg hne]
  · rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)).trans
    rw [h8, show Nat.totient 8 = 4 by decide]
    push_cast
    rw [add_sub_cancel_right]
    have hk0 : (0:ℝ) < k := by positivity
    field_simp
    norm_num

/-- Summing over all possible positive degrees yields a bound below the logarithm of two. -/
theorem sum_localCost (hodd : p = 8)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, Prime P) :
    ∑ P ∈ S, localCost P ≤ Real.log 2 + 7/64 := by
  let M := S.sup (fun P => Ideal.absNorm P)
  let b := fun k => p * k + 1
  let Q := (Icc 1 M).image b
  have hp0 := NeZero.pos p
  have hnot : 2 ∉ Q := by
    intro ht
    obtain ⟨k,hk,he⟩ := mem_image.mp ht
    have hpk : p ≤ p*k := Nat.le_mul_of_pos_right p (mem_Icc.mp hk).1
    unfold b at he
    have := hp.out
    omega
  have hinj : Function.Injective b :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hp0 (Nat.add_right_cancel h)
  have hmap : ∀ P ∈ S, Ideal.absNorm P ∈ insert 2 Q := by
    intro P hP
    rcases cyclo_absNorm_prime p (hS P hP) with he|⟨k,hk,he⟩
    · rw [he]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,?_⟩,he.symm⟩
      have hPM : Ideal.absNorm P ≤ M := le_sup (f:=fun J => Ideal.absNorm J) hP
      have hpk := Nat.le_mul_of_pos_left k hp0
      omega
  rw [← sum_fiberwise_of_maps_to (g:=fun P => Ideal.absNorm P) (s:=S) (t:=insert 2 Q) hmap
    localCost, sum_insert hnot, sum_image hinj.injOn]
  have htail :
      ∑ k ∈ Icc 1 M, ∑ P ∈ S.filter (fun P => Ideal.absNorm P = b k), localCost P ≤
      (1/16:ℝ) * (7/4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_inverse_sq M) (by norm_num : (0:ℝ) ≤ 1/16))
    rw [mul_sum]
    exact sum_le_sum fun k hk => unramified_cost hodd S hS (mem_Icc.mp hk).1
  exact (add_le_add (ramified_cost hodd S hS) htail).trans_eq (by norm_num)

theorem cyclo_moment (hodd : p = 8) {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    moment ((𝓞 K) ⧸ I) ≤ 5/2 := by
  obtain ⟨S,hS,h⟩ := moment_ideal hI
  apply (h.trans (Real.exp_le_exp.mpr (sum_localCost hodd S (fun P hP => (hS P hP).1)))).trans
  rw [Real.exp_add, Real.exp_log (by norm_num)]
  have h := Real.add_one_le_exp (-(7/64))
  rw [Real.exp_neg] at h
  have hh := (le_inv_comm₀ (by norm_num : (0:ℝ) < -(7/64)+1) (Real.exp_pos _)).mp h
  linarith

end
end Ramanujan
end CMGold
end
