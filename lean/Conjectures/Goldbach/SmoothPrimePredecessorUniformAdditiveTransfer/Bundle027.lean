import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle001
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle009
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle022
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle024
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle025
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle026

section
namespace SmoothPred.M6Elimination

open scoped BigOperators
open Finset

noncomputable section

theorem divisorTriples_card_le (n : ℕ) (hn : n ≠ 0) :
    (divisorTriples n).card ≤ n.divisors.card ^ 2 := by
  classical
  have hmem (d : ℕ × ℕ × ℕ) (hd : d ∈ divisorTriples n) :
      n = d.1*d.2.1*d.2.2 := (Finset.mem_filter.mp hd).2
  have hdiv : (divisorTriples n).card ≤ (n.divisors ×ˢ n.divisors).card := by
    apply Finset.card_le_card_of_injOn (fun d : ℕ × ℕ × ℕ => (d.1,d.2.1))
    · intro d hd
      have h := hmem d hd
      apply Finset.mem_product.mpr
      exact ⟨Nat.mem_divisors.mpr ⟨⟨d.2.1*d.2.2, by change n = d.1 * (d.2.1*d.2.2); rw [h]; ac_rfl⟩,hn⟩,
        Nat.mem_divisors.mpr ⟨⟨d.1*d.2.2, by change n = d.2.1 * (d.1*d.2.2); rw [h]; ac_rfl⟩,hn⟩⟩
    · rintro ⟨a,b,c⟩ hx ⟨d,e,f⟩ hy hxy
      have h₁ : a = d := congrArg Prod.fst hxy
      have h₂ : b = e := congrArg Prod.snd hxy
      subst d
      subst e
      have hx' : n = a*b*c := hmem _ hx
      have hy' : n = a*b*f := hmem _ hy
      have hp : 0 < a*b := by
        by_contra! hz
        have hzero : a*b = 0 := Nat.eq_zero_of_le_zero hz
        exact hn (by simp [hx', hzero])
      have hc : c = f := Nat.eq_of_mul_eq_mul_left hp (hx'.symm.trans hy')
      subst f
      rfl
  simpa [Finset.card_product, pow_two] using hdiv

theorem le_totient_mul_card_divisors (n : ℕ) (hn : n ≠ 0) :
    n ≤ n.totient * n.divisors.card := by
  classical
  let S := n.primeFactors
  have hdpos : 0 < ∏ p ∈ S, (p - 1) := Finset.prod_pos fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hb : ∏ p ∈ S, p ≤ (∏ p ∈ S, (p-1)) * n.divisors.card := by
    rw [Nat.card_divisors hn, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun p hp => ?_
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have he : 2 ≤ n.factorization p + 1 := by
      have := hpr.factorization_pos_of_dvd hn hpd
      omega
    calc
      p ≤ (p - 1) * 2 := by have := hpr.two_le; omega
      _ ≤ _ := Nat.mul_le_mul_left _ he
  apply Nat.le_of_mul_le_mul_right _ hdpos
  calc
    n * ∏ p ∈ S, (p - 1) = n.totient * ∏ p ∈ S, p :=
      (Nat.totient_mul_prod_primeFactors n).symm
    _ ≤ n.totient * ((∏ p ∈ S, (p - 1)) * n.divisors.card) :=
      Nat.mul_le_mul_left _ hb
    _ = _ := by ac_rfl

private theorem rpow_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (ε : ℝ) :
    (∏ p ∈ S, f p) ^ ε = ∏ p ∈ S, (f p) ^ ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hit ih =>
    have hi := hf i (Finset.mem_insert_self _ _)
    have hT : ∀ j ∈ T, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hit, Real.mul_rpow hi (Finset.prod_nonneg hT),
      ih hT, Finset.prod_insert hit]



theorem card_divisors_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  classical
  let a : ℝ := (2 : ℝ)^ε
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) hε
  let C₀ : ℝ := max 1 (a - 1)⁻¹
  have hC : 1 ≤ C₀ := le_max_left _ _
  have hCa : 1 ≤ C₀*(a-1) :=
    (inv_le_iff_one_le_mul₀ (sub_pos.mpr ha)).mp (le_max_right _ _)
  have hsmall (e : ℕ) : (e : ℝ)+1 ≤ C₀*a^e := by
    calc
      _ = 1 + (e : ℝ)*1 := by ring
      _ ≤ C₀ + (e : ℝ)*(C₀*(a-1)) :=
        (add_le_add) hC (mul_le_mul_of_nonneg_left hCa (by positivity))
      _ = C₀*(1 + (e : ℝ)*(a-1)) := by ring
      _ ≤ C₀*a^e := mul_le_mul_of_nonneg_left
        (one_add_mul_sub_le_pow (by linarith : -1 ≤ a) e) (by linarith)
  obtain ⟨P,hP⟩ := exists_nat_ge ((2 : ℝ)^ε⁻¹)
  have hlarge (p : ℕ) (hp : P ≤ p) : 2 ≤ (p : ℝ)^ε := by
    have h : (2 : ℝ)^ε⁻¹ ≤ (p : ℝ) :=
      hP.trans (by exact_mod_cast hp)
    have h' := Real.rpow_le_rpow (by positivity) h hε.le
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      inv_mul_cancel₀ hε.ne', Real.rpow_one] at h'
  have hbin (e : ℕ) : (e : ℝ)+1 ≤ (2 : ℝ)^e := by
    have hb := one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 2) e
    norm_num at hb
    simpa [add_comm] using hb
  refine ⟨C₀^P, one_le_pow₀ hC, ?_⟩
  intro n hn
  let S := n.primeFactors
  let f (p : ℕ) : ℝ := (((p : ℝ)^ε)^(n.factorization p))
  let g (p : ℕ) : ℝ := if p < P then C₀ else 1
  have hprod :
      ∏ p ∈ S, f p = (n : ℝ)^ε := by
    have heq (p : ℕ) : f p = ((p : ℝ)^(n.factorization p)) ^ ε := by
      unfold f
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm ε,
        Real.rpow_natCast_mul (Nat.cast_nonneg p)]
    simp_rw [heq]
    rw [← rpow_finset_prod S _ (by intros; positivity)]
    simp_rw [← Nat.cast_pow]
    rw [← Nat.cast_prod]
    congr 1
    exact_mod_cast (Nat.prod_factorization_pow_eq_self hn)
  have hg : ∏ p ∈ S, g p ≤ C₀^P := by
    unfold g
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    apply pow_le_pow_right₀ hC
    simpa using (Finset.card_le_card (show S.filter (· < P) ⊆ Finset.range P from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2))
  have hgpos (p : ℕ) : 0 ≤ g p := by unfold g; split <;> linarith
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p : ℝ)+1) := by
      rw [Nat.card_divisors hn, Nat.cast_prod]
      push_cast
      rfl
    _ ≤ ∏ p ∈ S, g p * f p := by
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro p hp
      by_cases hpP : p < P
      · rw [show g p = C₀ from ite_eq_left hpP]
        refine (hsmall _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        unfold f a
        have hp₂ : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp₂ hε.le) _
      · rw [show g p = 1 from ite_eq_right hpP, one_mul]
        exact (hbin _).trans (pow_le_pow_left₀ (by norm_num)
          (hlarge p (Nat.le_of_not_gt hpP)) _)
    _ = (∏ p ∈ S, g p) * (n : ℝ)^ε := by rw [Finset.prod_mul_distrib,hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)

private theorem reducingModulus_inv {n : ℕ} [NeZero n] (B : ZMod n) :
    (1 : ℝ) / reducingModulus B = (n.gcd B.val : ℝ) / (n : ℝ) := by
  have hm : (0 : ℝ) < (reducingModulus B : ℝ) := by exact_mod_cast reducingModulus_pos B
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [div_eq_div_iff hm.ne' hn.ne', one_mul]
  exact_mod_cast
    ((Nat.div_mul_cancel (Nat.gcd_dvd_left n B.val) :
      reducingModulus B * n.gcd B.val = n).symm.trans (Nat.mul_comm _ _))



theorem m6_budget_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (B : ZMod n),
      m6Budget B ≤ 2*C^7 * (n : ℝ)^(7*ε) * ((n.gcd B.val : ℝ)/(n : ℝ)) := by
  obtain ⟨C,hC,hτ⟩ := card_divisors_subpower ε hε
  refine ⟨C,hC,?_⟩
  intro n hn B
  let m := reducingModulus B
  let T : ℝ := C * (n : ℝ)^ε
  have hT : 0 ≤ T := mul_nonneg (by linarith) (by positivity)
  have hm : 0 < m := reducingModulus_pos B
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmp : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hnp : (0 : ℝ) < (n.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have τn : (n.divisors.card : ℝ) ≤ T := hτ n (NeZero.ne n)
  have τm : (m.divisors.card : ℝ) ≤ T := by
    have hmn : m ≤ n := Nat.le_of_dvd (NeZero.pos n) (reducingModulus_dvd B)
    exact (hτ m hm.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmn) hε.le) (by linarith))
  have htn : (n : ℝ)/(n.totient : ℝ) ≤ T := by
    apply (div_le_iff₀ hnp).mpr
    calc
      (n : ℝ) ≤ (n.totient : ℝ)*(n.divisors.card : ℝ) := by
        exact_mod_cast le_totient_mul_card_divisors n (NeZero.ne n)
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left τn hnp.le
  have htm : (1 : ℝ)/(m.totient : ℝ) ≤ T / m := by
    apply (div_le_div_iff₀ hmp hmr).mpr
    rw [one_mul, mul_comm T]
    calc
      (m : ℝ) ≤ (m.totient : ℝ)*(m.divisors.card : ℝ) := by
        exact_mod_cast le_totient_mul_card_divisors m hm.ne'
      _ ≤ _ := mul_le_mul_of_nonneg_left τm hmp.le
  have hD : ((divisorTriples n).card : ℝ) ≤ T^2 := by
    calc
      _ ≤ (n.divisors.card : ℝ)^2 := by exact_mod_cast divisorTriples_card_le n (NeZero.ne n)
      _ ≤ T^2 := pow_le_pow_left₀ (by positivity) τn _
  unfold m6Budget
  change (2 * ↑(divisorTriples n).card * (n : ℝ)^4) / ((n.totient : ℝ)^4 * (m.totient : ℝ)) ≤ _
  calc
    _ = 2 * ↑(divisorTriples n).card * ((n : ℝ)/(n.totient : ℝ))^4 *
        ((1 : ℝ)/(m.totient : ℝ)) := by rw [div_pow]; ring
    _ ≤ 2 * T^2 * T^4 * (T / m) := by
      have hN : ((n : ℝ)/(n.totient : ℝ))^4 ≤ T^4 :=
        pow_le_pow_left₀ (by positivity) htn _
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hN
          (by positivity) (by positivity))
        htm (by positivity) (by positivity)
    _ = 2 * T^7 * ((1 : ℝ)/m) := by ring
    _ = _ := by
      rw [show (1 : ℝ) / (m : ℝ) = _ from reducingModulus_inv B]
      unfold T
      have hexp : ((n : ℝ)^ε)^(7 : ℕ) = (n : ℝ)^(7*ε) := by
        rw [mul_comm (7 : ℝ) ε, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
          Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
      rw [mul_pow, hexp]
      ring



theorem m6_quantitative (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (χ : (ZMod n)ˣ →* ℂ) (A B : ZMod n),
      ‖normalizedTwist χ A B‖ ≤ C * (n : ℝ)^ε *
        ((n.gcd B.val : ℝ)/(n : ℝ))^((4 : ℝ)⁻¹) ∧
      ∀ (m d : ℕ) [NeZero m] (_h : n = m*d) (c : ZMod m),
        ‖restrictedNormalizedTwist χ A B c‖ ≤ C * (n : ℝ)^ε *
          ((n.gcd B.val : ℝ)/(n : ℝ))^((4 : ℝ)⁻¹) := by
  let ε₀ := 4*ε/7
  have hε₀ : 0 < ε₀ := by unfold ε₀; positivity
  obtain ⟨K,hK,hbound⟩ := m6_budget_subpower ε₀ hε₀
  have hbase : (0 : ℝ) < 2*K^7 := by positivity
  refine ⟨(2*K^7)^((4 : ℝ)⁻¹), Real.rpow_pos_of_pos hbase _, ?_⟩
  intro n hn χ A B
  have hm6 : (m6Budget B)^((4 : ℝ)⁻¹) ≤
       (2*K^7)^((4 : ℝ)⁻¹) * (n : ℝ)^ε *
         ((n.gcd B.val : ℝ)/(n : ℝ))^((4 : ℝ)⁻¹) := by
    have hp : 0 ≤ m6Budget B := by unfold m6Budget; positivity
    have hv := Real.rpow_le_rpow hp (hbound n B) (by norm_num : (0 : ℝ) ≤ 4⁻¹)
    refine hv.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 4
    unfold ε₀
    ring
  exact ⟨(normalized_twist_norm_le χ A B).trans hm6,
    fun m d _ h c => (restricted_m6_bound h χ A B c).trans hm6⟩






end
end SmoothPred.M6Elimination

end


section
namespace SmoothPred.M2LocalBound

open scoped BigOperators
open Finset SmoothPred.M2DetBridge SmoothPred.M2GateFibre SmoothPred.M2LiftedPhase
  SmoothPred.M6Elimination SmoothPred.M2GcdTails

noncomputable section

variable {N R m g q Q : ℕ} [NeZero N]

theorem liftB_gcd_le (hN : N = R*g) (hR : R = m*q) (hq : q = g*Q)
    (lam d i G : ℕ) (h : Vec N) (hi : i.Coprime Q)
    (hl : lam.gcd q ≤ G) (huv : (h.1.val*h.2.val).gcd q ≤ G) (hd : d.gcd q ≤ G) :
    N.gcd (liftB (d : ℤ) (i : ℤ) ((m*lam : ℕ) : ZMod N) h).val ≤ m*g^2*G^3 := by
  let x := m*lam*h.1.val*h.2.val*i*d
  have hx : liftB (d : ℤ) (i : ℤ) ((m*lam : ℕ) : ZMod N) h =
      ((-(x : ℤ) : ℤ) : ZMod N) := by
    unfold liftB phaseB coef1 x
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hqpos : 0 < q := by
    have hNpos : 0 < R*g := hN ▸ NeZero.pos N
    have hRpos : 0 < R := Nat.pos_of_mul_pos_right hNpos
    exact Nat.pos_of_mul_pos_left (hR ▸ hRpos)
  rw [hx, Nat.gcd_comm N, gcd_val_intCast, Int.natAbs_neg, Int.natAbs_natCast,
    hN, hR, hq]
  exact inverse_coefficient_gcd_bound m g Q lam h.1.val h.2.val i d G
    (hq ▸ hqpos) hi (hq ▸ hl) (hq ▸ huv) (hq ▸ hd)

private theorem m6_budget_explicit_root (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) [NeZero n] (b : ZMod n),
      (m6Budget b)^((4 : ℝ)⁻¹) ≤ K * (n : ℝ)^(7*ε/4) *
        ((n.gcd b.val : ℝ)/(n : ℝ))^((4 : ℝ)⁻¹) := by
  obtain ⟨C,hC,hB⟩ := m6_budget_subpower ε hε
  have hC' : 0 < C := by linarith
  refine ⟨(2*C^7)^((4 : ℝ)⁻¹), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro n hn b
  have hp : 0 ≤ m6Budget b := by unfold m6Budget; positivity
  refine (Real.rpow_le_rpow hp (hB n b) (by norm_num : (0 : ℝ) ≤ 4⁻¹)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 4



theorem good_budget_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (N R m g q G : ℕ) [NeZero N] (b : ZMod N),
      N = R*g → R = m*q → (m : ℝ) ≤ G → (g : ℝ) ≤ (G : ℝ)^4 →
      (G : ℝ) ≤ (q : ℝ)^((1 : ℝ)/1000) →
      N.gcd b.val ≤ m*g^2*G^3 →
      (g : ℝ)^2 * (m6Budget b)^((4 : ℝ)⁻¹) ≤ K * (q : ℝ)^(-(1 : ℝ)/5) := by
  obtain ⟨K,hK,hK'⟩ := m6_budget_explicit_root ((1 : ℝ)/1000) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro N R m g q G inst b hN hR hm hg hG hc
  have hNg : 0 < R*g := hN ▸ NeZero.pos N
  have hg0 : 0 < g := Nat.pos_of_mul_pos_left hNg
  have hmQ : 0 < m*q := hR ▸ Nat.pos_of_mul_pos_right hNg
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right hmQ
  have hg0' : 0 < (g : ℝ) := by exact_mod_cast hg0
  have hq₀ : 0 < q := Nat.pos_of_mul_pos_left hmQ
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq₀
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq₀
  have hpow (k : ℕ) : (G : ℝ)^k ≤ (q : ℝ)^((k : ℝ)/1000) := by
    calc
      _ ≤ ((q : ℝ)^((1 : ℝ)/1000))^k := pow_le_pow_left₀ (Nat.cast_nonneg _) hG _
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hq0.le]; congr 1; ring
  have hg₂ : (g : ℝ)^2 ≤ (q : ℝ)^((8 : ℝ)/1000) := by
    calc
      _ ≤ ((G : ℝ)^4)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hg _
      _ = (G : ℝ)^8 := by ring
      _ ≤ _ := hpow 8
  have hN₂ : (N : ℝ) ≤ (q : ℝ)^2 := by
    calc
      _ = (q : ℝ)*((m : ℝ)*(g : ℝ)) := by rw [hN,hR,Nat.cast_mul,Nat.cast_mul]; ring
      _ ≤ (q : ℝ)*(G : ℝ)^5 := by
        apply mul_le_mul_of_nonneg_left _ hq0.le
        calc
          _ ≤ (G : ℝ)*(G : ℝ)^4 := mul_le_mul hm hg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = _ := by ring
      _ ≤ (q : ℝ)*(q : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hq0.le
        exact (hpow 5).trans (by
          conv_rhs => rw [← Real.rpow_one (q : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
      _ = _ := by ring
  have hratio : ((N.gcd b.val : ℕ) : ℝ)/(N : ℝ) ≤
        (q : ℝ)^((7 : ℝ)/1000 - 1) := by
    have hc' : ((N.gcd b.val : ℕ) : ℝ) ≤ (m : ℝ)*(g : ℝ)^2*(G : ℝ)^3 := by
      exact_mod_cast hc
    calc
      _ ≤ ((m : ℝ)*(g : ℝ)^2*(G : ℝ)^3)/(N : ℝ) :=
        div_le_div_of_nonneg_right hc' (Nat.cast_nonneg _)
      _ = ((g : ℝ)*(G : ℝ)^3)/(q : ℝ) := by
        rw [hN,hR,Nat.cast_mul,Nat.cast_mul]
        field_simp [hm0.ne',hg0'.ne']
      _ ≤ (G : ℝ)^7/(q : ℝ) := by
        apply div_le_div_of_nonneg_right _ hq0.le
        exact (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (G : ℝ)^3)).trans_eq (by ring)
      _ ≤ (q : ℝ)^((7 : ℝ)/1000)/(q : ℝ) := div_le_div_of_nonneg_right (hpow 7) hq0.le
      _ = _ := by rw [Real.rpow_sub hq0,Real.rpow_one]
  have hNpow : (N : ℝ)^((7 : ℝ)/1000/4) ≤ (q : ℝ)^((14 : ℝ)/1000/4) := by
    calc
      _ ≤ ((q : ℝ)^2)^((7 : ℝ)/1000/4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hN₂ (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul hq0.le]; congr 1; norm_num
  have hratio' := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (N.gcd b.val : ℝ)/(N : ℝ))
    hratio (by norm_num : (0 : ℝ) ≤ 4⁻¹)
  rw [← Real.rpow_mul hq0.le] at hratio'
  have h₀ := hK' N b
  have h₁ : (m6Budget b)^((4 : ℝ)⁻¹) ≤ K * (N : ℝ)^((7 : ℝ)/1000/4) *
      ((N.gcd b.val : ℝ)/(N : ℝ))^((4 : ℝ)⁻¹) := by
    convert h₀ using 4; norm_num
  calc
    _ ≤ (g : ℝ)^2 * (K * (N : ℝ)^((7 : ℝ)/1000/4) *
        ((N.gcd b.val : ℝ)/(N : ℝ))^((4 : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ (q : ℝ)^((8 : ℝ)/1000) * (K * (q : ℝ)^((14 : ℝ)/1000/4) *
        (q : ℝ)^(((7 : ℝ)/1000-1)*4⁻¹)) :=
      mul_le_mul hg₂ (mul_le_mul (mul_le_mul_of_nonneg_left hNpow hK.le) hratio'
        (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = K * (q : ℝ)^((8 : ℝ)/1000+(14 : ℝ)/1000/4+((7 : ℝ)/1000-1)*4⁻¹) := by
      rw [Real.rpow_add hq0,Real.rpow_add hq0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)) hK.le



theorem exists_det_one_of_coprime (q u v : ℕ) (hp : (u.gcd v).Coprime q) :
    ∃ w : Vec q, det ((u : ZMod q),(v : ZMod q)) w = 1 := by
  let z := ZMod.unitOfCoprime (u.gcd v) hp
  let U : ZMod q := (u.gcdA v : ℤ)
  let V : ZMod q := (u.gcdB v : ℤ)
  have he : (u : ZMod q)*U+(v : ZMod q)*V = (z : ZMod q) := by
    have h := congrArg (fun y : ℤ => (y : ZMod q)) (Nat.gcd_eq_gcd_ab u v)
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.coe_unitOfCoprime,U,V,z] using h.symm
  refine ⟨(-V*(↑z⁻¹ : ZMod q),U*(↑z⁻¹ : ZMod q)), ?_⟩
  calc
    _ = ((u : ZMod q)*U+(v : ZMod q)*V)*(↑z⁻¹ : ZMod q) := by unfold det; ring
    _ = 1 := by rw [he,z.mul_inv]

def canonicalLift {R N : ℕ} (h : Vec R) : Vec N :=
  ((h.1.val : ZMod N),(h.2.val : ZMod N))

omit [NeZero N] in
theorem red_canonical_lift {R N : ℕ} [NeZero R] (hd : R ∣ N) (h : Vec R) :
    red (q:=R) (canonicalLift (N:=N) h) = h := by
  apply Prod.ext <;> simp only [red,canonicalLift,ZMod.cast_natCast hd,ZMod.natCast_zmod_val]

omit [NeZero N] in
theorem cast_cast_of_dvd {N R q : ℕ} (hRq : q ∣ R) (hNR : R ∣ N) (z : ZMod N) :
    (ZMod.cast (ZMod.cast z : ZMod R) : ZMod q) = ZMod.cast z :=
  DFunLike.congr_fun (ZMod.castHom_comp hRq hNR) z




theorem m5_good_entry_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {R m q : ℕ} [NeZero R] [NeZero m] [NeZero q]
      (_hR : R = m*q) (h h₀ : Vec R) (r : ZMod R) (χ : (ZMod R)ˣ →* ℂ) (d lam G : ℕ),
      (h.1.val.gcd h.2.val).Coprime q →
      (h.1.val*h.2.val).gcd q ≤ G →
      d.gcd q ≤ G → lam.gcd q ≤ G →
      (m : ℝ) ≤ G → (G : ℝ) ≤ (q : ℝ)^((1 : ℝ)/1000) →
      ((det (red (q:=q) h) (red (q:=q) h₀)).val.gcd q : ℝ) ≤ (G : ℝ)^4 →
      ‖weightedM5Gram q χ r ((m*lam : ℕ) : ZMod R) (d : ZMod R) h h₀‖ ≤
        K * (q : ℝ)^(-(1 : ℝ)/5) := by
  obtain ⟨K,hK,hbudget⟩ := good_budget_bound
  refine ⟨K,hK,?_⟩
  intro R m q iR im iq hR h h₀ r χ d lam G hprim huv hd hlam hm hG hg
  let hRq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  let hq := red (q:=q) h
  let h₀q := red (q:=q) h₀
  obtain ⟨wq,hbw⟩ := exists_det_one_of_coprime q h.1.val h.2.val hprim
  have hb : det hq wq = 1 := by
    simpa only [hq,red,ZMod.cast_eq_val] using hbw
  let Δ := det hq h₀q
  let g := Δ.val.gcd q
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  let _ : NeZero g := ⟨hg0.ne'⟩
  let Q := q/g
  have HQ : 0 < Q := by
    simpa only [Q,g,Nat.gcd_comm] using Nat.div_gcd_pos_of_pos_left Δ.val (NeZero.pos q)
  let _ : NeZero Q := ⟨HQ.ne'⟩
  have hqg : q = g*Q := (Nat.mul_div_cancel_left' (Nat.gcd_dvd_right Δ.val q)).symm
  let a := Δ.val/g
  have ha : a.Coprime Q := Nat.coprime_div_gcd_div_gcd hg0
  let u := ZMod.unitOfCoprime a ha
  let i := (↑u⁻¹ : ZMod Q).val
  have hi : i.Coprime Q := ZMod.val_coe_unit_coprime u⁻¹
  let A := (det h₀q wq).val
  have hgΔ : g*a = Δ.val := Nat.mul_div_cancel_left' (Nat.gcd_dvd_left Δ.val q)
  let N := R*g
  have hN0 : 0 < N := Nat.mul_pos (NeZero.pos R) hg0
  let _ : NeZero N := ⟨hN0.ne'⟩
  let hNR : R ∣ N := ⟨g,rfl⟩
  let hNq : q ∣ N := hRq.trans hNR
  let H := canonicalLift (N:=N) h
  let H₀ := canonicalLift (N:=N) h₀
  let W := canonicalLift (N:=N) wq
  have hH : red (q:=R) H = h := red_canonical_lift hNR h
  have hH₀ : red (q:=R) H₀ = h₀ := red_canonical_lift hNR h₀
  have hW : red (q:=q) (red (q:=R) W) = wq := by
    apply Prod.ext <;> simp only [W,canonicalLift,red,cast_cast_of_dvd hRq hNR,
      ZMod.cast_natCast hNq, ZMod.natCast_zmod_val]
  have hB : det (red (red (q:=R) H)) (red (red (q:=R) W)) = (1 : ZMod q) := by
    rw [hH,hW]
    exact hb
  have hHrec : red (red (q:=R) H₀) = lin (red (red (q:=R) H)) (red (red (q:=R) W))
      (ZMod.cast ((A : ℤ) : ZMod R)) ((g : ZMod q)*((a : ℤ) : ZMod q)) := by
    rw [hH,hH₀,hW,Int.cast_natCast,Int.cast_natCast,ZMod.cast_natCast hRq, ← Nat.cast_mul,
      hgΔ,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    exact (reconstruct hq wq h₀q hb).symm
  have hu : ((a : ℤ) : ZMod Q) = ↑u := by
    rw [Int.cast_natCast,ZMod.coe_unitOfCoprime]
  have hi' : ((i : ℤ) : ZMod Q) = ↑u⁻¹ := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hlin := m5_weighted_gram_bound (N:=N) (m:=m) rfl hR hqg
    (A : ℤ) (d : ℤ) (a : ℤ) (i : ℤ) (r.val : ZMod N) ((m*lam : ℕ) : ZMod N)
    H W H₀ χ u hu hi' hB hHrec
  rw [hH,hH₀,ZMod.cast_natCast hNR,ZMod.cast_natCast hNR,ZMod.natCast_zmod_val,Int.cast_natCast] at hlin
  have hHval : H.1.val = h.1.val ∧ H.2.val = h.2.val := by
    have hRN : R ≤ N := Nat.le_of_dvd hN0 hNR
    exact ⟨ZMod.val_natCast_of_lt (h.1.val_lt.trans_le hRN),
      ZMod.val_natCast_of_lt (h.2.val_lt.trans_le hRN)⟩
  have hInv := liftB_gcd_le (N:=N) rfl hR hqg lam d i G H hi hlam
    (by simpa only [hHval.1,hHval.2] using huv) hd
  exact hlin.trans (hbudget N R m g q G _ rfl hR hm hg hG hInv)





end
end SmoothPred.M2LocalBound

end


section
namespace SmoothPred.M2OrbitFourier

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.M6Elimination

noncomputable section

variable {n : ℕ} [NeZero n]

abbrev U (n : ℕ) := (ZMod n)ˣ
abbrev DC (n : ℕ) := DirichletCharacter ℂ n

def charHom (χ : DC n) : U n →* ℂ := (Units.coeHom ℂ).comp χ.toUnitHom

omit [NeZero n] in
theorem charHom_eq (χ : DC n) (u : U n) : charHom χ u = χ (u : ZMod n) := rfl

private theorem complex_normSq_eq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl

omit [NeZero n] in
private theorem star_char (χ : DC n) (u : U n) : star (charHom χ u) = charHom χ u⁻¹ := by
  have hnorm : ‖charHom χ u‖ = 1 := norm_unit_character (charHom χ) u
  have hu : star (charHom χ u) * charHom χ u = 1 := by
    rw [← complex_normSq_eq,hnorm]
    norm_num
  calc
    _ = star (charHom χ u) * charHom χ (u*u⁻¹) := by simp
    _ = _ := by rw [map_mul,← mul_assoc,hu,one_mul]

private theorem dual_orthog (u v : U n) :
    (∑ χ : DC n, star (charHom χ u)*charHom χ v) =
      if u = v then (n.totient : ℂ) else 0 := by
  simp_rw [star_char,← map_mul,charHom_eq]
  rw [DirichletCharacter.sum_characters_eq]
  have he : ((↑(u⁻¹*v) : ZMod n) = 1) ↔ u = v := by
    rw [← Units.val_one, Units.val_inj, inv_mul_eq_one]
  simp only [he]

private theorem fourier_unnorm_energy (f : U n → ℂ) :
    (∑ χ : DC n, ‖∑ u : U n, charHom χ u*f u‖^2) =
      (n.totient : ℝ) * ∑ u : U n, ‖f u‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [complex_normSq_eq]
  have hf (χ : DC n) :
      star (∑ u : U n, charHom χ u*f u) * (∑ v : U n, charHom χ v*f v) =
        ∑ u : U n, ∑ v : U n, (star (charHom χ u)*charHom χ v)*(star (f u)*f v) := by
    simp only [star_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [star_mul]
    ring
  simp_rw [hf]
  rw [Finset.sum_comm]
  have hs (u : U n) :
      (∑ χ : DC n, ∑ v : U n,
        (star (charHom χ u)*charHom χ v)*(star (f u)*f v)) =
        (n.totient : ℂ)*(star (f u)*f u) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ v : U n, (∑ χ : DC n, star (charHom χ u)*charHom χ v)*(star (f u)*f v) := by
        simp_rw [Finset.sum_mul]
      _ = _ := by
        have hstar (v : U n) :
            (∑ χ : DC n, (starRingEnd ℂ) (charHom χ u)*charHom χ v) =
            if u = v then (n.totient : ℂ) else 0 := dual_orthog u v
        simp [hstar,ite_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u _ => hs u)

def unitFourier (χ : DC n) (f : U n → ℂ) : ℂ :=
  (∑ u : U n, charHom χ u*f u)/(n.totient : ℂ)



theorem unit_fourier_parseval (f : U n → ℂ) :
    (∑ χ : DC n, ‖unitFourier χ f‖^2) =
      (∑ u : U n, ‖f u‖^2)/(n.totient : ℝ) := by
  have hn : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  simp only [unitFourier,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div,
    fourier_unnorm_energy]
  field_simp

section Action

variable {X : Type*} [Fintype X] [MulAction (U n) X]

def proj (χ : DC n) (f : X → ℂ) (x : X) : ℂ :=
  unitFourier χ (fun u => f (u⁻¹ • x))

def operator (K : X → X → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  (∑ y : X, K x y*f y)/(Fintype.card X : ℂ)

def charKernel (K : X → X → ℂ) (χ : DC n) (x y : X) : ℂ :=
  unitFourier χ (fun u => K x (u • y))

def energy (f : X → ℂ) : ℝ := ∑ x : X, ‖f x‖^2

omit [Fintype X] in
theorem projection_action (χ : DC n) (f : X → ℂ) (δ : U n) (x : X) :
    proj χ f (δ • x) = charHom χ δ * proj χ f x := by
  unfold proj unitFourier
  have hs :
      (∑ γ : U n, charHom χ γ * f (γ⁻¹ • (δ • x))) =
      ∑ γ : U n, charHom χ (δ*γ) * f ((δ*γ)⁻¹ • (δ • x)) :=
    (Fintype.sum_equiv (Equiv.mulLeft δ) _ _ (fun γ => rfl)).symm
  rw [hs, ← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : ℂ => z / (n.totient : ℂ))
  apply Finset.sum_congr rfl
  intro γ _
  rw [map_mul,mul_inv_rev,mul_smul,inv_smul_smul,mul_assoc]

theorem projection_energy (f : X → ℂ) :
    (∑ χ : DC n, energy (proj χ f)) = energy f := by
  have hn : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  unfold energy proj
  rw [Finset.sum_comm]
  simp_rw [unit_fourier_parseval]
  rw [← Finset.sum_div,Finset.sum_comm]
  have hconst (γ : U n) : (∑ x : X, ‖f (γ⁻¹ • x)‖^2) =
      ∑ x : X, ‖f x‖^2 :=
    Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ (fun _ => rfl)
  simp_rw [hconst]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  field_simp

omit [NeZero n] in
private theorem operator_action (K : X → X → ℂ)
    (hK : ∀ (γ : U n) (x y : X), K (γ • x) (γ • y) = K x y)
    (f : X → ℂ) (γ : U n) (x : X) :
    operator K f (γ • x) = (∑ y : X, K x y * f (γ • y))/(Fintype.card X : ℂ) := by
  unfold operator
  apply congrArg (fun z : ℂ => z / (Fintype.card X : ℂ))
  refine (Fintype.sum_equiv (MulAction.toPerm γ) _ _ (fun y => ?_)).symm
  exact congrArg (fun z : ℂ => z * f (γ • y)) (hK γ x y).symm

theorem projection_commutes (K : X → X → ℂ)
    (hK : ∀ (γ : U n) (x y : X), K (γ • x) (γ • y) = K x y)
    (χ : DC n) (f : X → ℂ) (x : X) :
    proj χ (operator K f) x = operator K (proj χ f) x := by
  unfold proj unitFourier
  simp_rw [operator_action K hK]
  unfold operator
  simp_rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro γ _
  ring

theorem operator_on_projection (K : X → X → ℂ) (χ : DC n) (f : X → ℂ) (x : X) :
    operator K (proj χ f) x = operator (charKernel K χ) (proj χ f) x := by
  let p := proj χ f
  have hconst (γ : U n) :
      (∑ y : X, (charHom χ γ * K x (γ • y))*p y) = ∑ y : X, K x y*p y := by
    refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ (fun y => ?_)
    change (charHom χ γ * K x (γ • y))*p y = K x (γ • y)*p (γ • y)
    rw [show p (γ • y) = charHom χ γ * p y from projection_action χ f γ y]
    ring
  have hn : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  have hs :
      (∑ y : X, K x y * p y) =
      (∑ γ : U n, ∑ y : X, (charHom χ γ * K x (γ • y))*p y)/(n.totient : ℂ) := by
    simp_rw [hconst]
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    field_simp
  change (∑ y : X, K x y*p y)/(Fintype.card X : ℂ) =
    (∑ y : X, charKernel K χ x y*p y)/(Fintype.card X : ℂ)
  apply congrArg (fun z : ℂ => z / (Fintype.card X : ℂ))
  rw [hs,Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  unfold charKernel unitFourier
  rw [div_mul_eq_mul_div,Finset.sum_mul]

omit [NeZero n] in
private theorem operator_energy_of_pointwise [Nonempty X] (K : X → X → ℂ)
    (f : X → ℂ) (D : ℝ) (_hD : 0 ≤ D) (hK : ∀ x y, ‖K x y‖ ≤ D) :
    energy (operator K f) ≤ D^2 * energy f := by
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun _ => (1 : ℝ)) (fun x => ‖f x‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hCS
  have hrow (x : X) : ‖operator K f x‖ ≤ (D * ∑ y : X, ‖f y‖)/(Fintype.card X : ℝ) := by
    unfold operator
    rw [norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hX.le
    apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK x y) (norm_nonneg _)
  unfold energy
  calc
    _ ≤ ∑ _x : X, ((D * ∑ y : X, ‖f y‖)/(Fintype.card X : ℝ))^2 :=
      Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hrow x) _)
    _ = D^2 * (∑ y : X, ‖f y‖)^2/(Fintype.card X : ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ hX).mpr
      rw [mul_assoc,mul_comm (∑ x : X, ‖f x‖^2)]
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg D)



theorem operator_energy_of_character_bounds [Nonempty X] (K : X → X → ℂ)
    (hK : ∀ (γ : U n) (x y : X), K (γ • x) (γ • y) = K x y)
    (f : X → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hχ : ∀ (χ : DC n) x y, ‖charKernel K χ x y‖ ≤ D) :
    energy (operator K f) ≤ D^2 * energy f := by
  rw [← projection_energy (n:=n) (operator K f), ← projection_energy (n:=n) f, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ _
  have hea : proj χ (operator K f) = operator (charKernel K χ) (proj χ f) := by
    funext x
    exact (projection_commutes K hK χ f x).trans (operator_on_projection K χ f x)
  rw [hea]
  exact operator_energy_of_pointwise (charKernel K χ) (proj χ f) D hD (hχ χ)

def probabilityMatrix (K : X → X → ℂ) : Matrix X X ℂ :=
  fun x y => K x y / (Fintype.card X : ℂ)



theorem operator_norm_of_character_bounds [Nonempty X] [DecidableEq X]
    (K : X → X → ℂ) (hK : ∀ (γ : U n) (x y : X), K (γ • x) (γ • y) = K x y)
    (D : ℝ) (hD : 0 ≤ D) (hχ : ∀ (χ : DC n) x y, ‖charKernel K χ x y‖ ≤ D) :
    ‖probabilityMatrix K‖ ≤ D := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let T : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X :=
    Matrix.toEuclideanCLM (n:=X) (𝕜:=ℂ) (probabilityMatrix K)
  change ‖T‖ ≤ D
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro f
  have hpoint (x : X) : (T f) x = operator K (fun y => f y) x := by
    have he := congrArg (fun F : X → ℂ => F x) (Matrix.ofLp_toEuclideanCLM (probabilityMatrix K) f)
    change (T f) x = (∑ y : X, (probabilityMatrix K) x y * f y) at he
    rw [he]
    unfold operator probabilityMatrix
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp_rw [hpoint]
  exact operator_energy_of_character_bounds K hK (fun y => f y) D hD hχ

end Action




end
end SmoothPred.M2OrbitFourier

end


section
namespace SmoothPred.M2GoodGram

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.M2DetBridge SmoothPred.M2GateFibre SmoothPred.M2LiftedPhase
  SmoothPred.M2LocalBound SmoothPred.M2GcdTails SmoothPred.M2OrbitFourier

noncomputable section

variable {R q m : ℕ} [NeZero R] [NeZero q]

theorem det_scale_right {S : Type*} [CommRing S] (x y : S × S) (a : S) :
    det x (scale a y) = a*det x y := by unfold det scale; ring

omit [NeZero R] [NeZero q] in
theorem unit_smul_scale (γ : (ZMod R)ˣ) (h : Vec R) :
    γ • h = scale (γ : ZMod R) h := rfl

theorem gcd_val_natCast (a : ℕ) : (a : ZMod q).val.gcd q = a.gcd q := by
  simpa only [Int.cast_natCast, Int.natAbs_natCast] using gcd_val_intCast q (a : ℤ)

theorem gcd_val_unit_mul (u : (ZMod q)ˣ) (z : ZMod q) :
    ((u : ZMod q)*z).val.gcd q = z.val.gcd q := by
  have h : ((↑(u : ZMod q).val*z.val : ℕ) : ZMod q) = (u : ZMod q)*z := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [← h,gcd_val_natCast]
  exact (ZMod.val_coe_unit_coprime u).gcd_mul_left_cancel z.val

theorem gcd_val_cast_down (a : ZMod R) : ((ZMod.cast a : ZMod q).val.gcd q) = a.val.gcd q := by
  rw [ZMod.cast_eq_val,gcd_val_natCast]

def coordProductGcd (q : ℕ) (h : Vec R) : ℕ := (h.1.val*h.2.val).gcd q

def jointlyCoprime (q : ℕ) (h : Vec R) : Prop := (h.1.val.gcd h.2.val).Coprime q

def detGcd (q : ℕ) (h k : Vec R) : ℕ := (det (red (q:=q) h) (red (q:=q) k)).val.gcd q

theorem coordProductGcd_red (h : Vec R) :
    coordProductGcd q h = ((red (q:=q) h).1*(red (q:=q) h).2).val.gcd q := by
  unfold coordProductGcd red
  simp only [ZMod.cast_eq_val,← Nat.cast_mul,gcd_val_natCast]

private theorem gcd_gcd_merge (a b c : ℕ) :
    (a.gcd c).gcd (b.gcd c) = (a.gcd b).gcd c := by
  rw [← Nat.gcd_assoc, Nat.gcd_right_comm a c b, Nat.gcd_gcd_self_left_right]

theorem jointlyCoprime_red (h : Vec R) :
    jointlyCoprime q h ↔
      (((red (q:=q) h).1.val.gcd q).gcd ((red (q:=q) h).2.val.gcd q)) = 1 := by
  change (h.1.val.gcd h.2.val).Coprime q ↔
    ((ZMod.cast h.1 : ZMod q).val.gcd q).gcd ((ZMod.cast h.2 : ZMod q).val.gcd q) = 1
  rw [gcd_val_cast_down,gcd_val_cast_down,gcd_gcd_merge,Nat.coprime_iff_gcd_eq_one]

theorem coordProductGcd_smul (hd : q ∣ R) (γ : (ZMod R)ˣ) (h : Vec R) :
    coordProductGcd q (γ • h) = coordProductGcd q h := by
  have he (u : (ZMod q)ˣ) (x y : ZMod q) :
      (((u : ZMod q)*x)*((u : ZMod q)*y)).val.gcd q = (x*y).val.gcd q := by
    rw [show ((u : ZMod q)*x)*((u : ZMod q)*y) =
      (↑(u*u) : ZMod q)*(x*y) by rw [Units.val_mul]; ring, gcd_val_unit_mul]
  rw [coordProductGcd_red,coordProductGcd_red,unit_smul_scale,red_scale hd]
  exact he (ZMod.unitsMap hd γ) (red (q:=q) h).1 (red (q:=q) h).2

theorem jointlyCoprime_smul (hd : q ∣ R) (γ : (ZMod R)ˣ) (h : Vec R) :
    jointlyCoprime q (γ • h) ↔ jointlyCoprime q h := by
  rw [jointlyCoprime_red,jointlyCoprime_red,unit_smul_scale,red_scale hd]
  change
    ((((↑(ZMod.unitsMap hd γ) : ZMod q)*(red (q:=q) h).1).val.gcd q).gcd
      (((↑(ZMod.unitsMap hd γ) : ZMod q)*(red (q:=q) h).2).val.gcd q) = 1) ↔ _
  rw [gcd_val_unit_mul,gcd_val_unit_mul]

omit [NeZero R] in
theorem detGcd_smul_left (hd : q ∣ R) (γ : (ZMod R)ˣ) (x y : Vec R) :
    detGcd q (γ • x) y = detGcd q x y := by
  unfold detGcd
  rw [unit_smul_scale,red_scale hd,det_scale_left,← ZMod.unitsMap_val hd,gcd_val_unit_mul]

omit [NeZero R] in
theorem detGcd_smul_right (hd : q ∣ R) (γ : (ZMod R)ˣ) (x y : Vec R) :
    detGcd q x (γ • y) = detGcd q x y := by
  unfold detGcd
  rw [unit_smul_scale,red_scale hd,det_scale_right,← ZMod.unitsMap_val hd,gcd_val_unit_mul]

omit [NeZero q] in
theorem m5Weight_scale (hd : q ∣ R) (r B d : ZMod R) (x l : Vec R) (γ : (ZMod R)ˣ) :
    m5Weight (q:=q) r B d (γ • x) (γ⁻¹ • l) = m5Weight (q:=q) r B d x l := by
  have hdet : det (γ • x) (γ⁻¹ • l) = det x l := by
    rw [unit_smul_scale,unit_smul_scale,det_scale_left,det_scale_right,← mul_assoc,γ.mul_inv,one_mul]
  have hp : (γ • x).2*(γ⁻¹ • l).1 = x.2*l.1 := by
    rw [unit_smul_scale,unit_smul_scale]
    calc
      _ = ((γ : ZMod R)*(↑γ⁻¹ : ZMod R))*(x.2*l.1) := by unfold scale; ring
      _ = _ := by rw [γ.mul_inv,one_mul]
  simp only [m5Weight,red_det hd,hdet,mul_assoc,hp]

omit [NeZero q] in
theorem m5Gram_invariant (hd : q ∣ R) (r B d : ZMod R) (γ : (ZMod R)ˣ) (x y : Vec R) :
    m5Gram (q:=q) r B d (γ • x) (γ • y) = m5Gram (q:=q) r B d x y := by
  unfold m5Gram
  apply congrArg (fun z : ℂ => z/(R : ℂ)^2)
  refine (Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ (fun l => ?_)).symm
  simp only [MulAction.toPerm_apply,m5Weight_scale hd]

def goodPair (q G : ℕ) (x y : Vec R) : Prop :=
  jointlyCoprime q x ∧ jointlyCoprime q y ∧ coordProductGcd q x ≤ G ∧ coordProductGcd q y ≤ G ∧
    (detGcd q x y : ℝ) ≤ (G : ℝ)^4

private instance (q G : ℕ) (x y : Vec R) : Decidable (goodPair q G x y) := by
  unfold goodPair jointlyCoprime
  infer_instance

theorem goodPair_scale_left (hd : q ∣ R) (G : ℕ) (γ : (ZMod R)ˣ) (x y : Vec R) :
    goodPair q G (γ • x) y ↔ goodPair q G x y := by
  simp only [goodPair,jointlyCoprime_smul hd,coordProductGcd_smul hd,detGcd_smul_left hd]

theorem goodPair_scale_right (hd : q ∣ R) (G : ℕ) (γ : (ZMod R)ˣ) (x y : Vec R) :
    goodPair q G x (γ • y) ↔ goodPair q G x y := by
  simp only [goodPair,jointlyCoprime_smul hd,coordProductGcd_smul hd,detGcd_smul_right hd]

def goodGram (q G : ℕ) (r B d : ZMod R) (x y : Vec R) : ℂ :=
  if goodPair q G x y then m5Gram (q:=q) r B d x y else 0

theorem goodGram_invariant (hd : q ∣ R) (G : ℕ) (r B d : ZMod R) (γχ : (ZMod R)ˣ)
    (x y : Vec R) : goodGram q G r B d (γχ • x) (γχ • y) = goodGram q G r B d x y := by
  by_cases h : goodPair q G x y
  · have hp := (goodPair_scale_left hd G γχ x (γχ • y)).mpr ((goodPair_scale_right hd G γχ x y).mpr h)
    simp only [goodGram,h,hp,ite_true,m5Gram_invariant hd]
  · have hp : ¬goodPair q G (γχ • x) (γχ • y) := fun h' =>
      h ((goodPair_scale_right hd G γχ x y).mp ((goodPair_scale_left hd G γχ x (γχ • y)).mp h'))
    simp only [goodGram,h,hp,ite_false]

set_option maxHeartbeats 600000 in


theorem goodGram_norm :
    ∃ K : ℝ, 0 < K ∧ ∀ {R q m : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (_hR : R = m*q) (r : ZMod R) (lam d G : ℕ), (m : ℝ) ≤ G →
      (G : ℝ) ≤ (q : ℝ)^((1 : ℝ)/1000) →
      lam.gcd q ≤ G → d.gcd q ≤ G →
      ‖probabilityMatrix (goodGram q G r ((m*lam : ℕ) : ZMod R) (d : ZMod R))‖ ≤
        K * (q : ℝ)^(-(1 : ℝ)/5) := by
  obtain ⟨K,hK,he⟩ := m5_good_entry_bound
  refine ⟨K,hK,?_⟩
  intro R q m iR iq im hR r lam d G hm hG hlam hd
  let hRq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  let B : ZMod R := (m*lam : ℕ)
  let D := K*(q : ℝ)^(-(1 : ℝ)/5)
  have hD : 0 ≤ D := by unfold D; positivity
  refine operator_norm_of_character_bounds (n:=R) _ (goodGram_invariant hRq G r B (d : ZMod R)) D hD ?_
  intro χ x y
  by_cases hp : goodPair q G x y
  · have hpy (γ : U R) : goodPair q G x (γ • y) := (goodPair_scale_right hRq G γ x y).mpr hp
    have hkg : charKernel (goodGram q G r B (d : ZMod R)) χ x y =
        weightedM5Gram q (charHom χ) r B (d : ZMod R) x y := by
      unfold charKernel unitFourier weightedM5Gram
      apply congrArg (fun z : ℂ => z / (R.totient : ℂ))
      apply Finset.sum_congr rfl
      intro γ _
      change charHom χ γ * goodGram q G r B (d : ZMod R) x (γ • y) =
        charHom χ γ * m5Gram (q:=q) r B (d : ZMod R) x (scale (γ : ZMod R) y)
      rw [goodGram,ite_eq_left (hpy γ),unit_smul_scale]
    rw [hkg]
    exact he hR x y r (charHom χ) d lam G hp.1 hp.2.2.1 hd hlam hm hG hp.2.2.2.2
  · have hpy (γ : U R) : ¬goodPair q G x (γ • y) := fun h => hp ((goodPair_scale_right hRq G γ x y).mp h)
    have hkg : charKernel (goodGram q G r B (d : ZMod R)) χ x y = 0 := by
      unfold charKernel unitFourier
      have hs (γ : U R) : goodGram q G r B (d : ZMod R) x (γ • y) = 0 := by
        rw [goodGram,ite_eq_right (hpy γ)]
      change (∑ γ : U R, charHom χ γ * goodGram q G r B (d : ZMod R) x (γ • y)) /
        (R.totient : ℂ) = 0
      simp_rw [hs,mul_zero,Finset.sum_const_zero,zero_div]
    rw [hkg,norm_zero]
    exact hD




end
end SmoothPred.M2GoodGram

end


section
namespace SmoothPred.M2PhysicalBridge

open SmoothPred.D2 SmoothPred.D5 SmoothPred.D5.PhysicalWalk SmoothPred.V2.Intrinsic
  SmoothPred.V2.Count SmoothPred.M2DetBridge SmoothPred.M2GateFibre
  SmoothPred.M2GoodGram

noncomputable section

variable {q : ℕ} [NeZero q]

def pointCast (z : Point) : Vec q := ((z.1 : ZMod q),(z.2 : ZMod q))

def scaledRootColumn (γ : DetOneRows (ZMod q)) (D : ℕ) (z : Point) : Vec q :=
  (modX γ z,(D : ZMod q)⁻¹*modY γ z)

def rotatedPoint (γ : DetOneRows (ZMod q)) (D : ℕ) (C₁ C₂ : Point) (h : Point) : Vec q :=
  lin (scaledRootColumn γ D C₁) (scaledRootColumn γ D C₂) (h.1 : ZMod q) (h.2 : ZMod q)

omit [NeZero q] in

theorem scaledRootColumn_det_one (γ : DetOneRows (ZMod q)) (D : ℕ)
    (hD : D.Coprime q) (C₁ C₂ : Point) (hC : det C₁ C₂ = (D : ℤ)) :
    det (scaledRootColumn γ D C₁) (scaledRootColumn γ D C₂) = 1 := by
  have hroot : det γ.val.1 γ.val.2 = 1 := γ.property
  have hcast : det (pointCast (q:=q) C₁) (pointCast (q:=q) C₂) = (D : ZMod q) := by
    have hp := congrArg (fun x : ℤ => (x : ZMod q)) hC
    simpa only [det,pointCast,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using hp
  calc
    _ = (D : ZMod q)⁻¹*det γ.val.1 γ.val.2 * det (pointCast (q:=q) C₁) (pointCast (q:=q) C₂) := by
      unfold scaledRootColumn pointCast det modX modY
      ring
    _ = _ := by
      rw [hroot,mul_one,hcast,mul_comm]
      exact ZMod.coe_mul_inv_eq_one D hD

omit [NeZero q] in
theorem rotatedPoint_place (γ : DetOneRows (ZMod q)) (D : ℕ) (C₁ C₂ h : Point) :
    rotatedPoint γ D C₁ C₂ h = scaledRootColumn γ D (place C₁ C₂ h) := by
  apply Prod.ext <;>
    simp only [rotatedPoint,scaledRootColumn,lin,place,modX,modY,Int.cast_add,Int.cast_mul] <;> ring

omit [NeZero q] in
private theorem inv_nat_mul (D b : ℕ) (hD : D.Coprime q) (hb : b.Coprime q) :
    (((D*b : ℕ) : ZMod q))⁻¹ = ((D : ZMod q)⁻¹)*((b : ZMod q)⁻¹) := by
  rw [Nat.cast_mul,← ZMod.coe_unitOfCoprime D hD,← ZMod.coe_unitOfCoprime b hb,
    ← Units.val_mul,ZMod.inv_coe_unit,ZMod.inv_coe_unit,ZMod.inv_coe_unit,mul_inv_rev,Units.val_mul,mul_comm]

omit [NeZero q] in


theorem edgeModAngle_eq_M2 (γ : DetOneRows (ZMod q)) (D a b : ℕ)
    (hD : D.Coprime q) (ha : a.Coprime q) (hb : b.Coprime q) (C₁ C₂ h l : Point) :
    edgeModAngle γ (D*b) (D*a) (place C₁ C₂ h) (place C₁ C₂ l) =
      (rotatedPoint γ D C₁ C₂ h).1*(rotatedPoint γ D C₁ C₂ l).2*(b : ZMod q)⁻¹ -
      (rotatedPoint γ D C₁ C₂ h).2*(rotatedPoint γ D C₁ C₂ l).1*(a : ZMod q)⁻¹ := by
  rw [rotatedPoint_place,rotatedPoint_place]
  unfold edgeModAngle scaledRootColumn
  rw [inv_nat_mul D b hD hb,inv_nat_mul D a hD ha]
  ring

theorem modularChar_eq_wave (a : ℤ) (x : ZMod q) :
    modularChar a x = SmoothPred.M6Elimination.wave ((a : ZMod q)*x) := by
  have hx : ((a : ZMod q)*x) = ((a*(x.val : ℤ) : ℤ) : ZMod q) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [hx]
  unfold modularChar SmoothPred.M6Elimination.wave SmoothPred.D5.e
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

omit [NeZero q] in
theorem integer_det_gate (D : ℕ) (hD : 0<D) (C₁ C₂ h l : Point) (a b : ℕ)
    (hC : det C₁ C₂ = (D : ℤ)) :
    det (place C₁ C₂ h) (place C₁ C₂ l) = ((D*b : ℕ) : ℤ) - ((D*a : ℕ) : ℤ) ↔
      det h l = (b : ℤ) - (a : ℤ) := by
  have he : det (place C₁ C₂ h) (place C₁ C₂ l) = (D : ℤ)*det h l := by
    have hp (z : Point) : place C₁ C₂ z = lin C₁ C₂ z.1 z.2 := by
      apply Prod.ext <;> unfold place lin <;> ring
    rw [hp h,hp l,det_lin_pair,hC,mul_comm]
    rfl
  have hd0 : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [he, Nat.cast_mul,Nat.cast_mul,← mul_sub]
  exact ⟨mul_left_cancel₀ hd0,congrArg (fun x : ℤ => (D : ℤ)*x)⟩

omit [NeZero q] in
theorem actual_slot_det_gate {K J : ℕ} (op : SlotOp (Fin K) J ℕ)
    (hD : 0<op.sharedProd) (C₁ C₂ h l : Point) (hC : det C₁ C₂ = (op.sharedProd : ℤ)) :
    det (place C₁ C₂ h) (place C₁ C₂ l) = (op.srcProd : ℤ) - (op.dstProd : ℤ) ↔
      det h l = (op.oldProd : ℤ)-(op.newProd : ℤ) := by
  rw [op.srcProd_eq,op.dstProd_eq,mul_comm op.oldProd,mul_comm op.newProd]
  exact integer_det_gate op.sharedProd hD C₁ C₂ h l op.newProd op.oldProd hC

theorem actual_slot_modular_phase {K J : ℕ} (op : SlotOp (Fin K) J ℕ) (γ : DetOneRows (ZMod q))
    (c : ℤ) (hD : op.sharedProd.Coprime q) (ha : op.newProd.Coprime q) (hb : op.oldProd.Coprime q)
    (C₁ C₂ h l : Point) :
    modularChar c (edgeModAngle γ op.srcProd op.dstProd (place C₁ C₂ h) (place C₁ C₂ l)) =
      SmoothPred.M6Elimination.wave ((c : ZMod q)*
        ((rotatedPoint γ op.sharedProd C₁ C₂ h).1*(rotatedPoint γ op.sharedProd C₁ C₂ l).2*
          (op.oldProd : ZMod q)⁻¹ -
        (rotatedPoint γ op.sharedProd C₁ C₂ h).2*(rotatedPoint γ op.sharedProd C₁ C₂ l).1*
          (op.newProd : ZMod q)⁻¹)) := by
  rw [modularChar_eq_wave,op.srcProd_eq,op.dstProd_eq,mul_comm op.oldProd,mul_comm op.newProd,
    edgeModAngle_eq_M2 γ op.sharedProd op.newProd op.oldProd hD ha hb]



theorem modelEdgeValue_modular_bridge {K J : ℕ} (ν : Fin K → ℝ) (d β U V s t ρ : ℝ)
    (c : ℤ) (ξ : ℕ → ℂ) (γ : DetOneRows (ZMod q)) (u v : PhysicalState K J)
    (k : PhysicalChoice K J) (C₁ C₂ h l : Point)
    (hh : u.1 = place C₁ C₂ h) (hl : v.1 = place C₁ C₂ l)
    (op : SlotOp (Fin K) J ℕ)
    (hop : op = SlotOp.ofSrc (fun i => (k i).1) u.2 (fun i => (k i).2))
    (hD : op.sharedProd.Coprime q) (ha : op.newProd.Coprime q) (hb : op.oldProd.Coprime q) :
    modelEdgeValue ν d β U V s t ρ c ξ γ u v k =
      op.edgeWeight (realPlaced U V s t ρ u.1) (realPlaced U V s t ρ v.1) β
        (fun x => ((slotPrefactor ν (d/x) J : ℝ) : ℂ)) ξ SmoothPred.D5.e *
      SmoothPred.M6Elimination.wave ((c : ZMod q)*
        ((rotatedPoint γ op.sharedProd C₁ C₂ h).1*(rotatedPoint γ op.sharedProd C₁ C₂ l).2*
          (op.oldProd : ZMod q)⁻¹ -
        (rotatedPoint γ op.sharedProd C₁ C₂ h).2*(rotatedPoint γ op.sharedProd C₁ C₂ l).1*
          (op.newProd : ZMod q)⁻¹)) := by
  unfold modelEdgeValue
  dsimp only
  rw [← hop,hh,hl,actual_slot_modular_phase op γ c hD ha hb C₁ C₂ h l]




end
end SmoothPred.M2PhysicalBridge

end


section
open Finset Set Real
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV
open SmoothPred.V5 SmoothPred.CResidual.C4
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P d : ℕ} {m : MarkBox K}

theorem chart_coord_primitive (u v h : Point)
    (hp : IsCoprime (place u v h).1 (place u v h).2) :
    IsCoprime h.1 h.2 := by
  obtain ⟨a,b,hab⟩ := hp
  refine ⟨a*u.1+b*u.2,a*v.1+b*v.2,?_⟩
  unfold place at hab
  dsimp only at hab
  linear_combination hab

theorem chart_coord_injective (u v : Point) (hdet : L5Kernel.det u v ≠ 0) :
    Function.Injective (place u v) := by
  intro z w h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  unfold place at h₁ h₂
  dsimp only at h₁ h₂
  have hz₁ : L5Kernel.det u v*(z.1-w.1)=0 := by
    unfold L5Kernel.det
    linear_combination v.2*h₁-v.1*h₂
  have hz₂ : L5Kernel.det u v*(z.2-w.2)=0 := by
    unfold L5Kernel.det
    linear_combination u.1*h₂-u.2*h₁
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz₁).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp hz₂).resolve_left hdet))

theorem choice_old_new_scalar {u v : (PhysicalState K J)} {k : PhysicalChoice K J}
    (hk : k ∈ m.fullChoices J d P u v) :
    (decodeSlot (u,v,k)).oldProd=slotScalar (choicePick k) u ∧
      (decodeSlot (u,v,k)).newProd=slotScalar (choicePick k) v := by
  refine ⟨rfl,?_⟩
  unfold SlotOp.newProd slotScalar
  apply prod_congr rfl
  intro i _
  have hi := congrFun (PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
    (padGate d) _ _ _ hk i) (k i).1
  rw [Function.update_self] at hi
  exact hi.symm

theorem fixed_choice_marks {u v : (PhysicalState K J)} {k : PhysicalChoice K J}
    (hk : k ∈ m.fullChoices J d P u v) :
    slotScalar (choicePick k) u ∈ m.A ∧ slotScalar (choicePick k) v ∈ m.A := by
  have h := (PhysicalWalk.mem_admissibleChoices.mp hk).2
  obtain ⟨h₁,h₂⟩ := choice_old_new_scalar hk
  exact ⟨h₁ ▸ h.2.2.1,h₂ ▸ h.2.2.2.1⟩

theorem fixed_choice_det {u v : (PhysicalState K J)} {k : PhysicalChoice K J}
    (hk : k ∈ m.fullChoices J d P u v) :
    crossV u.1 v.1 = (sharedKey u.2 (choicePick k):ℤ)*
      ((slotScalar (choicePick k) u:ℤ)-(slotScalar (choicePick k) v:ℤ)) := by
  have he := (PhysicalWalk.mem_admissibleChoices.mp hk).2.2.2.2.2.2
  obtain ⟨h₁,h₂⟩ := choice_old_new_scalar hk
  change crossV u.1 v.1 = ((decodeSlot (u,v,k)).srcProd:ℤ) - ((decodeSlot (u,v,k)).dstProd:ℤ) at he
  rw [he,SlotOp.srcProd_eq,SlotOp.dstProd_eq,h₁,h₂]
  push_cast
  change
    ((slotScalar (choicePick k) u:ℤ)*(sharedKey u.2 (choicePick k):ℤ) -
      (slotScalar (choicePick k) v:ℤ)*(sharedKey u.2 (choicePick k):ℤ)) = _
  ring

theorem sharedKey_of_same_retained (pick : ((Fin K → Fin (J+1)))) {u v : (PhysicalState K J)}
    (h : retainedLabels pick u=retainedLabels pick v) :
    sharedKey u.2 pick=sharedKey v.2 pick := by
  rw [sharedKey_prod,sharedKey_prod]
  apply prod_congr rfl
  rintro ⟨i,j⟩ _
  have hh := congrFun (congrFun h i) ((pick i).succAbove j)
  simpa only [retainedLabels,Fin.succAbove_ne,ite_false,keptValue] using hh

theorem anchored_empty_chart (hd : 0 < d) (hD : m.disjoint)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (pick : ((Fin K → Fin (J+1))))
    {ρ : ℝ} {u : (PhysicalState K J)} {E : (Finset (PrimeTag P))} {a : Draw P}
    (hprim : IsCoprime u.1.1 u.1.2) (hlist : slotListOK m.bands u.2)
    (hτ : tau ρ u.1 ∈ Icc (1/16:ℝ) 16) (hfirst : realV1First m ρ u)
    (hB : 32 ≤ m.B) (hb : d ≤ sharedKey u.2 pick) :
    let D := sharedKey u.2 pick
    let H := (m.H d:ℝ)
    ∃ (C₁ C₂ : Point) (A₁ A₂ : ℝ),
      L5Kernel.det C₁ C₂ = (D:ℤ) ∧ A₁*A₂=m.B ∧
      (m.B:ℝ)^((1:ℝ)/10)≤A₁ ∧ (m.B:ℝ)^((1:ℝ)/10)≤A₂ ∧
      (∀ (v : (PhysicalState K J)) (F : (Finset (PrimeTag P))) (b : Draw P),
        IsCoprime v.1.1 v.1.2 → tau ρ v.1 ∈ Icc (1/16:ℝ) 16 →
        emptyKey pick u E a=emptyKey pick v F b →
        |slopeCell H ρ v.1-slopeCell H ρ u.1|≤257 →
        ∃ h : Point, v.1=place C₁ C₂ h ∧ IsCoprime h.1 h.2 ∧
          |(h.1:ℝ)|≤(6*132096)*A₁ ∧ |(h.2:ℝ)|≤(2*132096)*A₂) ∧
      (∃ l₁ l₂ : ℝ, |l₁|≤16 ∧ |l₂|≤48 ∧ ∀ h : Point,
        tau ρ (place C₁ C₂ h) = l₁*((h.1:ℝ)/A₁)+l₂*((h.2:ℝ)/A₂)) := by
  dsimp only
  let D := sharedKey u.2 pick
  let H := (m.H d:ℝ)
  let w := smallCompanion u.1
  have hD₀ : 0 < D := hd.trans_le hb
  have hB' : (32:ℝ) ≤ m.B := by exact_mod_cast hB
  have hw : unitRow u.1 w := (smallCompanion_spec hprim).1
  have hτ' : 0 < tau ρ u.1 := (by norm_num : (0:ℝ)<1/16).trans_le hτ.1
  have hslope : GoodSlope ((D:ℝ)*(tau ρ w/tau ρ u.1)) (m.B:ℝ) :=
    goodSlope_of_first_family m u.2 pick _ hD₀ hfirst
  obtain ⟨C₁,C₂,A₁,A₂,hdet,harea,hA₁,hA₂,hbox,hlin⟩ :=
    explicit_lattice_chart (D:=(D:ℤ)) (Z:=132096) hB' (by norm_num)
      (by exact_mod_cast hD₀) hw hτ' hslope
  refine ⟨C₁,C₂,A₁,A₂,hdet,harea,hA₁,hA₂,?_,?_⟩
  · intro v F b hprim' hτv he hadj
    have hτv' : 0 < tau ρ v.1 := (by norm_num : (0:ℝ)<1/16).trans_le hτv.1
    have hH : 0 < H := Nat.cast_pos.mpr (m.hH hd)
    have hn := slopeCell_distance hH hadj
    have hdv := retained_product_dvd hD pick hlist hP hprim hprim' he
    have hcross : |(crossV u.1 v.1:ℝ)| ≤ ((D:ℤ):ℝ)*(m.B:ℝ)*132096 := by
      rw [cross_slope hτ' hτv',abs_mul,abs_of_pos (mul_pos hτ' hτv')]
      have hp : tau ρ u.1*tau ρ v.1 ≤ 256 :=
        (mul_le_mul hτ.2 hτv.2 hτv'.le (by norm_num)).trans_eq (by norm_num)
      have hh : H ≤ 2*(D:ℝ)*(m.B:ℝ) := by
        unfold H MarkBox.H
        push_cast
        gcongr
      calc
        _ ≤ 256*(258*H) := mul_le_mul hp hn (abs_nonneg _) (by norm_num)
        _ ≤ _ := by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤256*258)]
    have hr : |tau ρ v.1/tau ρ u.1| ≤ 132096 := by
      rw [abs_of_nonneg (div_nonneg hτv'.le hτ'.le)]
      apply (div_le_iff₀ hτ').mpr
      nlinarith only [hτv.2,hτ.1]
    obtain ⟨h,hz,hx,hy⟩ := hbox v.1 hdv hcross hr
    exact ⟨h,hz,chart_coord_primitive _ _ _ (hz ▸ hprim'),hx,hy⟩
  · obtain ⟨b₁,b₂,hb₁,hb₂,he⟩ := hlin
    refine ⟨tau ρ u.1*b₁,tau ρ u.1*b₂,?_,?_,?_⟩
    · rw [abs_mul,abs_of_pos hτ']
      exact (mul_le_mul hτ.2 hb₁ (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    · rw [abs_mul,abs_of_pos hτ']
      exact (mul_le_mul hτ.2 hb₂ (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    · intro h
      have h' := (div_eq_iff hτ'.ne').mp (he h)
      rw [h']; ring

end SmoothPred.V4.Actual
end

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat

variable {K : Type*} [Fintype K] [DecidableEq K]

abbrev Node (K : Type*) := Position × (K → ℕ)


theorem colliding_mass (s : K → Finset ℕ) (w : K → ℕ → ℝ)
    (hw : ∀ i q, 0 ≤ w i q) (hn : ∀ i, ∑ q ∈ s i, w i q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ i q, q ∈ s i → w i q ≤ ε)
    (b : K → ℕ) :
    (∑ a ∈ (Fintype.piFinset s).filter (fun a => ∃ i, a i = b i),
      D1.listWeight w a) ≤ (Fintype.card K : ℝ) * ε := by
  classical
  let F (i : K) := (s i).filter (fun q => q = b i)
  have hF (i : K) : F i ⊆ s i := filter_subset _ _
  have H := D1.forbidden_mass_le s w hw hn F hF
  have he : (Fintype.piFinset s).filter (fun a => ∃ i, a i = b i) =
      (Fintype.piFinset s).filter (fun a => ∃ i, a i ∈ F i) := by
    ext a
    simp only [mem_filter, F, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hm, i, hi⟩
      exact ⟨hm, i, hm i, hi⟩
    · rintro ⟨hm, i, _, hi⟩
      exact ⟨hm, i, hi⟩
  rw [he]
  refine H.trans ?_
  calc
    _ ≤ ∑ _i : K, ε := by
      apply sum_le_sum
      intro i _
      by_cases hi : b i ∈ s i
      · have hFi : F i = {b i} := by
          ext q
          simp only [F, mem_filter, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hi,h⟩⟩
        rw [hFi, sum_singleton]
        exact ha i _ hi
      · have hFi : F i = ∅ := by
          ext q
          simp only [F, mem_filter, notMem_empty, iff_false]
          rintro ⟨h, rfl⟩
          exact hi h
        simpa [hFi] using hε
    _ = _ := by simp [nsmul_eq_mul]



theorem fibre257 (U : Finset (Node K)) (p w : Position) (d : ℤ)
    (u v : ℝ) (a : K → ℕ) (hprim : det p w = 1)
    (hτ : 1/16 ≤ rootCoord u v p)
    (hU : ∀ j ∈ U, det p j.1 = d ∧ 1/16 ≤ rootCoord u v j.1 ∧
      rootCoord u v j.1 ≤ 16) :
    ((U.filter fun j => j.2 = a).card ≤ 257) := by
  classical
  let S := U.filter (fun j => j.2 = a)
  have he : Set.InjOn (fun j : Node K => j.1) S := by
    intro j hj k hk H
    exact Prod.ext H ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
  rw [← card_image_of_injOn he]
  apply fixed_det_positions_card_le _ p w d u v (1/16) 16 256 hprim (by linarith) (by norm_num; linarith)
  intro q hq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  exact hU j (mem_filter.mp hj).1



theorem counted_rows (U : Finset (Node K)) (p w : Position)
    (D : Finset ℤ) (A : ℤ → ℝ) (u v : ℝ)
    (s : K → Finset ℕ) (μ : K → ℕ → ℝ) (b : K → ℕ)
    (hw : ∀ i q, 0 ≤ μ i q) (hn : ∀ i, ∑ q ∈ s i, μ i q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ i q, q ∈ s i → μ i q ≤ ε)
    (hA : ∀ d ∈ D, 0 ≤ A d)
    (hprim : det p w = 1) (hτ : 1/16 ≤ rootCoord u v p)
    (hU : ∀ j ∈ U, det p j.1 ∈ D ∧ 1/16 ≤ rootCoord u v j.1 ∧
      rootCoord u v j.1 ≤ 16 ∧ j.2 ∈ Fintype.piFinset s ∧ ∃ i, j.2 i = b i) :
    (∑ j ∈ U, A (det p j.1) * D1.listWeight μ j.2) ≤
      257 * ((Fintype.card K : ℝ) * ε) * (∑ d ∈ D, A d) := by
  classical
  let T := (Fintype.piFinset s).filter (fun a => ∃ i, a i = b i)
  let z (j : Node K) := det p j.1
  have hz (j : Node K) (hj : j ∈ U) : z j ∈ D := (hU j hj).1
  rw [← sum_fiberwise_of_maps_to hz]
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  let Ud := U.filter (fun j => z j = d)
  have hUd (j) (hj : j ∈ Ud) := mem_filter.mp hj
  have hgeom (j) (hj : j ∈ Ud) : det p j.1 = d ∧ 1/16 ≤ rootCoord u v j.1 ∧
      rootCoord u v j.1 ≤ 16 :=
    ⟨(hUd j hj).2, (hU j (hUd j hj).1).2.1, (hU j (hUd j hj).1).2.2.1⟩
  have hh (j) (hj : j ∈ Ud) : j.2 ∈ T :=
    mem_filter.mpr ⟨(hU j (hUd j hj).1).2.2.2.1, (hU j (hUd j hj).1).2.2.2.2⟩
  have hbudget := fiber_budget Ud T Prod.snd (D1.listWeight μ)
    (fun j => A d * D1.listWeight μ j.2) (A d) 257 (hA _ hd)
    (fun a _ => prod_nonneg (fun i _ => hw i (a i))) hh
    (fun a _ => fibre257 Ud p w d u v a hprim hτ hgeom) (fun _ _ => le_rfl)
  calc
    _ = ∑ j ∈ Ud, A d * D1.listWeight μ j.2 := by
      apply sum_congr rfl
      intro j hj
      rw [(hgeom j hj).1]
    _ ≤ (257 * A d) * (∑ a ∈ T, D1.listWeight μ a) := hbudget
    _ ≤ (257 * A d) * ((Fintype.card K : ℝ) * ε) := by
      exact mul_le_mul_of_nonneg_left (colliding_mass s μ hw hn ε hε ha b) (mul_nonneg (by norm_num) (hA _ hd))
    _ = _ := by ring
end SmoothPred.V5.Repeat

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat

variable {K : Type*} [Fintype K] [DecidableEq K]

noncomputable def tagRoot (a : K → ℕ) : ℝ := ∏ i, invSqrtP (a i)

theorem tagRoot_pos (a : K → ℕ) : 0 < tagRoot a :=
  prod_pos fun i _ => invSqrtP_pos (a i)



noncomputable def numerical (V : K → ℝ) (f : Node K → Node K → ℂ)
    (i j : Node K) : ℂ :=
  ((∏ k, (V k)⁻¹) * (tagRoot j.2 * tagRoot i.2) : ℝ) • f i j

noncomputable def weight (c : ℝ) (i : Node K) : ℝ := c * tagRoot i.2

def collides (i j : Node K) : Prop := ∃ k, j.2 k = i.2 k

theorem collides_symm (i j : Node K) : collides i j ↔ collides j i :=
  ⟨fun ⟨k,h⟩ => ⟨k,h.symm⟩, fun ⟨k,h⟩ => ⟨k,h.symm⟩⟩

noncomputable def atoms (s : K → Finset ℕ) (V : K → ℝ) (k : K) (a : ℕ) : ℝ :=
  if a ∈ s k then ((a : ℝ) * V k)⁻¹ else 0

theorem ratio_le (s : K → Finset ℕ) (V : K → ℝ) (f : Node K → Node K → ℂ)
    (c : ℝ) (hc : 0 < c) (hV : ∀ i, 0 < V i)
    (i j : Node K) (hj : j.2 ∈ Fintype.piFinset s)
    (hpos : ∀ k, 0 < j.2 k) :
    ‖numerical V f i j‖ * weight c j / weight c i ≤
      ‖f i j‖ * D1.listWeight (atoms s V) j.2 := by
  have hs : 0 ≤ (∏ k, (V k)⁻¹) * (tagRoot j.2 * tagRoot i.2) := by
    exact mul_nonneg (prod_nonneg fun k _ => (inv_pos.mpr (hV k)).le)
      (mul_nonneg (tagRoot_pos _).le (tagRoot_pos _).le)
  have ha : D1.listWeight (atoms s V) j.2 =
      ∏ k, ((j.2 k : ℝ) * V k)⁻¹ := by
    apply prod_congr rfl
    intro k _
    have h := Fintype.mem_piFinset.mp hj k
    simp [atoms,h]
  rw [numerical, norm_smul, Real.norm_of_nonneg hs, weight, weight, ha]
  calc
    _ = ‖f i j‖ * ((∏ k, (V k)⁻¹) *
          ((tagRoot j.2 * tagRoot i.2) *
            ((c * tagRoot j.2) / (c * tagRoot i.2)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (empty_change_v1_row_atom_bound j.2 i.2 V c hc hV hpos) (norm_nonneg _)

theorem weighted_row (S : Finset (Node K)) (i : Node K) (w : Position)
    (D : Finset ℤ) (A : ℤ → ℝ) (u v c : ℝ)
    (s : K → Finset ℕ) (V : K → ℝ) (f : Node K → Node K → ℂ)
    (eligible original : Node K → Node K → Prop)
    (hV : ∀ k, 0 < V k) (hc : 0 < c)
    (hn : ∀ k, ∑ q ∈ s k, atoms s V k q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ k q, q ∈ s k → atoms s V k q ≤ ε)
    (hA : ∀ d ∈ D, 0 ≤ A d)
    (hprim : det i.1 w = 1) (hτ : 1/16 ≤ rootCoord u v i.1)
    (hS : ∀ j ∈ S, eligible i j → det i.1 j.1 ∈ D ∧
      1/16 ≤ rootCoord u v j.1 ∧ rootCoord u v j.1 ≤ 16 ∧
      j.2 ∈ Fintype.piFinset s ∧ (∀ k, 0 < j.2 k) ∧ ‖f i j‖ ≤ A (det i.1 j.1)) :
    (∑ j ∈ S, ‖addedKernel eligible collides original (numerical V f) i j‖ * weight c j) ≤
      (257 * ((Fintype.card K : ℝ) * ε) * (∑ d ∈ D, A d)) * weight c i := by
  classical
  have hwi : 0 < weight c i := mul_pos hc (tagRoot_pos _)
  have hnn (k q) : 0 ≤ atoms s V k q := by
    unfold atoms
    split
    · exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg q) (hV k).le)
    · exact le_rfl
  rw [addedKernel_row_sum]
  apply (div_le_iff₀ hwi).mp
  simp only [div_eq_mul_inv, sum_mul]
  let U := S.filter (fun j => eligible i j ∧ collides i j ∧ ¬ original i j)
  calc
    _ ≤ ∑ j ∈ U, A (det i.1 j.1) * D1.listWeight (atoms s V) j.2 := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj,he,_,_⟩ := mem_filter.mp hj
      obtain ⟨_,_,_,hs,hp,hf⟩ := hS j hj he
      exact (by simpa only [div_eq_mul_inv] using ratio_le s V f c hc hV i j hs hp :
        (‖numerical V f i j‖ * weight c j) * (weight c i)⁻¹ ≤
          ‖f i j‖ * D1.listWeight (atoms s V) j.2).trans
        (mul_le_mul_of_nonneg_right hf (prod_nonneg (fun k _ => hnn k (j.2 k))))
    _ ≤ _ := counted_rows U i.1 w D A u v s (atoms s V) i.2 hnn hn ε hε ha hA hprim hτ
      (fun j hj => by
        obtain ⟨hj,he,hh,_⟩ := mem_filter.mp hj
        obtain ⟨hd,hl,hu,hs,_,_⟩ := hS j hj he
        exact ⟨hd,hl,hu,hs,hh⟩)

end SmoothPred.V5.Repeat

end


section
open Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4.Register SmoothPred.V5
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P d : ℕ} {m : MarkBox K}

private theorem const_eq_tag_root (p : PrimeTag P) (a : Fin (tagSize p)) :
    V3.constantCoordinate (tagSize p) a = (invSqrtP (tagValue p):ℂ) := by
  simp [V3.constantCoordinate,invSqrtP,tagSize]

theorem middle_empty_number {u v : (PhysicalState K J)} {E : (Finset (PrimeTag P))} {a b : Draw P}
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) E)
    (hn : middle u v E E a b ≠ 0) :
    middle u v E E a b =
      (∏ p ∈ stateTags u P \ stateTags v P, (invSqrtP (tagValue p):ℂ)) *
      (∏ p ∈ stateTags v P \ stateTags u P, (invSqrtP (tagValue p):ℂ)) := by
  let C (p : PrimeTag P) : ℂ := (invSqrtP (tagValue p):ℂ)
  have ha := middle_supported_row hn
  have hb := middle_supported_col hn
  have hf := middle_unchanged_free hE hF hn
  have hnQ := hn
  unfold middle tensorMatrix at hnQ
  have hn' := Finset.prod_ne_zero_iff.mp hnQ
  unfold middle tensorMatrix
  calc
    _ = ∏ p : PrimeTag P, (if p∈stateTags u P \ stateTags v P then C p else 1) *
        (if p∈stateTags v P \ stateTags u P then C p else 1) := by
      apply prod_congr rfl
      intro p _
      by_cases hu : p∈stateTags u P <;> by_cases hv : p∈stateTags v P
      · have hline : tagLine p u.1=tagLine p v.1 := by
          by_contra hh
          apply hn' p (mem_univ _)
          simp [actualMode,hu,hv,frameMiddle,hh]
        simp [actualMode,hu,hv,frameMiddle,hline,fixedCoordinate,ha.1 p hu,hb.1 p hv,mem_sdiff]
      · have he : p∉E := fun h => disjoint_left.mp hE hu h
        simp [actualMode,hu,hv,he,frameMiddle,unitEntry,ha.1 p hu,hb.2 p hv he,
          mem_sdiff,C,const_eq_tag_root]
      · have he : p∉E := fun h => disjoint_left.mp hF hv h
        simp [actualMode,hu,hv,he,frameMiddle,unitEntry,ha.2 p hu he,hb.1 p hv,
          mem_sdiff,C,const_eq_tag_root]
      · by_cases h : p∈E
        · have hab := congrFun hf p
          simp only [freeDraw,h,ite_true] at hab
          simp [actualMode,hu,hv,h,frameMiddle,Matrix.one_apply,hab,mem_sdiff]
        · simp [actualMode,hu,hv,h,frameMiddle,unitEntry,ha.2 p hu h,hb.2 p hv h,mem_sdiff]
    _ = _ := by
      rw [prod_mul_distrib,←prod_filter,←prod_filter]
      simp only [filter_mem_eq_inter,univ_inter,C]

private theorem diff_with_common (A B E : (Finset (PrimeTag P))) (hE : Disjoint A E) :
    ((A ∪ E) \ (B ∪ E)) = A \ B := by
  ext p
  simp only [mem_sdiff,mem_union,not_or]
  exact ⟨fun h => ⟨h.1.resolve_right h.2.2,h.2.1⟩,
    fun h => ⟨Or.inl h.1,h.2,fun he => disjoint_left.mp hE h.1 he⟩⟩

theorem middle_empty_label_factor {u v : (PhysicalState K J)} {E : (Finset (PrimeTag P))} {a b : Draw P} {k : (PhysicalChoice K J)}
    (hdis : m.disjoint) (hP : ∀ i p, p∈m.s i → p≤P)
    (hk : k∈m.fullChoices J d P u v)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) E)
    (hn : middle u v E E a b ≠ 0)
    (hIn : reused (v,k) (E.image tagValue)=∅)
    (hOut : leaving u k E=∅) :
    middle u v E E a b =
      ((Repeat.tagRoot (fun i : Fin K => u.2 i (k i).1)):ℂ) *
      ((Repeat.tagRoot (fun i : Fin K => v.2 i (k i).1)):ℂ) := by
  have hk' := (m.flip_full hP hk).1
  have hRevIn : reused (u,back u k) (E.image tagValue)=∅ := hOut
  have hn' : middle v u E E b a ≠ 0 := by
    have h : star (middle u v E E a b) = middle v u E E b a := by
      unfold middle
      rw [←Matrix.conjTranspose_apply,tensor_adjoint]
      simp_rw [frame_star]
    exact h ▸ (star_ne_zero.mpr hn)
  have hv := fresh_exact hdis hk hn
  have hu := fresh_exact hdis hk' hn'
  rw [diff_with_common _ _ _ hF,hIn,sdiff_empty] at hv
  rw [diff_with_common _ _ _ hE,hRevIn,sdiff_empty] at hu
  rw [middle_empty_number hE hF hn,hu,hv,prod_image (newTag_inj hdis hk').injOn,
    prod_image (newTag_inj hdis hk).injOn,Repeat.tagRoot,Repeat.tagRoot,
    Complex.ofReal_prod,Complex.ofReal_prod]
  congr 1
  · apply prod_congr rfl
    intro i _
    have hi := congrFun (PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
      (padGate d) u v k hk i) (k i).1
    rw [Function.update_self] at hi
    exact congrArg (fun f : ℕ => (invSqrtP f:ℂ)) hi.symm

end SmoothPred.V4.Actual
end

end


section
open Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4.Register SmoothPred.V5
open SmoothPred.V2.Count SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P d q : ℕ} {m : MarkBox K}

def choiceNode (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) : Repeat.Node (Fin K) :=
  (u.1,fun i => u.2 i (pick i))

def canonicalChoice (pick : ((Fin K → Fin (J+1)))) (v : (PhysicalState K J)) : PhysicalChoice K J :=
  fun i => (pick i,v.2 i (pick i))

def canonicalOp (pick : ((Fin K → Fin (J+1)))) (u v : (PhysicalState K J)) : SlotOp (Fin K) J ℕ :=
  SlotOp.ofSrc pick u.2 (fun i => v.2 i (pick i))

theorem canonical_src (pick : ((Fin K → Fin (J+1)))) (u v : (PhysicalState K J)) :
    (canonicalOp pick u v).src=u.2 := by
  funext i
  exact Fin.insertNth_self_removeNth (pick i) (u.2 i)

theorem canonical_dst {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))}
    (h : retainedLabels pick u=retainedLabels pick v) :
    (canonicalOp pick u v).dst=v.2 := by
  funext i j
  rw [SlotOp.dst_eq_update,canonical_src,Function.update_apply]
  change (if j=pick i then v.2 i (pick i) else u.2 i j)=v.2 i j
  by_cases hj : j=pick i
  · simp [hj]
  · have hh := congrFun (congrFun h i) j
    simpa only [retainedLabels,hj,ite_false] using hh

theorem canonical_op_valid_iff {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))}
    (h : retainedLabels pick u=retainedLabels pick v)
    (hu : slotListOK m.bands u.2) (hv : slotListOK m.bands v.2) :
    (canonicalOp pick u v).Valid m.bands ↔ ¬ Repeat.collides (choiceNode pick u) (choiceNode pick v) := by
  rw [SlotOp.valid_iff_src]
  have hs := canonical_src pick u v
  rw [hs]
  constructor
  · intro ha hb
    obtain ⟨i,hi⟩ := hb
    apply (ha i).2.2.2
    exact ⟨pick i,hi.symm⟩
  · intro hn i
    refine ⟨(hu i).1,(hu i).2,(hv i).2 _,?_⟩
    rintro ⟨j,hj⟩
    change u.2 i j=v.2 i (pick i) at hj
    by_cases he : j=pick i
    · subst j
      exact hn ⟨i,hj.symm⟩
    · have hh := congrFun (congrFun h i) j
      simp only [retainedLabels,he,ite_false] at hh
      exact he ((hv i).1 (hh.symm.trans hj))




theorem canonical_choice_iff {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))}
    (h : retainedLabels pick u=retainedLabels pick v)
    (hu : slotListOK m.bands u.2) (hv : slotListOK m.bands v.2)
    (hP : ∀ i p, p∈m.s i → p≤P)
    (hM : slotScalar pick u∈m.A ∧ slotScalar pick v∈m.A)
    (hD : d ≤ sharedKey u.2 pick ∧ sharedKey u.2 pick < 2*d) :
    canonicalChoice pick v∈m.fullChoices J d P u v ↔
      ¬ Repeat.collides (choiceNode pick u) (choiceNode pick v) ∧
      crossV u.1 v.1 = (sharedKey u.2 pick:ℤ)*
        ((slotScalar pick u:ℤ)-(slotScalar pick v:ℤ)) := by
  have hD₁ : (canonicalOp pick u v).sharedProd=sharedKey u.2 pick := rfl
  have hOld : (canonicalOp pick u v).oldProd=slotScalar pick u := rfl
  have hNew : (canonicalOp pick u v).newProd=slotScalar pick v := rfl
  have hdet :
      (((canonicalOp pick u v).srcProd:ℕ):ℤ) - (((canonicalOp pick u v).dstProd:ℕ):ℤ) =
      (sharedKey u.2 pick:ℤ)*((slotScalar pick u:ℤ)-(slotScalar pick v:ℤ)) := by
    rw [SlotOp.srcProd_eq,SlotOp.dstProd_eq,hD₁,hOld,hNew]
    push_cast
    ring
  constructor
  · intro hk
    have hprops := (PhysicalWalk.mem_admissibleChoices.mp hk).2
    change (canonicalOp pick u v).Valid m.bands ∧
      (canonicalOp pick u v).dst=v.2 ∧
      m.markGate (canonicalOp pick u v).oldProd ∧ m.markGate (canonicalOp pick u v).newProd ∧
      padGate d (canonicalOp pick u v).sharedProd ∧
      crossV u.1 v.1 = ((canonicalOp pick u v).srcProd:ℤ)-((canonicalOp pick u v).dstProd:ℤ) at hprops
    exact ⟨(canonical_op_valid_iff h hu hv).mp hprops.1,hprops.2.2.2.2.2.trans hdet⟩
  · rintro ⟨hcoll,heq⟩
    apply PhysicalWalk.mem_admissibleChoices.mpr
    refine ⟨fun i => ⟨(m.hp i _ ((hv i).2 _)).pos,hP i _ ((hv i).2 _)⟩,?_⟩
    change (canonicalOp pick u v).Valid m.bands ∧
      (canonicalOp pick u v).dst=v.2 ∧
      m.markGate (canonicalOp pick u v).oldProd ∧ m.markGate (canonicalOp pick u v).newProd ∧
      padGate d (canonicalOp pick u v).sharedProd ∧
      crossV u.1 v.1 = ((canonicalOp pick u v).srcProd:ℤ)-((canonicalOp pick u v).dstProd:ℤ)
    exact ⟨(canonical_op_valid_iff h hu hv).mpr hcoll,canonical_dst h,hM.1,hM.2,hD,heq.trans hdet.symm⟩

theorem canonical_middle_nonzero {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hpu : IsCoprime u.1.1 u.1.2) (hpv : IsCoprime v.1.1 v.1.2)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) F)
    (ha : supportedDraw u E a) (hb : supportedDraw v F b)
    (hK : emptyKey pick u E a=emptyKey pick v F b)
    (hk : canonicalChoice pick v∈m.fullChoices J d P u v) :
    middle u v E F a b ≠0 := by
  have hEF : E=F := congrArg (fun x : EmptyKey K J P => x.2.1) hK
  subst F
  have hD : freeDraw E a=freeDraw E b := congrArg (fun x : EmptyKey K J P => x.2.2.1) hK
  unfold middle tensorMatrix
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  by_cases hu : p∈stateTags u P <;> by_cases hv : p∈stateTags v P
  · have he := fullChoice_shared_tagLine m hpu hpv hk hu hv
    simp [actualMode,hu,hv,frameMiddle,he,ha.1 p hu,hb.1 p hv,fixedCoordinate]
  · have h : p∉E := fun hp => disjoint_left.mp hE hu hp
    simp [actualMode,hu,hv,h,frameMiddle,unitEntry,ha.1 p hu,hb.2 p hv h,
      V3.constantCoordinate,Real.sqrt_ne_zero'] <;> positivity
  · have h : p∉E := fun hp => disjoint_left.mp hF hv hp
    simp [actualMode,hu,hv,h,frameMiddle,unitEntry,ha.2 p hu h,hb.1 p hv,
      V3.constantCoordinate,Real.sqrt_ne_zero'] <;> positivity
  · by_cases he : p∈E
    · have hab := congrFun hD p
      simp only [freeDraw,he,ite_true] at hab
      simp [actualMode,hu,hv,he,frameMiddle,Matrix.one_apply,hab]
    · simp [actualMode,hu,hv,he,frameMiddle,unitEntry,ha.2 p hu he,hb.2 p hv he]

end SmoothPred.V4.Actual
end

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4
open SmoothPred.V4.Register SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P d : ℕ} {m : MarkBox K}
variable {U : Type*} [Fintype U] (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P)))

def fixedEmptySlots (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (x y : (Draw P × U)) : Finset (PhysicalChoice K J) := by
  classical
  exact (selectedSlots m d pos mask (∅ : Finset (Fin K)) (∅ : Finset (Fin K)) x y).filter
    (fun k : (PhysicalChoice K J) => choicePick k=pick)

def fixedEmptyMat (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ) (w : Weight K J) (pick : ((Fin K → Fin (J+1)))) : Matrix (Draw P × U) (Draw P × U) ℂ := by
  classical
  exact fun x y => ∑ k ∈ fixedEmptySlots pos mask m d pick x y,
    w (pos x.2) (pos y.2) k * amp pos mask x y


theorem fixedEmptySlots_one (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ)
    {pick : ((Fin K → Fin (J+1)))} {x y : (Draw P × U)} {u v : (PhysicalChoice K J)}
    (hu : u ∈ fixedEmptySlots pos mask m d pick x y)
    (hv : v ∈ fixedEmptySlots pos mask m d pick x y) : u=v := by
  have hU : u ∈ selectedSlots m d pos mask ∅ ∅ x y ∧ choicePick u=pick := by
    simpa only [fixedEmptySlots,Finset.mem_filter] using hu
  have hV : v ∈ selectedSlots m d pos mask ∅ ∅ x y ∧ choicePick v=pick := by
    simpa only [fixedEmptySlots,Finset.mem_filter] using hv
  have hu' : u ∈ m.fullChoices J d P (pos x.2) (pos y.2) :=
    (Finset.mem_filter.mp hU.1).1
  have hv' : v ∈ m.fullChoices J d P (pos x.2) (pos y.2) :=
    (Finset.mem_filter.mp hV.1).1
  have hp := hU.2.trans hV.2.symm
  funext i
  have hi := congrFun hp i
  apply Prod.ext hi
  have h₁ := congrFun (PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
    (padGate d) _ _ _ hu' i) (u i).1
  have h₂ := congrFun (PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
    (padGate d) _ _ _ hv' i) (v i).1
  rw [Function.update_self] at h₁ h₂
  exact h₁.symm.trans ((congrArg ((pos y.2).2 i) hi).trans h₂)

theorem slice_empty_eq_sum_pick (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ)
    (w : Weight K J) :
    sliceMat m d pos mask w ∅ ∅ =
      ∑ pick : ((Fin K → Fin (J+1))), fixedEmptyMat pos mask m d w pick := by
  ext x y
  rw [Matrix.sum_apply]
  unfold sliceMat fixedEmptyMat fixedEmptySlots
  exact (sum_fiberwise_of_maps_to (fun k _ => mem_univ (choicePick k))
    (fun k => w (pos x.2) (pos y.2) k * amp pos mask x y)).symm

def unscaledFixedEmptyMat (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ) (w : Weight K J) (pick : ((Fin K → Fin (J+1)))) : Matrix (Draw P × U) (Draw P × U) ℂ :=
  ((((J+1)^K:ℕ):ℝ)) • fixedEmptyMat pos mask m d w pick

theorem slice_empty_eq_average_pick (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ)
    (w : Weight K J) :
    sliceMat m d pos mask w ∅ ∅ =
      ((((J+1)^K:ℕ):ℝ))⁻¹ • ∑ pick : ((Fin K → Fin (J+1))),
        unscaledFixedEmptyMat pos mask m d w pick := by
  rw [slice_empty_eq_sum_pick]
  simp_rw [unscaledFixedEmptyMat]
  rw [← Finset.smul_sum,← mul_smul,
    inv_mul_cancel₀ (show (((J+1)^K:ℕ):ℝ)≠0 by positivity),one_smul]

theorem slice_empty_norm_le_pick_bound (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ)
    (w : Weight K J) {L : ℝ}
    (h : ∀ pick : ((Fin K → Fin (J+1))), ‖unscaledFixedEmptyMat pos mask m d w pick‖ ≤ L) :
    ‖sliceMat m d pos mask w ∅ ∅‖ ≤ L := by
  let hN := (((J+1)^K:ℕ):ℝ)
  have hp : 0 < hN := by dsimp [hN]; positivity
  rw [slice_empty_eq_average_pick,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => h i))) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem fixedEmpty_entry_key (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ)
    {pick : ((Fin K → Fin (J+1)))} {x y : (Draw P × U)}
    (hx : IsCoprime (pos x.2).1.1 (pos x.2).1.2)
    (hy : IsCoprime (pos y.2).1.1 (pos y.2).1.2)
    (hE : Disjoint (stateTags (pos x.2) P) (mask x.2))
    (hF : Disjoint (stateTags (pos y.2) P) (mask y.2))
    {k : (PhysicalChoice K J)} (hk : k ∈ fixedEmptySlots pos mask m d pick x y) :
    emptyKey pick (pos x.2) (mask x.2) x.1 =
      emptyKey pick (pos y.2) (mask y.2) y.1 ∧
    supportedDraw (pos x.2) (mask x.2) x.1 ∧ supportedDraw (pos y.2) (mask y.2) y.1 := by
  have h : k ∈ selectedSlots m d pos mask ∅ ∅ x y ∧ choicePick k=pick := by
    simpa only [fixedEmptySlots,Finset.mem_filter] using hk
  obtain ⟨hf,hpick⟩ := h
  have h' : k ∈ m.fullChoices J d P (pos x.2) (pos y.2) ∧
      amp pos mask x y≠0 ∧ kind pos mask x (y,k)=(∅,∅) := by
    simpa only [selectedSlots,Finset.mem_filter] using hf
  obtain ⟨hChoice,hAmp,hKind⟩ := h'
  subst pick
  exact ⟨empty_key_eq hx hy hChoice hE hF hAmp (congrArg Prod.fst hKind) (congrArg Prod.snd hKind),
    middle_supported_row hAmp,middle_supported_col hAmp⟩

end SmoothPred.V4.Actual
end

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat
variable {K : Type*} [Fintype K] [DecidableEq K]



theorem counted_shifted_rows (U : Finset (Node K)) (p w : Position)
    (D : Finset ℤ) (A : ℤ → ℝ) (sft : (K → ℕ) → ℤ) (u v : ℝ)
    (s : K → Finset ℕ) (μ : K → ℕ → ℝ) (b : K → ℕ)
    (hw : ∀ i q, 0 ≤ μ i q) (hn : ∀ i, ∑ q ∈ s i, μ i q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ i q, q ∈ s i → μ i q ≤ ε)
    (hA : ∀ d ∈ D, 0 ≤ A d)
    (hprim : det p w = 1) (hτ : 1/16 ≤ rootCoord u v p)
    (hU : ∀ j ∈ U, det p j.1 - sft j.2 ∈ D ∧ 1/16 ≤ rootCoord u v j.1 ∧
      rootCoord u v j.1 ≤ 16 ∧ j.2 ∈ Fintype.piFinset s ∧ ∃ i, j.2 i = b i) :
    (∑ j ∈ U, A (det p j.1 - sft j.2) * D1.listWeight μ j.2) ≤
      257 * ((Fintype.card K : ℝ) * ε) * (∑ d ∈ D, A d) := by
  classical
  let T := (Fintype.piFinset s).filter (fun a => ∃ i, a i = b i)
  let z (j : Node K) := det p j.1 - sft j.2
  have hz (j : Node K) (hj : j ∈ U) : z j ∈ D := (hU j hj).1
  rw [← sum_fiberwise_of_maps_to hz]
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  let Ud := U.filter (fun j => z j = d)
  have hUd (j) (hj : j ∈ Ud) := mem_filter.mp hj
  have hgeom (a : K → ℕ) (j) (hj : j ∈ Ud.filter (fun j => j.2 = a)) :
      det p j.1 = d + sft a ∧ 1/16 ≤ rootCoord u v j.1 ∧ rootCoord u v j.1 ≤ 16 := by
    obtain ⟨hju,hta⟩ := mem_filter.mp hj
    have hdet : det p j.1 - sft j.2 = d := (hUd j hju).2
    rw [hta] at hdet
    exact ⟨by omega, (hU j (hUd j hju).1).2.1, (hU j (hUd j hju).1).2.2.1⟩
  have hh (j) (hj : j ∈ Ud) : j.2 ∈ T :=
    mem_filter.mpr ⟨(hU j (hUd j hj).1).2.2.2.1, (hU j (hUd j hj).1).2.2.2.2⟩
  have hbudget := fiber_budget Ud T Prod.snd (D1.listWeight μ)
    (fun j => A d * D1.listWeight μ j.2) (A d) 257 (hA _ hd)
    (fun a _ => prod_nonneg (fun i _ => hw i (a i))) hh
    (fun a _ => by
      let L := Ud.filter (fun j => j.2 = a)
      have hself : L.filter (fun j => j.2 = a) = L := filter_eq_self.mpr (fun _ hj => (mem_filter.mp hj).2)
      simpa only [hself] using fibre257 L p w (d + sft a) u v a hprim hτ (hgeom a)) (fun _ _ => le_rfl)
  calc
    _ = ∑ j ∈ Ud, A d * D1.listWeight μ j.2 := by
      apply sum_congr rfl
      intro j hj
      change A (z j) * _ = _
      rw [(hUd j hj).2]
    _ ≤ (257 * A d) * (∑ a ∈ T, D1.listWeight μ a) := hbudget
    _ ≤ (257 * A d) * ((Fintype.card K : ℝ) * ε) := by
      exact mul_le_mul_of_nonneg_left (colliding_mass s μ hw hn ε hε ha b) (mul_nonneg (by norm_num) (hA _ hd))
    _ = _ := by ring
end SmoothPred.V5.Repeat

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem weighted_shifted_row (S : Finset (Node K)) (i : Node K) (w : Position)
    (D : Finset ℤ) (A : ℤ → ℝ) (sft : (K → ℕ) → ℤ) (u v c : ℝ)
    (s : K → Finset ℕ) (V : K → ℝ) (f : Node K → Node K → ℂ)
    (eligible original : Node K → Node K → Prop)
    (hV : ∀ k, 0 < V k) (hc : 0 < c)
    (hn : ∀ k, ∑ q ∈ s k, atoms s V k q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ k q, q ∈ s k → atoms s V k q ≤ ε)
    (hA : ∀ d ∈ D, 0 ≤ A d)
    (hprim : det i.1 w = 1) (hτ : 1/16 ≤ rootCoord u v i.1)
    (hS : ∀ j ∈ S, eligible i j → det i.1 j.1 - sft j.2 ∈ D ∧
      1/16 ≤ rootCoord u v j.1 ∧ rootCoord u v j.1 ≤ 16 ∧
      j.2 ∈ Fintype.piFinset s ∧ (∀ k, 0 < j.2 k) ∧ ‖f i j‖ ≤ A (det i.1 j.1 - sft j.2)) :
    (∑ j ∈ S, ‖addedKernel eligible collides original (numerical V f) i j‖ * weight c j) ≤
      (257 * ((Fintype.card K : ℝ) * ε) * (∑ d ∈ D, A d)) * weight c i := by
  classical
  have hwi : 0 < weight c i := mul_pos hc (tagRoot_pos _)
  have hnn (k q) : 0 ≤ atoms s V k q := by
    unfold atoms
    split
    · exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg q) (hV k).le)
    · exact le_rfl
  rw [addedKernel_row_sum]
  apply (div_le_iff₀ hwi).mp
  simp only [div_eq_mul_inv, sum_mul]
  let U := S.filter (fun j => eligible i j ∧ collides i j ∧ ¬ original i j)
  calc
    _ ≤ ∑ j ∈ U, A (det i.1 j.1 - sft j.2) * D1.listWeight (atoms s V) j.2 := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj,he,_,_⟩ := mem_filter.mp hj
      obtain ⟨_,_,_,hs,hp,hf⟩ := hS j hj he
      exact (by simpa only [div_eq_mul_inv] using ratio_le s V f c hc hV i j hs hp :
        (‖numerical V f i j‖ * weight c j) * (weight c i)⁻¹ ≤
          ‖f i j‖ * D1.listWeight (atoms s V) j.2).trans
        (mul_le_mul_of_nonneg_right hf (prod_nonneg (fun k _ => hnn k (j.2 k))))
    _ ≤ _ := counted_shifted_rows U i.1 w D A sft u v s (atoms s V) i.2 hnn hn ε hε ha hA hprim hτ
      (fun j hj => by
        obtain ⟨hj,he,hh,_⟩ := mem_filter.mp hj
        obtain ⟨hd,hl,hu,hs,_,_⟩ := hS j hj he
        exact ⟨hd,hl,hu,hs,hh⟩)

end SmoothPred.V5.Repeat

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5.Repeat

variable {K : Type*} [Fintype K] [DecidableEq K]




theorem shifted_expansion_norm (S T : Finset (Node K))
    (D : Finset ℤ) (A : ℤ → ℝ) (sft : (K → ℕ) → (K → ℕ) → ℤ) (u v c : ℝ)
    (s : K → Finset ℕ) (V : K → ℝ) (f old : Node K → Node K → ℂ)
    (eligible original : Node K → Node K → Prop)
    (hV : ∀ k, 0 < V k) (hc : 0 < c)
    (hn : ∀ k, ∑ q ∈ s k, atoms s V k q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ k q, q ∈ s k → atoms s V k q ≤ ε)
    (hA : ∀ d ∈ D, 0 ≤ A d)
    (hD : ∀ d ∈ D, -d ∈ D) (hAs : ∀ d ∈ D, A (-d) = A d)
    (hsft : ∀ a b, sft a b = -sft b a)
    (hpos : ∀ i ∈ S ∪ T, (∃ w, det i.1 w = 1) ∧
      1/16 ≤ rootCoord u v i.1 ∧ rootCoord u v i.1 ≤ 16 ∧
      i.2 ∈ Fintype.piFinset s ∧ ∀ k, 0 < i.2 k)
    (hf : ∀ i ∈ S, ∀ j ∈ T, eligible i j →
      (det i.1 j.1 - sft i.2 j.2) ∈ D ∧ ‖f i j‖ ≤ A (det i.1 j.1 - sft i.2 j.2))
    (x : Node K → ℂ) :
    Real.sqrt (energy S (fun i => applyKernel T
      (expandedKernel old eligible collides original (numerical V f)) x i -
      applyKernel T old x i)) ≤
      (257 * ((Fintype.card K : ℝ) * ε) * (∑ d ∈ D, A d)) *
        Real.sqrt (energy T x) := by
  classical
  have nn : 0 ≤ 257 * ((Fintype.card K : ℝ) * ε) * (∑ d ∈ D, A d) :=
    mul_nonneg (by positivity) (sum_nonneg hA)
  have wp (i : Node K) : 0 < weight c i := mul_pos hc (tagRoot_pos _)
  apply expansion_difference_schur_equal _ _ _ _ _ _ _ _ _ _ nn
    (fun i _ => wp i) (fun j _ => wp j) _ _ x
  · intro i hi
    obtain ⟨⟨w, hw⟩, hlow, _, _, _⟩ := hpos i (mem_union_left _ hi)
    apply weighted_shifted_row T i w D A (sft i.2) u v c s V f eligible original hV hc hn ε hε ha hA hw hlow
    intro j hj he
    obtain ⟨_, hlow, hupp, hs, hp⟩ := hpos j (mem_union_right _ hj)
    exact ⟨(hf i hi j hj he).1, hlow, hupp, hs, hp, (hf i hi j hj he).2⟩
  · intro j hj
    obtain ⟨⟨w, hw⟩, hlow, _, _, _⟩ := hpos j (mem_union_right _ hj)
    let g (j i : Node K) := f i j
    have H := weighted_shifted_row S j w D A (sft j.2) u v c s V g
      (fun j i => eligible i j) (fun j i => original i j)
      hV hc hn ε hε ha hA hw hlow (fun i hi he => by
        obtain ⟨_, hl, hu, hs, hp⟩ := hpos i (mem_union_left _ hi)
        obtain ⟨hd,hbound⟩ := hf i hi j hj he
        have hswap : det j.1 i.1 - sft j.2 i.2 = -(det i.1 j.1 - sft i.2 j.2) := by
          rw [hsft j.2 i.2]; unfold det; ring
        exact ⟨hswap ▸ hD _ hd, hl, hu, hs, hp, by simpa only [g, hswap, hAs _ hd] using hbound⟩)
    refine le_trans (le_of_eq ?_) H
    apply sum_congr rfl
    intro i _
    congr 2
    have hnum : numerical V f i j = numerical V g j i := by
      simp only [numerical,g,mul_comm (tagRoot i.2) (tagRoot j.2)]
    unfold addedKernel
    simp only [collides_symm i j, hnum]

end SmoothPred.V5.Repeat

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real L5Kernel C4Cyclic
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {p : ℕ}


theorem ibox_residue {a : ℤ} {U : ℕ} {S : Finset ℤ} (hs : S ⊆ ibox a U)
    (he : ∀ i ∈ S, ∀ j ∈ S, (i : ZMod p) = j) :
    S.card ≤ U/p + 1 := by
  let n (i : ℤ) := (i-a).toNat
  have hc (i) (hi : i ∈ S) : (n i:ℤ)=i-a := by
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (mem_ibox.mp (hs hi)).1)
  rw [← card_range (U/p + 1)]
  refine card_le_card_of_injOn (fun i => n i / p) ?_ ?_
  · intro i hi
    have hU : n i ≤ U := by
      have := mem_ibox.mp (hs hi)
      unfold n
      omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hU))
  · intro i hi j hj hij
    have hem : (n i:ZMod p) = n j := by
      have hci := congrArg (fun x : ℤ => (x : ZMod p)) (hc i hi)
      have hcj := congrArg (fun x : ℤ => (x : ZMod p)) (hc j hj)
      simp only [Int.cast_natCast,Int.cast_sub] at hci hcj
      rw [hci,hcj,he i hi j hj]
    change n i / p = n j / p at hij
    have hmod : n i % p = n j % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp hem
    have hne : n i=n j := by
      rw [← Nat.mod_add_div (n i) p, hmod, hij, Nat.mod_add_div]
    have := hc i hi
    have := hc j hj
    omega

theorem ibox_linear [Fact p.Prime] {b : ℤ} {V : ℕ} {A B : ZMod p} (hb : B ≠ 0) :
    (∑ j ∈ ibox b V, if A+B*j = 0 then (1:ℕ) else 0) ≤ V/p+1 := by
  rw [← card_filter]
  refine ibox_residue (filter_subset _ _) ?_
  intro i hi j hj
  apply mul_left_cancel₀ hb
  exact add_left_cancel ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

def line (p : ℕ) (A B : ZMod p) (z : Pos) : Prop := A*z.1+B*z.2=0

theorem ibox_line {a b : ℤ} {U V : ℕ} (hp : p.Prime)
    {A B : ZMod p} (hne : A ≠ 0 ∨ B ≠ 0) :
    (((ibox a U ×ˢ ibox b V).filter (line p A B)).card:ℝ) ≤
      (U:ℝ)*V/p + (max U V:ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hdiv (n : ℕ) : ((n/p:ℕ):ℝ) ≤ (n:ℝ)/p :=
    (le_div_iff₀ hp').mpr (by exact_mod_cast Nat.div_mul_le_self n p)
  rw [card_filter, sum_product]
  rcases hne with ha|hb
  · rw [sum_comm]
    have han (j : ℤ) : (∑ i ∈ ibox a U, if line p A B (i,j) then (1:ℕ) else 0) ≤ U/p+1 := by
      unfold line
      simp only [add_comm (A * _)]
      exact ibox_linear (b:=a) (V:=U) (A:=B*(j:ZMod p)) ha
    have hs := sum_le_sum (s:=ibox b V) (fun j _ => han j)
    rw [sum_const,card_ibox,smul_eq_mul] at hs
    refine (Nat.cast_le.mpr hs).trans ?_
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    apply add_le_add _ (by exact_mod_cast le_max_right U V)
    exact (mul_le_mul_of_nonneg_left (hdiv U) (Nat.cast_nonneg V)).trans_eq (by ring)
  · have hbn (i : ℤ) : (∑ j ∈ ibox b V, if line p A B (i,j) then (1:ℕ) else 0) ≤ V/p+1 :=
      by
        refine le_trans (le_of_eq ?_) (ibox_linear (b:=b) (V:=V) (A:=A*(i:ZMod p)) hb)
        refine sum_congr rfl fun j _ => ?_
        unfold line
        split <;> simp [*]
    have hs := sum_le_sum (s:=ibox a U) (fun i _ => hbn i)
    rw [sum_const,card_ibox,smul_eq_mul] at hs
    refine (Nat.cast_le.mpr hs).trans ?_
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    apply add_le_add _ (by exact_mod_cast le_max_left U V)
    exact (mul_le_mul_of_nonneg_left (hdiv V) (Nat.cast_nonneg U)).trans_eq (by ring)

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real L5Kernel C4Cyclic
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι : Type*} {p : ℕ} {u v c : Pos} {W G r s : ℝ}

theorem transversal (hp : p.Prime) (hc : IsCoprime c.1 c.2)
    (hd : (det u v : ZMod p) ≠ 0) :
    (det c u:ZMod p) ≠ 0 ∨ (det c v:ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h₁ : c.1*det u v = u.1*det c v - v.1*det c u := by unfold det; ring
  have h₂ : c.2*det u v = u.2*det c v - v.2*det c u := by unfold det; ring
  by_contra! he
  have hcn := (hc.map (Int.castRingHom (ZMod p))).ne_zero_or_ne_zero
  rcases hcn with hcn|hcn
  · apply mul_ne_zero (show (c.1:ZMod p) ≠ 0 from hcn) hd
    rw [← Int.cast_mul,h₁,Int.cast_sub,Int.cast_mul,Int.cast_mul,he.1,he.2]
    ring
  · apply mul_ne_zero (show (c.2:ZMod p) ≠ 0 from hcn) hd
    rw [← Int.cast_mul,h₂,Int.cast_sub,Int.cast_mul,Int.cast_mul,he.1,he.2]
    ring

theorem frame_line {z : Pos} (h : (det c (frame u v z) : ZMod p)=0) :
    line p (det c u) (det c v) z := by
  have he : det c (frame u v z) = det c u*z.1+det c v*z.2 := by
    unfold det frame
    ring
  rw [he,Int.cast_add,Int.cast_mul,Int.cast_mul] at h
  exact h

theorem population (h : Shape W G r s) {S : Finset ι} {f : ι → Pos}
    (hp : p.Prime) (hd : (det u v : ZMod p) ≠ 0)
    (hf : ∀ i ∈ S, Placed u v (f i) r s)
    (hi : Set.InjOn f S)
    (hprim : ∀ i ∈ S, IsCoprime (f i).1 (f i).2)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, (det (f i) (f j) : ZMod p) = 0) :
    (S.card:ℝ) ≤ (8*G+1)*W/p + (8*G+1)*W^((9:ℝ)/10) := by
  have hg := h.hG
  have hw : 0 < W := zero_lt_one.trans_le h.hW
  by_cases hne : S.Nonempty
  · obtain ⟨i,hi'⟩ := hne
    obtain ⟨x,hx,hxm⟩ := locate h hf
    have htrans := transversal hp (hprim i hi') hd
    have hbox := ibox_line (a:=lower r) (b:=lower s) (U:=width r) (V:=width s) hp htrans
    have hcount : S.card ≤ ((window r s).filter
        (line p (det (f i) u) (det (f i) v))).card := by
      apply card_le_card_of_injOn x
      · intro j hj
        apply mem_filter.mpr
        refine ⟨hxm j hj, frame_line ?_⟩
        rw [← hx j hj]
        exact hpair i hi' j hj
      · intro j hj k hk he
        apply hi hj hk
        rw [hx j hj,hx k hk,he]
    refine (Nat.cast_le.mpr hcount).trans (hbox.trans (add_le_add
      (div_le_div_of_nonneg_right h.widths.1 (by positivity)) ?_))
    simpa only [show 1-(1:ℝ)/10=9/10 by norm_num] using h.widths.2
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    positivity

end
end SmoothPred.CResidual.C4

end
