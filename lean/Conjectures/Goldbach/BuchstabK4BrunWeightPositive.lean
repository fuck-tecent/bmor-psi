import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureGrh

/- Use the verified K3 slab chain and enclosure. The square penalty there
counts all candidates, so restricting that penalty to the sifted set
can only improve the lower bound. -/

open Finset BuchstabSwitching

namespace BrunTransfer

private lemma transpose (S U : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] :
    (∑ p ∈ S, ((U.filter (R p)).card : ℝ)) =
      ∑ q ∈ U, ((S.filter fun p => R p q).card : ℝ) := by
  simp only [← Finset.sum_boole]
  rw [Finset.sum_comm]

private lemma coprime_shift {N p q : ℕ} (h : p ∈ (range N).filter
    (fun p => p.Prime ∧ ¬ p ∣ N)) (hp : q.Prime) (hd : q ∣ N-p) : ¬ q ∣ N := by
  obtain ⟨hl,hp',hne⟩ := mem_filter.mp h
  intro d
  have t : q ∣ p := by
    have t := Nat.dvd_sub d hd
    rwa [Nat.sub_sub_self (mem_range.mp hl).le] at t
  exact hne (((Nat.prime_dvd_prime_iff_eq hp hp').mp t) ▸ d)

end BrunTransfer
open BrunTransfer

theorem Conjectures.Goldbach.BuchstabK4BrunWeightPositive : (by
  classical
  exact (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N < 10 ^ 500 → Even N →
      ∃ z y : ℝ, (N : ℝ) ≤ z * y ^ 4 ∧ (N : ℝ) < y ^ 5 ∧
        let sifted := (Finset.range N).filter (fun p =>
          p.Prime ∧ ¬ p ∣ N ∧
            ∀ q : ℕ, q.Prime → (q : ℝ) < z → ¬ q ∣ N → ¬ q ∣ N - p)
        let switch := fun a : ℕ =>
          a.primeFactors.filter (fun q : ℕ => z ≤ (q : ℝ) ∧ (q : ℝ) < y)
        let weight := fun a : ℕ =>
          1 - (((switch a).card : ℝ) + (((switch a).filter (fun q => q ^ 2 ∣ a)).card : ℝ)) / 2
        0 < ∑ p ∈ sifted, weight (N - p)) := by
  classical
  intro grh N lo hi evenN
  have top : 10^500 ≤ asymptoticCert.X_LS := by decide +kernel
  obtain ⟨c,hc,hlo,hhi⟩ :=
    ((exists_slab_or_ray N (by omega)).resolve_left (not_lt.mpr lo)).resolve_right
      (not_le.mpr (hi.trans_le top))
  obtain ⟨_,hz,hzy,hy4,hzy3,hpos,hnet⟩ := mem_allSlabs_valid hc
  obtain ⟨scale,hs,he⟩ :=
    Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureGrh grh c hc N evenN hlo hhi
  have hy : 1 ≤ c.y := by omega
  refine ⟨c.z,c.y,?_,?_,?_⟩
  · exact_mod_cast hhi.le.trans (hzy3.trans (Nat.mul_le_mul_left c.z
      (Nat.pow_le_pow_right hy (by decide : 3 ≤ 4))))
  · exact_mod_cast hhi.trans_le (hy4.trans
      (Nat.pow_le_pow_right hy (by decide : 4 ≤ 5)))
  let A := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  let S := A.filter (fun p => ∀ r ∈ range c.z, r.Prime → ¬ r ∣ N - p)
  let U := (Ico c.z c.y).filter (fun q => q.Prime ∧ ¬ q ∣ N)
  let W := fun a : ℕ => a.primeFactors.filter
    (fun q : ℕ => (c.z : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (c.y : ℝ))
  have posQ : 0 < (S.card : ℚ) - (1/2 : ℚ) * (∑ q ∈ U,
      (((S.filter (fun p => q ∣ N-p)).card : ℚ) +
        ((A.filter (fun p => q^2 ∣ N-p)).card : ℚ))) :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le hpos hnet) hs) he
  have posR := Rat.cast_lt (K := ℝ) |>.mpr posQ
  push_cast at posR
  have siftEq : (range N).filter (fun p =>
      p.Prime ∧ ¬ p ∣ N ∧ ∀ q : ℕ, q.Prime → (q : ℝ) < c.z → ¬ q ∣ N → ¬ q ∣ N-p) = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨hl,pr,nd,t⟩ := mem_filter.mp hp
      have ha : p ∈ A := mem_filter.mpr ⟨hl,pr,nd⟩
      exact mem_filter.mpr ⟨ha,fun q hq qp dv =>
        t q qp (by exact_mod_cast mem_range.mp hq) (coprime_shift ha qp dv) dv⟩
    · intro hp
      obtain ⟨ha,t⟩ := mem_filter.mp hp
      obtain ⟨hl,pr,nd⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hl,pr,nd,fun q qp hq _ => t q
        (mem_range.mpr (by exact_mod_cast hq)) qp⟩
  have cap (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ W (N-p)) :
      q ∈ U ∧ q ∣ N-p := by
    obtain ⟨hm,hz',hy'⟩ := mem_filter.mp hq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hm
    exact ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by exact_mod_cast hz',by exact_mod_cast hy'⟩,
      pr,coprime_shift (mem_filter.mp hp).1 pr dv⟩,dv⟩
  have loss :
      (∑ p ∈ S, (((W (N-p)).card : ℝ) +
        (((W (N-p)).filter fun q => q^2 ∣ N-p).card : ℝ))) ≤
      ∑ q ∈ U, (((S.filter (fun p => q ∣ N-p)).card : ℝ) +
        ((A.filter (fun p => q^2 ∣ N-p)).card : ℝ)) := by
    rw [sum_add_distrib,sum_add_distrib,
      ← transpose S U (fun p q => q ∣ N-p),← transpose A U (fun p q => q^2 ∣ N-p)]
    apply add_le_add
    · refine sum_le_sum fun p hp => Nat.cast_le.mpr (card_le_card ?_)
      exact fun q hq => mem_filter.mpr (cap p hp q hq)
    · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show S ⊆ A from filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _))
      refine sum_le_sum fun p hp => Nat.cast_le.mpr (card_le_card ?_)
      exact fun q hq => mem_filter.mpr ⟨(cap p hp q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  change 0 < ∑ p ∈ _, (1 - (((W (N-p)).card : ℝ) +
    (((W (N-p)).filter fun q => q^2 ∣ N-p).card : ℝ)) / 2)
  rw [siftEq,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
  linarith only [posR,loss]
