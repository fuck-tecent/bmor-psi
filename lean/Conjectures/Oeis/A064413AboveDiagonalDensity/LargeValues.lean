import Conjectures.Oeis.A064413AboveDiagonalDensity.Greedy
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Conjectures.Oeis.A064413AboveDiagonalDensity.Frontier
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-
Port to 4.36.0 from Peter Graham, The second-order asymptotic of the EKG sequence,
v7, https://doi.org/10.5281/zenodo.24382514 . New material under Apache-2.0.
https://www.apache.org/licenses/LICENSE-2.0
Changed module boundaries, dependencies, tactic settings and proofs for this port.
G marks source modules by Peter Graham.
-/

-- G  EKG.PartAArithmetic
section
namespace EKG

theorem partA_factor_forcing {d r M j : ℕ} {B : ℝ}
    (hr : r.Prime) (hshared : SharedPrime d (2 * r * M * j))
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ d → B < (p : ℝ))
    (hB : 3 < B) (hM : 2 ≤ M) (hj : 0 < j)
    (hMB : (M : ℝ) < B) (hjB : (j : ℝ) < B) : r ∣ d := by
  obtain ⟨p, hp, hpd, hpy⟩ := hshared
  have hpB : B < (p : ℝ) := hlarge p hp hpd
  rcases hp.dvd_mul.mp hpy with hp2rM | hpj
  · rcases hp.dvd_mul.mp hp2rM with hp2r | hpM
    · rcases hp.dvd_mul.mp hp2r with hp2 | hpr
      · have hp_le_two : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hp2
        have hp_le_two_real : (p : ℝ) ≤ 2 := by exact_mod_cast hp_le_two
        linarith
      · have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
        exact hpr_eq ▸ hpd
    · have hMpos : 0 < M := by omega
      have hp_le_M : p ≤ M := Nat.le_of_dvd hMpos hpM
      have hp_le_M_real : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp_le_M
      linarith
  · have hp_le_j : p ≤ j := Nat.le_of_dvd hj hpj
    have hp_le_j_real : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hp_le_j
    linarith

theorem partA_prime_cofactor {d r : ℕ} {B : ℝ}
    (hdpos : 0 < d) (hdnotprime : ¬ d.Prime)
    (hr : r.Prime) (hrd : r ∣ d)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ d → B < (p : ℝ))
    (hB : 0 < B) (hdcube : (d : ℝ) < B ^ 3) : (d / r).Prime := by
  obtain ⟨q, hdq⟩ := hrd
  have hquot : d / r = q := by
    rw [hdq]
    exact Nat.mul_div_cancel_left q hr.pos
  rw [hquot]
  have hqpos : 0 < q := by
    by_contra h
    have hqzero : q = 0 := by omega
    rw [hqzero, Nat.mul_zero] at hdq
    omega
  have hqone : q ≠ 1 := by
    intro h
    apply hdnotprime
    rw [hdq, h, Nat.mul_one]
    exact hr
  by_contra hqnotprime
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime hqone
  have hqd : q ∣ d := by
    rw [hdq]
    exact Nat.dvd_mul_left q r
  have hpd : p ∣ d := (Nat.minFac_dvd q).trans hqd
  have hrB : B < (r : ℝ) := hlarge r hr ⟨q, hdq⟩
  have hpB : B < (p : ℝ) := hlarge p hp hpd
  have hsq : (p : ℝ) ^ 2 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.minFac_sq_le_self hqpos hqnotprime)
  have hpsq : B ^ 2 < (p : ℝ) ^ 2 :=
    (sq_lt_sq₀ hB.le (hB.le.trans hpB.le)).mpr hpB
  have hqBsq : B ^ 2 < (q : ℝ) := hpsq.trans_le hsq
  have hdreal : (d : ℝ) = (r : ℝ) * (q : ℝ) := by
    exact_mod_cast hdq
  have hcube : B ^ 3 < (d : ℝ) := by
    calc
      B ^ 3 = B * B ^ 2 := by ring
      _ < (r : ℝ) * B ^ 2 := mul_lt_mul_of_pos_right hrB (sq_pos_of_pos hB)
      _ < (r : ℝ) * (q : ℝ) := mul_lt_mul_of_pos_left hqBsq (hB.trans hrB)
      _ = (d : ℝ) := hdreal.symm
  exact lt_asymm hdcube hcube

end EKG
end

-- G  EKG.PartAFinite
section
namespace EKG
namespace PartA

theorem controlling_prime {t : ℕ}
    (he : 9 ≤ frontier canonical t)
    (hgap : 6 * (earlyEvenCount canonical t + 1) <
      nonTickTop canonical t - frontier canonical t) :
    ∃ i r : ℕ, i ≤ t ∧ 2 ≤ i ∧
      nonTickTop canonical t = canonical.a i ∧ r.Prime ∧
      r ∣ canonical.a (i-1) ∧ r^2 ≤ nonTickTop canonical t ∧
      nonTickTop canonical t ≤ frontier canonical t +
        2*r*(earlyEvenCount canonical t+1) := by
  obtain ⟨i, hit, hnot, hval⟩ := nonTickTop_attained canonical t
  have hlarge : frontier canonical t < canonical.a i := by omega
  have hi : 2 ≤ i := by
    by_contra h
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with hc | hc
    · rw [hc, canonical.seed_zero] at hlarge
      omega
    · rw [hc, canonical.seed_one] at hlarge
      omega
  have hprev : i-1+1 = i := by omega
  have hprevobs : i-1 ≤ t := by omega
  have hodd : ¬ 2 ∣ canonical.a (i-1) := by
    intro htwo
    have hsmall := next_after_even_le_frontier canonical htwo
    rw [hprev] at hsmall
    have hmono := frontier_monotone canonical hprevobs
    omega
  have hneone : canonical.a (i-1) ≠ 1 := by
    intro hone
    have hindex : i-1 = 0 := canonical.injective
      (hone.trans canonical.seed_zero.symm)
    omega
  have hcomp : ¬ (canonical.a (i-1)).Prime := by
    intro hp
    have hp2 : canonical.a (i-1) ≠ 2 := by
      intro htwo
      apply hodd
      rw [htwo]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have htick : spanTickValue (canonical.a i) := by
      refine ⟨canonical.a (i-1), hp, hp2, ?_⟩
      simpa only [hprev] using hb.2.2.1
    exact hnot htick
  have hprevnot : ¬ spanTickValue (canonical.a (i-1)) := by
    rintro ⟨p, _, _, heq⟩
    have hthree : 3 ∣ canonical.a (i-1) := by
      rw [heq]
      exact Nat.dvd_mul_right 3 p
    have hb := canonical.term_span_le_six hi (by omega : i ≤ t+1) hthree
    omega
  have hbound := nonTick_le_top canonical hprevobs hprevnot
  have hrsq := (Nat.minFac_sq_le_self (canonical.positive (i-1)) hcomp).trans hbound
  have hspan := canonical.term_le_frontier_add hi (by omega : i ≤ t+1)
    (Nat.minFac_prime hneone) (Nat.minFac_dvd _)
  refine ⟨i, (canonical.a (i-1)).minFac, hit, hi, hval,
    Nat.minFac_prime hneone, Nat.minFac_dvd _, hrsq, ?_⟩
  omega

theorem predecessor_rough {n t : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hgap : 2 * B * (earlyEvenCount canonical t+1 : ℕ) <
      (canonical.a n : ℝ) - (frontier canonical t : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ canonical.a (n-1) → B < (p : ℝ) := by
  intro p hp hpd
  have hbound := canonical.term_le_frontier_add hn hnt hp hpd
  have hreal : (canonical.a n : ℝ) ≤ (frontier canonical t : ℝ) +
      2 * (p : ℝ) * (earlyEvenCount canonical t+1 : ℕ) := by
    exact_mod_cast hbound
  have hk : (0 : ℝ) ≤ (earlyEvenCount canonical t+1 : ℕ) := by positivity
  by_contra h
  have hpB : (p : ℝ) ≤ B := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_right hpB hk
  linarith

theorem even_witness_predecessor {n t : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hnt : n ≤ t) (hy : 2 ∣ canonical.a n)
    (hB : 3 < B)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ canonical.a (n-1) → B < (p : ℝ)) :
    ¬ (canonical.a (n-1)).Prime ∧
      ¬ spanTickValue (canonical.a (n-1)) ∧
      canonical.a (n-1) ≤ nonTickTop canonical t ∧
      smoothValue (canonical.a (n-1)) = canonical.a (n-1) := by
  have htwo : ¬ 2 ∣ canonical.a (n-1) := by
    intro hd
    have := hrough 2 Nat.prime_two hd
    norm_num at this
    linarith
  have hthree : ¬ 3 ∣ canonical.a (n-1) := by
    intro hd
    have := hrough 3 Nat.prime_three hd
    norm_num at this
    linarith
  have hnot : ¬ spanTickValue (canonical.a (n-1)) := by
    rintro ⟨p, _, _, heq⟩
    apply hthree
    rw [heq]
    exact Nat.dvd_mul_right 3 p
  have hcomp : ¬ (canonical.a (n-1)).Prime := by
    intro hp
    have hp2 : canonical.a (n-1) ≠ 2 := by
      intro heq
      apply htwo
      rw [heq]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have hprev : n-1+1 = n := by omega
    apply even_not_tick hy
    refine ⟨canonical.a (n-1), hp, hp2, ?_⟩
    simpa only [hprev] using hb.2.2.1
  have hsix : canonical.a (n-1) ≠ 6 := by
    intro heq
    apply htwo
    rw [heq]
    norm_num
  exact ⟨hcomp, hnot, nonTick_le_top canonical (by omega) hnot,
    smoothValue_of_ordinary hcomp hnot hsix⟩

noncomputable def rungs (t r M : ℕ) : Finset ℕ :=
  progressionIndices ((frontier canonical t + nonTickTop canonical t)/2)
    (nonTickTop canonical t) (2*r*M)

theorem rungs_card_exact (t r M : ℕ) :
    (rungs t r M).card =
      ((nonTickTop canonical t-1)/(2*r*M)+1) -
        (((frontier canonical t+nonTickTop canonical t)/2)/(2*r*M)+1) := by
  simp only [rungs, progressionIndices, Nat.card_Ico]

theorem rungs_count {t r M : ℕ} (hr : 0 < r) (hM : 0 < M)
    :
    ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) ≤
      4 * (r : ℝ) * M * ((rungs t r M).card + 1 : ℕ) := by
  have hd : 0 < 2*r*M := by positivity
  have hc := progression_span_le (e := (frontier canonical t + nonTickTop canonical t)/2)
    (v := nonTickTop canonical t) hd (le_refl (rungs t r M).card)
  have hmid : 2 * ((frontier canonical t + nonTickTop canonical t)/2) ≤
      frontier canonical t + nonTickTop canonical t := by omega
  have hreal : (nonTickTop canonical t : ℝ) ≤
      (((frontier canonical t + nonTickTop canonical t)/2 : ℕ) : ℝ) +
        (2 : ℝ)*r*M*((rungs t r M).card+1 : ℕ) := by exact_mod_cast hc
  have hmidreal : 2 * (((frontier canonical t + nonTickTop canonical t)/2 : ℕ) : ℝ) ≤
      (frontier canonical t : ℝ) + nonTickTop canonical t := by exact_mod_cast hmid
  linarith

structure RungWitness (t i r M : ℕ) (B : ℝ) (j n q : ℕ) : Prop where
  index_ge : 2 ≤ n
  index_lt : n < i
  value_eq : canonical.a n = 2*r*M*j
  predecessor_eq : canonical.a (n-1) = r*q
  cofactor_prime : q.Prime
  cofactor_large : B < (q : ℝ)
  predecessor_notprime : ¬ (canonical.a (n-1)).Prime
  predecessor_nottick : ¬ spanTickValue (canonical.a (n-1))
  predecessor_le : canonical.a (n-1) ≤ nonTickTop canonical t
  smooth_value : smoothValue (canonical.a n) = canonical.a n
  smooth_predecessor : smoothValue (canonical.a (n-1)) = canonical.a (n-1)

theorem many_predecessor_injection {t i r M : ℕ} {B : ℝ}
    (he : 9 ≤ frontier canonical t)
    (hlarge : frontier canonical t < nonTickTop canonical t)
    (hi : 2 ≤ i) (hit : i ≤ t)
    (hval : nonTickTop canonical t = canonical.a i)
    (hr : r.Prime) (hri : r ∣ canonical.a (i-1))
    (hM : 2 ≤ M) (hB : 3 < B) (hMB : (M : ℝ) < B)
    (hscale : 4*B*(earlyEvenCount canonical t+1 : ℕ) ≤
      (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ))
    (hstride : (nonTickTop canonical t : ℝ) ≤ (2*r*M : ℕ)*B)
    (hcube : (nonTickTop canonical t : ℝ) < B^3) :
    ∃ index cofactor : ℕ → ℕ,
      (∀ j ∈ rungs t r M, RungWitness t i r M B j (index j) (cofactor j)) ∧
      Set.InjOn cofactor (rungs t r M : Set ℕ) := by
  classical
  have hd : 0 < 2*r*M := by have := hr.pos; positivity
  have hocc : ∀ j : ℕ, ∃ n : ℕ, j ∈ rungs t r M →
      2 ≤ n ∧ n < i ∧ canonical.a n = 2*r*M*j := by
    intro j
    by_cases hj : j ∈ rungs t r M
    · obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
      have hymid : frontier canonical t + nonTickTop canonical t < 2*(2*r*M*j) := by
        omega
      have hyp : 0 < 2*r*M*j := by omega
      have hrdiv : r ∣ 2*r*M*j :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left r 2) M) j
      have hyi : 2*r*M*j < canonical.a i := by omega
      obtain ⟨n, hni, hnval⟩ := smaller_multiple_used canonical hi hr hri hyp hrdiv hyi
      have hn : 2 ≤ n := by
        by_contra h
        have hcases : n = 0 ∨ n = 1 := by omega
        rcases hcases with hz | ho
        · rw [hz, canonical.seed_zero] at hnval
          omega
        · rw [ho, canonical.seed_one] at hnval
          omega
      exact ⟨n, fun _ => ⟨hn, hni, hnval⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  let index : ℕ → ℕ := fun j => Classical.choose (hocc j)
  have hindex : ∀ j, j ∈ rungs t r M →
      2 ≤ index j ∧ index j < i ∧ canonical.a (index j) = 2*r*M*j :=
    fun j => Classical.choose_spec (hocc j)
  let cofactor : ℕ → ℕ := fun j => canonical.a (index j-1)/r
  have hw : ∀ j ∈ rungs t r M,
      RungWitness t i r M B j (index j) (cofactor j) := by
    intro j hj
    obtain ⟨hn, hni, hyn⟩ := hindex j hj
    obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
    have hjpos : 0 < j := by
      by_contra h
      have hz : j = 0 := by omega
      rw [hz, Nat.mul_zero] at hylo
      omega
    have hymid : frontier canonical t + nonTickTop canonical t < 2*(2*r*M*j) := by
      omega
    have hymidreal : (frontier canonical t : ℝ) + nonTickTop canonical t <
        2 * ((2*r*M*j : ℕ) : ℝ) := by exact_mod_cast hymid
    have hrough : ∀ p : ℕ, p.Prime → p ∣ canonical.a (index j-1) → B < (p : ℝ) := by
      apply predecessor_rough hn (by omega : index j ≤ t+1)
      rw [hyn]
      linarith
    have heven : 2 ∣ canonical.a (index j) := by
      rw [hyn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 r) M) j
    obtain ⟨hcomp, hnot, hbound, hsmooth⟩ :=
      even_witness_predecessor hn (by omega : index j ≤ t) heven hB hrough
    have hjreal : (2*r*M : ℕ)*(j : ℝ) < (nonTickTop canonical t : ℝ) := by
      exact_mod_cast hyhi
    have hdreal : (0 : ℝ) < (2*r*M : ℕ) := by exact_mod_cast hd
    have hjB : (j : ℝ) < B := by nlinarith
    have hshared := canonical.eligible (index j) hn
    rw [hyn] at hshared
    have hrd : r ∣ canonical.a (index j-1) :=
      partA_factor_forcing hr hshared hrough hB hM hjpos hMB hjB
    have hprime : (cofactor j).Prime := by
      apply partA_prime_cofactor (canonical.positive (index j-1)) hcomp hr hrd hrough
        (by linarith : 0 < B)
      have hb : (canonical.a (index j-1) : ℝ) ≤ nonTickTop canonical t := by
        exact_mod_cast hbound
      exact hb.trans_lt hcube
    have hpred : canonical.a (index j-1) = r*cofactor j :=
      (Nat.mul_div_cancel' hrd).symm
    have hqd : cofactor j ∣ canonical.a (index j-1) := by
      rw [hpred]
      exact Nat.dvd_mul_left (cofactor j) r
    have hybig : 6 < canonical.a (index j) := by omega
    have hynotprime : ¬ (canonical.a (index j)).Prime :=
      Nat.not_prime_of_dvd_of_lt heven (by omega : 2 ≤ 2) (by omega : 2 < canonical.a (index j))
    exact ⟨hn, hni, hyn, hpred, hprime, hrough _ hprime hqd,
      hcomp, hnot, hbound,
      smoothValue_of_ordinary hynotprime (even_not_tick heven) (by omega), hsmooth⟩
  refine ⟨index, cofactor, hw, ?_⟩
  intro j hj k hk heq
  have wj := hw j hj
  have wk := hw k hk
  have hpred : canonical.a (index j-1) = canonical.a (index k-1) := by
    rw [wj.predecessor_eq, wk.predecessor_eq, heq]
  have hidx : index j = index k := by
    have := canonical.injective hpred
    have := wj.index_ge
    have := wk.index_ge
    omega
  have hvalues : 2*r*M*j = 2*r*M*k := by
    rw [← wj.value_eq, ← wk.value_eq, hidx]
  exact Nat.eq_of_mul_eq_mul_left hd hvalues

end PartA
end EKG
end

-- G  EKG.PartAParameters
section
namespace EKG.PartA

open Real Filter

structure ExcursionParameters (t M : ℕ) (B : ℝ) : Prop where
  frontier_large : 9 ≤ frontier canonical t
  gap_large : 6 * (earlyEvenCount canonical t + 1) <
    nonTickTop canonical t - frontier canonical t
  scale_large : 3 < B
  multiplier_lt : (M : ℝ) < B
  gap_scale : 4 * B * (earlyEvenCount canonical t + 1 : ℕ) ≤
    (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)
  cube : (nonTickTop canonical t : ℝ) < B ^ 3
  comparable : (nonTickTop canonical t : ℝ) < 2 * (frontier canonical t : ℝ)
  stride : ∀ r : ℕ, r ^ 2 ≤ nonTickTop canonical t →
    nonTickTop canonical t ≤ frontier canonical t +
      2 * r * (earlyEvenCount canonical t + 1) →
    (nonTickTop canonical t : ℝ) ≤ (2 * r * M : ℕ) * B

theorem eventually_excursion_parameters (delta : ℝ) (hdelta : 0 < delta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ t : ℕ in atTop,
      delta * logRate (frontier canonical t) ≤
        (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) →
      ExcursionParameters t M
        (delta / (4 * 793) * Real.sqrt (frontier canonical t)) := by
  let beta : ℝ := delta / (4 * 793)
  have hb : 0 < beta := by dsimp [beta]; positivity
  have hb2 : 0 < beta ^ 2 := sq_pos_of_pos hb
  have hb3 : 0 < beta ^ 3 := pow_pos hb 3
  have hbeta : 4 * beta * 793 = delta := by dsimp [beta]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / beta ^ 2)
  let M := N + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hMN : (N : ℝ) ≤ M := by dsimp [M]; push_cast; linarith
  have hN' : 1 < (N : ℝ) * beta ^ 2 := (div_lt_iff₀ hb2).mp hN
  have hbM : 1 ≤ beta ^ 2 * M := by
    have h := mul_le_mul_of_nonneg_left hMN hb2.le
    nlinarith only [h, hN']
  let D : ℝ := 4 * 793 ^ 2 + 2 * 793
  have hD : 0 < D := by dsimp [D]; norm_num
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hs : Tendsto (fun t => Real.sqrt (frontier canonical t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  have hl : Tendsto (fun t => Real.log (frontier canonical t)) atTop atTop :=
    Real.tendsto_log_atTop.comp hf
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_early_count_bound canonical,
    eventually_nonTickTop_log_span canonical,
    hf.eventually (eventually_gt_atTop (9 : ℝ)),
    hl.eventually (eventually_gt_atTop D),
    hs.eventually (eventually_gt_atTop ((M : ℝ) / beta)),
    hs.eventually (eventually_gt_atTop (3 / beta)),
    hs.eventually (eventually_gt_atTop (6 * 793 / delta)),
    hs.eventually (eventually_gt_atTop (2 / beta ^ 3))]
    with t hcount hspan he9 hlog hrootM hroot3 hrootgap hrootcube
  intro hgap
  let e : ℝ := frontier canonical t
  let v : ℝ := nonTickTop canonical t
  let k : ℝ := (earlyEvenCount canonical t + 1 : ℕ)
  let s : ℝ := Real.sqrt e
  let B : ℝ := beta * s
  have he : 0 < e := by dsimp [e]; linarith
  have hspos : 0 < s := Real.sqrt_pos.2 he
  have hsq : s ^ 2 = e := Real.sq_sqrt he.le
  have hlpos : 0 < Real.log e := by dsimp [e]; linarith
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hMreal : 0 ≤ (M : ℝ) := by positivity
  have hkc : k * Real.log e ≤ 793 * s := by
    change k ≤ 793 * (s / Real.log e) at hcount
    rw [← mul_div_assoc] at hcount
    exact (le_div_iff₀ hlpos).mp hcount
  have hgc : delta * e ≤ (v - e) * Real.log e := by
    change delta * (e / Real.log e) ≤ v - e at hgap
    rw [← mul_div_assoc] at hgap
    exact (div_le_iff₀ hlpos).mp hgap
  have hspan' : v - e ≤ D * (e / Real.log e) := hspan
  have hDscale : D * (e / Real.log e) < e := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hlpos).mpr
    have h := mul_lt_mul_of_pos_right hlog he
    dsimp [e] at *
    nlinarith only [h]
  have hv : v < 2 * e := by linarith
  have hMlt : (M : ℝ) < B := by
    have h := (div_lt_iff₀ hb).mp hrootM
    dsimp [B, s, e]
    nlinarith only [h]
  have hthree : 3 < B := by
    have h := (div_lt_iff₀ hb).mp hroot3
    dsimp [B, s, e]
    nlinarith only [h]
  have hrootgap' : 6 * 793 < delta * s := by
    have h := (div_lt_iff₀ hdelta).mp hrootgap
    dsimp [s, e]
    nlinarith only [h]
  have hbig : 6 * 793 * s < delta * e := by
    calc
      6 * 793 * s < (delta * s) * s :=
        mul_lt_mul_of_pos_right hrootgap' hspos
      _ = delta * e := by rw [← hsq]; ring
  have hgapreal : 6 * k < v - e := by
    apply (mul_lt_mul_iff_left₀ hlpos).mp
    nlinarith only [hkc, hgc, hbig]
  have hev : frontier canonical t ≤ nonTickTop canonical t := by
    have hreal : e ≤ v := by linarith
    dsimp [e, v] at hreal
    exact_mod_cast hreal
  have hgapnat : 6 * (earlyEvenCount canonical t + 1) <
      nonTickTop canonical t - frontier canonical t := by
    have hcast : ((6 * (earlyEvenCount canonical t + 1) : ℕ) : ℝ) <
        ((nonTickTop canonical t - frontier canonical t : ℕ) : ℝ) := by
      rw [Nat.cast_sub hev]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgapreal
    exact_mod_cast hcast
  have hscalemul : (4 * B * k) * Real.log e ≤ delta * e := by
    calc
      (4 * B * k) * Real.log e = (4 * beta * s) * (k * Real.log e) := by
        dsimp [B]; ring
      _ ≤ (4 * beta * s) * (793 * s) :=
        mul_le_mul_of_nonneg_left hkc (by positivity)
      _ = (4 * beta * 793) * s ^ 2 := by ring
      _ = delta * e := by rw [hbeta, hsq]
  have hscale : 4 * B * k ≤ v - e :=
    (mul_le_mul_iff_left₀ hlpos).mp (hscalemul.trans hgc)
  have hrootcube' : 2 < beta ^ 3 * s := by
    have h := (div_lt_iff₀ hb3).mp hrootcube
    dsimp [s, e]
    nlinarith only [h]
  have hcube : v < B ^ 3 := by
    have hce : 2 * e < (beta ^ 3 * s) * e :=
      mul_lt_mul_of_pos_right hrootcube' he
    have hident : (beta ^ 3 * s) * e = B ^ 3 := by
      dsimp [B]
      rw [← hsq]
      ring
    rw [hident] at hce
    exact hv.trans hce
  refine ⟨by exact_mod_cast he9.le, hgapnat, hthree, hMlt, hscale,
    hcube, hv, ?_⟩
  intro r hrsq hrspan
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hrspan' : v ≤ e + 2 * (r : ℝ) * k := by
    dsimp [v, e, k]
    exact_mod_cast hrspan
  have hgapr : (v - e) * Real.log e ≤ (2 * (r : ℝ) * k) * Real.log e :=
    mul_le_mul_of_nonneg_right (by linarith) hlpos.le
  have hkr := mul_le_mul_of_nonneg_left hkc (show (0 : ℝ) ≤ 2 * r by positivity)
  have hrscale : delta * e ≤ (r : ℝ) * (2 * 793 * s) := by
    nlinarith only [hgc, hgapr, hkr]
  have hcancel : (2 * beta * s) * (2 * 793 * s) ≤
      (r : ℝ) * (2 * 793 * s) := by
    calc
      (2 * beta * s) * (2 * 793 * s) = delta * e := by
        rw [← hbeta, ← hsq]; ring
      _ ≤ _ := hrscale
  have hrlower : 2 * beta * s ≤ (r : ℝ) :=
    (mul_le_mul_iff_left₀ (show (0 : ℝ) < 2 * 793 * s by positivity)).mp hcancel
  have hfour : 4 * e ≤ (4 * (beta ^ 2 * M)) * e := by
    have h := mul_le_mul_of_nonneg_right hbM he.le
    nlinarith only [h]
  have hstride := mul_le_mul_of_nonneg_right hrlower
    (show (0 : ℝ) ≤ 2 * (M : ℝ) * B by positivity)
  have hident : (4 * (beta ^ 2 * M)) * e =
      (2 * beta * s) * (2 * (M : ℝ) * B) := by
    dsimp [B]
    rw [← hsq]
    ring
  have hfinal : v ≤ (2 * (r : ℝ) * M) * B := by
    calc
      v ≤ 4 * e := by linarith
      _ ≤ (4 * (beta ^ 2 * M)) * e := hfour
      _ = (2 * beta * s) * (2 * (M : ℝ) * B) := hident
      _ ≤ (r : ℝ) * (2 * (M : ℝ) * B) := hstride
      _ = (2 * (r : ℝ) * M) * B := by ring
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hfinal

end EKG.PartA
end

-- G  EKG.PartALocalization
section
namespace EKG

open Real Filter

theorem partA_adjacent_localization :
    ∃ A : ℝ, 0 < A ∧ ∃ X : ℝ, ∀ e : ℝ, X ≤ e → ∀ n : ℕ,
      e < (canonical.a n : ℝ) → (canonical.a n : ℝ) ≤ 2 * e →
      smoothValue (canonical.a n) = canonical.a n →
      smoothValue (canonical.a (n - 1)) = canonical.a (n - 1) →
      |(canonical.a (n - 1) : ℝ) - (canonical.a n : ℝ)| ≤
        A * logRate e := by
  classical
  obtain ⟨C, hC, N₀, hN₀⟩ := smoothed_rate canonical
  have htime : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (2 * C)))
  let N : ℕ := N₀ + Nlog + 2
  let F : ℕ := (Finset.range N).sup canonical.a
  refine ⟨32 * C + 1, by positivity,
    max 6 (max (F : ℝ) (Real.exp (2 * Real.log 4))), ?_⟩
  intro e he n hey hyupper hysmooth hdsmooth
  have he6 : 6 ≤ e := (le_max_left _ _).trans he
  have heinner : max (F : ℝ) (Real.exp (2 * Real.log 4)) ≤ e :=
    (le_max_right _ _).trans he
  have heF : (F : ℝ) ≤ e := (le_max_left _ _).trans heinner
  have heexp : Real.exp (2 * Real.log 4) ≤ e :=
    (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have heone : 1 < e := by linarith
  have hnN : N ≤ n := by
    by_contra h
    have hnsmall : n < N := by omega
    have hbound : canonical.a n ≤ F :=
      Finset.le_sup (Finset.mem_range.mpr hnsmall)
    have hboundreal : (canonical.a n : ℝ) ≤ (F : ℝ) := by
      exact_mod_cast hbound
    linarith
  have hnbase : N₀ ≤ n := by dsimp [N] at hnN; omega
  have hnprevbase : N₀ ≤ n - 1 := by dsimp [N] at hnN; omega
  have hnlog : Nlog ≤ n := by dsimp [N] at hnN; omega
  have hntwo : 2 ≤ n := by dsimp [N] at hnN; omega
  let T : ℝ := ((n + 1 : ℕ) : ℝ)
  have hTreal : T = (n : ℝ) + 1 := by simp [T]
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hlogTlarge : 2 * C ≤ Real.log T := hNlog n hnlog
  have hlogTpos : 0 < Real.log T := by linarith
  have hcurrent := hN₀ n hnbase
  rw [hysmooth] at hcurrent
  change |(canonical.a n : ℝ) - T| ≤ C * logRate T at hcurrent
  have hhalf : C * logRate T ≤ T / 2 := by
    unfold logRate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlogTpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogTlarge hTpos.le
    nlinarith only [hmul]
  have hcurrenthalf := abs_le.mp (hcurrent.trans hhalf)
  have hTlower : e / 2 ≤ T := by linarith [hcurrenthalf.2]
  have hTupper : T ≤ 4 * e := by linarith [hcurrenthalf.1]
  have hnlower : e / 2 ≤ (n : ℝ) := by
    linarith [hcurrenthalf.2]
  have hnupper : (n : ℝ) ≤ 4 * e := by linarith
  have hlogE : 2 * Real.log 4 ≤ Real.log e := by
    have h := Real.log_le_log (Real.exp_pos (2 * Real.log 4)) heexp
    rwa [Real.log_exp] at h
  have hlog24 : Real.log 2 ≤ Real.log 4 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlogE2 : 2 * Real.log 2 ≤ Real.log e := by linarith
  have hlogDouble : 2 * Real.log 4 ≤ Real.log (2 * e) :=
    hlogE.trans (Real.log_le_log hepos (by linarith))
  have hdouble : logRate (2 * e) ≤ 4 * logRate e :=
    logRate_le_of_comparable hepos (by linarith) (by linarith) hlogE2
  have hrate : ∀ x : ℝ, e / 2 ≤ x → x ≤ 4 * e →
      logRate x ≤ 16 * logRate e := by
    intro x hxlower hxupper
    have hx := logRate_le_of_quarter_comparable
      (show 0 < 2 * e by linarith) (by linarith : (2 * e) / 4 ≤ x)
      (by linarith : x ≤ 2 * (2 * e)) hlogDouble
    calc
      logRate x ≤ 4 * logRate (2 * e) := hx
      _ ≤ 4 * (4 * logRate e) :=
        mul_le_mul_of_nonneg_left hdouble (by norm_num)
      _ = 16 * logRate e := by ring
  have hrateone : 1 ≤ logRate e := by
    unfold logRate
    apply (le_div_iff₀ (Real.log_pos heone)).mpr
    have h := Real.log_le_sub_one_of_pos hepos
    linarith
  have hprevious := hN₀ (n - 1) hnprevbase
  rw [hdsmooth, show n - 1 + 1 = n by omega] at hprevious
  have hcurrentbound : |(canonical.a n : ℝ) - T| ≤
      C * (16 * logRate e) :=
    hcurrent.trans (mul_le_mul_of_nonneg_left (hrate T hTlower hTupper) hC.le)
  have hpreviousbound : |(canonical.a (n - 1) : ℝ) - (n : ℝ)| ≤
      C * (16 * logRate e) :=
    hprevious.trans
      (mul_le_mul_of_nonneg_left (hrate (n : ℝ) hnlower hnupper) hC.le)
  have hunit : |(n : ℝ) - T| = 1 := by
    have h : (n : ℝ) - T = -1 := by linarith
    rw [h]
    norm_num
  have htriangle := abs_sub_le (canonical.a (n - 1) : ℝ) (n : ℝ)
    (canonical.a n : ℝ)
  have htriangle' := abs_sub_le (n : ℝ) T (canonical.a n : ℝ)
  rw [hunit, abs_sub_comm T (canonical.a n : ℝ)] at htriangle'
  nlinarith only [htriangle, htriangle', hcurrentbound, hpreviousbound, hrateone]

end EKG
end

-- G  EKG.PartACapacity
section
namespace EKG.PartA

open Finset

private lemma prod_one_sub_mul_one_add_sum_le_one
    {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    (∏ i ∈ S, (1 - x i)) * (1 + ∑ i ∈ S, x i) ≤ 1 := by
  classical
  revert hx
  induction S using Finset.induction_on with
  | empty => intro hx; simp
  | @insert i S hi ih =>
    intro hx
    have hxi := hx i (mem_insert_self i S)
    have hxS : ∀ j ∈ S, 0 ≤ x j ∧ x j ≤ 1 :=
      fun j hj => hx j (mem_insert_of_mem hj)
    have hP : 0 ≤ ∏ j ∈ S, (1 - x j) :=
      prod_nonneg fun j hj => sub_nonneg.mpr (hxS j hj).2
    have hQ : 0 ≤ ∑ j ∈ S, x j :=
      sum_nonneg fun j hj => (hxS j hj).1
    have hPQ := ih hxS
    rw [prod_insert hi, sum_insert hi]
    have herror := mul_nonneg (mul_nonneg hP hxi.1) (add_nonneg hQ hxi.1)
    nlinarith

private lemma exists_prime_finset_large_reciprocal_sum (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ B < ∑ p ∈ S, (1 : ℝ) / p := by
  classical
  by_contra h
  push_neg at h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := B)
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) n
  · intro F
    simpa only [Finset.sum_filter, Set.indicator_apply, Set.mem_setOf_eq] using
      h (F.filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)

theorem exists_modulus_totient_density (eta : ℝ) (heta : 0 < eta) :
    ∃ W : ℕ, W ≠ 0 ∧ (W.totient : ℝ) / W < eta := by
  classical
  obtain ⟨S, hS, hsum⟩ := exists_prime_finset_large_reciprocal_sum (1 / eta)
  let W : ℕ := ∏ p ∈ S, p
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW
  have hfac : W.primeFactors = S := Nat.primeFactors_prod hS
  have hphi : (W.totient : ℝ) = (W : ℝ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    rw [← hfac]
    have h := congrArg (fun q : ℚ => (q : ℝ))
      (Nat.totient_eq_mul_prod_factors W)
    push_cast at h
    exact h
  have hrho : (W.totient : ℝ) / W = ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    apply (div_eq_iff hWr).mpr
    simpa only [mul_comm] using hphi
  have hx : ∀ p ∈ S, 0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
    exact ⟨by positivity, (div_le_one (by positivity)).mpr hp1⟩
  have hprod := prod_one_sub_mul_one_add_sum_le_one S (fun p => (1 : ℝ) / p) hx
  simp only [one_div] at hprod
  rw [← hrho] at hprod
  have hlarge : 1 < (∑ p ∈ S, (1 : ℝ) / p) * eta :=
    (div_lt_iff₀ heta).mp hsum
  have hs0 : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p := sum_nonneg fun p hp => (hx p hp).1
  have hr0 : 0 ≤ (W.totient : ℝ) / W := by positivity
  refine ⟨W, hW, ?_⟩
  by_contra hbad
  have hbad' : eta ≤ (W.totient : ℝ) / W := le_of_not_gt hbad
  have hmul := mul_nonneg (sub_nonneg.mpr hbad') hs0
  simp only [one_div] at hlarge hs0 hmul
  nlinarith

theorem prime_finset_card_le_modulus_interval
    (W : ℕ) (hW : W ≠ 0) (F : Finset ℕ) (m L : ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ m ≤ p ∧ p < m + L) :
    F.card ≤ W.totient * (L / W + 1) + W.primeFactors.card := by
  classical
  let A := (Finset.Ico m (m + L)).filter (Nat.Coprime W)
  have hsub : F ⊆ A ∪ W.primeFactors := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hF p hp
    by_cases hc : W.Coprime p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, hc⟩)
    · apply mem_union_right
      apply hpp.mem_primeFactors _ hW
      apply hpp.dvd_iff_not_coprime.mpr
      simpa only [Nat.coprime_comm] using hc
  calc
    F.card ≤ (A ∪ W.primeFactors).card := card_le_card hsub
    _ ≤ A.card + W.primeFactors.card := card_union_le _ _
    _ ≤ W.totient * (L / W + 1) + W.primeFactors.card :=
      Nat.add_le_add_right (Nat.Ico_filter_coprime_le m L hW) _

theorem prime_capacity_real_windows (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset ℕ) (a z : ℝ), 0 ≤ z →
      (∀ p ∈ F, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ a + z) →
      (F.card : ℝ) ≤ eta * z + C := by
  classical
  obtain ⟨W, hW, hdensity⟩ := exists_modulus_totient_density eta heta
  let C : ℝ := eta + (W.totient : ℝ) + (W.primeFactors.card : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro F a z hz hF
  by_cases hne : F.Nonempty
  · let m := F.min' hne
    let n := F.max' hne
    have hm : m ∈ F := min'_mem F hne
    have hn : n ∈ F := max'_mem F hne
    have hmn : m ≤ n := min'_le_max' F hne
    let L := n - m + 1
    have hinterval : ∀ p ∈ F, p.Prime ∧ m ≤ p ∧ p < m + L := by
      intro p hp
      refine ⟨(hF p hp).1, min'_le F p hp, ?_⟩
      have hpmax : p ≤ n := le_max' F p hp
      dsimp [L]
      omega
    have hcount := prime_finset_card_le_modulus_interval W hW F m L hinterval
    have hcast : (F.card : ℝ) ≤
        (W.totient : ℝ) * (((L / W : ℕ) : ℝ) + 1) + W.primeFactors.card := by
      exact_mod_cast hcount
    have hdiv : ((L / W : ℕ) : ℝ) ≤ (L : ℝ) / W := Nat.cast_div_le
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (show (0 : ℝ) ≤ W.totient by positivity)
    have hlen : (L : ℝ) ≤ z + 1 := by
      have hreal := (hF n hn).2.2
      have hreal' := (hF m hm).2.1
      dsimp [L]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmn]
      linarith
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have hdL := mul_le_mul_of_nonneg_right (le_of_lt hdensity) hL0
    have hlen' := mul_le_mul_of_nonneg_left hlen (le_of_lt heta)
    have hidentity : (W.totient : ℝ) * ((L : ℝ) / W) =
        ((W.totient : ℝ) / W) * L := by ring
    dsimp [C]
    nlinarith
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    simp only [card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg (le_of_lt heta) hz) (by dsimp [C]; positivity)

end EKG.PartA
end

-- G  EKG.PartAWindow
section
namespace EKG.PartA

theorem window_gap_bound :
    ∃ H : ℝ, 0 < H ∧ ∃ X : ℝ,
      ∀ eta : ℝ, 0 < eta → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t i r M : ℕ) (B : ℝ),
        X ≤ (frontier canonical t : ℝ) →
        9 ≤ frontier canonical t →
        frontier canonical t < nonTickTop canonical t →
        2 ≤ i → i ≤ t →
        nonTickTop canonical t = canonical.a i →
        r.Prime → r ∣ canonical.a (i - 1) →
        2 ≤ M → 3 < B → (M : ℝ) < B →
        4 * B * (earlyEvenCount canonical t + 1 : ℕ) ≤
          (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) →
        (nonTickTop canonical t : ℝ) ≤ (2 * r * M : ℕ) * B →
        (nonTickTop canonical t : ℝ) < B ^ 3 →
        (nonTickTop canonical t : ℝ) ≤ (frontier canonical t : ℝ) +
          (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate (frontier canonical t) →
        (nonTickTop canonical t : ℝ) < 2 * (frontier canonical t : ℝ) →
        (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) ≤
          8 * H * eta * (M : ℝ) * logRate (frontier canonical t) +
            4 * (r : ℝ) * (M : ℝ) * (C + 1) := by
  classical
  obtain ⟨A, hA, Xloc, hlocal⟩ := partA_adjacent_localization
  let H : ℝ := A + (4 * 793 ^ 2 + 2 * 793 : ℝ)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H, hH, max 3 Xloc, ?_⟩
  intro eta heta
  obtain ⟨C, hC, hcapacity⟩ := prime_capacity_real_windows eta heta
  refine ⟨C, hC, ?_⟩
  intro t i r M B heX he hlarge hi hit hval hr hri hM hB hMB
    hscale hstride hcube hspan hv2
  let e : ℝ := frontier canonical t
  let v : ℝ := nonTickTop canonical t
  have he3 : 3 ≤ e := (le_max_left _ _).trans heX
  have heloc : Xloc ≤ e := (le_max_right _ _).trans heX
  have hL : 0 ≤ logRate e := logRate_nonneg (by linarith)
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hMpos : 0 < M := by omega
  have hd : 0 < 2 * r * M := by have := hr.pos; positivity
  obtain ⟨index, cofactor, hw, hinj⟩ :=
    many_predecessor_injection he hlarge hi hit hval hr hri hM hB hMB
      hscale hstride hcube
  let F : Finset ℕ := (rungs t r M).image cofactor
  have hcard : F.card = (rungs t r M).card :=
    Finset.card_image_of_injOn hinj
  have hmembers : ∀ q ∈ F,
      q.Prime ∧ (e - H * logRate e) / (r : ℝ) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ (e - H * logRate e) / (r : ℝ) +
          2 * H * logRate e / (r : ℝ) := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have w := hw j hj
    obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
    have hyE_nat : frontier canonical t < canonical.a (index j) := by
      rw [w.value_eq]
      have hymid : frontier canonical t + nonTickTop canonical t <
          2 * (2 * r * M * j) := by omega
      omega
    have hyv_nat : canonical.a (index j) < nonTickTop canonical t := by
      rw [w.value_eq]
      exact hyhi
    have hyE : e < (canonical.a (index j) : ℝ) := by
      dsimp [e]
      exact_mod_cast hyE_nat
    have hyv : (canonical.a (index j) : ℝ) < v := by
      dsimp [v]
      exact_mod_cast hyv_nat
    have hloc := hlocal e heloc (index j) hyE
      (by linarith : (canonical.a (index j) : ℝ) ≤ 2 * e)
      w.smooth_value w.smooth_predecessor
    have hlocbounds := abs_le.mp hloc
    have hC1L : 0 ≤ (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate e :=
      mul_nonneg (by norm_num) hL
    have hdlo : e - H * logRate e ≤ (canonical.a (index j - 1) : ℝ) := by
      dsimp [H]
      nlinarith only [hlocbounds.1, hyE.le, hC1L]
    have hyspan : (canonical.a (index j) : ℝ) ≤
        e + (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate e :=
      hyv.le.trans hspan
    have hdhi : (canonical.a (index j - 1) : ℝ) ≤ e + H * logRate e := by
      dsimp [H]
      nlinarith only [hlocbounds.2, hyspan]
    have hpred : (canonical.a (index j - 1) : ℝ) =
        (r : ℝ) * (cofactor j : ℝ) := by
      exact_mod_cast w.predecessor_eq
    refine ⟨w.cofactor_prime, ?_, ?_⟩
    · apply (div_le_iff₀ hrreal).mpr
      nlinarith only [hdlo, hpred]
    · have hright : (e - H * logRate e) / (r : ℝ) +
          2 * H * logRate e / (r : ℝ) =
            (e + H * logRate e) / (r : ℝ) := by ring
      rw [hright]
      apply (le_div_iff₀ hrreal).mpr
      nlinarith only [hdhi, hpred]
  have hz : 0 ≤ 2 * H * logRate e / (r : ℝ) := by positivity
  have hcap := hcapacity F ((e - H * logRate e) / (r : ℝ))
    (2 * H * logRate e / (r : ℝ)) hz hmembers
  rw [hcard] at hcap
  have hcount : v - e ≤ 4 * (r : ℝ) * (M : ℝ) *
      (((rungs t r M).card : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (rungs_count (t := t) hr.pos hMpos)
  have hmulpos : 0 ≤ 4 * (r : ℝ) * (M : ℝ) := by positivity
  change v - e ≤ 8 * H * eta * (M : ℝ) * logRate e +
    4 * (r : ℝ) * (M : ℝ) * (C + 1)
  calc
    v - e ≤ 4 * (r : ℝ) * (M : ℝ) * (((rungs t r M).card : ℝ) + 1) := hcount
    _ ≤ 4 * (r : ℝ) * (M : ℝ) *
        (eta * (2 * H * logRate e / (r : ℝ)) + C + 1) :=
      mul_le_mul_of_nonneg_left (by linarith :
        ((rungs t r M).card : ℝ) + 1 ≤
          eta * (2 * H * logRate e / (r : ℝ)) + C + 1) hmulpos
    _ = 8 * H * eta * (M : ℝ) * logRate e +
        4 * (r : ℝ) * (M : ℝ) * (C + 1) := by
      field_simp [ne_of_gt hrreal]
      <;> ring

end EKG.PartA
end

-- G  EKG.PartA
section
namespace EKG.PartA

open Real Filter Asymptotics

theorem canonical_upper_excursion :
    ∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
      max ((nonTickTop canonical u : ℝ) - (frontier canonical u : ℝ)) 0 ≤
        delta * (frontier canonical u : ℝ) / Real.log (frontier canonical u) := by
  obtain ⟨H, hH, X, hwindow⟩ := window_gap_bound
  intro delta hdelta
  obtain ⟨M, hM, hparameters⟩ := eventually_excursion_parameters delta hdelta
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let eta : ℝ := delta / (32 * H * M)
  have heta : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨C, hC, hcapacity⟩ := hwindow eta heta
  let R : ℝ := 8 * M * (C + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hsmall : ∀ᶠ e : ℝ in atTop,
      |Real.log e| ≤ (delta / (4 * R)) * Real.sqrt e := by
    have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
      (by positivity : 0 < delta / (4 * R))
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with e he he0
    simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg e)] using he
  have heventual : ∀ᶠ t : ℕ in atTop,
      max ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) 0 ≤
        delta * logRate (frontier canonical t) := by
    filter_upwards [hparameters, eventually_nonTickTop_log_span canonical,
      hf.eventually (eventually_ge_atTop X),
      hf.eventually (eventually_gt_atTop (3 : ℝ)), hf.eventually hsmall]
      with t hparams hspan hX he3 hlogsmall
    let e : ℝ := frontier canonical t
    let v : ℝ := nonTickTop canonical t
    let B : ℝ := delta / (4 * 793) * Real.sqrt e
    have he : 0 < e := by dsimp [e]; linarith
    have helog : 0 < Real.log e := Real.log_pos (by dsimp [e]; linarith)
    have hL : 0 < logRate e := div_pos he helog
    have hno : ¬ delta * logRate e ≤ v - e := by
      intro hgap
      have p := hparams hgap
      have hlarge : frontier canonical t < nonTickTop canonical t := by
        have := p.gap_large
        omega
      obtain ⟨i, r, hit, hi, hval, hr, hri, hrsq, hrspan⟩ :=
        controlling_prime p.frontier_large p.gap_large
      have hbound := hcapacity t i r M B hX p.frontier_large hlarge
        hi hit hval hr hri hM p.scale_large p.multiplier_lt p.gap_scale
        (p.stride r hrsq hrspan) p.cube (by linarith [hspan]) p.comparable
      have hrsqreal : (r : ℝ)^2 ≤ v := by dsimp [v]; exact_mod_cast hrsq
      have hs : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
      have hs2 : (Real.sqrt e)^2 = e := Real.sq_sqrt he.le
      have hr0 : (0 : ℝ) ≤ r := by positivity
      have hrbound : (r : ℝ) ≤ 2 * Real.sqrt e := by
        have hv := p.comparable
        change v < 2*e at hv
        nlinarith
      have herr : 4 * (r : ℝ) * M * (C+1) ≤ R * Real.sqrt e := by
        have hm := mul_le_mul_of_nonneg_right hrbound
          (show (0 : ℝ) ≤ 4 * M * (C+1) by positivity)
        dsimp [R]
        nlinarith only [hm]
      have hfirst : 8 * H * eta * (M : ℝ) * logRate e =
          delta / 4 * logRate e := by
        dsimp [eta]
        field_simp [ne_of_gt hH, ne_of_gt hMpos]
        <;> ring
      have hlog : Real.log e ≤ delta / (4*R) * Real.sqrt e :=
        (le_abs_self _).trans hlogsmall
      have hlog' : Real.log e * (4*R) ≤ delta * Real.sqrt e := by
        apply (le_div_iff₀ (show 0 < 4*R by positivity)).mp
        simpa only [div_mul_eq_mul_div] using hlog
      have hlogmul := mul_le_mul_of_nonneg_right hlog' hs
      have herror : R * Real.sqrt e ≤ delta / 4 * logRate e := by
        change R * Real.sqrt e ≤ delta / 4 * (e / Real.log e)
        rw [← mul_div_assoc]
        apply (le_div_iff₀ helog).mpr
        have hdsq : delta * (Real.sqrt e)^2 = delta * e := by rw [hs2]
        nlinarith only [hlogmul, hdsq]
      change v-e ≤ 8*H*eta*(M:ℝ)*logRate e + 4*(r:ℝ)*M*(C+1) at hbound
      rw [hfirst] at hbound
      have hpositive : 0 < delta * logRate e := mul_pos hdelta hL
      linarith
    exact max_le (le_of_lt (lt_of_not_ge hno)) (by positivity)
  obtain ⟨u0, hu0⟩ := eventually_atTop.mp heventual
  refine ⟨u0, ?_⟩
  intro u hu
  simpa only [logRate, ← mul_div_assoc] using hu0 u hu

end EKG.PartA
end
