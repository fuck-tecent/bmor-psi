import Conjectures.Oeis.A064413AboveDiagonalDensity.Frontier
import Conjectures.Oeis.A064413AboveDiagonalDensity.AnalyticBounds
import Conjectures.Oeis.A064413AboveDiagonalDensity.LargeValues
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Oeis.A064413AboveDiagonalDensity.IntervalCounts

/-
Port to 4.36.0 from Peter Graham, The second-order asymptotic of the EKG sequence,
v7, https://doi.org/10.5281/zenodo.24382514 . New material under Apache-2.0.
https://www.apache.org/licenses/LICENSE-2.0
Changed module boundaries, dependencies, tactic settings and proofs for this port.
G marks source modules by Peter Graham.
-/

-- G  EKG.PartBRoughness
section
namespace EKG.PartB

open Real Filter

theorem canonical_missing_composite_upper_bound {i u e : ℕ}
    (hi : 8 ≤ i) (hu : 1 < u) (hnp : ¬ u.Prime)
    (hbelow : u < frontier canonical i)
    (hfree : ¬ UsedBefore canonical.a (i + 1) u) (hue : u ≤ e) :
    (frontier canonical i : ℝ) - (u : ℝ) ≤
      2 * (u.minFac : ℝ) * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) := by
  have h15 := HoleCounting.missing_composite_ge_fifteen canonical
    hi hu hnp hbelow hfree
  have hbase := canonical.missing_composite_bound h15 hnp hbelow hfree
  have hpi : Nat.primeCounting (Nat.sqrt u) ≤ Nat.primeCounting (Nat.sqrt e) :=
    Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hue)
  have hcount : 13 * Nat.primeCounting (Nat.sqrt u) + 724 ≤
      13 * Nat.primeCounting (Nat.sqrt e) + 724 := by omega
  have hnat : frontier canonical i - u ≤
      2 * u.minFac * (13 * Nat.primeCounting (Nat.sqrt e) + 724) :=
    hbase.trans (Nat.mul_le_mul_left (2 * u.minFac) hcount)
  have hreal : ((frontier canonical i - u : ℕ) : ℝ) ≤
      ((2 * u.minFac * (13 * Nat.primeCounting (Nat.sqrt e) + 724) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hbelow.le] at hreal
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

theorem canonical_missing_composite_rough {i u e : ℕ} {B : ℝ}
    (hi : 8 ≤ i) (hu : 1 < u) (hnp : ¬ u.Prime)
    (hbelow : u < frontier canonical i)
    (hfree : ¬ UsedBefore canonical.a (i + 1) u) (hue : u ≤ e)
    (hgap : 2 * B * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) <
      (frontier canonical i : ℝ) - (u : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ u → B < (p : ℝ) := by
  have hbound := canonical_missing_composite_upper_bound hi hu hnp hbelow hfree hue
  intro p hp hpd
  have hmin : u.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpd
  have hminreal : (u.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin
  by_contra h
  have hpB : (p : ℝ) ≤ B := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_right (hminreal.trans hpB)
    (show (0 : ℝ) ≤ (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) by positivity)
  nlinarith only [hbound, hgap, hmul]

theorem canonical_missing_composite_geometry {t h e : ℕ}
    (ht : 8 ≤ t) (hh : 1 < h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier canonical t)
    (hfree : ¬ UsedBefore canonical.a (t + 1) h) (hhe : h ≤ e) :
    h.minFac.Prime ∧ h.minFac ∣ h ∧ h.minFac ^ 2 ≤ h ∧
      (frontier canonical t : ℝ) - (h : ℝ) ≤
        2 * (h.minFac : ℝ) * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) := by
  refine ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd h,
    Nat.minFac_sq_le_self (by omega) hnp, ?_⟩
  exact canonical_missing_composite_upper_bound ht hh hnp hbelow hfree hhe

theorem eventually_hole_factor_count_real :
    ∀ᶠ x : ℝ in atTop,
      13 * sqrtPrimeCount x + 724 ≤ 802 * sqrtLogRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate]
    with x hp hr
  linarith

theorem eventually_hole_factor_count :
    ∀ᶠ e : ℕ in atTop,
      ((13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) : ℝ) ≤
        802 * sqrtLogRate (e : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun e : ℕ => (e : ℝ)) atTop atTop).eventually
      eventually_hole_factor_count_real
  filter_upwards [h] with e he
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, primeCounting_sqrt_nat_eq]
    using he

theorem eventually_canonical_hole_factor_count :
    ∀ᶠ t : ℕ in atTop,
      ((13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ) : ℝ) ≤
        802 * sqrtLogRate (frontier canonical t : ℝ) :=
  (frontier_tendsto_atTop canonical).eventually eventually_hole_factor_count

end EKG.PartB
end

-- G  EKG.PartBParameters
section
namespace EKG.PartB

open Real Filter

structure HoleParameters (delta : ℝ) (t h M : ℕ) (B : ℝ) : Prop where
  factor_prime : h.minFac.Prime
  factor_dvd : h.minFac ∣ h
  factor_sq : h.minFac ^ 2 ≤ h
  gap_upper : (frontier canonical t : ℝ) - (h : ℝ) ≤
    1604 * logRate (frontier canonical t)
  scale_large : 3 < B
  multiplier_lt : (M : ℝ) < B
  cube : (frontier canonical t : ℝ) < B ^ 3
  stride : (frontier canonical t : ℝ) ≤ (2 * h.minFac * M : ℕ) * B
  rough_scale : 2 * B *
    (13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ) ≤
      delta / 3 * logRate (frontier canonical t)

theorem eventually_hole_parameters (delta : ℝ) (hdelta : 0 < delta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ t : ℕ in atTop, ∀ h : ℕ,
      2 ≤ h → ¬ h.Prime → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t + 1) h →
      delta * logRate (frontier canonical t) ≤
        (frontier canonical t : ℝ) - (h : ℝ) →
      HoleParameters delta t h M
        (delta / (6 * 802) * Real.sqrt (frontier canonical t)) := by
  let alpha : ℝ := delta / 1604
  let beta : ℝ := delta / (6 * 802)
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have hb : 0 < beta := by dsimp [beta]; positivity
  have hab : 0 < alpha * beta := mul_pos ha hb
  have hb3 : 0 < beta ^ 3 := pow_pos hb 3
  have halpha : 1604 * alpha = delta := by dsimp [alpha]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (alpha * beta))
  let M := N + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hMN : (N : ℝ) ≤ M := by dsimp [M]; push_cast; linarith
  have hN' : 1 < (N : ℝ) * (alpha * beta) := (div_lt_iff₀ hab).mp hN
  have habM : 1 ≤ (alpha * beta) * M := by
    have h := mul_le_mul_of_nonneg_left hMN hab.le
    nlinarith only [h, hN']
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hroot : Tendsto (fun t => Real.sqrt (frontier canonical t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_canonical_hole_factor_count,
    eventually_ge_atTop (8 : ℕ), hf.eventually (eventually_gt_atTop (2 : ℝ)),
    hroot.eventually (eventually_gt_atTop ((M : ℝ) / beta)),
    hroot.eventually (eventually_gt_atTop (3 / beta)),
    hroot.eventually (eventually_gt_atTop (1 / beta ^ 3))]
    with t hcount ht he2 hrootM hroot3 hrootcube
  intro h hh hnp hbelow hfree hgap
  let e : ℝ := frontier canonical t
  let q : ℝ := Real.sqrt e
  let s : ℝ := h.minFac
  let F : ℝ := (13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ)
  let B : ℝ := beta * q
  have he : 0 < e := by dsimp [e]; linarith
  have helog : 0 < Real.log e := Real.log_pos (by dsimp [e]; linarith)
  have hq : 0 < q := Real.sqrt_pos.2 he
  have hq0 : 0 ≤ q := hq.le
  have hsq : q ^ 2 = e := Real.sq_sqrt he.le
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨hsprime, hsdvd, hssq, hbound⟩ :=
    canonical_missing_composite_geometry ht (by omega : 1 < h) hnp hbelow hfree hbelow.le
  have hssqreal : s ^ 2 ≤ (h : ℝ) := by dsimp [s]; exact_mod_cast hssq
  have hhe : (h : ℝ) ≤ e := by dsimp [e]; exact_mod_cast hbelow.le
  have hsroot : s ≤ q := Real.le_sqrt_of_sq_le (hssqreal.trans hhe)
  change e - (h : ℝ) ≤ 2 * s * F at hbound
  change F ≤ 802 * sqrtLogRate e at hcount
  have hmajor : e - (h : ℝ) ≤ 1604 * logRate e := by
    have hsf := mul_le_mul_of_nonneg_right hsroot hF0
    calc
      e - (h : ℝ) ≤ 2 * s * F := hbound
      _ ≤ 2 * q * F := by nlinarith only [hsf]
      _ ≤ 2 * q * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = 1604 * logRate e := by
        rw [← sqrtLogRate_mul_sqrt he.le]
        dsimp [q]
        ring
  have hupper : e - (h : ℝ) ≤ (1604 * s * q) / Real.log e := by
    calc
      e - (h : ℝ) ≤ 2 * s * F := hbound
      _ ≤ 2 * s * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (1604 * s * q) / Real.log e := by dsimp [sqrtLogRate, q]; ring
  have hscaled : delta * e ≤ 1604 * s * q := by
    change delta * (e / Real.log e) ≤ e - (h : ℝ) at hgap
    rw [← mul_div_assoc] at hgap
    have hlo := (div_le_iff₀ helog).mp hgap
    have hhi := (le_div_iff₀ helog).mp hupper
    exact hlo.trans hhi
  have hcancel : (alpha * q) * (1604 * q) ≤ s * (1604 * q) := by
    calc
      (alpha * q) * (1604 * q) = delta * e := by rw [← halpha, ← hsq]; ring
      _ ≤ s * (1604 * q) := by nlinarith only [hscaled]
  have hslower : alpha * q ≤ s :=
    (mul_le_mul_iff_left₀ (show (0 : ℝ) < 1604 * q by positivity)).mp hcancel
  have hthree : 3 < B := by
    have h := (div_lt_iff₀ hb).mp hroot3
    dsimp [B, q, e]
    nlinarith only [h]
  have hMlt : (M : ℝ) < B := by
    have h := (div_lt_iff₀ hb).mp hrootM
    dsimp [B, q, e]
    nlinarith only [h]
  have hcube : e < B ^ 3 := by
    have hrootcube' : 1 < beta ^ 3 * q := by
      have h := (div_lt_iff₀ hb3).mp hrootcube
      dsimp [q, e]
      nlinarith only [h]
    have hmul := mul_lt_mul_of_pos_right hrootcube' he
    have hid : (beta ^ 3 * q) * e = B ^ 3 := by
      dsimp [B]
      rw [← hsq]
      ring
    simpa only [one_mul, hid] using hmul
  have hstride : e ≤ (2 * s * M) * B := by
    have hm := mul_le_mul_of_nonneg_right habM he.le
    have hsmul := mul_le_mul_of_nonneg_right hslower
      (show (0 : ℝ) ≤ 2 * (M : ℝ) * B by positivity)
    calc
      e ≤ (2 * ((alpha * beta) * M)) * e := by nlinarith only [hm, he]
      _ = (alpha * q) * (2 * (M : ℝ) * B) := by
        dsimp [B]
        rw [← hsq]
        ring
      _ ≤ s * (2 * (M : ℝ) * B) := hsmul
      _ = (2 * s * M) * B := by ring
  have hrough : 2 * B * F ≤ delta / 3 * logRate e := by
    calc
      2 * B * F ≤ 2 * B * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = delta / 3 * logRate e := by
        rw [← sqrtLogRate_mul_sqrt he.le]
        dsimp [B, beta, q]
        ring
  refine ⟨hsprime, hsdvd, hssq, hmajor, hthree, hMlt, hcube, ?_, hrough⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hstride

end EKG.PartB
end

-- G  EKG.PartBFinite
section
namespace EKG.PartB

noncomputable def rungs (t h s M : ℕ) : Finset ℕ :=
  progressionIndices ((h + frontier canonical t)/2) (frontier canonical t) (2*s*M)

noncomputable def successorRungs (t h s M : ℕ) : Finset ℕ := by
  classical
  exact (rungs t h s M).filter (fun j => 2*s*M*j ≠ canonical.a t)

noncomputable def discardedRungs (t h s M : ℕ) : Finset ℕ := by
  classical
  exact (rungs t h s M).filter (fun j => 2*s*M*j = canonical.a t)

theorem rungs_card_exact (t h s M : ℕ) :
    (rungs t h s M).card =
      ((frontier canonical t-1)/(2*s*M)+1) -
        (((h+frontier canonical t)/2)/(2*s*M)+1) := by
  simp only [rungs, progressionIndices, Nat.card_Ico]

theorem rungs_card_split (t h s M : ℕ) :
    (successorRungs t h s M).card + (discardedRungs t h s M).card =
      (rungs t h s M).card := by
  classical
  simpa only [successorRungs, discardedRungs, not_not] using
    (Finset.card_filter_add_card_filter_not (s := rungs t h s M)
      (fun j => 2*s*M*j ≠ canonical.a t))

theorem discarded_card_le_one {t h s M : ℕ} (hs : 0 < s) (hM : 0 < M) :
    (discardedRungs t h s M).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro j hj k hk
  have hjval := (Finset.mem_filter.mp hj).2
  have hkval := (Finset.mem_filter.mp hk).2
  have hd : 0 < 2*s*M := by positivity
  exact Nat.eq_of_mul_eq_mul_left hd (hjval.trans hkval.symm)

theorem successor_rungs_count {t h s M : ℕ} (hs : 0 < s) (hM : 0 < M) :
    (frontier canonical t : ℝ) - (h : ℝ) ≤
      4 * (s : ℝ) * M * ((successorRungs t h s M).card + 2 : ℕ) := by
  have hd : 0 < 2*s*M := by positivity
  have hc := progression_span_le (e := (h+frontier canonical t)/2)
    (v := frontier canonical t) hd (le_refl (rungs t h s M).card)
  have hmid : 2*((h+frontier canonical t)/2) ≤ h+frontier canonical t := by omega
  have hreal : (frontier canonical t : ℝ) ≤
      (((h+frontier canonical t)/2 : ℕ) : ℝ) +
        (2 : ℝ)*s*M*((rungs t h s M).card+1 : ℕ) := by exact_mod_cast hc
  have hmidreal : 2*(((h+frontier canonical t)/2 : ℕ) : ℝ) ≤
      (h : ℝ)+frontier canonical t := by exact_mod_cast hmid
  have hcard : (rungs t h s M).card ≤ (successorRungs t h s M).card+1 := by
    have := rungs_card_split t h s M
    have := discarded_card_le_one (t:=t) (h:=h) hs hM
    omega
  have hcardreal : ((rungs t h s M).card+1 : ℕ) ≤
      ((successorRungs t h s M).card+2 : ℕ) := by omega
  have hcast : (((rungs t h s M).card+1 : ℕ) : ℝ) ≤
      (((successorRungs t h s M).card+2 : ℕ) : ℝ) := by exact_mod_cast hcardreal
  have hm := mul_le_mul_of_nonneg_left hcast (show (0:ℝ) ≤ 4*s*M by positivity)
  linarith

structure SuccessorWitness (t h s M j i : ℕ) : Prop where
  index_ge : 2 ≤ i
  index_lt : i < t
  value_eq : canonical.a i = 2*s*M*j
  successor_lt : canonical.a (i+1) < h

theorem many_successors {t h s M : ℕ}
    (hh : 2 ≤ h) (hbelow : h < frontier canonical t)
    (hfree : ¬ UsedBefore canonical.a (t+1) h)
    (hs : s.Prime) (hsh : s ∣ h) (hM : 2 ≤ M) :
    ∃ index : ℕ → ℕ,
      (∀ j ∈ successorRungs t h s M, SuccessorWitness t h s M j (index j)) ∧
      Set.InjOn (fun j => canonical.a (index j+1))
        (successorRungs t h s M : Set ℕ) := by
  classical
  have hd : 0 < 2*s*M := by have := hs.pos; positivity
  have hex : ∀ j : ℕ, ∃ i : ℕ, j ∈ successorRungs t h s M →
      SuccessorWitness t h s M j i := by
    intro j
    by_cases hj : j ∈ successorRungs t h s M
    · obtain ⟨hjr,hjlast⟩ := Finset.mem_filter.mp hj
      obtain ⟨hylo,hyhi⟩ := progressionIndices_bounds hd hjr
      have hyh : h < 2*s*M*j := by omega
      have hypos : 0 < 2*s*M*j := by omega
      have heven : 2 ∣ 2*s*M*j :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
      obtain ⟨i,hi,hval⟩ := smaller_even_used canonical hypos heven hyhi
      have hit : i < t := by
        have hil : i ≤ t := by omega
        have hne : i ≠ t := by intro heq; subst i; exact hjlast hval.symm
        omega
      have hi2 : 2 ≤ i := by
        by_contra hn
        have hc : i=0 ∨ i=1 := by omega
        rcases hc with hc | hc
        · rw [hc,canonical.seed_zero] at hval
          omega
        · rw [hc,canonical.seed_one] at hval
          omega
      have hsi : s ∣ canonical.a i := by
        rw [hval]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left s 2) M) j
      exact ⟨i,fun _ => ⟨hi2,hit,hval,
        MissingComposites.successor_lt_missing canonical hit (by omega) hfree hs hsi hsh⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  let index : ℕ → ℕ := fun j => Classical.choose (hex j)
  have hw : ∀ j ∈ successorRungs t h s M, SuccessorWitness t h s M j (index j) :=
    fun j => Classical.choose_spec (hex j)
  refine ⟨index,hw,?_⟩
  intro j hj k hk heq
  have hij : index j = index k := by
    have := canonical.injective heq
    omega
  have hval : (2*s*M)*j = (2*s*M)*k := by
    rw [← (hw j hj).value_eq, ← (hw k hk).value_eq,hij]
  exact Nat.eq_of_mul_eq_mul_left hd hval

theorem successor_ordinary {s M j i : ℕ}
    (hi : 2 ≤ i) (hs : s.Prime) (hM : 2 ≤ M) (hj : 0 < j)
    (hy : canonical.a i = 2*s*M*j)
    (hbelow : canonical.a (i+1) < frontier canonical i) :
    ¬ (canonical.a (i+1)).Prime ∧
      ¬ spanTickValue (canonical.a (i+1)) ∧
      smoothValue (canonical.a (i+1)) = canonical.a (i+1) := by
  have hfree : ¬ UsedBefore canonical.a (i+1) (canonical.a (i+1)) := term_unused canonical (i+1)
  have hodd : ¬ 2 ∣ canonical.a (i+1) := by
    intro heven
    exact hfree (smaller_even_used canonical (canonical.positive _) heven hbelow)
  have heven : 2 ∣ canonical.a i := by
    rw [hy]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
  have hcomp : ¬ (canonical.a (i+1)).Prime := by
    intro hp
    have hp2 : canonical.a (i+1) ≠ 2 := by intro heq; apply hodd; rw [heq]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have htwice : canonical.a i = 2*canonical.a (i+1) := by simpa using hb.2.1
    have heq : canonical.a (i+1) = s*(M*j) := by nlinarith [hy]
    have hMj : 2 ≤ M*j := by nlinarith
    have hsdiv : s ∣ canonical.a (i+1) := by rw [heq]; exact Nat.dvd_mul_right s _
    have hslt : s < canonical.a (i+1) := by rw [heq]; nlinarith [hs.pos]
    exact (Nat.not_prime_of_dvd_of_lt hsdiv hs.two_le hslt) hp
  have hnottick : ¬ spanTickValue (canonical.a (i+1)) := by
    rintro ⟨p,hp,hp2,hval⟩
    obtain ⟨n,hn,hindex,hprev⟩ := odd_prime_tick_unique canonical hp hp2 hval
    have heq : canonical.a i = p := by simpa using hprev
    exact primeStructure_odd_not_two_dvd hp hp2 (by rwa [←heq])
  exact ⟨hcomp,hnottick,smoothValue_of_ordinary hcomp hnottick
    (by intro heq; apply hodd; rw [heq]; norm_num)⟩

end EKG.PartB
end

-- G  EKG.PartBLocalization
section
namespace EKG.PartB

open Real Filter

theorem occurrence_late (N : ℕ) :
    ∃ X : ℝ, ∀ e : ℝ, X ≤ e → ∀ i : ℕ,
      e / 2 < (canonical.a i : ℝ) → N ≤ i := by
  classical
  let F : ℕ := (Finset.range N).sup canonical.a
  refine ⟨2 * (F : ℝ), ?_⟩
  intro e he i hy
  by_contra h
  have hi : i < N := by omega
  have hbound : canonical.a i ≤ F :=
    Finset.le_sup (Finset.mem_range.mpr hi)
  have hboundreal : (canonical.a i : ℝ) ≤ (F : ℝ) := by
    exact_mod_cast hbound
  linarith

theorem logRate_mono_of_one_le_log {f e : ℝ}
    (hf : 0 < f) (hlogf : 1 ≤ Real.log f) (hfe : f ≤ e) :
    logRate f ≤ logRate e := by
  have he : 0 < e := hf.trans_le hfe
  have hlogfpos : 0 < Real.log f := by linarith
  have hloge : 0 < Real.log e :=
    hlogfpos.trans_le (Real.log_le_log hf hfe)
  have hexpf : Real.exp 1 ≤ f := (Real.le_log_iff_exp_le hf).mp hlogf
  have hratio := Real.log_div_self_antitoneOn hexpf (hexpf.trans hfe) hfe
  have hcross := (div_le_div_iff₀ he hf).mp hratio
  unfold logRate
  apply (div_le_div_iff₀ hlogfpos hloge).mpr
  nlinarith only [hcross]

theorem successor_localization :
    ∃ H : ℝ, 0 < H ∧ ∀ N : ℕ, ∃ X : ℝ,
      ∀ e : ℝ, X ≤ e → ∀ i : ℕ,
        e / 2 < (canonical.a i : ℝ) → (canonical.a i : ℝ) ≤ e →
        smoothValue (canonical.a i) = canonical.a i →
        smoothValue (canonical.a (i + 1)) = canonical.a (i + 1) →
        N ≤ i ∧
          |(canonical.a (i + 1) : ℝ) - (canonical.a i : ℝ)| ≤
            H * logRate e := by
  classical
  obtain ⟨C, hC, N₀, hN₀⟩ := smoothed_rate canonical
  have htime : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (max (2 * C) (2 * Real.log 2))))
  refine ⟨32 * C + 1, by positivity, ?_⟩
  intro N
  obtain ⟨Xocc, hocc⟩ := occurrence_late (N + N₀ + Nlog + 2)
  refine ⟨max 6 (max Xocc (Real.exp (2 * Real.log 4))), ?_⟩
  intro e he i hy hyupper hysmooth husmooth
  have he6 : 6 ≤ e := (le_max_left _ _).trans he
  have heinner : max Xocc (Real.exp (2 * Real.log 4)) ≤ e :=
    (le_max_right _ _).trans he
  have heocc : Xocc ≤ e := (le_max_left _ _).trans heinner
  have heexp : Real.exp (2 * Real.log 4) ≤ e :=
    (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have heone : 1 < e := by linarith
  have hi : N + N₀ + Nlog + 2 ≤ i := hocc e heocc i hy
  have hiN : N ≤ i := by omega
  have hibase : N₀ ≤ i := by omega
  have hinextbase : N₀ ≤ i + 1 := by omega
  have hilog : Nlog ≤ i := by omega
  let T : ℝ := ((i + 1 : ℕ) : ℝ)
  let U : ℝ := ((i + 1 + 1 : ℕ) : ℝ)
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTone : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast (show 1 ≤ i + 1 by omega)
  have hUT : U = T + 1 := by simp [T, U]
  have hlogTbound : max (2 * C) (2 * Real.log 2) ≤ Real.log T := hNlog i hilog
  have hlogTlarge : 2 * C ≤ Real.log T :=
    (le_max_left _ _).trans hlogTbound
  have hlogTtwo : 2 * Real.log 2 ≤ Real.log T :=
    (le_max_right _ _).trans hlogTbound
  have hlogTpos : 0 < Real.log T := by linarith
  have hcurrent := hN₀ i hibase
  rw [hysmooth] at hcurrent
  change |(canonical.a i : ℝ) - T| ≤ C * logRate T at hcurrent
  have hhalf : C * logRate T ≤ T / 2 := by
    unfold logRate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlogTpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogTlarge hTpos.le
    nlinarith only [hmul]
  have hcurrenthalf := abs_le.mp (hcurrent.trans hhalf)
  have hTlower : e / 4 ≤ T := by linarith [hcurrenthalf.2]
  have hTupper : T ≤ 2 * e := by linarith [hcurrenthalf.1]
  have hlogE : 2 * Real.log 4 ≤ Real.log e := by
    have h := Real.log_le_log (Real.exp_pos (2 * Real.log 4)) heexp
    rwa [Real.log_exp] at h
  have hL : 0 ≤ logRate e := logRate_nonneg heone
  have hrateTfour : logRate T ≤ 4 * logRate e :=
    logRate_le_of_quarter_comparable hepos hTlower hTupper hlogE
  have hrateT : logRate T ≤ 16 * logRate e := by linarith
  have hrateUT : logRate U ≤ 4 * logRate T :=
    logRate_le_of_comparable hTpos (by linarith) (by linarith) hlogTtwo
  have hrateU : logRate U ≤ 16 * logRate e := by linarith
  have hrateone : 1 ≤ logRate e := by
    unfold logRate
    apply (le_div_iff₀ (Real.log_pos heone)).mpr
    have h := Real.log_le_sub_one_of_pos hepos
    linarith
  have hnext := hN₀ (i + 1) hinextbase
  rw [husmooth] at hnext
  change |(canonical.a (i + 1) : ℝ) - U| ≤ C * logRate U at hnext
  have hcurrentbound : |(canonical.a i : ℝ) - T| ≤ C * (16 * logRate e) :=
    hcurrent.trans (mul_le_mul_of_nonneg_left hrateT hC.le)
  have hnextbound : |(canonical.a (i + 1) : ℝ) - U| ≤ C * (16 * logRate e) :=
    hnext.trans (mul_le_mul_of_nonneg_left hrateU hC.le)
  have hunit : |U - T| = 1 := by
    have h : U - T = 1 := by linarith
    rw [h]
    norm_num
  have htriangle := abs_sub_le (canonical.a (i + 1) : ℝ) U (canonical.a i : ℝ)
  have htriangle' := abs_sub_le U T (canonical.a i : ℝ)
  rw [hunit, abs_sub_comm T (canonical.a i : ℝ)] at htriangle'
  refine ⟨hiN, ?_⟩
  nlinarith only [htriangle, htriangle', hcurrentbound, hnextbound, hrateone]

end EKG.PartB
end

-- G  EKG.PartBInjection
section
namespace EKG.PartB

open Real Filter

structure PrimeSuccessorWitness (t h s M : ℕ) (H : ℝ) (j i q : ℕ) : Prop
    extends SuccessorWitness t h s M j i where
  cofactor_prime : q.Prime
  successor_eq : canonical.a (i+1) = s*q
  window_lower : (frontier canonical t : ℝ) - H*logRate (frontier canonical t) <
    (canonical.a (i+1) : ℝ)

theorem many_prime_successors :
    ∃ H : ℝ, 0 < H ∧ ∀ delta : ℝ, 0 < delta → ∃ X : ℝ,
      ∀ t h s M : ℕ, ∀ B : ℝ,
      X ≤ (frontier canonical t : ℝ) →
      2 ≤ h → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      s.Prime → s ∣ h → 2 ≤ M → 3 < B → (M : ℝ) < B →
      delta*logRate (frontier canonical t) ≤ (frontier canonical t : ℝ)-(h : ℝ) →
      (frontier canonical t : ℝ)-(h : ℝ) ≤ 1604*logRate (frontier canonical t) →
      2*B*(13*Nat.primeCounting (Nat.sqrt (frontier canonical t))+724 : ℕ) ≤
        delta/3*logRate (frontier canonical t) →
      (frontier canonical t : ℝ) ≤ (2*s*M : ℕ)*B →
      (frontier canonical t : ℝ) < B^3 →
      ∃ index cofactor : ℕ → ℕ,
        (∀ j ∈ successorRungs t h s M,
          PrimeSuccessorWitness t h s M H j (index j) (cofactor j)) ∧
        Set.InjOn cofactor (successorRungs t h s M : Set ℕ) := by
  obtain ⟨H₀,hH₀,hlocal⟩ := successor_localization
  refine ⟨H₀+802,by linarith,?_⟩
  intro delta hdelta
  obtain ⟨NA,hA⟩ := PartA.canonical_upper_excursion (delta/6) (by positivity)
  have hf : Tendsto (fun i => (frontier canonical i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  obtain ⟨Nlog,hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp hf).eventually (eventually_ge_atTop (1:ℝ)))
  let N := NA+Nlog+8
  obtain ⟨Xlate,hlate⟩ := occurrence_late N
  obtain ⟨Xloc,hloc⟩ := hlocal N
  refine ⟨max 32 (max Xlate Xloc),?_⟩
  intro t h s M B hX hh hbelow hfree hs hsh hM hB hMB hgap hupper hscale hstride hcube
  classical
  let e : ℝ := frontier canonical t
  have he32 : 32 ≤ e := (le_max_left _ _).trans hX
  have heinner : max Xlate Xloc ≤ e := (le_max_right _ _).trans hX
  have heXlate : Xlate ≤ e := (le_max_left _ _).trans heinner
  have heXloc : Xloc ≤ e := (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have hLpos : 0 < logRate e := div_pos hepos (Real.log_pos (by linarith))
  have hd : 0 < 2*s*M := by have := hs.pos; positivity
  obtain ⟨index,hindex,hsuccinj⟩ := many_successors hh hbelow hfree hs hsh hM
  let cofactor : ℕ → ℕ := fun j => canonical.a (index j+1)/s
  have hw : ∀ j ∈ successorRungs t h s M,
      PrimeSuccessorWitness t h s M (H₀+802) j (index j) (cofactor j) := by
    intro j hj
    let n := index j
    let u := canonical.a (n+1)
    have w : SuccessorWitness t h s M j n := hindex j hj
    have hjr := (Finset.mem_filter.mp hj).1
    obtain ⟨hylo,hyhi⟩ := progressionIndices_bounds hd hjr
    have hymid : h+frontier canonical t < 2*(2*s*M*j) := by omega
    have hymidreal : (h : ℝ)+e < 2*(canonical.a n : ℝ) := by
      rw [w.value_eq]
      dsimp [e]
      exact_mod_cast hymid
    have hyhalf : e/2 < (canonical.a n : ℝ) := by
      have hhreal : (0:ℝ) ≤ h := by positivity
      linarith
    have hyupper : (canonical.a n : ℝ) ≤ e := by
      rw [w.value_eq]
      dsimp [e]
      exact_mod_cast hyhi.le
    have hnN : N ≤ n := hlate e heXlate n hyhalf
    have hn8 : 8 ≤ n := by dsimp [N] at hnN; omega
    have hjpos : 0 < j := by
      by_contra hn
      have hz : j=0 := by omega
      rw [hz,Nat.mul_zero] at hylo
      omega
    have heven : 2 ∣ canonical.a n := by
      rw [w.value_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
    have hybig : 6 < canonical.a n := by
      have hyreal : (6:ℝ) < canonical.a n := by linarith
      exact_mod_cast hyreal
    have hycomp : ¬ (canonical.a n).Prime :=
      Nat.not_prime_of_dvd_of_lt heven (by decide) (by omega)
    have hysmooth : smoothValue (canonical.a n)=canonical.a n :=
      smoothValue_of_ordinary hycomp (even_not_tick heven) (by omega)

    have hnA : NA ≤ n := by dsimp [N] at hnN; omega
    have hnlog : Nlog ≤ n := by dsimp [N] at hnN; omega
    have hlogf : 1 ≤ Real.log (frontier canonical n : ℝ) := hNlog n hnlog
    have hfpos : (0:ℝ) < frontier canonical n := by
      exact_mod_cast (frontier_spec canonical n).1
    have hfmono : (frontier canonical n : ℝ) ≤ e := by
      dsimp [e]
      exact_mod_cast (frontier_monotone canonical w.index_lt.le)
    have hrate := logRate_mono_of_one_le_log hfpos hlogf hfmono
    have ha : max ((nonTickTop canonical n : ℝ)-(frontier canonical n : ℝ)) 0 ≤
        (delta/6)*logRate (frontier canonical n) := by
      simpa only [logRate,←mul_div_assoc] using hA n hnA
    have hyTop : (canonical.a n : ℝ) ≤ nonTickTop canonical n := by
      exact_mod_cast (nonTick_le_top canonical (le_refl n) (even_not_tick heven))
    have hfdown : (canonical.a n : ℝ)-(frontier canonical n : ℝ) ≤
        (delta/6)*logRate e := by
      have hmul := mul_le_mul_of_nonneg_left hrate (show (0:ℝ) ≤ delta/6 by positivity)
      have hmax := le_max_left ((nonTickTop canonical n : ℝ)-(frontier canonical n : ℝ)) 0
      linarith
    have hult : (u : ℝ) < (h : ℝ) := by exact_mod_cast w.successor_lt
    have hpost : delta/3*logRate e < (frontier canonical n : ℝ)-(u : ℝ) := by
      nlinarith only [hfdown,hymidreal,hult,hgap]
    have hubelow : u < frontier canonical n := by
      have : (u : ℝ) < (frontier canonical n : ℝ) := by
        have : 0 < delta/3*logRate e := by positivity
        linarith
      exact_mod_cast this
    obtain ⟨hucomp,hunottick,husmooth⟩ :=
      successor_ordinary w.index_ge hs hM hjpos w.value_eq hubelow
    have hufree : ¬ UsedBefore canonical.a (n+1) u := term_unused canonical (n+1)
    have huone : 1 < u := by
      have hup := canonical.positive (n+1)
      have hune : u ≠ 1 := by
        intro heq
        have := canonical.injective (heq.trans canonical.seed_zero.symm)
        omega
      omega

    have hu15 := HoleCounting.missing_composite_ge_fifteen canonical
      hn8 huone hucomp hubelow hufree
    have hue : u ≤ frontier canonical t := (lt_trans w.successor_lt hbelow).le
    have hrough : ∀ p : ℕ, p.Prime → p ∣ u → B < (p : ℝ) := by
      apply canonical_missing_composite_rough hn8 huone hucomp hubelow hufree hue
      exact hscale.trans_lt hpost
    have hshared : SharedPrime u (2*s*M*j) := by
      obtain ⟨p,hp,hpy,hpu⟩ := canonical.eligible (n+1) (by omega)
      refine ⟨p,hp,hpu,?_⟩
      simpa only [Nat.add_sub_cancel,w.value_eq] using hpy
    have hjreal : (2*s*M : ℕ)*(j : ℝ) < e := by
      dsimp [e]
      exact_mod_cast hyhi
    have hdreal : (0:ℝ) < (2*s*M : ℕ) := by exact_mod_cast hd
    have hjB : (j : ℝ) < B := by nlinarith
    have hsd : s ∣ u := partA_factor_forcing hs hshared hrough hB hM hjpos hMB hjB
    have hprime : (cofactor j).Prime := by
      apply partA_prime_cofactor (canonical.positive (n+1)) hucomp hs hsd hrough
        (by linarith : 0<B)
      have huereal : (u : ℝ) < e := by
        dsimp [e,u]
        exact_mod_cast (lt_of_lt_of_le w.successor_lt hbelow.le)
      exact huereal.trans hcube
    have heq : u=s*cofactor j := (Nat.mul_div_cancel' hsd).symm
    have hlocbound := (hloc e heXloc n hyhalf hyupper hysmooth husmooth).2
    have hlocal_lower := (abs_le.mp hlocbound).1
    have hwindow : e-(H₀+802)*logRate e < (u : ℝ) := by
      nlinarith only [hlocal_lower,hymidreal,hupper]
    exact ⟨w,hprime,heq,hwindow⟩
  refine ⟨index,cofactor,hw,?_⟩
  intro j hj k hk heq
  have wj := hw j hj
  have wk := hw k hk
  apply hsuccinj hj hk
  change canonical.a (index j+1)=canonical.a (index k+1)
  rw [wj.successor_eq,wk.successor_eq,heq]

end EKG.PartB
end

-- G  EKG.PartBWindow
section
namespace EKG.PartB

theorem window_gap_bound :
    ∃ H : ℝ, 0 < H ∧ ∀ delta : ℝ, 0 < delta → ∃ X : ℝ,
      ∀ eta : ℝ, 0 < eta → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t h s M : ℕ, ∀ B : ℝ,
      X ≤ (frontier canonical t : ℝ) →
      2 ≤ h → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      s.Prime → s ∣ h → 2 ≤ M → 3 < B → (M : ℝ) < B →
      delta*logRate (frontier canonical t) ≤ (frontier canonical t : ℝ)-(h : ℝ) →
      (frontier canonical t : ℝ)-(h : ℝ) ≤ 1604*logRate (frontier canonical t) →
      2*B*(13*Nat.primeCounting (Nat.sqrt (frontier canonical t))+724 : ℕ) ≤
        delta/3*logRate (frontier canonical t) →
      (frontier canonical t : ℝ) ≤ (2*s*M : ℕ)*B →
      (frontier canonical t : ℝ) < B^3 →
      (frontier canonical t : ℝ)-(h : ℝ) ≤
        4*H*eta*(M : ℝ)*logRate (frontier canonical t) +
          4*(s : ℝ)*M*(C+2) := by
  classical
  obtain ⟨H,hH,hinjection⟩ := many_prime_successors
  refine ⟨H,hH,?_⟩
  intro delta hdelta
  obtain ⟨X,hinj⟩ := hinjection delta hdelta
  refine ⟨max 3 X,?_⟩
  intro eta heta
  obtain ⟨C,hC,hcapacity⟩ := PartA.prime_capacity_real_windows eta heta
  refine ⟨C,hC,?_⟩
  intro t h s M B hX hh hbelow hfree hs hsh hM hB hMB hgap hupper hscale hstride hcube
  let e : ℝ := frontier canonical t
  have he3 : 3 ≤ e := (le_max_left _ _).trans hX
  have heX : X ≤ e := (le_max_right _ _).trans hX
  have hL : 0 ≤ logRate e := logRate_nonneg (by linarith)
  have hsreal : (0:ℝ) < s := by exact_mod_cast hs.pos
  obtain ⟨index,cofactor,hw,hcofactor⟩ :=
    hinj t h s M B heX hh hbelow hfree hs hsh hM hB hMB
      hgap hupper hscale hstride hcube
  let F := (successorRungs t h s M).image cofactor
  have hcard : F.card=(successorRungs t h s M).card :=
    Finset.card_image_of_injOn hcofactor
  have hmembers : ∀ q ∈ F, q.Prime ∧
      (e-H*logRate e)/(s : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (e-H*logRate e)/(s : ℝ)+H*logRate e/(s : ℝ) := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have w := hw j hj
    have heq : (canonical.a (index j+1) : ℝ)=(s : ℝ)*(cofactor j : ℝ) := by
      exact_mod_cast w.successor_eq
    refine ⟨w.cofactor_prime,?_,?_⟩
    · apply (div_le_iff₀ hsreal).mpr
      nlinarith only [w.window_lower,heq]
    · have hu : (canonical.a (index j+1) : ℝ) ≤ e := by
        dsimp [e]
        exact_mod_cast (le_trans w.successor_lt.le hbelow.le)
      have hupperq : (cofactor j : ℝ) ≤ e/(s : ℝ) := by
        apply (le_div_iff₀ hsreal).mpr
        nlinarith only [hu,heq]
      have hid : (e-H*logRate e)/(s : ℝ)+H*logRate e/(s : ℝ)=e/(s : ℝ) := by ring
      rwa [hid]
  have hcap := hcapacity F ((e-H*logRate e)/(s : ℝ))
    (H*logRate e/(s : ℝ)) (by positivity) hmembers
  rw [hcard] at hcap
  have hcount : e-(h : ℝ) ≤ 4*(s : ℝ)*(M : ℝ)*
      (((successorRungs t h s M).card : ℝ)+2) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      (successor_rungs_count (t:=t) (h:=h) hs.pos (by omega : 0<M))
  have hmulpos : (0:ℝ) ≤ 4*(s : ℝ)*M := by positivity
  calc
    e-(h : ℝ) ≤ 4*(s : ℝ)*(M : ℝ)*
        (((successorRungs t h s M).card : ℝ)+2) := hcount
    _ ≤ 4*(s : ℝ)*(M : ℝ)*(eta*(H*logRate e/(s : ℝ))+C+2) :=
      mul_le_mul_of_nonneg_left (by linarith) hmulpos
    _ = 4*H*eta*(M : ℝ)*logRate e+4*(s : ℝ)*M*(C+2) := by
      field_simp [ne_of_gt hsreal]
      <;> ring

end EKG.PartB
end

-- G  EKG.PartB
section
namespace EKG.PartB

open Real Filter Asymptotics

theorem canonical_missing_composite :
    ∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
      ∀ h : ℕ, 2 ≤ h → ¬ h.Prime → h < frontier canonical u →
        ¬ UsedBefore canonical.a (u+1) h →
        (frontier canonical u : ℝ)-(h : ℝ) <
          delta*(frontier canonical u : ℝ)/Real.log (frontier canonical u) := by
  obtain ⟨H,hH,hwindow⟩ := window_gap_bound
  intro delta hdelta
  obtain ⟨M,hM,hparameters⟩ := eventually_hole_parameters delta hdelta
  obtain ⟨X,hwin⟩ := hwindow delta hdelta
  have hMpos : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  let eta : ℝ := delta/(16*H*M)
  have heta : 0<eta := by dsimp [eta]; positivity
  obtain ⟨C,hC,hcapacity⟩ := hwin eta heta
  let R : ℝ := 4*M*(C+2)
  have hR : 0<R := by dsimp [R]; positivity
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hsmall : ∀ᶠ e : ℝ in atTop,
      |Real.log e| ≤ (delta/(4*R))*Real.sqrt e := by
    have h := (isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).bound
      (by positivity : 0<delta/(4*R))
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with e he he0
    simpa only [Real.norm_eq_abs,←Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg e)] using he
  have heventual : ∀ᶠ t : ℕ in atTop, ∀ h : ℕ,
      2 ≤ h → ¬ h.Prime → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      (frontier canonical t : ℝ)-(h : ℝ) < delta*logRate (frontier canonical t) := by
    filter_upwards [hparameters,hf.eventually (eventually_ge_atTop X),
      hf.eventually (eventually_gt_atTop (3:ℝ)),hf.eventually hsmall]
      with t hparams hX he3 hlogsmall
    intro h hh hnp hbelow hfree
    let e : ℝ := frontier canonical t
    let B : ℝ := delta/(6*802)*Real.sqrt e
    have he : 0<e := by dsimp [e]; linarith
    have helog : 0<Real.log e := Real.log_pos (by dsimp [e]; linarith)
    have hL : 0<logRate e := div_pos he helog
    by_contra hno
    have hgap : delta*logRate e ≤ e-(h : ℝ) := le_of_not_gt hno
    have p := hparams h hh hnp hbelow hfree hgap
    have hbound := hcapacity t h h.minFac M B hX hh hbelow hfree
      p.factor_prime p.factor_dvd hM p.scale_large p.multiplier_lt hgap
      p.gap_upper p.rough_scale p.stride p.cube
    have hssq : (h.minFac : ℝ)^2 ≤ (h : ℝ) := by exact_mod_cast p.factor_sq
    have hhe : (h : ℝ) ≤ e := by dsimp [e]; exact_mod_cast hbelow.le
    have hs0 : (0:ℝ) ≤ h.minFac := by positivity
    have hroot0 : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
    have hroot2 : (Real.sqrt e)^2=e := Real.sq_sqrt he.le
    have hsbound : (h.minFac : ℝ) ≤ Real.sqrt e := by nlinarith
    have herr : 4*(h.minFac : ℝ)*M*(C+2) ≤ R*Real.sqrt e := by
      have hm := mul_le_mul_of_nonneg_right hsbound
        (show (0:ℝ) ≤ 4*M*(C+2) by positivity)
      dsimp [R]
      nlinarith only [hm]
    have hfirst : 4*H*eta*(M : ℝ)*logRate e=delta/4*logRate e := by
      dsimp [eta]
      field_simp [ne_of_gt hH,ne_of_gt hMpos]
      <;> ring
    have hlog : Real.log e ≤ delta/(4*R)*Real.sqrt e :=
      (le_abs_self _).trans hlogsmall
    have hlog' : Real.log e*(4*R) ≤ delta*Real.sqrt e := by
      apply (le_div_iff₀ (show 0<4*R by positivity)).mp
      simpa only [div_mul_eq_mul_div] using hlog
    have hlogmul := mul_le_mul_of_nonneg_right hlog' hroot0
    have herror : R*Real.sqrt e ≤ delta/4*logRate e := by
      change R*Real.sqrt e ≤ delta/4*(e/Real.log e)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ helog).mpr
      have hdsq : delta*(Real.sqrt e)^2=delta*e := by rw [hroot2]
      nlinarith only [hlogmul,hdsq]
    change e-(h : ℝ) ≤ 4*H*eta*(M : ℝ)*logRate e+
      4*(h.minFac : ℝ)*M*(C+2) at hbound
    rw [hfirst] at hbound
    have hpositive : 0<delta*logRate e := mul_pos hdelta hL
    linarith
  obtain ⟨u0,hu0⟩ := eventually_atTop.mp heventual
  refine ⟨u0,?_⟩
  intro u hu h hh hnp hbelow hfree
  simpa only [logRate,←mul_div_assoc] using hu0 u hu h hh hnp hbelow hfree

end EKG.PartB
end

-- G  EKG.EndpointStructure
section
namespace EKG.CanonicalEndpoint

theorem smoothValue_eq_archive {m : ℕ} (hm2 : m ≠ 2) (hm6 : m ≠ 6) :
    smoothValue m = EKG.smoothValue m := by
  by_cases hp : m.Prime
  · simp [smoothValue, EKG.smoothValue, hp, hm2]
  · by_cases ht : (m / 3).Prime ∧ m = 3 * (m / 3)
    · have ht2 : m / 3 ≠ 2 := by
        intro he
        apply hm6
        omega
      have hnew : (m / 3).Prime ∧ m / 3 ≠ 2 ∧ m = 3 * (m / 3) :=
        ⟨ht.1, ht2, ht.2⟩
      simp only [smoothValue, EKG.smoothValue,
        ite_eq_right (show ¬ (m.Prime ∧ m ≠ 2) from fun h => hp h.1),
        ite_eq_right hp, ite_eq_left ht, ite_eq_left hnew]
    · have ht' : ¬ ((m / 3).Prime ∧ m / 3 ≠ 2 ∧ m = 3 * (m / 3)) := by
        rintro ⟨hprime, _, heq⟩
        exact ht ⟨hprime, heq⟩
      simp only [smoothValue, EKG.smoothValue, ite_eq_right hp,
        show ¬ (m.Prime ∧ m ≠ 2) from fun h => hp h.1,
        if_false, ite_eq_right ht, ite_eq_right ht']

theorem smoothValue_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    smoothValue p = 2 * p := by
  simp [smoothValue, hp, hp2]

theorem smoothValue_of_odd_prime_tick {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    smoothValue (3 * p) = 2 * p := by
  have hpge := hp.two_le
  have htwo : 3 * p ≠ 2 := by omega
  have hsix : 3 * p ≠ 6 := by omega
  rw [smoothValue_eq_archive htwo hsix]
  exact EKG.smoothValue_of_three_mul_prime hp

theorem b_eq_archive_smoothing {n : ℕ} (hn : 5 ≤ n) :
    b n = EKG.smoothValue (canonical.a (n - 1)) := by
  have hm2 : canonical.a (n - 1) ≠ 2 := by
    intro he
    have hi := canonical.injective (he.trans canonical.seed_one.symm)
    omega
  have hsix : canonical.a 3 = 6 := by
    simpa [FiniteBase.value] using
      (FiniteBase.first_thirteen canonical (n := 3) (by omega))
  have hm6 : canonical.a (n - 1) ≠ 6 := by
    intro he
    have hi := canonical.injective (he.trans hsix.symm)
    omega
  exact smoothValue_eq_archive hm2 hm6

theorem frontier_post_eq_pre {i : ℕ} (hi : 1 ≤ i)
    (hne : canonical.a i ≠ frontier canonical (i - 1)) :
    frontier canonical i = frontier canonical (i - 1) := by
  apply Nat.le_antisymm
  · have hs := frontier_spec canonical (i - 1)
    apply frontier_le canonical i _ hs.1 hs.2.1
    rintro ⟨j, hj, he⟩
    by_cases hji : j = i
    · subst j
      exact hne he
    · apply hs.2.2
      exact ⟨j, by omega, he⟩
  · exact frontier_monotone canonical (by omega)

theorem eventual_ordinary_proximity (delta : ℝ) (hdelta : 0 < delta) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      1 < canonical.a i → ¬ (canonical.a i).Prime →
      ¬ spanTickValue (canonical.a i) →
      |(canonical.a i : ℝ) - (frontier canonical (i - 1) : ℝ)| ≤
        delta * logRate (frontier canonical (i - 1)) := by
  obtain ⟨NA, hA⟩ := PartA.canonical_upper_excursion delta hdelta
  obtain ⟨NB, hB⟩ := PartB.canonical_missing_composite delta hdelta
  refine ⟨NA + NB + 4, ?_⟩
  intro i hi hbig hcomp hnt
  have hi4 : 4 ≤ i := by omega
  have he4 := frontier_ge_four canonical (t := i - 1) (by omega)
  have he1 : (1 : ℝ) < (frontier canonical (i - 1) : ℝ) := by
    exact_mod_cast (show 1 < frontier canonical (i - 1) by omega)
  have hR : 0 ≤ delta * logRate (frontier canonical (i - 1)) := by
    unfold logRate
    exact mul_nonneg hdelta.le (div_nonneg (by positivity)
      (Real.log_pos he1).le)
  apply abs_le.mpr
  constructor
  · by_cases hbelow : canonical.a i < frontier canonical (i - 1)
    · have hfree : ¬ UsedBefore canonical.a (i - 1 + 1) (canonical.a i) := by
        simpa only [show i - 1 + 1 = i by omega] using term_unused canonical i
      have hb := hB (i - 1) (by omega) (canonical.a i) (by omega)
        hcomp hbelow hfree
      have hb' : (frontier canonical (i - 1) : ℝ) - (canonical.a i : ℝ) <
          delta * logRate (frontier canonical (i - 1)) := by
        simpa only [logRate, ← mul_div_assoc] using hb
      linarith
    · have hlo : (frontier canonical (i - 1) : ℝ) ≤ (canonical.a i : ℝ) := by
        exact_mod_cast (Nat.le_of_not_gt hbelow)
      linarith
  · by_cases heq : canonical.a i = frontier canonical (i - 1)
    · rw [heq, sub_self]
      exact hR
    · have hf := frontier_post_eq_pre (by omega : 1 ≤ i) heq
      have ha := hA i (by omega)
      rw [hf] at ha
      have ha' : max ((nonTickTop canonical i : ℝ) -
          (frontier canonical (i - 1) : ℝ)) 0 ≤
          delta * logRate (frontier canonical (i - 1)) := by
        simpa only [logRate, ← mul_div_assoc] using ha
      have htop : (canonical.a i : ℝ) ≤ (nonTickTop canonical i : ℝ) := by
        exact_mod_cast nonTick_le_top canonical (i := i) le_rfl hnt
      have hmax := le_max_left ((nonTickTop canonical i : ℝ) -
        (frontier canonical (i - 1) : ℝ)) (0 : ℝ)
      linarith

theorem eventual_frontier_proxy (delta : ℝ) (hdelta : 0 < delta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ j : ℕ,
      2 ≤ j ∧ j ≤ 4 ∧
      |(b n : ℝ) - (frontier canonical (n - j) : ℝ)| ≤
        delta * logRate (frontier canonical (n - j)) := by
  obtain ⟨N, hN⟩ := eventual_ordinary_proximity delta hdelta
  refine ⟨N + 10, ?_⟩
  intro n hn
  have hn10 : 10 ≤ n := by omega
  have hsmooth := b_eq_archive_smoothing (n := n) (by omega)
  rcases canonical.smoothed_position_cases (n := n - 1) (by omega) with ho | hf
  · refine ⟨2, by omega, by omega, ?_⟩
    rw [hsmooth, ho.2.2.2]
    have hnear := hN (n - 1) (by omega) ho.1 ho.2.1 ho.2.2.1
    simpa only [show n - 1 - 1 = n - 2 by omega] using hnear
  · rcases hf with hf | hf
    · refine ⟨3, by omega, by omega, ?_⟩
      rw [hsmooth, hf, show n - 1 - 2 = n - 3 by omega, sub_self, abs_zero]
      unfold logRate
      have he4 := frontier_ge_four canonical (t := n - 3) (by omega)
      have he1 : (1 : ℝ) < (frontier canonical (n - 3) : ℝ) := by
        exact_mod_cast (show 1 < frontier canonical (n - 3) by omega)
      exact mul_nonneg hdelta.le (div_nonneg (by positivity) (Real.log_pos he1).le)
    · refine ⟨4, by omega, by omega, ?_⟩
      rw [hsmooth, hf, show n - 1 - 3 = n - 4 by omega, sub_self, abs_zero]
      unfold logRate
      have he4 := frontier_ge_four canonical (t := n - 4) (by omega)
      have he1 : (1 : ℝ) < (frontier canonical (n - 4) : ℝ) := by
        exact_mod_cast (show 1 < frontier canonical (n - 4) by omega)
      exact mul_nonneg hdelta.le (div_nonneg (by positivity) (Real.log_pos he1).le)

end EKG.CanonicalEndpoint
end
