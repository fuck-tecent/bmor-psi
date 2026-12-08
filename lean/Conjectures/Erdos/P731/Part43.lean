import Mathlib
import Conjectures.Erdos.P731.Part10
import Conjectures.Erdos.P731.Part33
import Conjectures.Erdos.P731.Part36
import Conjectures.Erdos.P731.Part40
import Conjectures.Erdos.P731.Part42

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteNonterminalSum ===
section
/-!
# The concrete nonterminal family block-`L²` bounds (PRIORITY 1)

This module discharges the two nonterminal-family block-`L²` bounds that feed
`concreteStripPacketBound_of_families`, for the lower and upper moving strips,
uniform in `z ≥ 1` and eventually in `X`, with absolute constants.

Strategy (repo vocabulary).  A `paperNonterminalModes d K` mode `m` has a
leading coordinate `r := (firstNonzero m …).1 + 1 < d`.  Grouping modes by `r`
and the dyadic classes of the two leading digits gives the packets
`paperNonterminalPowerPacket d K r k l` (leading digit magnitude `∈ [2^k,2^{k+1})`,
successor digit magnitude `∈ [2^l,2^{l+1})`) and the `b=0` packets
`paperNonterminalZeroNextPowerPacket d K r k`.  These are proved to partition
`paperNonterminalModes` in `StripConcreteDyadicPartition`.

For a single such block, `block_packet_l2X_le` (the abstract wiring of
`packet_l2X_le_of_centered_arc`) reduces the cross-prime `L²` mass to
`√(𝓡·(1+2π))·√(|P|·concreteModeEnergy block)`, where `𝓡` is the concrete
short-arc multiplicity, bounded by `O(2^k·2^l)` via the same-prime spacing
`boxFreq_spacing_ge_inv_twoX` and the cross-prime packet uniqueness
`nonterminal_incidence_unique` (the CRITICAL incidence leaf).  The block energy
is `≤ A_d·U_{r-1}(2^k)·U_r(2^l)` (`paperNonterminalDyadicPacket_energy_le`), and
`|P|·A_d ≤ 2·M` (`lowerStripM_sandwich`).  Summation over `r,k,l` is done by the
double-dyadic packet-weight majorants of `StripConcretePacketAssembly`.
-/

namespace Erdos731

open Filter Topology
open Classical
open scoped BigOperators Real

/-- **Abstract per-block wiring.**  The cross-prime block `L²` mass of a finite
set `S` of concrete Fourier modes over primes `P` is controlled by the concrete
short-arc multiplicity `R` and the block coefficient energy, via the block
large sieve `packet_l2X_le_of_centered_arc`.  The frequencies must all lie in a
common window `[c, c+w)` with `w < 1/2`, and every centered `(2X)⁻¹`-arc must
meet at most `R` of the `|P|·|S|` pairs. -/
theorem block_packet_l2X_le
    (X : ℕ) (hX : 1 ≤ X) (P : Finset ℕ) (d K : ℕ)
    (S : Finset (FourierIndex d K)) (eta : ℝ)
    (R : ℕ) (hR : 1 ≤ R) (c w : ℝ) (hw : w < 1 / 2)
    (hmem : ∀ p ∈ P, ∀ m ∈ S, c ≤ boxFreq p d K m ∧ boxFreq p d K m < c + w)
    (harc : ∀ target : ℝ,
      ((P ×ˢ S).filter (fun pm =>
        |boxFreq pm.1 d K pm.2 - target| ≤ 1 / (2 * (X : ℝ)))).card ≤ R) :
    l2X X (fun n => ‖∑ p ∈ P, ∑ m ∈ S,
        boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m)‖)
      ≤ Real.sqrt ((R : ℝ) * (1 + 2 * Real.pi)) *
        Real.sqrt ((P.card : ℝ) * concreteModeEnergy eta d K S) := by
  classical
  have key := packet_l2X_le_of_centered_arc X hX
    (ι := {x : ℕ × FourierIndex d K // x ∈ P ×ˢ S})
    (fun i => boxFreq i.1.1 d K i.1.2)
    (fun i => boxCoeff eta d K i.1.2)
    R hR c w hw
    (by
      rintro ⟨⟨p, m⟩, hpm⟩
      simp only [Finset.mem_product] at hpm
      exact hmem p hpm.1 m hpm.2)
    (by
      intro target
      have hcard : (Finset.univ.filter (fun i : {x : ℕ × FourierIndex d K // x ∈ P ×ˢ S} =>
          |boxFreq i.1.1 d K i.1.2 - target| ≤ 1 / (2 * (X:ℝ)))).card
          = ((P ×ˢ S).filter (fun pm => |boxFreq pm.1 d K pm.2 - target| ≤ 1 / (2*(X:ℝ)))).card := by
        rw [← Finset.card_image_of_injective _ Subtype.coe_injective]
        congr 1
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨p, hp, hfilt, rfl⟩; exact ⟨hp, hfilt⟩
        · rintro ⟨hx, hfilt⟩; exact ⟨x, hx, hfilt, rfl⟩
      rw [hcard]; exact harc target)
  have hfun : (fun n : ℕ => ‖∑ p ∈ P, ∑ m ∈ S,
        boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m)‖)
      = (fun n : ℕ => ‖∑ i : {x : ℕ × FourierIndex d K // x ∈ P ×ˢ S},
          (boxCoeff eta d K i.1.2) * LargeSieve.e ((n:ℝ) * boxFreq i.1.1 d K i.1.2)‖) := by
    funext n
    congr 1
    rw [Finset.sum_coe_sort (P ×ˢ S)
      (fun x => boxCoeff eta d K x.2 * LargeSieve.e ((n:ℝ) * boxFreq x.1 d K x.2))]
    rw [Finset.sum_product]
    rfl
  have henergy : (P.card : ℝ) * concreteModeEnergy eta d K S
      = ∑ i : {x : ℕ × FourierIndex d K // x ∈ P ×ˢ S}, ‖boxCoeff eta d K i.1.2‖ ^ 2 := by
    rw [Finset.sum_coe_sort (P ×ˢ S) (fun x => ‖boxCoeff eta d K x.2‖ ^ 2)]
    rw [Finset.sum_product]
    simp only [concreteModeEnergy]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfun, henergy]
  exact key

/-- **CRITICAL incidence leaf (full-block short-arc multiplicity).**  For a set
`S` of nonterminal modes all led at coordinate `r`, whose two leading integer
digits range over `A` (coordinate `r`) and `B` (coordinate `r+1`), the number of
prime/mode pairs whose frequency lands in a centered `(2X)⁻¹`-arc is at most
`3·|A|·|B|`, uniformly in the target.

Mechanism: for a fixed prime `p`, distinct modes are `(2X)⁻¹`-spaced
(`boxFreq_spacing_ge_inv_twoX`, using `2K < p` and `p^d ≤ 2X`), so at most `3`
modes of one prime hit the arc.  Across primes, each realized leading pair
`(a,b)` is hit by at most one prime (`nonterminal_incidence_unique`, using the
separation `hsep` and the packet-center estimate `boxFreq_packet_center`), so the
set of participating primes injects into `A ×ˢ B`. -/
theorem block_arc_card_le
    (X : ℕ) (hX : 1 ≤ X) (P : Finset ℕ) (d K : ℕ) (S : Finset (FourierIndex d K))
    (r : ℕ) (hr : 1 ≤ r) (Pm Pp tail : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (htail : 0 ≤ tail)
    (A B : Finset ℤ)
    (hprime : ∀ p ∈ P, 2 ≤ p)
    (hpK : ∀ p ∈ P, 2 * K < p)
    (hpd : ∀ p ∈ P, p ^ d ≤ 2 * X)
    (hrange : ∀ p ∈ P, (p : ℝ) ∈ Set.Icc Pm Pp)
    (hmode : ∀ m ∈ S, ∃ hm : m ≠ zeroFourierIndex d K,
        (firstNonzero m hm).1 + 1 = r ∧ r < d)
    (hleadMem : ∀ m ∈ S,
        concreteDigitInt m r ∈ A ∧ concreteDigitInt m (r + 1) ∈ B)
    (hlead1 : ∀ m ∈ S, 1 ≤ |(concreteDigitInt m r : ℝ)|)
    (hsep : ∀ m ∈ S,
        ((r : ℝ) + 1) * |(concreteDigitInt m (r + 1) : ℝ)| ≤
            (1 / 2) * r * |(concreteDigitInt m r : ℝ)| * Pm ∧
        2 * (1 / (2 * (X : ℝ)) + tail) <
            (r : ℝ) * |(concreteDigitInt m r : ℝ)| * Pm / (2 * Pp ^ (r + 2)))
    (htailBudget : ∀ p ∈ P, 2 * (K : ℝ) / (p : ℝ) ^ (r + 2) ≤ tail)
    (target : ℝ) :
    ((P ×ˢ S).filter (fun pm =>
        |boxFreq pm.1 d K pm.2 - target| ≤ 1 / (2 * (X : ℝ)))).card ≤
      3 * (A.card * B.card) := by
  classical
  set arc : ℝ := 1 / (2 * (X:ℝ)) with harcdef
  have hXpos : (0:ℝ) < X := by exact_mod_cast hX
  have harcpos : 0 < arc := by rw [harcdef]; positivity
  have sep3 : ∀ (T : Finset (FourierIndex d K)) (p : ℕ) (tg : ℝ),
      0 < p → 2 * K < p → p ^ d ≤ 2 * X →
      (∀ m ∈ T, |boxFreq p d K m - tg| ≤ arc) → T.card ≤ 3 := by
    intro T p tg hp hpK' hpd' hclose
    set g : FourierIndex d K → ℤ := fun m => ⌊(boxFreq p d K m - (tg - arc)) / arc⌋ with hg
    have hginj : Set.InjOn g T := by
      intro m hm m' hm' hgeq
      by_contra hne
      have hsp : arc ≤ |boxFreq p d K m - boxFreq p d K m'| := by
        have h1 := boxFreq_spacing_ge_inv_twoX p d K X hp hpK' hpd' hne
        have h2 : LargeSieve.nid (boxFreq p d K m - boxFreq p d K m') ≤ |boxFreq p d K m - boxFreq p d K m'| := by
          have := round_le (boxFreq p d K m - boxFreq p d K m') 0
          simpa [LargeSieve.nid] using this
        have h3 : ((2 * X : ℕ) : ℝ)⁻¹ = arc := by rw [harcdef]; push_cast; ring
        rw [h3] at h1; linarith
      have hgeq' : (⌊(boxFreq p d K m - (tg - arc)) / arc⌋ : ℤ)
          = ⌊(boxFreq p d K m' - (tg - arc)) / arc⌋ := by
        have := hgeq; simp only [hg] at this; exact this
      have hgeqR : ((⌊(boxFreq p d K m - (tg - arc)) / arc⌋ : ℤ) : ℝ)
          = ((⌊(boxFreq p d K m' - (tg - arc)) / arc⌋ : ℤ) : ℝ) := by exact_mod_cast hgeq'
      have hle1 := Int.floor_le ((boxFreq p d K m - (tg - arc)) / arc)
      have hlt1 := Int.lt_floor_add_one ((boxFreq p d K m - (tg - arc)) / arc)
      have hle2 := Int.floor_le ((boxFreq p d K m' - (tg - arc)) / arc)
      have hlt2 := Int.lt_floor_add_one ((boxFreq p d K m' - (tg - arc)) / arc)
      have hfloor : |(boxFreq p d K m - (tg - arc)) / arc - (boxFreq p d K m' - (tg - arc)) / arc| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have hdiff : (boxFreq p d K m - (tg - arc)) / arc - (boxFreq p d K m' - (tg - arc)) / arc
          = (boxFreq p d K m - boxFreq p d K m') / arc := by field_simp; ring
      rw [hdiff, abs_div, abs_of_pos harcpos, div_lt_one harcpos] at hfloor
      linarith
    have himg : T.image g ⊆ Finset.Icc (0:ℤ) 2 := by
      intro k hk
      simp only [Finset.mem_image] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      have hc := hclose m hm
      rw [abs_le] at hc
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · rw [hg]; simp only; rw [Int.le_floor]; push_cast
        apply div_nonneg _ harcpos.le; linarith [hc.1]
      · rw [hg]; simp only
        have hlt : ⌊(boxFreq p d K m - (tg - arc)) / arc⌋ < 3 := by
          rw [Int.floor_lt]; push_cast; rw [div_lt_iff₀ harcpos]; nlinarith [hc.2]
        omega
    calc T.card = (T.image g).card := (Finset.card_image_of_injOn hginj).symm
      _ ≤ (Finset.Icc (0:ℤ) 2).card := Finset.card_le_card himg
      _ = 3 := by decide
  have center_bound : ∀ pm ∈ (P ×ˢ S), |boxFreq pm.1 d K pm.2 -
      ((concreteDigitInt pm.2 r : ℝ)/(pm.1:ℝ)^r
        + (concreteDigitInt pm.2 (r+1) : ℝ)/(pm.1:ℝ)^(r+1))| ≤ tail := by
    intro pm hpm
    obtain ⟨hpmP1, hpmP2⟩ := Finset.mem_product.mp hpm
    obtain ⟨hm_ne, hfn, hrd⟩ := hmode pm.2 hpmP2
    have hc := boxFreq_packet_center (hprime pm.1 hpmP1) pm.2 hm_ne (by rw [hfn]; exact hrd)
    simp only at hc
    rw [hfn] at hc
    rw [concreteDigitFn_eq_cast, concreteDigitFn_eq_cast] at hc
    exact le_trans hc (htailBudget pm.1 hpmP1)
  set F := (P ×ˢ S).filter (fun pm => |boxFreq pm.1 d K pm.2 - target| ≤ arc) with hFdef
  set glead : ℕ × FourierIndex d K → ℤ × ℤ :=
    fun pm => (concreteDigitInt pm.2 r, concreteDigitInt pm.2 (r+1)) with hgleaddef
  have huniq : ∀ pm ∈ F, ∀ qm ∈ F, glead pm = glead qm → pm.1 = qm.1 := by
    intro pm hpm qm hqm hlead_eq
    by_contra hne
    obtain ⟨hpmPS, hpm_arc⟩ := Finset.mem_filter.mp hpm
    obtain ⟨hqmPS, hqm_arc⟩ := Finset.mem_filter.mp hqm
    obtain ⟨hpmP1, hpmP2⟩ := Finset.mem_product.mp hpmPS
    obtain ⟨hqmP1, hqmP2⟩ := Finset.mem_product.mp hqmPS
    have hla : concreteDigitInt pm.2 r = concreteDigitInt qm.2 r := (Prod.ext_iff.mp hlead_eq).1
    have hlb : concreteDigitInt pm.2 (r+1) = concreteDigitInt qm.2 (r+1) := (Prod.ext_iff.mp hlead_eq).2
    set a : ℝ := (concreteDigitInt pm.2 r : ℝ) with ha_def
    set b : ℝ := (concreteDigitInt pm.2 (r+1) : ℝ) with hb_def
    set Sp : Finset ℤ := {(pm.1:ℤ), (qm.1:ℤ)} with hSp
    set theta : ℤ → ℝ := fun q => if q = (pm.1:ℤ) then boxFreq pm.1 d K pm.2 else boxFreq qm.1 d K qm.2 with htheta_def
    have hqpne : (qm.1:ℤ) ≠ (pm.1:ℤ) := fun h => hne (by exact_mod_cast h.symm)
    have key := nonterminal_incidence_unique a b r hr Pm Pp arc tail
      (by rw [ha_def]; exact hlead1 pm.2 hpmP2)
      hPm hPmp harcpos.le htail
      (by rw [ha_def, hb_def]; exact (hsep pm.2 hpmP2).1)
      (by rw [ha_def]; exact (hsep pm.2 hpmP2).2)
      target Sp theta
      (by
        intro q hq
        rw [hSp] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · have := hrange pm.1 hpmP1; exact_mod_cast this
        · have := hrange qm.1 hqmP1; exact_mod_cast this)
      (by
        intro q hq
        rw [hSp] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · simp only [htheta_def, if_pos rfl]; exact hpm_arc
        · simp only [htheta_def, if_neg hqpne]; exact hqm_arc)
      (by
        intro q hq
        rw [hSp] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · simp only [htheta_def, if_pos rfl]
          have hcb := center_bound pm hpmPS
          rw [← ha_def, ← hb_def] at hcb
          convert hcb using 4
        · simp only [htheta_def, if_neg hqpne]
          have hcb := center_bound qm hqmPS
          rw [← hla, ← hlb, ← ha_def, ← hb_def] at hcb
          convert hcb using 4)
    have hcard2 : Sp.card = 2 := by
      rw [hSp, Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hqpne.symm),
        Finset.card_singleton]
    omega
  have hfactor : (F.image Prod.fst).card ≤ (F.image glead).card := by
    set φ : (ℤ × ℤ) → ℕ := fun v =>
      if h : ∃ pm ∈ F, glead pm = v then (Classical.choose h).1 else 0 with hφ
    have hsub : F.image Prod.fst ⊆ (F.image glead).image φ := by
      intro p hp
      simp only [Finset.mem_image] at hp
      obtain ⟨pm, hpm, rfl⟩ := hp
      simp only [Finset.mem_image]
      refine ⟨glead pm, ⟨pm, hpm, rfl⟩, ?_⟩
      have hex : ∃ qm ∈ F, glead qm = glead pm := ⟨pm, hpm, rfl⟩
      have hval : φ (glead pm) = (Classical.choose hex).1 := dif_pos hex
      rw [hval]
      obtain ⟨hqmF, hqmlead⟩ := Classical.choose_spec hex
      exact huniq (Classical.choose hex) hqmF pm hpm hqmlead
    calc (F.image Prod.fst).card ≤ ((F.image glead).image φ).card := Finset.card_le_card hsub
      _ ≤ (F.image glead).card := Finset.card_image_le
  have hle2 : (F.image glead).card ≤ A.card * B.card := by
    apply leading_pair_image_card_le F glead A B
    intro pm hpm
    have hpmP2 : pm.2 ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hpm).1).2
    exact hleadMem pm.2 hpmP2
  have hmul : F.card ≤ 3 * (F.image Prod.fst).card := by
    apply Finset.card_le_mul_card_image F 3
    intro p hp
    have hpP : p ∈ P := by
      simp only [Finset.mem_image] at hp
      obtain ⟨pm, hpm, rfl⟩ := hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hpm).1).1
    set fib := F.filter (fun pm => Prod.fst pm = p) with hfib
    have hinj : Set.InjOn (Prod.snd) (↑fib : Set (ℕ × FourierIndex d K)) := by
      intro a ha b hb hab
      simp only [hfib, Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    have hcardfib : fib.card = (fib.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    rw [hcardfib]
    apply sep3 (fib.image Prod.snd) p target
      (by have := hprime p hpP; omega) (hpK p hpP) (hpd p hpP)
    intro m hm
    simp only [Finset.mem_image] at hm
    obtain ⟨pm, hpm, rfl⟩ := hm
    have hpmF : pm ∈ F := (Finset.mem_filter.mp hpm).1
    have hp1 : pm.1 = p := (Finset.mem_filter.mp hpm).2
    have := (Finset.mem_filter.mp hpmF).2
    rw [hp1] at this
    exact this
  calc F.card ≤ 3 * (F.image Prod.fst).card := hmul
    _ ≤ 3 * (F.image glead).card := by omega
    _ ≤ 3 * (A.card * B.card) := by omega

/-- **General coefficient-energy factorization.**  The energy of the set of modes
whose every coordinate digit is constrained to a fixed digit-set `C i` factors as
the product of the coordinate energies of those digit-sets. -/
theorem concreteModeEnergy_constraint_prod
    (eta : ℝ) (d K : ℕ) (C : Fin d → Finset ℤ)
    (hC : ∀ i, C i ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ)) :
    concreteModeEnergy eta d K
        (Finset.univ.filter (fun m => ∀ i, fourierDigit m i ∈ C i)) =
      ∏ i : Fin d, ∑ a ∈ C i, coordinateCoeffEnergy eta i.1 a := by
  unfold concreteModeEnergy
  simp only [boxCoeff_norm_sq_eq_prod]
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun x _ => fun i _ => fourierDigit x i) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [Finset.mem_pi]
    intro i _
    exact hm.2 i
  · intro a ha b hb h
    funext i
    have hh := congrFun (congrFun h i) (Finset.mem_univ i)
    simp only [fourierDigit] at hh
    exact Fin.ext (by omega)
  · intro b hb
    simp only [Finset.mem_pi] at hb
    refine ⟨fun i => ⟨Int.toNat (b i (Finset.mem_univ i) + K), ?_⟩, ?_, ?_⟩
    · have := hC i (hb i (Finset.mem_univ i))
      rw [Finset.mem_Icc] at this
      have : b i (Finset.mem_univ i) + K < 2 * K + 1 := by omega
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have := hC i (hb i (Finset.mem_univ i))
      rw [Finset.mem_Icc] at this
      simp only [fourierDigit]
      rw [Int.toNat_of_nonneg (by omega)]
      simpa using hb i (Finset.mem_univ i)
    · funext i _
      have := hC i (hb i (Finset.mem_univ i))
      rw [Finset.mem_Icc] at this
      simp only [fourierDigit]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
  · intro m hm
    rw [Finset.prod_attach Finset.univ
      (fun i => coordinateCoeffEnergy eta i.1 (fourierDigit m i))]

/-- The zero Fourier-coefficient energy is at most half the coordinate mass. -/
theorem coordinateCoeffEnergy_zero_le
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100) (i : ℕ) :
    coordinateCoeffEnergy eta i 0 ≤ (1 / 2) * StripMinorant.aj eta (i + 1) := by
  have hi : (0:ℝ) ≤ (i:ℝ) := by positivity
  have hpos : 0 < StripMinorant.epsj eta (i + 1) := by unfold StripMinorant.epsj; positivity
  have hle : StripMinorant.epsj eta (i + 1) ≤ 1 / 20 := by
    unfold StripMinorant.epsj
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [hi, sq_nonneg ((i:ℝ)+2)]
  have hh : StripMinorant.aj eta (i + 1) ≤ 1 / 2 := StripMinorant.aj_le_half heta0.le _
  have h0 : 0 ≤ StripMinorant.aj eta (i + 1) := by
    unfold StripMinorant.aj; nlinarith [hle, hpos]
  unfold coordinateCoeffEnergy
  rw [phiCoeff_zero _ hpos hle]
  have heq : StripMinorant.aj eta (i + 1) = 1 / 2 - 4 * StripMinorant.epsj eta (i + 1) := rfl
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by rw [← heq]; exact h0), ← heq]
  nlinarith [h0, hh]

/-- Per-coordinate digit constraint of the refined two-coordinate nonterminal
block led at (one-based) coordinate `r`: zeros strictly before `r`, dyadic class
`2^k` at `r`, dyadic class `2^l` at `r+1`, and free elsewhere. -/
noncomputable def ntBlockConstraint (d K r k l : ℕ) : Fin d → Finset ℤ := fun i =>
  if i.1 + 1 < r then {0}
  else if i.1 + 1 = r then digitMagnitudeBlock K (2 ^ k)
  else if i.1 + 1 = r + 1 then digitMagnitudeBlock K (2 ^ l)
  else Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Per-coordinate digit constraint of the refined `b=0` nonterminal block: as
`ntBlockConstraint` but the successor coordinate `r+1` is pinned to `0`. -/
noncomputable def ntBlockConstraint0 (d K r k : ℕ) : Fin d → Finset ℤ := fun i =>
  if i.1 + 1 < r then {0}
  else if i.1 + 1 = r then digitMagnitudeBlock K (2 ^ k)
  else if i.1 + 1 = r + 1 then {0}
  else Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- The refined two-coordinate nonterminal block (leading coordinate exactly
`r`, dyadic classes `2^k`, `2^l`). -/
noncomputable def ntBlock2 (d K r k l : ℕ) : Finset (FourierIndex d K) :=
  Finset.univ.filter (fun m => ∀ i, fourierDigit m i ∈ ntBlockConstraint d K r k l i)

/-- The refined `b=0` nonterminal block. -/
noncomputable def ntBlock0 (d K r k : ℕ) : Finset (FourierIndex d K) :=
  Finset.univ.filter (fun m => ∀ i, fourierDigit m i ∈ ntBlockConstraint0 d K r k i)

/-- Product of the piecewise per-coordinate factor over `Fin d`. -/
theorem prod_ite_two_aux (d r : ℕ) (hr : 1 ≤ r) (hrd : r + 1 ≤ d) (A B : ℝ) :
    ∏ i : Fin d, (if i.1 + 1 < r then (1/2:ℝ) else if i.1 + 1 = r then A
        else if i.1 + 1 = r + 1 then B else 1) = (1/2)^(r-1) * A * B := by
  have hfac : ∀ i : Fin d, (if i.1 + 1 < r then (1/2:ℝ) else if i.1 + 1 = r then A
        else if i.1 + 1 = r + 1 then B else 1)
      = (if i.1 + 1 < r then (1/2:ℝ) else 1) * (if i.1 + 1 = r then A else 1)
        * (if i.1 + 1 = r + 1 then B else 1) := by
    intro i; split_ifs <;> ring_nf <;> omega
  rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_eq_prod_range (fun x => if x + 1 < r then (1/2:ℝ) else 1) d,
      Fin.prod_univ_eq_prod_range (fun x => if x + 1 = r then A else 1) d,
      Fin.prod_univ_eq_prod_range (fun x => if x + 1 = r + 1 then B else 1) d]
  have c2 : ∏ x ∈ Finset.range d, (if x + 1 = r then A else 1) = A := by
    rw [show (fun x => if x + 1 = r then A else 1) = (fun x => if r - 1 = x then A else 1) from ?_]
    · rw [Finset.prod_ite_eq]; simp only [Finset.mem_range]; rw [if_pos (by omega)]
    · funext x; by_cases h : x + 1 = r <;> by_cases h2 : r - 1 = x <;> simp_all <;> omega
  have c3 : ∏ x ∈ Finset.range d, (if x + 1 = r + 1 then B else 1) = B := by
    rw [show (fun x => if x + 1 = r + 1 then B else 1) = (fun x => if r = x then B else 1) from ?_]
    · rw [Finset.prod_ite_eq]; simp only [Finset.mem_range]; rw [if_pos (by omega)]
    · funext x; by_cases h : x + 1 = r + 1 <;> by_cases h2 : r = x <;> simp_all
  have c1 : ∏ x ∈ Finset.range d, (if x + 1 < r then (1/2:ℝ) else 1) = (1/2)^(r-1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; congr 1
    rw [show (Finset.range d).filter (fun x => x + 1 < r) = Finset.range (r-1) from ?_]
    · rw [Finset.card_range]
    · ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [c1, c2, c3]

/-- **Decay energy bound, two-coordinate block.**  The forced-zero leading
coordinates contribute the geometric factor `(1/2)^{r-1}`. -/
theorem ntBlock2_energy_le
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K r k l : ℕ) (hr : 1 ≤ r) (hrd : r + 1 ≤ d) :
    concreteModeEnergy eta d K (ntBlock2 d K r k l) ≤
      (1 / 2) ^ (r - 1) * (StripMinorant.Ad eta d *
        normalizedDyadicEnergy eta (r - 1) K (2 ^ k) *
        normalizedDyadicEnergy eta r K (2 ^ l)) := by
  have hC : ∀ i : Fin d, ntBlockConstraint d K r k l i ⊆ Finset.Icc (-(K:ℤ)) (K:ℤ) := by
    intro i; unfold ntBlockConstraint
    split_ifs
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
      simp only [Finset.mem_Icc]; omega
    · exact digitMagnitudeBlock_subset_box K _
    · exact digitMagnitudeBlock_subset_box K _
    · exact subset_rfl
  unfold ntBlock2
  rw [concreteModeEnergy_constraint_prod eta d K (ntBlockConstraint d K r k l) hC]
  have hstep : ∏ i : Fin d, (∑ a ∈ ntBlockConstraint d K r k l i, coordinateCoeffEnergy eta i.1 a)
      ≤ ∏ i : Fin d, ((if i.1 + 1 < r then (1/2:ℝ)
          else if i.1 + 1 = r then normalizedDyadicEnergy eta (r-1) K (2^k)
          else if i.1 + 1 = r + 1 then normalizedDyadicEnergy eta r K (2^l) else 1)
        * StripMinorant.aj eta (i.1 + 1)) := by
    apply Finset.prod_le_prod₀
    · intro i _; exact Finset.sum_nonneg (fun a _ => coordinateCoeffEnergy_nonneg _ _ _)
    · intro i _
      have hajpos : 0 < StripMinorant.aj eta (i.1 + 1) := concrete_aj_pos eta heta0 heta1 i.1
      unfold ntBlockConstraint
      split_ifs with h1 h2 h3
      · rw [Finset.sum_singleton]
        exact coordinateCoeffEnergy_zero_le eta heta0 heta1 i.1
      · apply le_of_eq
        show coordinateDyadicEnergy eta i.1 K (2^k) = _
        have hi : r - 1 = i.1 := by omega
        rw [normalizedDyadicEnergy, hi, div_mul_cancel₀ _ (ne_of_gt hajpos)]
      · apply le_of_eq
        show coordinateDyadicEnergy eta i.1 K (2^l) = _
        have hi : r = i.1 := by omega
        rw [normalizedDyadicEnergy, hi, div_mul_cancel₀ _ (ne_of_gt hajpos)]
      · rw [one_mul]
        show coordinateTruncatedEnergy eta i.1 K ≤ _
        exact coordinateTruncatedEnergy_le_aj eta heta0 heta1 i.1 K
  refine le_trans hstep ?_
  rw [Finset.prod_mul_distrib, prod_aj_fin_eq_Ad,
      prod_ite_two_aux d r hr hrd (normalizedDyadicEnergy eta (r-1) K (2^k))
        (normalizedDyadicEnergy eta r K (2^l))]
  apply le_of_eq; ring

/-- **Decay energy bound, `b=0` block.** -/
theorem ntBlock0_energy_le
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d K r k : ℕ) (hr : 1 ≤ r) (hrd : r + 1 ≤ d) :
    concreteModeEnergy eta d K (ntBlock0 d K r k) ≤
      (1 / 2) ^ (r - 1) * (StripMinorant.Ad eta d *
        normalizedDyadicEnergy eta (r - 1) K (2 ^ k)) := by
  have hC : ∀ i : Fin d, ntBlockConstraint0 d K r k i ⊆ Finset.Icc (-(K:ℤ)) (K:ℤ) := by
    intro i; unfold ntBlockConstraint0
    split_ifs
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp only [Finset.mem_Icc]; omega
    · exact digitMagnitudeBlock_subset_box K _
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp only [Finset.mem_Icc]; omega
    · exact subset_rfl
  unfold ntBlock0
  rw [concreteModeEnergy_constraint_prod eta d K (ntBlockConstraint0 d K r k) hC]
  have hstep : ∏ i : Fin d, (∑ a ∈ ntBlockConstraint0 d K r k i, coordinateCoeffEnergy eta i.1 a)
      ≤ ∏ i : Fin d, ((if i.1 + 1 < r then (1/2:ℝ)
          else if i.1 + 1 = r then normalizedDyadicEnergy eta (r-1) K (2^k)
          else if i.1 + 1 = r + 1 then (1/2:ℝ) else 1)
        * StripMinorant.aj eta (i.1 + 1)) := by
    apply Finset.prod_le_prod₀
    · intro i _; exact Finset.sum_nonneg (fun a _ => coordinateCoeffEnergy_nonneg _ _ _)
    · intro i _
      have hajpos : 0 < StripMinorant.aj eta (i.1 + 1) := concrete_aj_pos eta heta0 heta1 i.1
      unfold ntBlockConstraint0
      split_ifs with h1 h2 h3
      · rw [Finset.sum_singleton]; exact coordinateCoeffEnergy_zero_le eta heta0 heta1 i.1
      · apply le_of_eq
        show coordinateDyadicEnergy eta i.1 K (2^k) = _
        have hi : r - 1 = i.1 := by omega
        rw [normalizedDyadicEnergy, hi, div_mul_cancel₀ _ (ne_of_gt hajpos)]
      · rw [Finset.sum_singleton]; exact coordinateCoeffEnergy_zero_le eta heta0 heta1 i.1
      · rw [one_mul]; show coordinateTruncatedEnergy eta i.1 K ≤ _
        exact coordinateTruncatedEnergy_le_aj eta heta0 heta1 i.1 K
  refine le_trans hstep ?_
  rw [Finset.prod_mul_distrib, prod_aj_fin_eq_Ad,
      prod_ite_two_aux d r hr hrd (normalizedDyadicEnergy eta (r-1) K (2^k)) (1/2)]
  have hA : 0 ≤ normalizedDyadicEnergy eta (r-1) K (2^k) :=
    normalizedDyadicEnergy_nonneg eta heta0 heta1 _ _ _
  have hAd : 0 ≤ StripMinorant.Ad eta d := (StripMinorant.Ad_pos heta0 heta1 d).le
  have hp : 0 ≤ (1/2:ℝ)^(r-1) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hp hA) hAd]

/-- **Leading-coordinate and digit-class facts for `ntBlock2`.** -/
theorem ntBlock2_facts (d K r k l : ℕ) (hr : 1 ≤ r) (hrd : r + 1 ≤ d) (m : FourierIndex d K)
    (hm : m ∈ ntBlock2 d K r k l) :
    (∃ hm0 : m ≠ zeroFourierIndex d K, (firstNonzero m hm0).1 + 1 = r ∧ r < d) ∧
      concreteDigitInt m r ∈ digitMagnitudeBlock K (2^k) ∧
      concreteDigitInt m (r+1) ∈ digitMagnitudeBlock K (2^l) := by
  have hcdr : concreteDigitInt m r = fourierDigit m ⟨r-1, by omega⟩ := by
    unfold concreteDigitInt; rw [dif_pos (by omega)]
  have hcdr1 : concreteDigitInt m (r+1) = fourierDigit m ⟨r, by omega⟩ := by
    unfold concreteDigitInt; rw [dif_pos (by omega)]; simp only [Nat.add_sub_cancel]
  unfold ntBlock2 at hm; rw [Finset.mem_filter] at hm
  have hleadk := hm.2 ⟨r-1, by omega⟩
  unfold ntBlockConstraint at hleadk
  have hidxk : (⟨r-1, by omega⟩ : Fin d).1 + 1 = r := by simp; omega
  rw [hidxk, if_neg (lt_irrefl r), if_pos rfl] at hleadk
  have hleadl := hm.2 ⟨r, by omega⟩
  unfold ntBlockConstraint at hleadl
  have hidxl : (⟨r, by omega⟩ : Fin d).1 + 1 = r + 1 := by simp
  rw [hidxl, if_neg (by omega), if_neg (by omega), if_pos rfl] at hleadl
  refine ⟨?_, by rw [hcdr]; exact hleadk, by rw [hcdr1]; exact hleadl⟩
  have hge2k : ((2^k:ℕ):ℤ) ≤ |fourierDigit m ⟨r-1, by omega⟩| :=
    (Finset.mem_filter.mp hleadk).2.1
  have hne : fourierDigit m ⟨r-1, by omega⟩ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hge2k
    have h1 : (1:ℤ) ≤ ((2^k:ℕ):ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  have hm0 : m ≠ zeroFourierIndex d K := by
    intro h; rw [h] at hne; exact hne (fourierDigit_zero d K _)
  refine ⟨hm0, ?_, by omega⟩
  have hmem_nz : (⟨r-1, by omega⟩ : Fin d) ∈ nonzeroCoords m := by
    unfold nonzeroCoords; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne⟩
  have hzero : ∀ i : Fin d, i.1 + 1 < r → fourierDigit m i = 0 := by
    intro i hi
    have h := hm.2 i
    unfold ntBlockConstraint at h
    rw [if_pos hi] at h; simpa using h
  have hle : firstNonzero m hm0 ≤ ⟨r-1, by omega⟩ := Finset.min'_le _ _ hmem_nz
  have hge : ¬ (firstNonzero m hm0 < ⟨r-1, by omega⟩) := by
    intro hlt
    have hnz := fourierDigit_firstNonzero_ne m hm0
    exact hnz (hzero (firstNonzero m hm0) (by have : (firstNonzero m hm0).1 < r - 1 := hlt; omega))
  have heq : firstNonzero m hm0 = ⟨r-1, by omega⟩ := le_antisymm hle (not_lt.mp hge)
  rw [heq]; simp; omega

/-- **Leading-coordinate and digit-class facts for `ntBlock0`.** -/
theorem ntBlock0_facts (d K r k : ℕ) (hr : 1 ≤ r) (hrd : r + 1 ≤ d) (m : FourierIndex d K)
    (hm : m ∈ ntBlock0 d K r k) :
    (∃ hm0 : m ≠ zeroFourierIndex d K, (firstNonzero m hm0).1 + 1 = r ∧ r < d) ∧
      concreteDigitInt m r ∈ digitMagnitudeBlock K (2^k) ∧
      concreteDigitInt m (r+1) = 0 := by
  have hcdr : concreteDigitInt m r = fourierDigit m ⟨r-1, by omega⟩ := by
    unfold concreteDigitInt; rw [dif_pos (by omega)]
  have hcdr1 : concreteDigitInt m (r+1) = fourierDigit m ⟨r, by omega⟩ := by
    unfold concreteDigitInt; rw [dif_pos (by omega)]; simp only [Nat.add_sub_cancel]
  unfold ntBlock0 at hm; rw [Finset.mem_filter] at hm
  have hleadk := hm.2 ⟨r-1, by omega⟩
  unfold ntBlockConstraint0 at hleadk
  have hidxk : (⟨r-1, by omega⟩ : Fin d).1 + 1 = r := by simp; omega
  rw [hidxk, if_neg (lt_irrefl r), if_pos rfl] at hleadk
  have hleadl := hm.2 ⟨r, by omega⟩
  unfold ntBlockConstraint0 at hleadl
  have hidxl : (⟨r, by omega⟩ : Fin d).1 + 1 = r + 1 := by simp
  rw [hidxl, if_neg (by omega), if_neg (by omega), if_pos rfl] at hleadl
  simp only [Finset.mem_singleton] at hleadl
  refine ⟨?_, by rw [hcdr]; exact hleadk, by rw [hcdr1]; exact hleadl⟩
  have hge2k : ((2^k:ℕ):ℤ) ≤ |fourierDigit m ⟨r-1, by omega⟩| :=
    (Finset.mem_filter.mp hleadk).2.1
  have hne : fourierDigit m ⟨r-1, by omega⟩ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hge2k
    have h1 : (1:ℤ) ≤ ((2^k:ℕ):ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  have hm0 : m ≠ zeroFourierIndex d K := by
    intro h; rw [h] at hne; exact hne (fourierDigit_zero d K _)
  refine ⟨hm0, ?_, by omega⟩
  have hmem_nz : (⟨r-1, by omega⟩ : Fin d) ∈ nonzeroCoords m := by
    unfold nonzeroCoords; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne⟩
  have hzero : ∀ i : Fin d, i.1 + 1 < r → fourierDigit m i = 0 := by
    intro i hi
    have h := hm.2 i
    unfold ntBlockConstraint0 at h
    rw [if_pos hi] at h; simpa using h
  have hle : firstNonzero m hm0 ≤ ⟨r-1, by omega⟩ := Finset.min'_le _ _ hmem_nz
  have hge : ¬ (firstNonzero m hm0 < ⟨r-1, by omega⟩) := by
    intro hlt
    have hnz := fourierDigit_firstNonzero_ne m hm0
    exact hnz (hzero (firstNonzero m hm0) (by have : (firstNonzero m hm0).1 < r - 1 := hlt; omega))
  have heq : firstNonzero m hm0 = ⟨r-1, by omega⟩ := le_antisymm hle (not_lt.mp hge)
  rw [heq]; simp; omega

set_option maxHeartbeats 1600000 in
/-- **Per-block `L²`, two-coordinate block.**  Combines `block_packet_l2X_le`
(wiring), `block_arc_card_le` (incidence, `R ≤ 3·|A|·|B| ≤ 12·2^k·2^l`),
`ntBlock2_energy_le` (decay energy) and the mean sandwich `hsand`
(`|P|·A_d ≤ 2M`) into the summable weight shape. -/
theorem block2_l2X_le
    (X : ℕ) (hX : 1 ≤ X) (P : Finset ℕ) (d K : ℕ) (Pm Pp M : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (hprimeP : ∀ p ∈ P, p.Prime)
    (hpK : ∀ p ∈ P, 2 * K < p)
    (hpd : ∀ p ∈ P, p ^ d ≤ 2 * X)
    (hrange : ∀ p ∈ P, (p : ℝ) ∈ Set.Icc Pm Pp)
    (hwin : ∀ p ∈ P, ∀ m : FourierIndex d K, |boxFreq p d K m| < 1 / 8)
    (hPmK : 4 * (K : ℝ) ≤ Pm)
    (hsand : (P.card : ℝ) * StripMinorant.Ad (1 / 100) d ≤ 2 * M) (hMnn : 0 ≤ M)
    (r k l : ℕ) (hr : 1 ≤ r) (hrd : r + 1 ≤ d)
    (hsep2 : 2 * (1 / (2 * (X : ℝ)) + 2 * (K : ℝ) / Pm ^ (r + 2)) <
        (r : ℝ) * Pm / (2 * Pp ^ (r + 2))) :
    l2X X (fun n => ‖∑ p ∈ P, ∑ m ∈ ntBlock2 d K r k l,
        boxCoeff (1 / 100) d K m * expChar ((n : ℝ) * boxFreq p d K m)‖)
      ≤ Real.sqrt (24 * (1 + 2 * Real.pi) * M) * ((Real.sqrt (1 / 2)) ^ (r - 1) *
          (Real.sqrt (((2 : ℕ) ^ k : ℝ) * normalizedDyadicEnergy (1 / 100) (r - 1) K (2 ^ k)) *
           Real.sqrt (((2 : ℕ) ^ l : ℝ) * normalizedDyadicEnergy (1 / 100) r K (2 ^ l)))) := by
  by_cases hSempty : ntBlock2 d K r k l = ∅
  · rw [hSempty]
    simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    have h0 : l2X X (fun _ : ℕ => (0:ℝ)) = 0 := by simp [l2X, avg]
    rw [h0]; positivity
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
  set A := digitMagnitudeBlock K (2^k) with hAdef
  set B := digitMagnitudeBlock K (2^l) with hBdef
  obtain ⟨_, hm0A, hm0B⟩ := ntBlock2_facts d K r k l hr hrd m0 hm0
  have hAcard : 1 ≤ A.card := Finset.card_pos.mpr ⟨_, hm0A⟩
  have hBcard : 1 ≤ B.card := Finset.card_pos.mpr ⟨_, hm0B⟩
  set R := 3 * (A.card * B.card) with hRdef
  have hR : 1 ≤ R := by rw [hRdef]; nlinarith [hAcard, hBcard]
  have hfacts := fun m (hm : m ∈ ntBlock2 d K r k l) => ntBlock2_facts d K r k l hr hrd m hm
  have hlead1 : ∀ m ∈ ntBlock2 d K r k l, 1 ≤ |(concreteDigitInt m r : ℝ)| := by
    intro m hm
    have ha := (hfacts m hm).2.1
    have h2k : ((2^k:ℕ):ℤ) ≤ |concreteDigitInt m r| := (Finset.mem_filter.mp ha).2.1
    have h1k : (1:ℤ) ≤ ((2^k:ℕ):ℤ) := by exact_mod_cast Nat.one_le_two_pow
    have hge : (1:ℤ) ≤ |concreteDigitInt m r| := le_trans h1k h2k
    calc (1:ℝ) ≤ (|concreteDigitInt m r| : ℤ) := by exact_mod_cast hge
      _ = |(concreteDigitInt m r : ℝ)| := by rw [Int.cast_abs]
  have hsep : ∀ m ∈ ntBlock2 d K r k l,
      ((r:ℝ)+1) * |(concreteDigitInt m (r+1):ℝ)| ≤ 1/2 * r * |(concreteDigitInt m r:ℝ)| * Pm ∧
      2 * (1/(2*(X:ℝ)) + 2*(K:ℝ)/Pm^(r+2)) < r * |(concreteDigitInt m r:ℝ)| * Pm / (2*Pp^(r+2)) := by
    intro m hm
    have ha1 := hlead1 m hm
    have haK : |(concreteDigitInt m r : ℝ)| ≤ K := by
      have := abs_concreteDigitInt_le m r; rw [← Int.cast_abs]; exact_mod_cast this
    have hbK : |(concreteDigitInt m (r+1) : ℝ)| ≤ K := by
      have := abs_concreteDigitInt_le m (r+1); rw [← Int.cast_abs]; exact_mod_cast this
    have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hKnn : (0:ℝ) ≤ K := by positivity
    refine ⟨?_, ?_⟩
    · nlinarith [ha1, haK, hbK, hrR, hPmK, hPm,
        mul_nonneg (sub_nonneg.mpr ha1) (mul_nonneg hPm.le (by linarith : (0:ℝ) ≤ r))]
    · have hPppos : (0:ℝ) < Pp := lt_of_lt_of_le hPm hPmp
      have hmono : (r:ℝ) * Pm / (2*Pp^(r+2)) ≤ r * |(concreteDigitInt m r:ℝ)| * Pm / (2*Pp^(r+2)) := by
        gcongr
        nlinarith [ha1, mul_nonneg (by exact_mod_cast Nat.zero_le r : (0:ℝ) ≤ (r:ℝ)) hPm.le]
      linarith [hsep2, hmono]
  have harc : ∀ target : ℝ, ((P ×ˢ ntBlock2 d K r k l).filter (fun pm =>
      |boxFreq pm.1 d K pm.2 - target| ≤ 1 / (2 * (X:ℝ)))).card ≤ R := by
    intro target
    exact block_arc_card_le X hX P d K (ntBlock2 d K r k l) r hr Pm Pp (2*(K:ℝ)/Pm^(r+2))
      hPm hPmp (by positivity) A B
      (fun p hp => (hprimeP p hp).two_le) hpK hpd hrange
      (fun m hm => (hfacts m hm).1)
      (fun m hm => ⟨(hfacts m hm).2.1, (hfacts m hm).2.2⟩)
      hlead1 hsep
      (fun p hp => by
        have hple : Pm ≤ (p:ℝ) := (hrange p hp).1
        have hpow : Pm^(r+2) ≤ (p:ℝ)^(r+2) := by gcongr
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
      target
  have hmem : ∀ p ∈ P, ∀ m ∈ ntBlock2 d K r k l,
      -(1/8) ≤ boxFreq p d K m ∧ boxFreq p d K m < -(1/8) + 1/4 := by
    intro p hp m _
    have hb := hwin p hp m
    rw [abs_lt] at hb
    obtain ⟨hb1, hb2⟩ := hb
    constructor
    · linarith
    · linarith
  have hpacket := block_packet_l2X_le X hX P d K (ntBlock2 d K r k l) (1/100) R hR
    (-(1/8)) (1/4) (by norm_num) hmem harc
  refine le_trans hpacket ?_
  set energy := concreteModeEnergy (1/100) d K (ntBlock2 d K r k l) with hEdef
  set ad := StripMinorant.Ad (1/100) d with haddef
  set U1 := normalizedDyadicEnergy (1/100) (r-1) K (2^k) with hU1def
  set U2 := normalizedDyadicEnergy (1/100) r K (2^l) with hU2def
  have hU1nn : 0 ≤ U1 := normalizedDyadicEnergy_nonneg _ (by norm_num) (by norm_num) _ _ _
  have hU2nn : 0 ≤ U2 := normalizedDyadicEnergy_nonneg _ (by norm_num) (by norm_num) _ _ _
  have hadpos : 0 < ad := StripMinorant.Ad_pos (by norm_num) (by norm_num) d
  have hpcnn : 0 ≤ (P.card:ℝ) := by positivity
  have hEnn : 0 ≤ energy := concreteModeEnergy_nonneg _ _ _ _
  have hca : (A.card:ℝ) ≤ 2*(2^k:ℝ) := by
    have := card_digitMagnitudeBlock_le K (2^k); rw [hAdef]; exact_mod_cast this
  have hcb : (B.card:ℝ) ≤ 2*(2^l:ℝ) := by
    have := card_digitMagnitudeBlock_le K (2^l); rw [hBdef]; exact_mod_cast this
  have hRle : (R:ℝ) ≤ 12*(2^k:ℝ)*(2^l:ℝ) := by
    rw [hRdef]; push_cast
    nlinarith [hca, hcb, (Nat.cast_nonneg A.card : (0:ℝ) ≤ (A.card:ℝ)),
      (Nat.cast_nonneg B.card : (0:ℝ) ≤ (B.card:ℝ)),
      pow_nonneg (by norm_num:(0:ℝ)≤2) k, pow_nonneg (by norm_num:(0:ℝ)≤2) l]
  have e_energy : energy ≤ (1/2)^(r-1) * (ad * U1 * U2) :=
    ntBlock2_energy_le (1/100) (by norm_num) (by norm_num) d K r k l hr hrd
  have hLHSnn : 0 ≤ Real.sqrt ((R:ℝ)*(1+2*π))*Real.sqrt ((P.card:ℝ)*energy) := by positivity
  have htarnn : 0 ≤ Real.sqrt (24*(1+2*π)*M)*((Real.sqrt (1/2))^(r-1)*
      (Real.sqrt ((2^k:ℝ)*U1)*Real.sqrt ((2^l:ℝ)*U2))) := by positivity
  have hsqh : ((Real.sqrt (1/2))^(r-1))^2 = (1/2:ℝ)^(r-1) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hsq : (Real.sqrt ((R:ℝ)*(1+2*π))*Real.sqrt ((P.card:ℝ)*energy))^2
      ≤ (Real.sqrt (24*(1+2*π)*M)*((Real.sqrt (1/2))^(r-1)*
          (Real.sqrt ((2^k:ℝ)*U1)*Real.sqrt ((2^l:ℝ)*U2))))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsqh]
    have s1 : (P.card:ℝ)*energy ≤ (P.card:ℝ)*((1/2)^(r-1)*(ad*U1*U2)) :=
      mul_le_mul_of_nonneg_left e_energy hpcnn
    have s2 : (R:ℝ)*(1+2*π)*((P.card:ℝ)*energy)
        ≤ (R:ℝ)*(1+2*π)*((P.card:ℝ)*((1/2)^(r-1)*(ad*U1*U2))) :=
      mul_le_mul_of_nonneg_left s1 (by positivity)
    refine le_trans s2 ?_
    have hG : 0 ≤ (1+2*π)*(1/2:ℝ)^(r-1)*U1*U2 := by positivity
    have hRpcAd : (R:ℝ)*((P.card:ℝ)*ad) ≤ 12*(2^k:ℝ)*(2^l:ℝ)*(2*M) := by
      have h1 : (R:ℝ)*((P.card:ℝ)*ad) ≤ (12*(2^k:ℝ)*(2^l:ℝ))*((P.card:ℝ)*ad) :=
        mul_le_mul_of_nonneg_right hRle (by positivity)
      have h2 : (12*(2^k:ℝ)*(2^l:ℝ))*((P.card:ℝ)*ad) ≤ (12*(2^k:ℝ)*(2^l:ℝ))*(2*M) :=
        mul_le_mul_of_nonneg_left hsand (by positivity)
      linarith
    have final : (R:ℝ)*(1+2*π)*((P.card:ℝ)*((1/2)^(r-1)*(ad*U1*U2)))
        = ((1+2*π)*(1/2:ℝ)^(r-1)*U1*U2) * ((R:ℝ)*((P.card:ℝ)*ad)) := by ring
    rw [final]
    refine le_trans (mul_le_mul_of_nonneg_left hRpcAd hG) ?_
    apply le_of_eq; ring
  have hfin := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hLHSnn, Real.sqrt_sq htarnn] at hfin

/-- **Per-block `L²`, `b=0` block.**  As `block2_l2X_le` with the successor
coordinate pinned to `0` (single-coordinate weight). -/
theorem block0_l2X_le
    (X : ℕ) (hX : 1 ≤ X) (P : Finset ℕ) (d K : ℕ) (Pm Pp M : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (hprimeP : ∀ p ∈ P, p.Prime)
    (hpK : ∀ p ∈ P, 2 * K < p)
    (hpd : ∀ p ∈ P, p ^ d ≤ 2 * X)
    (hrange : ∀ p ∈ P, (p : ℝ) ∈ Set.Icc Pm Pp)
    (hwin : ∀ p ∈ P, ∀ m : FourierIndex d K, |boxFreq p d K m| < 1 / 8)
    (hsand : (P.card : ℝ) * StripMinorant.Ad (1 / 100) d ≤ 2 * M) (hMnn : 0 ≤ M)
    (r k : ℕ) (hr : 1 ≤ r) (hrd : r + 1 ≤ d)
    (hsep2 : 2 * (1 / (2 * (X : ℝ)) + 2 * (K : ℝ) / Pm ^ (r + 2)) <
        (r : ℝ) * Pm / (2 * Pp ^ (r + 2))) :
    l2X X (fun n => ‖∑ p ∈ P, ∑ m ∈ ntBlock0 d K r k,
        boxCoeff (1 / 100) d K m * expChar ((n : ℝ) * boxFreq p d K m)‖)
      ≤ Real.sqrt (24 * (1 + 2 * Real.pi) * M) * ((Real.sqrt (1 / 2)) ^ (r - 1) *
          Real.sqrt (((2 : ℕ) ^ k : ℝ) * normalizedDyadicEnergy (1 / 100) (r - 1) K (2 ^ k))) := by
  by_cases hSempty : ntBlock0 d K r k = ∅
  · rw [hSempty]
    simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    have h0 : l2X X (fun _ : ℕ => (0:ℝ)) = 0 := by simp [l2X, avg]
    rw [h0]; positivity
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
  set A := digitMagnitudeBlock K (2^k) with hAdef
  obtain ⟨_, hm0A, hm0B⟩ := ntBlock0_facts d K r k hr hrd m0 hm0
  have hAcard : 1 ≤ A.card := Finset.card_pos.mpr ⟨_, hm0A⟩
  set R := 3 * (A.card * ({(0:ℤ)} : Finset ℤ).card) with hRdef
  have hR : 1 ≤ R := by rw [hRdef]; simp; omega
  have hfacts := fun m (hm : m ∈ ntBlock0 d K r k) => ntBlock0_facts d K r k hr hrd m hm
  have hlead1 : ∀ m ∈ ntBlock0 d K r k, 1 ≤ |(concreteDigitInt m r : ℝ)| := by
    intro m hm
    have ha := (hfacts m hm).2.1
    have h2k : ((2^k:ℕ):ℤ) ≤ |concreteDigitInt m r| := (Finset.mem_filter.mp ha).2.1
    have h1k : (1:ℤ) ≤ ((2^k:ℕ):ℤ) := by exact_mod_cast Nat.one_le_two_pow
    have hge : (1:ℤ) ≤ |concreteDigitInt m r| := le_trans h1k h2k
    calc (1:ℝ) ≤ (|concreteDigitInt m r| : ℤ) := by exact_mod_cast hge
      _ = |(concreteDigitInt m r : ℝ)| := by rw [Int.cast_abs]
  have hsep : ∀ m ∈ ntBlock0 d K r k,
      ((r:ℝ)+1) * |(concreteDigitInt m (r+1):ℝ)| ≤ 1/2 * r * |(concreteDigitInt m r:ℝ)| * Pm ∧
      2 * (1/(2*(X:ℝ)) + 2*(K:ℝ)/Pm^(r+2)) < r * |(concreteDigitInt m r:ℝ)| * Pm / (2*Pp^(r+2)) := by
    intro m hm
    have ha1 := hlead1 m hm
    have hb0 : concreteDigitInt m (r+1) = 0 := (hfacts m hm).2.2
    have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
    refine ⟨?_, ?_⟩
    · rw [hb0]; push_cast; simp only [abs_zero, mul_zero]
      positivity
    · have hPppos : (0:ℝ) < Pp := lt_of_lt_of_le hPm hPmp
      have hmono : (r:ℝ) * Pm / (2*Pp^(r+2)) ≤ r * |(concreteDigitInt m r:ℝ)| * Pm / (2*Pp^(r+2)) := by
        gcongr
        nlinarith [ha1, mul_nonneg (by exact_mod_cast Nat.zero_le r : (0:ℝ) ≤ (r:ℝ)) hPm.le]
      linarith [hsep2, hmono]
  have harc : ∀ target : ℝ, ((P ×ˢ ntBlock0 d K r k).filter (fun pm =>
      |boxFreq pm.1 d K pm.2 - target| ≤ 1 / (2 * (X:ℝ)))).card ≤ R := by
    intro target
    exact block_arc_card_le X hX P d K (ntBlock0 d K r k) r hr Pm Pp (2*(K:ℝ)/Pm^(r+2))
      hPm hPmp (by positivity) A {(0:ℤ)}
      (fun p hp => (hprimeP p hp).two_le) hpK hpd hrange
      (fun m hm => (hfacts m hm).1)
      (fun m hm => ⟨(hfacts m hm).2.1, by rw [(hfacts m hm).2.2]; simp⟩)
      hlead1 hsep
      (fun p hp => by
        have hple : Pm ≤ (p:ℝ) := (hrange p hp).1
        have hpow : Pm^(r+2) ≤ (p:ℝ)^(r+2) := by gcongr
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
      target
  have hmem : ∀ p ∈ P, ∀ m ∈ ntBlock0 d K r k,
      -(1/8) ≤ boxFreq p d K m ∧ boxFreq p d K m < -(1/8) + 1/4 := by
    intro p hp m _
    have hb := hwin p hp m
    rw [abs_lt] at hb
    obtain ⟨hb1, hb2⟩ := hb
    constructor
    · linarith
    · linarith
  have hpacket := block_packet_l2X_le X hX P d K (ntBlock0 d K r k) (1/100) R hR
    (-(1/8)) (1/4) (by norm_num) hmem harc
  refine le_trans hpacket ?_
  set energy := concreteModeEnergy (1/100) d K (ntBlock0 d K r k) with hEdef
  set ad := StripMinorant.Ad (1/100) d with haddef
  set U1 := normalizedDyadicEnergy (1/100) (r-1) K (2^k) with hU1def
  have hU1nn : 0 ≤ U1 := normalizedDyadicEnergy_nonneg _ (by norm_num) (by norm_num) _ _ _
  have hadpos : 0 < ad := StripMinorant.Ad_pos (by norm_num) (by norm_num) d
  have hpcnn : 0 ≤ (P.card:ℝ) := by positivity
  have hEnn : 0 ≤ energy := concreteModeEnergy_nonneg _ _ _ _
  have hca : (A.card:ℝ) ≤ 2*(2^k:ℝ) := by
    have := card_digitMagnitudeBlock_le K (2^k); rw [hAdef]; exact_mod_cast this
  have hRle : (R:ℝ) ≤ 12*(2^k:ℝ) := by
    rw [hRdef]; simp only [Finset.card_singleton, mul_one]; push_cast
    nlinarith [hca, (Nat.cast_nonneg A.card : (0:ℝ) ≤ (A.card:ℝ)),
      pow_nonneg (by norm_num:(0:ℝ)≤2) k]
  have e_energy : energy ≤ (1/2)^(r-1) * (ad * U1) :=
    ntBlock0_energy_le (1/100) (by norm_num) (by norm_num) d K r k hr hrd
  have hLHSnn : 0 ≤ Real.sqrt ((R:ℝ)*(1+2*π))*Real.sqrt ((P.card:ℝ)*energy) := by positivity
  have htarnn : 0 ≤ Real.sqrt (24*(1+2*π)*M)*((Real.sqrt (1/2))^(r-1)*
      Real.sqrt ((2^k:ℝ)*U1)) := by positivity
  have hsqh : ((Real.sqrt (1/2))^(r-1))^2 = (1/2:ℝ)^(r-1) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hsq : (Real.sqrt ((R:ℝ)*(1+2*π))*Real.sqrt ((P.card:ℝ)*energy))^2
      ≤ (Real.sqrt (24*(1+2*π)*M)*((Real.sqrt (1/2))^(r-1)*
          Real.sqrt ((2^k:ℝ)*U1)))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsqh]
    have s1 : (P.card:ℝ)*energy ≤ (P.card:ℝ)*((1/2)^(r-1)*(ad*U1)) :=
      mul_le_mul_of_nonneg_left e_energy hpcnn
    have s2 : (R:ℝ)*(1+2*π)*((P.card:ℝ)*energy)
        ≤ (R:ℝ)*(1+2*π)*((P.card:ℝ)*((1/2)^(r-1)*(ad*U1))) :=
      mul_le_mul_of_nonneg_left s1 (by positivity)
    refine le_trans s2 ?_
    have hG : 0 ≤ (1+2*π)*(1/2:ℝ)^(r-1)*U1 := by positivity
    have hRpcAd : (R:ℝ)*((P.card:ℝ)*ad) ≤ 12*(2^k:ℝ)*(2*M) := by
      have h1 : (R:ℝ)*((P.card:ℝ)*ad) ≤ (12*(2^k:ℝ))*((P.card:ℝ)*ad) :=
        mul_le_mul_of_nonneg_right hRle (by positivity)
      have h2 : (12*(2^k:ℝ))*((P.card:ℝ)*ad) ≤ (12*(2^k:ℝ))*(2*M) :=
        mul_le_mul_of_nonneg_left hsand (by positivity)
      linarith
    have final : (R:ℝ)*(1+2*π)*((P.card:ℝ)*((1/2)^(r-1)*(ad*U1)))
        = ((1+2*π)*(1/2:ℝ)^(r-1)*U1) * ((R:ℝ)*((P.card:ℝ)*ad)) := by ring
    rw [final]
    refine le_trans (mul_le_mul_of_nonneg_left hRpcAd hG) ?_
    apply le_of_eq; ring
  have hfin := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hLHSnn, Real.sqrt_sq htarnn] at hfin

/-- Dyadic exponent uniqueness: an integer digit lies in at most one dyadic
magnitude block. -/
theorem dMB_dyadic_unique (K k k' : ℕ) (a : ℤ) (h : a ∈ digitMagnitudeBlock K (2^k))
    (h' : a ∈ digitMagnitudeBlock K (2^k')) : k = k' := by
  unfold digitMagnitudeBlock at h h'
  rw [Finset.mem_filter] at h h'
  obtain ⟨_, hk1, hk2⟩ := h
  obtain ⟨_, hk1', hk2'⟩ := h'
  have hk2'' : |a| < 2^(k+1) := by
    have he : ((2 * 2^k : ℕ):ℤ) = 2^(k+1) := by push_cast; ring
    rw [← he]; exact_mod_cast hk2
  have hk2''' : |a| < 2^(k'+1) := by
    have he : ((2 * 2^k' : ℕ):ℤ) = 2^(k'+1) := by push_cast; ring
    rw [← he]; exact_mod_cast hk2'
  have hk1c : (2:ℤ)^k ≤ |a| := by exact_mod_cast hk1
  have hk1c' : (2:ℤ)^k' ≤ |a| := by exact_mod_cast hk1'
  by_contra hne
  rcases Nat.lt_or_ge k k' with hlt | hge
  · have : (2:ℤ)^(k+1) ≤ 2^k' := by apply pow_le_pow_right₀ (by norm_num); omega
    linarith
  · have hlt' : k' < k := by omega
    have : (2:ℤ)^(k'+1) ≤ 2^k := by apply pow_le_pow_right₀ (by norm_num); omega
    linarith

/-- Every member of `ntBlock2` is a paper-nonterminal mode. -/
theorem ntBlock2_subset_modes (d K r k l : ℕ) (hr : 1 ≤ r) (hrd : r < d) :
    ntBlock2 d K r k l ⊆ paperNonterminalModes d K := by
  intro m hm
  obtain ⟨⟨hm0, hlead, _⟩, _, _⟩ := ntBlock2_facts d K r k l hr (by omega) m hm
  rw [mem_paperNonterminalModes_iff]
  exact ⟨hm0, by rw [hlead]; exact hrd⟩

/-- Every member of `ntBlock0` is a paper-nonterminal mode. -/
theorem ntBlock0_subset_modes (d K r k : ℕ) (hr : 1 ≤ r) (hrd : r < d) :
    ntBlock0 d K r k ⊆ paperNonterminalModes d K := by
  intro m hm
  obtain ⟨⟨hm0, hlead, _⟩, _, _⟩ := ntBlock0_facts d K r k hr (by omega) m hm
  rw [mem_paperNonterminalModes_iff]
  exact ⟨hm0, by rw [hlead]; exact hrd⟩

/-- Coverage: a nonterminal mode with nonzero successor digit lies in its
canonical two-coordinate block. -/
theorem mem_ntBlock2_cover (d K r : ℕ) (m : FourierIndex d K) (hm0 : m ≠ zeroFourierIndex d K)
    (hlead : (firstNonzero m hm0).1 + 1 = r) (hrd : r < d)
    (hnext : fourierDigit m ⟨r, by omega⟩ ≠ 0) :
    m ∈ ntBlock2 d K r (Nat.log 2 (fourierDigit m ⟨r-1, by omega⟩).natAbs)
        (Nat.log 2 (fourierDigit m ⟨r, by omega⟩).natAbs) := by
  have hlnz : fourierDigit m ⟨r-1, by omega⟩ ≠ 0 := by
    have hh : (⟨r-1, by omega⟩ : Fin d) = firstNonzero m hm0 := by apply Fin.ext; simp; omega
    rw [hh]; exact fourierDigit_firstNonzero_ne m hm0
  unfold ntBlock2
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i
  unfold ntBlockConstraint
  split_ifs with h1 h2 h3
  · simp only [Finset.mem_singleton]
    have hlt : i < firstNonzero m hm0 := by rw [Fin.lt_def]; omega
    exact fourierDigit_eq_zero_before_first m hm0 i hlt
  · have hi : i = ⟨r-1, by omega⟩ := by apply Fin.ext; simp; omega
    rw [hi]
    have := fourierDigit_mem_canonical_dyadic_block m ⟨r-1, by omega⟩ hlnz
    unfold digitDyadicLower at this; exact this
  · have hi : i = ⟨r, by omega⟩ := by apply Fin.ext; simp; omega
    rw [hi]
    have := fourierDigit_mem_canonical_dyadic_block m ⟨r, by omega⟩ hnext
    unfold digitDyadicLower at this; exact this
  · simp only [Finset.mem_Icc]
    have := abs_fourierDigit_le m i; rw [abs_le] at this; exact this

/-- Coverage: a nonterminal mode with zero successor digit lies in its canonical
`b=0` block. -/
theorem mem_ntBlock0_cover (d K r : ℕ) (m : FourierIndex d K) (hm0 : m ≠ zeroFourierIndex d K)
    (hlead : (firstNonzero m hm0).1 + 1 = r) (hrd : r < d)
    (hnext : fourierDigit m ⟨r, by omega⟩ = 0) :
    m ∈ ntBlock0 d K r (Nat.log 2 (fourierDigit m ⟨r-1, by omega⟩).natAbs) := by
  have hlnz : fourierDigit m ⟨r-1, by omega⟩ ≠ 0 := by
    have hh : (⟨r-1, by omega⟩ : Fin d) = firstNonzero m hm0 := by apply Fin.ext; simp; omega
    rw [hh]; exact fourierDigit_firstNonzero_ne m hm0
  unfold ntBlock0
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i
  unfold ntBlockConstraint0
  split_ifs with h1 h2 h3
  · simp only [Finset.mem_singleton]
    have hlt : i < firstNonzero m hm0 := by rw [Fin.lt_def]; omega
    exact fourierDigit_eq_zero_before_first m hm0 i hlt
  · have hi : i = ⟨r-1, by omega⟩ := by apply Fin.ext; simp; omega
    rw [hi]
    have := fourierDigit_mem_canonical_dyadic_block m ⟨r-1, by omega⟩ hlnz
    unfold digitDyadicLower at this; exact this
  · simp only [Finset.mem_singleton]
    have hi : i = ⟨r, by omega⟩ := by apply Fin.ext; simp; omega
    rw [hi]; exact hnext
  · simp only [Finset.mem_Icc]
    have := abs_fourierDigit_le m i; rw [abs_le] at this; exact this

/-- **Partition of the nonterminal family by leading coordinate and dyadic
class.**  Every paper-nonterminal mode lies in exactly one refined block
`ntBlock2 d K r k l` (`b≠ 0`) or `ntBlock0 d K r k` (`b=0`), with leading
coordinate `r ∈ [1,d)` and dyadic classes `2^k, 2^l` of its two leading digits,
provided `q` is large enough (`K < 2^{q+1}`) to cover all digit magnitudes. -/
theorem nonterminal_partition_sum (d K q : ℕ) (hK : K < 2 ^ (q + 1))
    {R : Type*} [AddCommMonoid R] (g : FourierIndex d K → R) :
    ∑ m ∈ paperNonterminalModes d K, g m
      = (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (q + 1),
           ∑ l ∈ Finset.range (q + 1), ∑ m ∈ ntBlock2 d K r k l, g m)
      + (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (q + 1),
           ∑ m ∈ ntBlock0 d K r k, g m) := by
  classical
  set I2 := (Finset.Ico 1 d) ×ˢ (Finset.range (q+1)) ×ˢ (Finset.range (q+1)) with hI2def
  set I0 := (Finset.Ico 1 d) ×ˢ (Finset.range (q+1)) with hI0def
  set B2 := I2.biUnion (fun x => ntBlock2 d K x.1 x.2.1 x.2.2) with hB2def
  set B0 := I0.biUnion (fun x => ntBlock0 d K x.1 x.2) with hB0def
  have hmemI2 : ∀ x : ℕ×ℕ×ℕ, x ∈ I2 ↔ (1 ≤ x.1 ∧ x.1 < d) ∧ x.2.1 < q+1 ∧ x.2.2 < q+1 := by
    intro x; rw [hI2def]; simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
  have hmemI0 : ∀ x : ℕ×ℕ, x ∈ I0 ↔ (1 ≤ x.1 ∧ x.1 < d) ∧ x.2 < q+1 := by
    intro x; rw [hI0def]; simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
  have hdisj2 : (↑I2 : Set (ℕ×ℕ×ℕ)).PairwiseDisjoint
      (fun x => ntBlock2 d K x.1 x.2.1 x.2.2) := by
    intro x hx y hy hne
    rw [Finset.mem_coe, hmemI2] at hx hy
    rw [Function.onFun, Finset.disjoint_left]
    intro m hmx hmy
    obtain ⟨⟨hm0x, hlx, _⟩, hax, hbx⟩ := ntBlock2_facts d K x.1 x.2.1 x.2.2 hx.1.1 (by omega) m hmx
    obtain ⟨⟨hm0y, hly, _⟩, hay, hby⟩ := ntBlock2_facts d K y.1 y.2.1 y.2.2 hy.1.1 (by omega) m hmy
    have hr : x.1 = y.1 := by rw [← hlx, ← hly]
    rw [← hr] at hay hby
    have hk : x.2.1 = y.2.1 := dMB_dyadic_unique K _ _ _ hax hay
    have hl : x.2.2 = y.2.2 := dMB_dyadic_unique K _ _ _ hbx hby
    exact hne (Prod.ext hr (Prod.ext hk hl))
  have hdisj0 : (↑I0 : Set (ℕ×ℕ)).PairwiseDisjoint (fun x => ntBlock0 d K x.1 x.2) := by
    intro x hx y hy hne
    rw [Finset.mem_coe, hmemI0] at hx hy
    rw [Function.onFun, Finset.disjoint_left]
    intro m hmx hmy
    obtain ⟨⟨hm0x, hlx, _⟩, hax, _⟩ := ntBlock0_facts d K x.1 x.2 hx.1.1 (by omega) m hmx
    obtain ⟨⟨hm0y, hly, _⟩, hay, _⟩ := ntBlock0_facts d K y.1 y.2 hy.1.1 (by omega) m hmy
    have hr : x.1 = y.1 := by rw [← hlx, ← hly]
    rw [← hr] at hay
    have hk : x.2 = y.2 := dMB_dyadic_unique K _ _ _ hax hay
    exact hne (Prod.ext hr hk)
  have key2 : (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (q + 1),
        ∑ l ∈ Finset.range (q + 1), ∑ m ∈ ntBlock2 d K r k l, g m) = ∑ m ∈ B2, g m := by
    rw [hB2def, Finset.sum_biUnion hdisj2, hI2def, Finset.sum_product]
    apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_product]
  have key0 : (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (q + 1),
        ∑ m ∈ ntBlock0 d K r k, g m) = ∑ m ∈ B0, g m := by
    rw [hB0def, Finset.sum_biUnion hdisj0, hI0def, Finset.sum_product]
  have hB2B0 : Disjoint B2 B0 := by
    rw [Finset.disjoint_left]
    intro m hmB2 hmB0
    rw [hB2def, Finset.mem_biUnion] at hmB2
    rw [hB0def, Finset.mem_biUnion] at hmB0
    obtain ⟨x, hx, hmx⟩ := hmB2
    obtain ⟨y, hy, hmy⟩ := hmB0
    rw [hmemI2] at hx; rw [hmemI0] at hy
    obtain ⟨⟨hm0x, hlx, _⟩, _, hbx⟩ := ntBlock2_facts d K x.1 x.2.1 x.2.2 hx.1.1 (by omega) m hmx
    obtain ⟨⟨hm0y, hly, _⟩, _, hby⟩ := ntBlock0_facts d K y.1 y.2 hy.1.1 (by omega) m hmy
    have hr : x.1 = y.1 := by rw [← hlx, ← hly]
    rw [← hr] at hby
    -- hbx : concreteDigitInt m (x.1+1) ∈ dMB(2^x.2.2); hby : concreteDigitInt m (x.1+1) = 0
    have h2k : ((2^x.2.2:ℕ):ℤ) ≤ |concreteDigitInt m (x.1+1)| := (Finset.mem_filter.mp hbx).2.1
    rw [hby] at h2k; simp only [abs_zero] at h2k
    have h1k : (1:ℤ) ≤ ((2^x.2.2:ℕ):ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  have hcover : paperNonterminalModes d K = B2 ∪ B0 := by
    apply subset_antisymm
    · intro m hm
      rw [mem_paperNonterminalModes_iff] at hm
      obtain ⟨hm0, hfn⟩ := hm
      set r := (firstNonzero m hm0).1 + 1 with hrdef
      have hrd : r < d := hfn
      have hr1 : 1 ≤ r := by omega
      have hlead : (firstNonzero m hm0).1 + 1 = r := rfl
      have hkb : Nat.log 2 (fourierDigit m ⟨r-1, by omega⟩).natAbs < q + 1 := by
        have hh1 := digit_log_le_cutoff_log (abs_fourierDigit_le m ⟨r-1, by omega⟩)
        have hh2 : Nat.log 2 K < q + 1 := by
          rcases eq_or_ne K 0 with h | h
          · simp [h]
          · exact Nat.log_lt_of_lt_pow h hK
        omega
      by_cases hnext : fourierDigit m ⟨r, by omega⟩ = 0
      · refine Finset.mem_union_right _ ?_
        rw [hB0def, Finset.mem_biUnion]
        refine ⟨(r, Nat.log 2 (fourierDigit m ⟨r-1, by omega⟩).natAbs), ?_, ?_⟩
        · rw [hmemI0]; exact ⟨⟨hr1, hrd⟩, hkb⟩
        · exact mem_ntBlock0_cover d K r m hm0 hlead hrd hnext
      · refine Finset.mem_union_left _ ?_
        rw [hB2def, Finset.mem_biUnion]
        have hlb : Nat.log 2 (fourierDigit m ⟨r, by omega⟩).natAbs < q + 1 := by
          have hh1 := digit_log_le_cutoff_log (abs_fourierDigit_le m ⟨r, by omega⟩)
          have hh2 : Nat.log 2 K < q + 1 := by
            rcases eq_or_ne K 0 with h | h
            · simp [h]
            · exact Nat.log_lt_of_lt_pow h hK
          omega
        refine ⟨(r, Nat.log 2 (fourierDigit m ⟨r-1, by omega⟩).natAbs,
            Nat.log 2 (fourierDigit m ⟨r, by omega⟩).natAbs), ?_, ?_⟩
        · rw [hmemI2]; exact ⟨⟨hr1, hrd⟩, hkb, hlb⟩
        · exact mem_ntBlock2_cover d K r m hm0 hlead hrd hnext
    · apply Finset.union_subset
      · intro m hm
        rw [hB2def, Finset.mem_biUnion] at hm
        obtain ⟨x, hx, hmx⟩ := hm
        rw [hmemI2] at hx
        exact ntBlock2_subset_modes d K x.1 x.2.1 x.2.2 hx.1.1 hx.1.2 hmx
      · intro m hm
        rw [hB0def, Finset.mem_biUnion] at hm
        obtain ⟨x, hx, hmx⟩ := hm
        rw [hmemI0] at hx
        exact ntBlock0_subset_modes d K x.1 x.2 hx.1.1 hx.1.2 hmx
  rw [key2, key0, ← Finset.sum_union hB2B0, ← hcover]

/-- **Per-coordinate dyadic weight-sum majorant.**  The dyadic packet-weight
sum of a single coordinate grows at most polynomially in the coordinate index,
uniformly in the Fourier cutoff `K` and the truncation depth `q`.  (The bump
smoothing `ε_i ∼ i⁻²` makes the Fourier-decay constant polynomial in `i`.) -/
theorem coordCoeffEnergy_orderK_bound (i K M : ℕ) (hM : 0 < M) (a : ℤ)
    (ha : a ∈ digitMagnitudeBlock K M) (cc : ℝ)
    (hcceq : cc = 1/2 * (StripMinorant.epsj (1/100) (i+1))⁻¹^3 * StripMinorant.bump0DerivSup 2) :
    coordinateCoeffEnergy (1/100) i a ≤ cc^2/(2*Real.pi)^4/(M:ℝ)^4 := by
  set ε := StripMinorant.epsj (1/100) (i+1) with hε
  have hεpos : 0 < ε := by rw [hε]; unfold StripMinorant.epsj; positivity
  have hεle : ε ≤ 1/20 := by
    rw [hε]; unfold StripMinorant.epsj
    rw [div_le_iff₀ (by positivity)]; push_cast
    nlinarith [(by positivity : (0:ℝ) ≤ (i:ℝ)), sq_nonneg ((i:ℝ)+2)]
  have hmem := Finset.mem_filter.mp ha
  have hMa : (M:ℤ) ≤ |a| := hmem.2.1
  have hMR : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have haM : (M:ℝ) ≤ |(a:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hMa
  have hapos : (0:ℝ) < |(a:ℝ)| := lt_of_lt_of_le (by linarith) haM
  have ha0 : a ≠ 0 := by
    rintro rfl; simp only [Int.cast_zero, abs_zero] at hapos; exact lt_irrefl _ hapos
  have hb := phiCoeff_norm_le_orderK ε hεpos hεle 2 a ha0
  have hbcc : ‖phiCoeff ε a‖ ≤ cc / (2*Real.pi*|(a:ℝ)|)^2 := by rw [hcceq]; convert hb using 3
  unfold coordinateCoeffEnergy
  rw [← hε]
  have hnn : 0 ≤ ‖phiCoeff ε a‖ := norm_nonneg _
  have step1 : ‖phiCoeff ε a‖^2 ≤ (cc/(2*Real.pi*|(a:ℝ)|)^2)^2 := pow_le_pow_left₀ hnn hbcc 2
  refine le_trans step1 ?_
  rw [div_pow, div_div]
  gcongr
  have heq : ((2*Real.pi*|(a:ℝ)|)^2)^2 = (2*Real.pi)^4 * |(a:ℝ)|^4 := by ring
  rw [heq]
  have hple : (M:ℝ)^4 ≤ |(a:ℝ)|^4 := pow_le_pow_left₀ (by linarith) haM 4
  nlinarith [hple, Real.pi_pos, pow_pos (by positivity : (0:ℝ) < 2*Real.pi) 4]

theorem coordinate_weightSum_poly_le :
    ∃ (B p : ℝ), 0 ≤ B ∧ 0 ≤ p ∧ ∀ (i K q : ℕ),
      ∑ k ∈ Finset.range (q + 1),
        Real.sqrt (((2 : ℕ) ^ k : ℝ) * normalizedDyadicEnergy (1 / 100) i K (2 ^ k))
        ≤ B * ((i : ℝ) + 2) ^ p := by
  set B2 := StripMinorant.bump0DerivSup 2 with hB2def
  have hB2nn : (0:ℝ) ≤ B2 := StripMinorant.bump0DerivSup_nonneg 2
  refine ⟨Real.sqrt 5 * 10000^3 * B2 / (2*Real.pi)^2, 6, by positivity, by norm_num, ?_⟩
  intro i K q
  set ε := StripMinorant.epsj (1/100) (i+1) with hε
  have hεpos : 0 < ε := by rw [hε]; unfold StripMinorant.epsj; positivity
  have hinv : ε⁻¹ = 10000*((i:ℝ)+2)^2 := by
    rw [hε]; unfold StripMinorant.epsj; rw [inv_div]; push_cast; ring
  set cc := 1/2 * ε⁻¹^3 * B2 with hccdef
  have hccnn : 0 ≤ cc := by rw [hccdef]; have : 0 < ε⁻¹ := inv_pos.mpr hεpos; positivity
  have hccval : cc = 1/2 * (10000*((i:ℝ)+2)^2)^3 * B2 := by rw [hccdef, hinv]
  have hcde : ∀ M:ℕ, 0<M → coordinateDyadicEnergy (1/100) i K M ≤ 2*cc^2/(2*Real.pi)^4/(M:ℝ)^3 := by
    intro M hM
    unfold coordinateDyadicEnergy
    have hcard : (digitMagnitudeBlock K M).card ≤ 2*M := card_digitMagnitudeBlock_le K M
    have hconst : 0 ≤ cc^2/(2*Real.pi)^4/(M:ℝ)^4 := by positivity
    calc ∑ a ∈ digitMagnitudeBlock K M, coordinateCoeffEnergy (1/100) i a
        ≤ ∑ a ∈ digitMagnitudeBlock K M, cc^2/(2*Real.pi)^4/(M:ℝ)^4 :=
          Finset.sum_le_sum (fun a ha => coordCoeffEnergy_orderK_bound i K M hM a ha cc hccdef)
      _ = (digitMagnitudeBlock K M).card * (cc^2/(2*Real.pi)^4/(M:ℝ)^4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2*M : ℕ) * (cc^2/(2*Real.pi)^4/(M:ℝ)^4) := by
          apply mul_le_mul_of_nonneg_right _ hconst; exact_mod_cast hcard
      _ = 2*cc^2/(2*Real.pi)^4/(M:ℝ)^3 := by
          have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
          push_cast; field_simp
  have haj : (2:ℝ)/5 ≤ StripMinorant.aj (1/100) (i+1) := by
    have hi : (0:ℝ) ≤ (i:ℝ) := by positivity
    have he : StripMinorant.epsj (1/100) (i+1) ≤ 1/40 := by
      unfold StripMinorant.epsj; rw [div_le_iff₀ (by positivity)]; push_cast
      nlinarith [hi, sq_nonneg ((i:ℝ)+2)]
    have h0 : 0 ≤ StripMinorant.epsj (1/100) (i+1) := by unfold StripMinorant.epsj; positivity
    unfold StripMinorant.aj; linarith
  have hnde : ∀ M:ℕ, 0<M → normalizedDyadicEnergy (1/100) i K M ≤ 5*cc^2/(2*Real.pi)^4/(M:ℝ)^3 := by
    intro M hM
    have h1 := hcde M hM
    have hajpos : 0 < StripMinorant.aj (1/100) (i+1) := by linarith [haj]
    set Q := cc^2/(2*Real.pi)^4/(M:ℝ)^3 with hQ
    have hQnn : (0:ℝ) ≤ Q := by rw [hQ]; positivity
    have h1' : coordinateDyadicEnergy (1/100) i K M ≤ 2*Q := by rw [hQ]; convert h1 using 1; ring
    have h5Q : 5*cc^2/(2*Real.pi)^4/(M:ℝ)^3 = 5*Q := by rw [hQ]; ring
    unfold normalizedDyadicEnergy
    rw [div_le_iff₀ hajpos, h5Q]
    nlinarith [h1', mul_nonneg hQnn
      (by linarith [haj] : (0:ℝ) ≤ 5*StripMinorant.aj (1/100) (i+1) - 2)]
  have hk : ∀ k : ℕ, Real.sqrt (((2:ℕ)^k : ℝ) * normalizedDyadicEnergy (1/100) i K (2^k))
      ≤ (Real.sqrt 5 * cc/(2*Real.pi)^2) * (1/2)^k := by
    intro k
    have hMpos : 0 < (2:ℕ)^k := by positivity
    have hb := hnde (2^k) hMpos
    push_cast at hb ⊢
    set W := normalizedDyadicEnergy (1/100) i K (2^k) with hW
    have hpk : (0:ℝ) < (2:ℝ)^k := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt 5 * cc/(2*Real.pi)^2 * (1/2)^k := by positivity
    have hhalf : (1/2:ℝ)^k = 1/(2:ℝ)^k := by rw [div_pow, one_pow]
    have h5 : Real.sqrt 5 ^2 = 5 := Real.sq_sqrt (by norm_num)
    rw [hhalf] at hrhs_nn ⊢
    have key : (2:ℝ)^k * W ≤ (Real.sqrt 5 * cc/(2*Real.pi)^2 * (1/(2:ℝ)^k))^2 := by
      have hstep : (2:ℝ)^k * W ≤ (2:ℝ)^k * (5*cc^2/(2*Real.pi)^4/((2:ℝ)^k)^3) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      refine le_trans hstep ?_
      have hexpand : (Real.sqrt 5 * cc/(2*Real.pi)^2 * (1/(2:ℝ)^k))^2
          = Real.sqrt 5^2 * (cc/(2*Real.pi)^2 * (1/(2:ℝ)^k))^2 := by ring
      rw [hexpand, h5]
      apply le_of_eq
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    refine le_trans (Real.sqrt_le_sqrt key) ?_
    rw [Real.sqrt_sq hrhs_nn]
  have hgeom : ∑ k ∈ Finset.range (q+1), (1/2:ℝ)^k ≤ 2 := by
    have hsummable : Summable (fun k:ℕ => (1/2:ℝ)^k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hle : ∑ k ∈ Finset.range (q+1), (1/2:ℝ)^k ≤ ∑' k, (1/2:ℝ)^k :=
      hsummable.sum_le_tsum _ (fun k _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    norm_num at hle ⊢; linarith [hle]
  have hcoef_nn : 0 ≤ Real.sqrt 5 * cc/(2*Real.pi)^2 := by positivity
  have hsum_le : ∑ k ∈ Finset.range (q + 1),
        Real.sqrt (((2 : ℕ) ^ k : ℝ) * normalizedDyadicEnergy (1 / 100) i K (2 ^ k))
      ≤ (Real.sqrt 5 * cc/(2*Real.pi)^2) * 2 := by
    calc ∑ k ∈ Finset.range (q + 1),
          Real.sqrt (((2 : ℕ) ^ k : ℝ) * normalizedDyadicEnergy (1 / 100) i K (2 ^ k))
        ≤ ∑ k ∈ Finset.range (q+1), (Real.sqrt 5 * cc/(2*Real.pi)^2) * (1/2)^k :=
          Finset.sum_le_sum (fun k _ => hk k)
      _ = (Real.sqrt 5 * cc/(2*Real.pi)^2) * ∑ k ∈ Finset.range (q+1), (1/2:ℝ)^k := by
          rw [Finset.mul_sum]
      _ ≤ (Real.sqrt 5 * cc/(2*Real.pi)^2) * 2 :=
          mul_le_mul_of_nonneg_left hgeom hcoef_nn
  have hrpow : ((i:ℝ)+2)^(6:ℝ) = ((i:ℝ)+2)^(6:ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have heqfin : (Real.sqrt 5 * cc/(2*Real.pi)^2) * 2
      = Real.sqrt 5 * 10000^3 * B2 / (2*Real.pi)^2 * ((i:ℝ)+2)^(6:ℝ) := by
    rw [hccval, hrpow]; ring
  exact le_of_le_of_eq hsum_le heqfin

/-- **Geometric-polynomial summation.**  A polynomially bounded packet factor,
weighted by the geometric decay `(√(1/2))^{r-1}`, has uniformly bounded truncated
Minkowski triple sums.  This is the polynomial-tolerant analogue of
`EnergyCompletion.nonterminal_l2_assembly`, needed because the per-coordinate
weight sums grow polynomially (not logarithmically). -/
theorem geom_poly_sum_bound (B p : ℝ) (hB : 0 ≤ B) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (T : ℕ → ℝ),
      (∀ r, 0 ≤ T r) → (∀ r, T r ≤ B * ((r : ℝ) + 2) ^ p) →
      ∑ r ∈ Finset.Ico 1 d,
        (Real.sqrt (1 / 2)) ^ (r - 1) * (T r * T (r + 1) + T r) ≤ C := by
  set q : ℝ := Real.sqrt (1 / 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hqsq : q ^ 2 = 1 / 2 := by rw [hq]; exact Real.sq_sqrt (by norm_num)
  have hq2 : (1:ℝ) ≤ 2 * q := by nlinarith [hqsq, hq0]
  set N : ℕ := ⌈p⌉₊ with hN
  have hpN : p ≤ (N : ℝ) := Nat.le_ceil p
  have hsummable : ∀ (M c : ℕ), Summable (fun r : ℕ => q ^ r * ((r : ℝ) + c) ^ M) := by
    intro M c
    have hbase : Summable (fun r : ℕ => (r : ℝ) ^ M * q ^ r) :=
      summable_pow_mul_geometric_of_norm_lt_one M (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
    have hgeom : Summable (fun r : ℕ => q ^ r) := summable_geometric_of_lt_one hq0 hq1
    set g : ℕ → ℝ := fun r => (2:ℝ) ^ M * ((r:ℝ)^M * q^r) + (2:ℝ)^M * (c:ℝ)^M * q^r with hg
    have hgsum : Summable g := (hbase.mul_left _).add (hgeom.mul_left _)
    refine Summable.of_nonneg_of_le (fun r => mul_nonneg (pow_nonneg hq0 _) (by positivity)) (fun r => ?_) hgsum
    have hadd : ((r:ℝ) + c) ^ M ≤ 2 ^ M * ((r:ℝ)^M + (c:ℝ)^M) := by
      refine le_trans (add_pow_le (by positivity) (by positivity) M) ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)) (by positivity)
    calc q^r * ((r:ℝ)+c)^M ≤ q^r * (2^M * ((r:ℝ)^M + (c:ℝ)^M)) :=
          mul_le_mul_of_nonneg_left hadd (pow_nonneg hq0 _)
      _ = g r := by rw [hg]; ring
  set maj : ℕ → ℝ := fun r => 2 * q ^ r * (B^2 * ((r:ℝ)+3)^(2*N) + B * ((r:ℝ)+3)^N) with hmaj
  have hmajsum : Summable maj := by
    have h1 : Summable (fun r : ℕ => q^r * ((r:ℝ)+3)^(2*N)) := hsummable (2*N) 3
    have h2 : Summable (fun r : ℕ => q^r * ((r:ℝ)+3)^N) := hsummable N 3
    have hs : Summable (fun r : ℕ => (2*B^2) * (q^r * ((r:ℝ)+3)^(2*N)) + (2*B) * (q^r * ((r:ℝ)+3)^N)) :=
      (h1.mul_left _).add (h2.mul_left _)
    refine hs.congr (fun r => ?_); rw [hmaj]; ring
  have hmajnn : ∀ r, 0 ≤ maj r := by intro r; rw [hmaj]; positivity
  refine ⟨∑' r, maj r, tsum_nonneg hmajnn, fun d T hT0 hT => ?_⟩
  have hTbound : ∀ s : ℕ, ∀ base : ℝ, 1 ≤ base → ((s:ℝ)+2) ≤ base → T s ≤ B * base ^ N := by
    intro s base hbase1 hbase2
    have h1 : ((s:ℝ)+2)^p ≤ base ^ N := by
      rw [← Real.rpow_natCast base N]
      refine le_trans (Real.rpow_le_rpow (by positivity) hbase2 hp) ?_
      exact Real.rpow_le_rpow_of_exponent_le hbase1 hpN
    exact le_trans (hT s) (mul_le_mul_of_nonneg_left h1 hB)
  have hterm : ∀ r ∈ Finset.Ico 1 d,
      q ^ (r - 1) * (T r * T (r + 1) + T r) ≤ maj r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hrnn : (0:ℝ) ≤ (r:ℝ) := Nat.cast_nonneg r
    have hTr : T r ≤ B * ((r:ℝ)+3)^N :=
      hTbound r ((r:ℝ)+3) (by linarith) (by linarith)
    have hTr1 : T (r+1) ≤ B * ((r:ℝ)+3)^N :=
      hTbound (r+1) ((r:ℝ)+3) (by linarith) (by push_cast; linarith)
    have hq_shift : q ^ (r - 1) ≤ 2 * q ^ r := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp only [Nat.succ_sub_one]
      calc q^m = q^m * 1 := by ring
        _ ≤ q^m * (2*q) := mul_le_mul_of_nonneg_left hq2 (pow_nonneg hq0 m)
        _ = 2 * q^(m+1) := by rw [pow_succ]; ring
    have hBN : (0:ℝ) ≤ B * ((r:ℝ)+3)^N := mul_nonneg hB (by positivity)
    have hTexpr : (0:ℝ) ≤ T r * T (r+1) + T r := add_nonneg (mul_nonneg (hT0 r) (hT0 (r+1))) (hT0 r)
    have hprod : T r * T (r+1) + T r ≤ B^2 * ((r:ℝ)+3)^(2*N) + B * ((r:ℝ)+3)^N := by
      have h1 : T r * T (r+1) ≤ B^2 * ((r:ℝ)+3)^(2*N) := by
        calc T r * T (r+1) ≤ (B*((r:ℝ)+3)^N) * (B*((r:ℝ)+3)^N) :=
              mul_le_mul hTr hTr1 (hT0 _) hBN
          _ = B^2 * ((r:ℝ)+3)^(2*N) := by rw [two_mul, pow_add]; ring
      linarith [hTr]
    calc q ^ (r-1) * (T r * T (r + 1) + T r)
        ≤ (2 * q^r) * (B^2*((r:ℝ)+3)^(2*N) + B*((r:ℝ)+3)^N) :=
          mul_le_mul hq_shift hprod hTexpr (by positivity)
      _ = maj r := by rw [hmaj]
  calc ∑ r ∈ Finset.Ico 1 d, q ^ (r-1) * (T r * T (r + 1) + T r)
      ≤ ∑ r ∈ Finset.Ico 1 d, maj r := Finset.sum_le_sum hterm
    _ ≤ ∑' r, maj r := hmajsum.sum_le_tsum _ (fun r _ => hmajnn r)

set_option maxHeartbeats 1000000 in
/-- **Uniform per-block separation (lower edge).**  The packet-separation
condition `hsep2` of `block2_l2X_le`/`block0_l2X_le` holds uniformly over all
leading coordinates `r ∈ [1,d)`, eventually in `X`.  Derived from the concrete
nonterminal separation exponent `lowerStrip_separation_exponent` (`-13/20+ε`). -/
theorem lowerStrip_sep2_eventual (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r < lowerStripD X z →
      2 * (1 / (2 * (X : ℝ)) +
          2 * (lowerStripK X z : ℝ) / (lowerStripPm X z) ^ (r + 2)) <
        (r : ℝ) * (lowerStripPm X z) / (2 * (lowerStripPp X z) ^ (r + 2)) := by
  obtain ⟨hPp_inf, hPm_inf⟩ := lowerStrip_endpoints_tendsto z
  have hz : (0:ℝ) < 13/20 - 1/100 := by norm_num
  have hto : Filter.Tendsto (fun X:ℕ => (lowerStripPp X z)^(-13/20+1/100 : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop hz).comp hPp_inf
    refine h0.congr (fun X => ?_)
    simp only [Function.comp]; rw [show (-(13/20-1/100):ℝ) = -13/20+1/100 by norm_num]
  have hsmall : ∀ᶠ X:ℕ in atTop, (lowerStripPp X z)^(-13/20+1/100 : ℝ) ≤ 1/64 :=
    hto.eventually_le_const (by norm_num)
  have hr := lowerStrip_endpoint_ratio_tendsto z
  have hlt : (1/2 : ℝ) < (2:ℝ)^(-(1/4:ℝ)) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) (show (-1:ℝ) < -(1/4) by norm_num)
    rw [Real.rpow_neg_one] at h; norm_num at h; linarith
  have hPp2 : ∀ᶠ X:ℕ in atTop, lowerStripPp X z ≤ 2 * lowerStripPm X z := by
    filter_upwards [hr.eventually_const_lt hlt] with X hX
    have hPp : (0:ℝ) < lowerStripPp X z := Real.exp_pos _
    rw [lt_div_iff₀ hPp] at hX; linarith
  filter_upwards [lowerStrip_separation_exponent z (1/100) (by norm_num), hsmall, hPp2,
      hPm_inf.eventually_ge_atTop 16, (lowerStripD_tendsto_atTop z).eventually_ge_atTop 33,
      Filter.eventually_ge_atTop 1] with X hsep hPpsm hPp2m hPm16 hD33 hX1
  set K : ℝ := (lowerStripK X z : ℝ) with hKdef
  set Pm : ℝ := lowerStripPm X z with hPmdef
  set Pp : ℝ := lowerStripPp X z with hPpdef
  set D : ℕ := lowerStripD X z with hDdef
  have hPm : (0:ℝ) < Pm := Real.exp_pos _
  have hPp : (0:ℝ) < Pp := Real.exp_pos _
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0:ℝ) < X := by linarith
  have hLnn : 0 ≤ Ldef X := Real.log_nonneg (by nlinarith)
  have hKnn : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hPmp : Pm ≤ Pp := by
    rw [hPmdef, hPpdef]; unfold lowerStripPm lowerStripPp
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hLnn (by positivity) (by norm_num))
  have hPpD : Pp ^ D ≤ 2 * X := by
    have hDpos : (0:ℝ) < (D : ℝ) + 1/4 := by positivity
    have hexp : (D : ℝ) * (Ldef X / ((D : ℝ) + 1/4)) ≤ Ldef X := by
      have hle1 : (D : ℝ) / ((D : ℝ) + 1/4) ≤ 1 := (div_le_one hDpos).mpr (by linarith)
      calc (D : ℝ) * (Ldef X / ((D : ℝ) + 1/4))
          = Ldef X * ((D : ℝ) / ((D : ℝ) + 1/4)) := by ring
        _ ≤ Ldef X * 1 := mul_le_mul_of_nonneg_left hle1 hLnn
        _ = Ldef X := by ring
    rw [hPpdef, hDdef]; unfold lowerStripPp
    rw [← Real.exp_nat_mul]
    rw [show (2:ℝ) * X = Real.exp (Ldef X) by
      rw [show Ldef X = Real.log (2 * X) from rfl, Real.exp_log (by positivity)]]
    exact Real.exp_le_exp.mpr hexp
  clear_value K Pm Pp D
  have hDPm : 16 * Pp ≤ ((D:ℝ) - 1) * Pm := by
    have hDr : (33:ℝ) ≤ D := by exact_mod_cast hD33
    nlinarith [hPp2m, hPm, hDr]
  intro r hr1 hrD
  have hr1r : (1:ℝ) ≤ r := by exact_mod_cast hr1
  have hPpr : (0:ℝ) < Pp ^ (r+2) := by positivity
  have hPmr : (0:ℝ) < Pm ^ (r+2) := by positivity
  have hI : 16 * Pp ^ (r+2) ≤ (r:ℝ) * Pm * Pp ^ D := by
    rcases Nat.lt_or_ge (r+2) (D+1) with hcase | hcase
    · have hle : r + 2 ≤ D := by omega
      have hsplit : Pp ^ D = Pp ^ (r+2) * Pp ^ (D - (r+2)) := by rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have hrPm : (16:ℝ) ≤ (r:ℝ)*Pm := by nlinarith [hr1r, hPm16]
      have h1 : (1:ℝ) ≤ Pp ^ (D - (r+2)) := one_le_pow₀ (by linarith)
      have hppge : Pp^(r+2) ≤ Pp^(r+2)*Pp^(D-(r+2)) := by nlinarith [h1, hPpr]
      calc 16 * Pp^(r+2) ≤ ((r:ℝ)*Pm) * (Pp^(r+2)*Pp^(D-(r+2))) :=
            mul_le_mul hrPm hppge hPpr.le (by linarith [hrPm])
        _ = (r:ℝ) * Pm * (Pp^(r+2)*Pp^(D-(r+2))) := by ring
    · have heq : r + 2 = D + 1 := by omega
      have hrD1 : (r:ℝ) = (D:ℝ) - 1 := by
        have h2 : r = D - 1 := by omega
        have h3 : 1 ≤ D := by omega
        rw [h2]; push_cast [Nat.cast_sub h3]; ring
      rw [heq, pow_succ, hrD1]
      nlinarith [mul_le_mul_of_nonneg_right hDPm (pow_pos hPp D).le, hPp]
  have hII : 16 * K * Pp ^ (r+2) < (r:ℝ) * Pm * Pm ^ (r+2) := by
    have hrho1 : (1:ℝ) ≤ Pp / Pm := (one_le_div hPm).mpr hPmp
    have hrho0 : (0:ℝ) ≤ Pp / Pm := by positivity
    have hKM : (0:ℝ) ≤ K / Pm := by positivity
    have hrhopow : (Pp/Pm) ^ (r+2) ≤ (Pp/Pm) ^ (D+1) := by
      apply pow_le_pow_right₀ hrho1; omega
    have step1 : (K/Pm) * (Pp/Pm) ^ (r+2) ≤ (K/Pm) * (Pp/Pm) ^ (D+1) :=
      mul_le_mul_of_nonneg_left hrhopow hKM
    have hrhoD1 : (K/Pm) * (Pp/Pm) ^ (D+1) = (Pp/Pm) * ((K/Pm) * (Pp/Pm) ^ D) := by
      rw [pow_succ]; ring
    have step2 : (Pp/Pm) * ((K/Pm) * (Pp/Pm) ^ D) ≤ (Pp/Pm) * (Pp)^(-13/20+1/100:ℝ) :=
      mul_le_mul_of_nonneg_left hsep hrho0
    have hle : (K/Pm) * (Pp/Pm)^(r+2) ≤ (Pp/Pm) * Pp^(-13/20+1/100:ℝ) := by
      calc (K/Pm)*(Pp/Pm)^(r+2) ≤ (K/Pm)*(Pp/Pm)^(D+1) := step1
        _ = (Pp/Pm)*((K/Pm)*(Pp/Pm)^D) := hrhoD1
        _ ≤ (Pp/Pm)*Pp^(-13/20+1/100:ℝ) := step2
    have hrle : Pp/Pm ≤ 2 := by rw [div_le_iff₀ hPm]; linarith
    have hpn : (0:ℝ) ≤ Pp^(-13/20+1/100:ℝ) := Real.rpow_nonneg hPp.le _
    have hprod : (Pp/Pm) * Pp^(-13/20+1/100:ℝ) ≤ 2 * (1/64) :=
      mul_le_mul hrle hPpsm hpn (by norm_num)
    have hchain : 16 * ((K/Pm) * (Pp/Pm) ^ (r+2)) < 1 := by linarith [hle, hprod]
    have hid : 16 * ((K/Pm) * (Pp/Pm) ^ (r+2)) = 16 * K * Pp ^ (r+2) / (Pm * Pm ^ (r+2)) := by
      rw [div_pow]; field_simp
    rw [hid] at hchain
    have hden : (0:ℝ) < Pm * Pm ^ (r+2) := by positivity
    rw [div_lt_iff₀ hden] at hchain
    nlinarith [hchain, mul_nonneg (show (0:ℝ) ≤ (r:ℝ)-1 by linarith) hden.le]
  have hpartI : 1 / (2 * (X:ℝ)) < (r:ℝ) * Pm / (8 * Pp ^ (r+2)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hI, mul_le_mul_of_nonneg_left hPpD (show (0:ℝ) ≤ (r:ℝ)*Pm by positivity),
      mul_pos (mul_pos (show (0:ℝ) < (r:ℝ) by linarith) hPm) hXpos, hPpr]
  have hpartII : 2 * K / Pm ^ (r+2) < (r:ℝ) * Pm / (8 * Pp ^ (r+2)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hII, hPmr, hPpr]
  have hsum : 1 / (2 * (X:ℝ)) + 2 * K / Pm ^ (r+2) < (r:ℝ) * Pm / (4 * Pp ^ (r+2)) := by
    have hhalf : (r:ℝ) * Pm / (8 * Pp ^ (r+2)) + (r:ℝ) * Pm / (8 * Pp ^ (r+2))
        = (r:ℝ) * Pm / (4 * Pp ^ (r+2)) := by ring
    linarith [hpartI, hpartII, hhalf]
  have hfin : (r:ℝ) * Pm / (2 * Pp ^ (r+2)) = 2 * ((r:ℝ) * Pm / (4 * Pp ^ (r+2))) := by ring
  rw [hfin]; linarith [hsum]

set_option maxHeartbeats 1000000 in
/-- **Uniform per-block separation (upper edge).** -/
theorem upperStrip_sep2_eventual (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r < upperStripD X z →
      2 * (1 / (2 * (X : ℝ)) +
          2 * (upperStripK X z : ℝ) / (upperStripPm X z) ^ (r + 2)) <
        (r : ℝ) * (upperStripPm X z) / (2 * (upperStripPp X z) ^ (r + 2)) := by
  obtain ⟨hPp_inf, hPm_inf⟩ := upperStrip_endpoints_tendsto z
  have hz : (0:ℝ) < 13/20 - 1/100 := by norm_num
  have hto : Filter.Tendsto (fun X:ℕ => (upperStripPp X z)^(-13/20+1/100 : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop hz).comp hPp_inf
    refine h0.congr (fun X => ?_)
    simp only [Function.comp]; rw [show (-(13/20-1/100):ℝ) = -13/20+1/100 by norm_num]
  have hsmall : ∀ᶠ X:ℕ in atTop, (upperStripPp X z)^(-13/20+1/100 : ℝ) ≤ 1/64 :=
    hto.eventually_le_const (by norm_num)
  have hr := upperStrip_endpoint_ratio_tendsto z
  have hlt : (1/2 : ℝ) < (2:ℝ)^(-(1/4:ℝ)) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) (show (-1:ℝ) < -(1/4) by norm_num)
    rw [Real.rpow_neg_one] at h; norm_num at h; linarith
  have hPp2 : ∀ᶠ X:ℕ in atTop, upperStripPp X z ≤ 2 * upperStripPm X z := by
    filter_upwards [hr.eventually_const_lt hlt] with X hX
    have hPp : (0:ℝ) < upperStripPp X z := Real.exp_pos _
    rw [lt_div_iff₀ hPp] at hX; linarith
  filter_upwards [upperStrip_separation_exponent z (1/100) (by norm_num), hsmall, hPp2,
      hPm_inf.eventually_ge_atTop 16, (upperStripD_tendsto_atTop z).eventually_ge_atTop 33,
      Filter.eventually_ge_atTop 1] with X hsep hPpsm hPp2m hPm16 hD33 hX1
  set K : ℝ := (upperStripK X z : ℝ) with hKdef
  set Pm : ℝ := upperStripPm X z with hPmdef
  set Pp : ℝ := upperStripPp X z with hPpdef
  set D : ℕ := upperStripD X z with hDdef
  have hPm : (0:ℝ) < Pm := Real.exp_pos _
  have hPp : (0:ℝ) < Pp := Real.exp_pos _
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0:ℝ) < X := by linarith
  have hLnn : 0 ≤ Ldef X := Real.log_nonneg (by nlinarith)
  have hKnn : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hPmp : Pm ≤ Pp := by
    rw [hPmdef, hPpdef]; unfold upperStripPm upperStripPp
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hLnn (by positivity) (by norm_num))
  have hPpD : Pp ^ D ≤ 2 * X := by
    have hDpos : (0:ℝ) < (D : ℝ) + 1/4 := by positivity
    have hexp : (D : ℝ) * (Ldef X / ((D : ℝ) + 1/4)) ≤ Ldef X := by
      have hle1 : (D : ℝ) / ((D : ℝ) + 1/4) ≤ 1 := (div_le_one hDpos).mpr (by linarith)
      calc (D : ℝ) * (Ldef X / ((D : ℝ) + 1/4))
          = Ldef X * ((D : ℝ) / ((D : ℝ) + 1/4)) := by ring
        _ ≤ Ldef X * 1 := mul_le_mul_of_nonneg_left hle1 hLnn
        _ = Ldef X := by ring
    rw [hPpdef, hDdef]; unfold upperStripPp
    rw [← Real.exp_nat_mul]
    rw [show (2:ℝ) * X = Real.exp (Ldef X) by
      rw [show Ldef X = Real.log (2 * X) from rfl, Real.exp_log (by positivity)]]
    exact Real.exp_le_exp.mpr hexp
  clear_value K Pm Pp D
  have hDPm : 16 * Pp ≤ ((D:ℝ) - 1) * Pm := by
    have hDr : (33:ℝ) ≤ D := by exact_mod_cast hD33
    nlinarith [hPp2m, hPm, hDr]
  intro r hr1 hrD
  have hr1r : (1:ℝ) ≤ r := by exact_mod_cast hr1
  have hPpr : (0:ℝ) < Pp ^ (r+2) := by positivity
  have hPmr : (0:ℝ) < Pm ^ (r+2) := by positivity
  have hI : 16 * Pp ^ (r+2) ≤ (r:ℝ) * Pm * Pp ^ D := by
    rcases Nat.lt_or_ge (r+2) (D+1) with hcase | hcase
    · have hle : r + 2 ≤ D := by omega
      have hsplit : Pp ^ D = Pp ^ (r+2) * Pp ^ (D - (r+2)) := by rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have hrPm : (16:ℝ) ≤ (r:ℝ)*Pm := by nlinarith [hr1r, hPm16]
      have h1 : (1:ℝ) ≤ Pp ^ (D - (r+2)) := one_le_pow₀ (by linarith)
      have hppge : Pp^(r+2) ≤ Pp^(r+2)*Pp^(D-(r+2)) := by nlinarith [h1, hPpr]
      calc 16 * Pp^(r+2) ≤ ((r:ℝ)*Pm) * (Pp^(r+2)*Pp^(D-(r+2))) :=
            mul_le_mul hrPm hppge hPpr.le (by linarith [hrPm])
        _ = (r:ℝ) * Pm * (Pp^(r+2)*Pp^(D-(r+2))) := by ring
    · have heq : r + 2 = D + 1 := by omega
      have hrD1 : (r:ℝ) = (D:ℝ) - 1 := by
        have h2 : r = D - 1 := by omega
        have h3 : 1 ≤ D := by omega
        rw [h2]; push_cast [Nat.cast_sub h3]; ring
      rw [heq, pow_succ, hrD1]
      nlinarith [mul_le_mul_of_nonneg_right hDPm (pow_pos hPp D).le, hPp]
  have hII : 16 * K * Pp ^ (r+2) < (r:ℝ) * Pm * Pm ^ (r+2) := by
    have hrho1 : (1:ℝ) ≤ Pp / Pm := (one_le_div hPm).mpr hPmp
    have hrho0 : (0:ℝ) ≤ Pp / Pm := by positivity
    have hKM : (0:ℝ) ≤ K / Pm := by positivity
    have hrhopow : (Pp/Pm) ^ (r+2) ≤ (Pp/Pm) ^ (D+1) := by
      apply pow_le_pow_right₀ hrho1; omega
    have step1 : (K/Pm) * (Pp/Pm) ^ (r+2) ≤ (K/Pm) * (Pp/Pm) ^ (D+1) :=
      mul_le_mul_of_nonneg_left hrhopow hKM
    have hrhoD1 : (K/Pm) * (Pp/Pm) ^ (D+1) = (Pp/Pm) * ((K/Pm) * (Pp/Pm) ^ D) := by
      rw [pow_succ]; ring
    have step2 : (Pp/Pm) * ((K/Pm) * (Pp/Pm) ^ D) ≤ (Pp/Pm) * (Pp)^(-13/20+1/100:ℝ) :=
      mul_le_mul_of_nonneg_left hsep hrho0
    have hle : (K/Pm) * (Pp/Pm)^(r+2) ≤ (Pp/Pm) * Pp^(-13/20+1/100:ℝ) := by
      calc (K/Pm)*(Pp/Pm)^(r+2) ≤ (K/Pm)*(Pp/Pm)^(D+1) := step1
        _ = (Pp/Pm)*((K/Pm)*(Pp/Pm)^D) := hrhoD1
        _ ≤ (Pp/Pm)*Pp^(-13/20+1/100:ℝ) := step2
    have hrle : Pp/Pm ≤ 2 := by rw [div_le_iff₀ hPm]; linarith
    have hpn : (0:ℝ) ≤ Pp^(-13/20+1/100:ℝ) := Real.rpow_nonneg hPp.le _
    have hprod : (Pp/Pm) * Pp^(-13/20+1/100:ℝ) ≤ 2 * (1/64) :=
      mul_le_mul hrle hPpsm hpn (by norm_num)
    have hchain : 16 * ((K/Pm) * (Pp/Pm) ^ (r+2)) < 1 := by linarith [hle, hprod]
    have hid : 16 * ((K/Pm) * (Pp/Pm) ^ (r+2)) = 16 * K * Pp ^ (r+2) / (Pm * Pm ^ (r+2)) := by
      rw [div_pow]; field_simp
    rw [hid] at hchain
    have hden : (0:ℝ) < Pm * Pm ^ (r+2) := by positivity
    rw [div_lt_iff₀ hden] at hchain
    nlinarith [hchain, mul_nonneg (show (0:ℝ) ≤ (r:ℝ)-1 by linarith) hden.le]
  have hpartI : 1 / (2 * (X:ℝ)) < (r:ℝ) * Pm / (8 * Pp ^ (r+2)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hI, mul_le_mul_of_nonneg_left hPpD (show (0:ℝ) ≤ (r:ℝ)*Pm by positivity),
      mul_pos (mul_pos (show (0:ℝ) < (r:ℝ) by linarith) hPm) hXpos, hPpr]
  have hpartII : 2 * K / Pm ^ (r+2) < (r:ℝ) * Pm / (8 * Pp ^ (r+2)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hII, hPmr, hPpr]
  have hsum : 1 / (2 * (X:ℝ)) + 2 * K / Pm ^ (r+2) < (r:ℝ) * Pm / (4 * Pp ^ (r+2)) := by
    have hhalf : (r:ℝ) * Pm / (8 * Pp ^ (r+2)) + (r:ℝ) * Pm / (8 * Pp ^ (r+2))
        = (r:ℝ) * Pm / (4 * Pp ^ (r+2)) := by ring
    linarith [hpartI, hpartII, hhalf]
  have hfin : (r:ℝ) * Pm / (2 * Pp ^ (r+2)) = 2 * ((r:ℝ) * Pm / (4 * Pp ^ (r+2))) := by ring
  rw [hfin]; linarith [hsum]

/-- **Bundled per-block hypotheses (lower edge), eventually in `X`.**  Gathers
exactly the arithmetic/geometric inputs of `block2_l2X_le`/`block0_l2X_le` for
the concrete lower strip data (primality, `2K<p`, `p^d≤2X`, prime range, the
window `|boxFreq|<1/8`, `4K≤Pm`, and the mean sandwich `|P|·A_d≤2M`). -/
theorem lowerStrip_blockHyps_eventual (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      (∀ p ∈ lowerStripPrimes X z, p.Prime) ∧
      (∀ p ∈ lowerStripPrimes X z, 2 * lowerStripK X z < p) ∧
      (∀ p ∈ lowerStripPrimes X z, p ^ lowerStripD X z ≤ 2 * X) ∧
      (∀ p ∈ lowerStripPrimes X z,
        (p : ℝ) ∈ Set.Icc (lowerStripPm X z) (lowerStripPp X z)) ∧
      (∀ p ∈ lowerStripPrimes X z, ∀ m : FourierIndex (lowerStripD X z) (lowerStripK X z),
        |boxFreq p (lowerStripD X z) (lowerStripK X z) m| < 1 / 8) ∧
      4 * (lowerStripK X z : ℝ) ≤ lowerStripPm X z ∧
      ((lowerStripPrimes X z).card : ℝ) *
          StripMinorant.Ad (1 / 100) (lowerStripD X z) ≤ 2 * lowerStripM X z := by
  have hek_ev : ∀ᶠ X : ℕ in atTop, 8 * (lowerStripK X z : ℝ) + 8 ≤ lowerStripPm X z := by
    have hsep := lowerStrip_separation_exponent z (1/100) (by norm_num)
    obtain ⟨hPp_inf, hPm_inf⟩ := lowerStrip_endpoints_tendsto z
    have hz : (0:ℝ) < 13/20 - 1/100 := by norm_num
    have hto : Filter.Tendsto (fun X:ℕ => (lowerStripPp X z)^(-13/20+1/100 : ℝ)) atTop (nhds 0) := by
      have h0 := (tendsto_rpow_neg_atTop hz).comp hPp_inf
      refine h0.congr (fun X => ?_)
      simp only [Function.comp]
      rw [show (-(13/20-1/100):ℝ) = -13/20+1/100 by norm_num]
    have hPp_small : ∀ᶠ X:ℕ in atTop, (lowerStripPp X z)^(-13/20+1/100 : ℝ) ≤ 1/16 :=
      hto.eventually_le_const (by norm_num)
    have hPm_big : ∀ᶠ X:ℕ in atTop, (16:ℝ) ≤ lowerStripPm X z := hPm_inf.eventually_ge_atTop 16
    filter_upwards [hsep, hPp_small, hPm_big, Filter.eventually_ge_atTop 1] with X h1 h2 h3 hX1
    have hPm : (0:ℝ) < lowerStripPm X z := Real.exp_pos _
    have hXr : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1
    have hLnn : 0 ≤ Ldef X := Real.log_nonneg (by nlinarith)
    have hPmp : lowerStripPm X z ≤ lowerStripPp X z := by
      unfold lowerStripPm lowerStripPp
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hLnn (by positivity) (by norm_num))
    have hK : (0:ℝ) ≤ (lowerStripK X z : ℝ) := Nat.cast_nonneg _
    have hge1 : (1:ℝ) ≤ (lowerStripPp X z / lowerStripPm X z) ^ (lowerStripD X z : ℕ) :=
      one_le_pow₀ ((one_le_div hPm).mpr hPmp)
    have hchain : (lowerStripK X z : ℝ) / lowerStripPm X z ≤ 1/16 := by
      calc (lowerStripK X z : ℝ) / lowerStripPm X z
          ≤ (lowerStripK X z : ℝ) / lowerStripPm X z *
              (lowerStripPp X z / lowerStripPm X z) ^ (lowerStripD X z : ℕ) :=
            le_mul_of_one_le_right (div_nonneg hK hPm.le) hge1
        _ ≤ (lowerStripPp X z)^(-13/20+1/100 : ℝ) := h1
        _ ≤ 1/16 := h2
    have h16 : 16 * (lowerStripK X z : ℝ) ≤ lowerStripPm X z := by
      rw [div_le_iff₀ hPm] at hchain; linarith
    nlinarith [h16, h3, hK]
  filter_upwards [lowerStrip_cutoff_lt_Pm z, lowerStripPrimes_period_ratio z,
      lowerStripM_sandwich z, hek_ev, Filter.eventually_ge_atTop 1] with X hcut hpr hsand hek hX1
  have hXpos : (0:ℝ) < X := by
    have hh : (1:ℝ) ≤ X := by exact_mod_cast hX1
    linarith
  have hK : (0:ℝ) ≤ (lowerStripK X z : ℝ) := Nat.cast_nonneg _
  refine ⟨fun p hp => (lowerStripPrimes_ledger hp).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hlt : lowerStripPm X z < (p:ℝ) := (lowerStripPrimes_ledger hp).2.1
    have : (2 * lowerStripK X z : ℝ) < (p:ℝ) := by linarith
    exact_mod_cast this
  · intro p hp
    have hr := hpr p hp
    have hple : ((p ^ lowerStripD X z : ℕ) : ℝ) ≤ 2 * X := by
      rw [div_le_iff₀ hXpos] at hr; nlinarith [hr, hXpos]
    exact_mod_cast hple
  · intro p hp
    have hl := (lowerStripPrimes_ledger hp).2.1
    have hr := (lowerStripPrimes_ledger hp).2.2
    exact Set.mem_Icc.mpr ⟨le_of_lt hl, hr⟩
  · intro p hp m
    have hp1 : 1 < p := (lowerStripPrimes_ledger hp).1.one_lt
    have hb := boxFreq_abs_le p (lowerStripD X z) (lowerStripK X z) hp1 m
    have hlt : lowerStripPm X z < (p:ℝ) := (lowerStripPrimes_ledger hp).2.1
    have hp1r : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp1
    have hpm1 : 8 * (lowerStripK X z : ℝ) < (p:ℝ) - 1 := by linarith [hek, hlt]
    have hdivlt : (lowerStripK X z : ℝ) / ((p:ℝ) - 1) < 1/8 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith [hb, hdivlt]
  · linarith [hek, hK]
  · have h1 := hsand.1
    nlinarith [h1]

/-- **Bundled per-block hypotheses (upper edge), eventually in `X`.** -/
theorem upperStrip_blockHyps_eventual (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      (∀ p ∈ upperStripPrimes X z, p.Prime) ∧
      (∀ p ∈ upperStripPrimes X z, 2 * upperStripK X z < p) ∧
      (∀ p ∈ upperStripPrimes X z, p ^ upperStripD X z ≤ 2 * X) ∧
      (∀ p ∈ upperStripPrimes X z,
        (p : ℝ) ∈ Set.Icc (upperStripPm X z) (upperStripPp X z)) ∧
      (∀ p ∈ upperStripPrimes X z, ∀ m : FourierIndex (upperStripD X z) (upperStripK X z),
        |boxFreq p (upperStripD X z) (upperStripK X z) m| < 1 / 8) ∧
      4 * (upperStripK X z : ℝ) ≤ upperStripPm X z ∧
      ((upperStripPrimes X z).card : ℝ) *
          StripMinorant.Ad (1 / 100) (upperStripD X z) ≤ 2 * upperStripM X z := by
  have hek_ev : ∀ᶠ X : ℕ in atTop, 8 * (upperStripK X z : ℝ) + 8 ≤ upperStripPm X z := by
    have hsep := upperStrip_separation_exponent z (1/100) (by norm_num)
    obtain ⟨hPp_inf, hPm_inf⟩ := upperStrip_endpoints_tendsto z
    have hz : (0:ℝ) < 13/20 - 1/100 := by norm_num
    have hto : Filter.Tendsto (fun X:ℕ => (upperStripPp X z)^(-13/20+1/100 : ℝ)) atTop (nhds 0) := by
      have h0 := (tendsto_rpow_neg_atTop hz).comp hPp_inf
      refine h0.congr (fun X => ?_)
      simp only [Function.comp]
      rw [show (-(13/20-1/100):ℝ) = -13/20+1/100 by norm_num]
    have hPp_small : ∀ᶠ X:ℕ in atTop, (upperStripPp X z)^(-13/20+1/100 : ℝ) ≤ 1/16 :=
      hto.eventually_le_const (by norm_num)
    have hPm_big : ∀ᶠ X:ℕ in atTop, (16:ℝ) ≤ upperStripPm X z := hPm_inf.eventually_ge_atTop 16
    filter_upwards [hsep, hPp_small, hPm_big, Filter.eventually_ge_atTop 1] with X h1 h2 h3 hX1
    have hPm : (0:ℝ) < upperStripPm X z := Real.exp_pos _
    have hXr : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1
    have hLnn : 0 ≤ Ldef X := Real.log_nonneg (by nlinarith)
    have hPmp : upperStripPm X z ≤ upperStripPp X z := by
      unfold upperStripPm upperStripPp
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hLnn (by positivity) (by norm_num))
    have hK : (0:ℝ) ≤ (upperStripK X z : ℝ) := Nat.cast_nonneg _
    have hge1 : (1:ℝ) ≤ (upperStripPp X z / upperStripPm X z) ^ (upperStripD X z : ℕ) :=
      one_le_pow₀ ((one_le_div hPm).mpr hPmp)
    have hchain : (upperStripK X z : ℝ) / upperStripPm X z ≤ 1/16 := by
      calc (upperStripK X z : ℝ) / upperStripPm X z
          ≤ (upperStripK X z : ℝ) / upperStripPm X z *
              (upperStripPp X z / upperStripPm X z) ^ (upperStripD X z : ℕ) :=
            le_mul_of_one_le_right (div_nonneg hK hPm.le) hge1
        _ ≤ (upperStripPp X z)^(-13/20+1/100 : ℝ) := h1
        _ ≤ 1/16 := h2
    have h16 : 16 * (upperStripK X z : ℝ) ≤ upperStripPm X z := by
      rw [div_le_iff₀ hPm] at hchain; linarith
    nlinarith [h16, h3, hK]
  filter_upwards [upperStrip_cutoff_lt_Pm z,
      upperStripM_sandwich z, hek_ev, Filter.eventually_ge_atTop 1] with X hcut hsand hek hX1
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0:ℝ) < X := by linarith
  have hLnn : 0 ≤ Ldef X := Real.log_nonneg (by nlinarith [hXr])
  have hK : (0:ℝ) ≤ (upperStripK X z : ℝ) := Nat.cast_nonneg _
  refine ⟨fun p hp => (upperStripPrimes_ledger hp).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hlt : upperStripPm X z < (p:ℝ) := (upperStripPrimes_ledger hp).2.1
    have : (2 * upperStripK X z : ℝ) < (p:ℝ) := by linarith
    exact_mod_cast this
  · intro p hp
    have hple : ((p ^ upperStripD X z : ℕ) : ℝ) ≤ 2 * X := by
      have hpp : (p:ℝ) ≤ upperStripPp X z := (upperStripPrimes_ledger hp).2.2
      have hpnn : (0:ℝ) ≤ (p:ℝ) := Nat.cast_nonneg _
      have hpow : (p:ℝ) ^ (upperStripD X z) ≤ (upperStripPp X z) ^ (upperStripD X z) :=
        pow_le_pow_left₀ hpnn hpp _
      have hDpos : (0:ℝ) < (upperStripD X z : ℝ) + 1/4 := by positivity
      have hexp : (upperStripD X z : ℝ) * (Ldef X / ((upperStripD X z : ℝ) + 1/4)) ≤ Ldef X := by
        have hle1 : (upperStripD X z : ℝ) / ((upperStripD X z : ℝ) + 1/4) ≤ 1 :=
          (div_le_one hDpos).mpr (by linarith)
        calc (upperStripD X z : ℝ) * (Ldef X / ((upperStripD X z : ℝ) + 1/4))
            = Ldef X * ((upperStripD X z : ℝ) / ((upperStripD X z : ℝ) + 1/4)) := by ring
          _ ≤ Ldef X * 1 := mul_le_mul_of_nonneg_left hle1 hLnn
          _ = Ldef X := by ring
      have hPpD : (upperStripPp X z) ^ (upperStripD X z) ≤ 2 * X := by
        unfold upperStripPp
        rw [← Real.exp_nat_mul]
        rw [show (2:ℝ) * X = Real.exp (Ldef X) by
          rw [show Ldef X = Real.log (2 * X) from rfl, Real.exp_log (by positivity)]]
        exact Real.exp_le_exp.mpr hexp
      calc ((p ^ upperStripD X z : ℕ) : ℝ) = (p:ℝ) ^ (upperStripD X z) := by push_cast; ring
        _ ≤ (upperStripPp X z) ^ (upperStripD X z) := hpow
        _ ≤ 2 * X := hPpD
    exact_mod_cast hple
  · intro p hp
    have hl := (upperStripPrimes_ledger hp).2.1
    have hr := (upperStripPrimes_ledger hp).2.2
    exact Set.mem_Icc.mpr ⟨le_of_lt hl, hr⟩
  · intro p hp m
    have hp1 : 1 < p := (upperStripPrimes_ledger hp).1.one_lt
    have hb := boxFreq_abs_le p (upperStripD X z) (upperStripK X z) hp1 m
    have hlt : upperStripPm X z < (p:ℝ) := (upperStripPrimes_ledger hp).2.1
    have hp1r : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp1
    have hpm1 : 8 * (upperStripK X z : ℝ) < (p:ℝ) - 1 := by linarith [hek, hlt]
    have hdivlt : (upperStripK X z : ℝ) / ((p:ℝ) - 1) < 1/8 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith [hb, hdivlt]
  · linarith [hek, hK]
  · have h1 := hsand.1
    nlinarith [h1]

/-- **Minkowski for the norm of a finite complex sum.** -/
theorem l2X_normSum_le (X : ℕ) {ι : Type*} (s : Finset ι) (G : ι → ℕ → ℂ) :
    l2X X (fun n => ‖∑ i ∈ s, G i n‖) ≤ ∑ i ∈ s, l2X X (fun n => ‖G i n‖) := by
  refine le_trans (l2X_mono_of_sq_le X _ (fun n => ∑ i ∈ s, ‖G i n‖) ?_) ?_
  · intro n _
    have h1 : ‖∑ i ∈ s, G i n‖ ≤ ∑ i ∈ s, ‖G i n‖ := norm_sum_le _ _
    have h2 : (0:ℝ) ≤ ∑ i ∈ s, ‖G i n‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    nlinarith [norm_nonneg (∑ i ∈ s, G i n), h1, h2]
  · exact l2X_sum_le X s (fun i n => ‖G i n‖)

/-- **Abstract nonterminal family assembly.**  Combines the block partition
(`nonterminal_partition_sum`), the per-block `L²` bounds
(`block2_l2X_le`/`block0_l2X_le`), and the geometric-polynomial summation
(`hgeom`, from `geom_poly_sum_bound`) into the nonterminal family `L²` bound with
the absolute constant `√(24(1+2π))·C`.  The per-coordinate weight-sum majorant
`hW` (from `coordinate_weightSum_poly_le`) supplies the polynomial `T`-bound. -/
theorem nonterminal_family_of_data
    (X : ℕ) (hX : 1 ≤ X) (P : Finset ℕ) (d K : ℕ) (Pm Pp M B p C : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (hMnn : 0 ≤ M) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hprimeP : ∀ q ∈ P, q.Prime)
    (hpK : ∀ q ∈ P, 2 * K < q)
    (hpd : ∀ q ∈ P, q ^ d ≤ 2 * X)
    (hrange : ∀ q ∈ P, (q : ℝ) ∈ Set.Icc Pm Pp)
    (hwin : ∀ q ∈ P, ∀ m : FourierIndex d K, |boxFreq q d K m| < 1 / 8)
    (hPmK : 4 * (K : ℝ) ≤ Pm)
    (hsand : (P.card : ℝ) * StripMinorant.Ad (1 / 100) d ≤ 2 * M)
    (hsep2 : ∀ r : ℕ, 1 ≤ r → r < d →
        2 * (1 / (2 * (X : ℝ)) + 2 * (K : ℝ) / Pm ^ (r + 2)) <
          (r : ℝ) * Pm / (2 * Pp ^ (r + 2)))
    (hW : ∀ (i q : ℕ), ∑ k ∈ Finset.range (q + 1),
        Real.sqrt (((2 : ℕ) ^ k : ℝ) * normalizedDyadicEnergy (1 / 100) i K (2 ^ k))
        ≤ B * ((i : ℝ) + 2) ^ p)
    (hgeom : ∀ (T : ℕ → ℝ), (∀ r, 0 ≤ T r) → (∀ r, T r ≤ B * ((r : ℝ) + 2) ^ p) →
        ∑ r ∈ Finset.Ico 1 d,
          (Real.sqrt (1 / 2)) ^ (r - 1) * (T r * T (r + 1) + T r) ≤ C) :
    l2X X (fun n => ‖∑ q ∈ P, ∑ m ∈ paperNonterminalModes d K,
        boxCoeff (1 / 100) d K m * expChar ((n : ℝ) * boxFreq q d K m)‖)
      ≤ Real.sqrt (24 * (1 + 2 * Real.pi)) * C * Real.sqrt M := by
  set F : ℕ → FourierIndex d K → ℕ → ℂ :=
    fun q m n => boxCoeff (1 / 100) d K m * expChar ((n : ℝ) * boxFreq q d K m) with hFdef
  have hKlt : K < 2 ^ (K + 1) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))
  have hpart : ∀ n : ℕ, (∑ q ∈ P, ∑ m ∈ paperNonterminalModes d K, F q m n)
      = (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
           ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)
        + (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1),
           ∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n) := by
    intro n
    rw [Finset.sum_comm]
    rw [nonterminal_partition_sum d K K hKlt (fun m => ∑ q ∈ P, F q m n)]
    congr 1
    · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun l _ => ?_)))
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [Finset.sum_comm]
  have hred : l2X X (fun n => ‖∑ q ∈ P, ∑ m ∈ paperNonterminalModes d K, F q m n‖)
      ≤ (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
           l2X X (fun n => ‖∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n‖))
        + (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1),
           l2X X (fun n => ‖∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n‖)) := by
    have hZeq : (fun n => ‖∑ q ∈ P, ∑ m ∈ paperNonterminalModes d K, F q m n‖)
        = (fun n => ‖(∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)
          + (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n)‖) := by
      funext n; rw [hpart n]
    rw [hZeq]
    refine le_trans (l2X_mono_of_sq_le X _ (fun n =>
        ‖(∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)‖
        + ‖(∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n)‖) ?_) ?_
    · intro n _
      have h1 := norm_add_le
        (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)
        (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n)
      have h2 : (0:ℝ) ≤ ‖(∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)‖
          + ‖(∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n)‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [h1, h2, norm_nonneg ((∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)
          + (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K + 1),
             ∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n))]
    · refine le_trans (l2X_add_le X _ _) ?_
      gcongr
      · refine le_trans (l2X_normSum_le X _ (fun r n => ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1), ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)) ?_
        gcongr with r _
        refine le_trans (l2X_normSum_le X _ (fun k n => ∑ l ∈ Finset.range (K + 1), ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)) ?_
        gcongr with k _
        exact l2X_normSum_le X _ (fun l n => ∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l, F q m n)
      · refine le_trans (l2X_normSum_le X _ (fun r n => ∑ k ∈ Finset.range (K + 1), ∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n)) ?_
        gcongr with r _
        exact l2X_normSum_le X _ (fun k n => ∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k, F q m n)
  refine le_trans hred ?_
  set C0 := Real.sqrt (24 * (1 + 2 * Real.pi) * M) with hC0
  have hC0nn : 0 ≤ C0 := Real.sqrt_nonneg _
  set W : ℕ → ℕ → ℝ := fun i k =>
    Real.sqrt (((2:ℕ)^k:ℝ) * normalizedDyadicEnergy (1/100) i K (2^k)) with hWdef
  set T : ℕ → ℝ := fun r => ∑ k ∈ Finset.range (K+1), W (r-1) k with hTdef
  have hWnn : ∀ i k, 0 ≤ W i k := fun i k => Real.sqrt_nonneg _
  have hT0 : ∀ r, 0 ≤ T r := fun r => Finset.sum_nonneg (fun k _ => hWnn _ _)
  have hTle : ∀ r, T r ≤ B * ((r:ℝ)+2)^p := by
    intro r
    refine le_trans (hW (r-1) K) ?_
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.rpow_le_rpow (by positivity) _ hp
    have : ((r-1:ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.sub_le r 1
    linarith
  have hb2 : ∀ r ∈ Finset.Ico 1 d, ∀ k ∈ Finset.range (K+1), ∀ l ∈ Finset.range (K+1),
      l2X X (fun n => ‖∑ q ∈ P, ∑ m ∈ ntBlock2 d K r k l,
          boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq q d K m)‖)
        ≤ C0 * ((Real.sqrt (1/2))^(r-1) * (W (r-1) k * W r l)) := by
    intro r hr k _ l _
    rw [Finset.mem_Ico] at hr
    exact block2_l2X_le X hX P d K Pm Pp M hPm hPmp hprimeP hpK hpd hrange hwin hPmK hsand hMnn
      r k l hr.1 (by omega) (hsep2 r hr.1 hr.2)
  have hb0 : ∀ r ∈ Finset.Ico 1 d, ∀ k ∈ Finset.range (K+1),
      l2X X (fun n => ‖∑ q ∈ P, ∑ m ∈ ntBlock0 d K r k,
          boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq q d K m)‖)
        ≤ C0 * ((Real.sqrt (1/2))^(r-1) * W (r-1) k) := by
    intro r hr k _
    rw [Finset.mem_Ico] at hr
    exact block0_l2X_le X hX P d K Pm Pp M hPm hPmp hprimeP hpK hpd hrange hwin hsand hMnn
      r k hr.1 (by omega) (hsep2 r hr.1 hr.2)
  refine le_trans (add_le_add
    (Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun k hk =>
      Finset.sum_le_sum (fun l hl => hb2 r hr k hk l hl))))
    (Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun k hk => hb0 r hr k hk)))) ?_
  have hstep : (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
        C0 * ((Real.sqrt (1/2))^(r-1) * (W (r-1) k * W r l)))
      + (∑ r ∈ Finset.Ico 1 d, ∑ k ∈ Finset.range (K+1),
        C0 * ((Real.sqrt (1/2))^(r-1) * W (r-1) k))
      = C0 * ∑ r ∈ Finset.Ico 1 d, (Real.sqrt (1/2))^(r-1) * (T r * T (r+1) + T r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have e2 : ∑ k ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
          C0 * ((Real.sqrt (1/2))^(r-1) * (W (r-1) k * W r l))
        = C0 * ((Real.sqrt (1/2))^(r-1) * (T r * T (r+1))) := by
      have hTr1 : T (r+1) = ∑ l ∈ Finset.range (K+1), W r l := by rw [hTdef]; simp
      have hLHS : ∑ k ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
            C0 * ((Real.sqrt (1/2))^(r-1) * (W (r-1) k * W r l))
          = (C0 * (Real.sqrt (1/2))^(r-1)) * ∑ k ∈ Finset.range (K+1),
            ∑ l ∈ Finset.range (K+1), (W (r-1) k * W r l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      rw [hLHS, hTr1, hTdef, Finset.sum_mul_sum]; ring
    have e0 : ∑ k ∈ Finset.range (K+1), C0 * ((Real.sqrt (1/2))^(r-1) * W (r-1) k)
        = C0 * ((Real.sqrt (1/2))^(r-1) * T r) := by
      rw [hTdef, Finset.mul_sum, Finset.mul_sum]
    rw [e2, e0]; ring
  rw [hstep]
  refine le_trans (mul_le_mul_of_nonneg_left (hgeom T hT0 hTle) hC0nn) ?_
  rw [hC0, show (24:ℝ) * (1 + 2 * Real.pi) * M = (24 * (1 + 2 * Real.pi)) * M by ring,
    Real.sqrt_mul (by positivity)]
  apply le_of_eq; ring

/-- **Lower nonterminal family block-`L²` bound** (feeds
`concreteStripPacketBound_of_families`). -/
theorem lowerStrip_nonterminal_family_bound :
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      l2X X (fun n => ‖∑ p ∈ lowerStripPrimes X z,
          ∑ m ∈ paperNonterminalModes (lowerStripD X z) (lowerStripK X z),
          boxCoeff (1 / 100) (lowerStripD X z) (lowerStripK X z) m *
            expChar ((n : ℝ) * boxFreq p (lowerStripD X z) (lowerStripK X z) m)‖)
        ≤ Cn * Real.sqrt (lowerStripM X z) := by
  obtain ⟨B, pp, hB, hp, hW⟩ := coordinate_weightSum_poly_le
  obtain ⟨C, hC0, hgeomC⟩ := geom_poly_sum_bound B pp hB hp
  refine ⟨Real.sqrt (24 * (1 + 2 * Real.pi)) * C, by positivity, fun z hz => ?_⟩
  filter_upwards [lowerStrip_blockHyps_eventual z, lowerStrip_sep2_eventual z,
      lowerStripM_eventually_pos z, Filter.eventually_ge_atTop 1] with X hbh hsep hMpos hX1
  obtain ⟨hprime, hpK, hpd, hrange, hwin, hPmK, hsand⟩ := hbh
  have hPm : 0 < lowerStripPm X z := Real.exp_pos _
  have hLnn : 0 ≤ Ldef X := by
    have hX' : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    exact Real.log_nonneg (by nlinarith)
  have hPmp : lowerStripPm X z ≤ lowerStripPp X z := by
    unfold lowerStripPm lowerStripPp
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hLnn (by positivity) (by norm_num))
  exact nonterminal_family_of_data X hX1 (lowerStripPrimes X z) (lowerStripD X z)
    (lowerStripK X z) (lowerStripPm X z) (lowerStripPp X z) (lowerStripM X z) B pp C
    hPm hPmp hMpos.le hB hp hprime hpK hpd hrange hwin hPmK hsand hsep
    (fun i q => hW i (lowerStripK X z) q)
    (fun T hT0 hT => hgeomC (lowerStripD X z) T hT0 hT)

/-- **Upper nonterminal family block-`L²` bound** (feeds
`concreteStripPacketBound_of_families`). -/
theorem upperStrip_nonterminal_family_bound :
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      l2X X (fun n => ‖∑ p ∈ upperStripPrimes X z,
          ∑ m ∈ paperNonterminalModes (upperStripD X z) (upperStripK X z),
          boxCoeff (1 / 100) (upperStripD X z) (upperStripK X z) m *
            expChar ((n : ℝ) * boxFreq p (upperStripD X z) (upperStripK X z) m)‖)
        ≤ Cn * Real.sqrt (upperStripM X z) := by
  obtain ⟨B, pp, hB, hp, hW⟩ := coordinate_weightSum_poly_le
  obtain ⟨C, hC0, hgeomC⟩ := geom_poly_sum_bound B pp hB hp
  refine ⟨Real.sqrt (24 * (1 + 2 * Real.pi)) * C, by positivity, fun z hz => ?_⟩
  filter_upwards [upperStrip_blockHyps_eventual z, upperStrip_sep2_eventual z,
      upperStripM_eventually_pos z, Filter.eventually_ge_atTop 1] with X hbh hsep hMpos hX1
  obtain ⟨hprime, hpK, hpd, hrange, hwin, hPmK, hsand⟩ := hbh
  have hPm : 0 < upperStripPm X z := Real.exp_pos _
  have hLnn : 0 ≤ Ldef X := by
    have hX' : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    exact Real.log_nonneg (by nlinarith)
  have hPmp : upperStripPm X z ≤ upperStripPp X z := by
    unfold upperStripPm upperStripPp
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hLnn (by positivity) (by norm_num))
  exact nonterminal_family_of_data X hX1 (upperStripPrimes X z) (upperStripD X z)
    (upperStripK X z) (upperStripPm X z) (upperStripPp X z) (upperStripM X z) B pp C
    hPm hPmp hMpos.le hB hp hprime hpK hpd hrange hwin hPmK hsand hsep
    (fun i q => hW i (upperStripK X z) q)
    (fun T hT0 hT => hgeomC (upperStripD X z) T hT0 hT)

end Erdos731
end
