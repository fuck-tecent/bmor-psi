import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.QCharBasic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part009
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeShift
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeCancel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

-- SplitPrimes
section
open scoped BigOperators Topology NumberField
open Filter

namespace Seven
noncomputable section

private def apUpTo (q a n : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 (2 ^ n)).filter (fun p => p.Prime ∧ p ≡ a [MOD q])

private lemma apUpTo_mono (q a : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    apUpTo q a m ⊆ apUpTo q a n := by
  intro p hp
  simp only [apUpTo, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.pow_le_pow_right (by decide) hmn)⟩, hp.2⟩

private def apTheta (q a n : ℕ) : ℝ := ∑ p ∈ apUpTo q a n, Real.log p

private def apMass (q a n : ℕ) : ℝ := ∑ p ∈ apUpTo q a n, 1 / ((p : ℝ) - 1)

private lemma apTheta_limit {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun n : ℕ => apTheta q a n / (2 : ℝ) ^ n) atTop
      (𝓝 (q.totient : ℝ)⁻¹) := by
  have h := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hf (n : ℕ) : ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using Nat.floor_natCast (R := ℝ) (2 ^ n)
  simpa only [Function.comp_def, hf, apTheta, apUpTo] using h

private lemma apTheta_mass_le (q a n : ℕ) :
    apTheta q a (n + 1) - apTheta q a n ≤
      ((n : ℝ) + 1) * 2 ^ (n + 1) * (apMass q a (n + 1) - apMass q a n) := by
  have hs := apUpTo_mono q a (Nat.le_succ n)
  unfold apTheta apMass
  rw [← eq_sub_of_add_eq (Finset.sum_sdiff (f := fun p : ℕ => Real.log p) hs),
    ← eq_sub_of_add_eq (Finset.sum_sdiff (f := fun p : ℕ => 1 / ((p : ℝ) - 1)) hs),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h := (Finset.mem_sdiff.mp hp).1
  simp only [apUpTo, Finset.mem_filter, Finset.mem_Ioc] at h
  have h1 : (1 : ℝ) < p := by exact_mod_cast h.2.1.one_lt
  have h2 : (p : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast h.1.2
  calc
    _ ≤ Real.log ((2 : ℝ) ^ (n + 1)) := Real.log_le_log (by linarith) h2
    _ ≤ (n : ℝ) + 1 := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      apply mul_le_of_le_one_right (by positivity)
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma apMass_gain {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (q.totient : ℝ)⁻¹ / 8 * (1 / ((n : ℝ) + 1)) ≤
      apMass q a (n + 1) - apMass q a n := by
  let c := (q.totient : ℝ)⁻¹
  have ht : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have hc : 0 < c := by unfold c; positivity
  have hlim := apTheta_limit ha
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hlim.eventually (lt_mem_nhds (show 3 * c / 4 < c by linarith))).and
    (hlim.eventually (gt_mem_nhds (show c < 5 * c / 4 by linarith))))
  refine ⟨n₀, fun n hn => ?_⟩
  have hu := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp (hn₀ n hn).2
  have hd := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n + 1))).mp
    (hn₀ (n + 1) (Nat.le_succ_of_le hn)).1
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * 2 ^ (n + 1))
  calc
    _ = c / 8 * 2 ^ (n + 1) := by change _ * (c / 8 * _) = _; field_simp
    _ ≤ apTheta q a (n + 1) - apTheta q a n := by
      rw [pow_succ] at hd ⊢
      linarith
    _ ≤ _ := apTheta_mass_le q a n

/-- Arbitrarily large reciprocal mass in a reduced progression, after any cutoff. -/
theorem exists_prime_ap_reciprocal {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (N : ℕ) (B : ℝ) :
    ∃ D : Finset ℕ, (∀ p ∈ D, p.Prime ∧ p ≡ a [MOD q] ∧ N < p) ∧
      B < ∑ p ∈ D, 1 / ((p : ℝ) - 1) := by
  obtain ⟨k, hk⟩ := apMass_gain ha
  let m := k + N
  let c := (q.totient : ℝ)⁻¹ / 8
  have ht : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have hc : 0 < c := by unfold c; positivity
  let H := fun n : ℕ => ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)
  have hinc : ∀ n ≥ m, c * (H n - H m) ≤ apMass q a n - apMass q a m := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hstep : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := Finset.sum_range_succ _ n
      rw [hstep]
      have h := hk n ((Nat.le_add_right k N).trans hn)
      change c * _ ≤ _ at h
      linarith
  have hdiv : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hbig, hn⟩ :=
    ((hdiv.eventually (eventually_gt_atTop (B / c + H m))).and (eventually_ge_atTop m)).exists
  refine ⟨apUpTo q a n \ apUpTo q a m, ?_, ?_⟩
  · intro p hp
    obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hp
    simp only [apUpTo, Finset.mem_filter, Finset.mem_Ioc] at h h'
    refine ⟨h.2.1, h.2.2, ?_⟩
    by_contra! hsmall
    exact h' ⟨⟨h.1.1, (hsmall.trans (Nat.le_add_left N k)).trans Nat.lt_two_pow_self.le⟩, h.2⟩
  · rw [eq_sub_of_add_eq (Finset.sum_sdiff (f := fun p : ℕ => 1 / ((p : ℝ) - 1)) (apUpTo_mono q a hn))]
    apply lt_of_lt_of_le _ (hinc n hn)
    rw [mul_comm, ← div_lt_iff₀ hc]
    linarith

section Units

variable {F : Type*} [Field F] [NumberField F]

/-- Every exceptional residue characteristic divides a positive summand. -/
def unitOrderCutoff (u : (𝓞 F)ˣ) (M : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 M, Ideal.absNorm (Ideal.span {((u ^ i : (𝓞 F)ˣ) : 𝓞 F) - 1})

theorem orderOf_reduction_gt {u : (𝓞 F)ˣ} (hu : ¬ IsOfFinOrder u)
    {M : ℕ} (P : Ideal (𝓞 F)) (hP : unitOrderCutoff u M < Ideal.absNorm P) :
    M < orderOf (Units.map (Ideal.Quotient.mk P).toMonoidHom u) := by
  let φ := Units.map (Ideal.Quotient.mk P).toMonoidHom
  let n := orderOf (φ u)
  let : Finite (𝓞 F ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp
    (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hP))
  have hn : 0 < n := (isOfFinOrder_of_finite (φ u)).orderOf_pos
  by_contra! hnM
  have hm : n ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hn, hnM⟩
  let x := ((u ^ n : (𝓞 F)ˣ) : 𝓞 F) - 1
  have hx : x ≠ 0 := by
    intro hx
    exact hu (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext (sub_eq_zero.mp hx)⟩)
  have hval : φ (u ^ n) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one (φ u)
  have hmem : x ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    unfold x
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hval
  have hpos : 0 < Ideal.absNorm (Ideal.span {x}) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Ideal.span_singleton_eq_bot.not.mpr hx))
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  have hle : Ideal.absNorm (Ideal.span {x}) ≤ unitOrderCutoff u M := by
    unfold unitOrderCutoff
    exact Finset.single_le_sum (f := fun i => Ideal.absNorm (Ideal.span
      {((u ^ i : (𝓞 F)ˣ) : 𝓞 F) - 1})) (fun _ _ => Nat.zero_le _) hm
  exact (not_le_of_gt hP) ((Nat.le_of_dvd hpos hdvd).trans hle)

end Units

/-- Every rational prime in the progression, above seven, admits a
residue field of that prime cardinality. -/
theorem exists_split_prime_seven {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {7} ℚ F] {p : ℕ}
    (hp : p.Prime) (hmod : p ≡ 1 [MOD 7]) (hp7 : 7 < p) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ Ideal.absNorm P = p := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hpi := Nat.prime_iff_prime_int.mp hp
  let : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpi.ne_zero).mpr hpi).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hpi.ne_zero)
  obtain ⟨P, hP, hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hcast : (p : ZMod 7) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 7).mpr hmod
  have hnd : ¬ p ∣ 7 := fun h => (not_le_of_gt hp7) (Nat.le_of_dvd (by decide) h)
  refine ⟨P, hP, ?_⟩
  rw [← Ideal.pow_inertiaDeg p P,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p F P hnd, hcast, orderOf_one, pow_one]

/-- The auxiliary rational primes can be chosen with arbitrarily large
reciprocal mass. All of the designated non-torsion units simultaneously
have large order in every chosen residue field. -/
theorem exists_large_unit_order_seven
    (U : Finset (𝓞 (CyclotomicField 7 ℚ))ˣ) (hU : ∀ u ∈ U, ¬ IsOfFinOrder u)
    (M N : ℕ) (B : ℝ) :
    ∃ D : Finset ℕ, B < (∑ p ∈ D, 1 / ((p : ℝ) - 1)) ∧
      ∀ p ∈ D, p.Prime ∧ p ≡ 1 [MOD 7] ∧ N < p ∧
        ∃ P : Ideal (𝓞 (CyclotomicField 7 ℚ)), P.IsMaximal ∧ Ideal.absNorm P = p ∧
          ∀ u ∈ U, M < orderOf (Units.map (Ideal.Quotient.mk P).toMonoidHom u) := by
  let : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let C := ∑ u ∈ U, unitOrderCutoff u M
  obtain ⟨D, hD, hB⟩ := exists_prime_ap_reciprocal
    (show Nat.Coprime 1 7 by decide) (7 + N + C) B
  refine ⟨D, hB, ?_⟩
  intro p hp
  obtain ⟨hprime, hmod, hgt⟩ := hD p hp
  obtain ⟨P, hP, hn⟩ := exists_split_prime_seven (F := CyclotomicField 7 ℚ)
    hprime hmod (by omega)
  refine ⟨hprime, hmod, by omega, P, hP, hn, ?_⟩
  intro u hu
  apply orderOf_reduction_gt (hU u hu)
  rw [hn]
  have hle : unitOrderCutoff u M ≤ C :=
    Finset.single_le_sum (f := fun v => unitOrderCutoff v M) (fun _ _ => Nat.zero_le _) hu
  omega

/-- Any choice of prime-field coordinates with distinct characteristics
is surjective already on the rational integers. -/
theorem prime_coordinates_surjective {R : Type*} [CommRing R]
    {D : Finset ℕ} (hD : ∀ p ∈ D, Nat.Prime p)
    (φ : ∀ p : D, R →+* ZMod p.val) :
    Function.Surjective (fun x : R => fun p : D => φ p x) := by
  intro y
  let n := Nat.chineseRemainderOfFinset (fun p : D => (y p).val)
    (fun p : D => p.val) Finset.univ (fun p _ => (hD p.val p.property).ne_zero)
    (fun p _ q _ hpq => (Nat.coprime_primes (hD p.val p.property)
      (hD q.val q.property)).mpr (Subtype.coe_ne_coe.mpr hpq))
  refine ⟨(n.val : R), ?_⟩
  funext p
  let : NeZero p.val := ⟨(hD p.val p.property).ne_zero⟩
  change φ p (n.val : R) = y p
  rw [map_natCast, (ZMod.natCast_eq_natCast_iff n.val (y p).val p.val).mpr
    (n.property p (Finset.mem_univ p)), ZMod.natCast_zmod_val]

private theorem coordinate_of_ideal {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 F)) (hP : Ideal.absNorm P = p) :
    ∃ φ : 𝓞 F →+* ZMod p,
      (∀ x : 𝓞 F, x ≠ 0 → Ideal.absNorm (Ideal.span {x}) < p → φ x ≠ 0) ∧
      ∀ u : (𝓞 F)ˣ, orderOf (Units.map φ.toMonoidHom u) =
        orderOf (Units.map (Ideal.Quotient.mk P).toMonoidHom u) := by
  let : Finite (𝓞 F ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (hP ▸ hp.ne_zero)
  let : Fintype (𝓞 F ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 F ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card]
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hP
  let e := (ZMod.ringEquivOfPrime _ hp hcard).symm
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk P), ?_, ?_⟩
  · intro x hx hlt h
    have hmem : x ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      (e.injective (h.trans (map_zero e).symm))
    have hpos : 0 < Ideal.absNorm (Ideal.span {x}) :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr hx))
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    exact (not_le_of_gt hlt) (hP ▸ Nat.le_of_dvd hpos hdvd)
  · intro u
    exact orderOf_injective (Units.map e.toRingHom.toMonoidHom)
      (Units.map_injective e.injective) (Units.map (Ideal.Quotient.mk P).toMonoidHom u)

/-- Construct simultaneous prime-field coordinates. They avoid every
specified nonzero element, and their unit orders exceed the threshold. -/
theorem exists_auxiliary_coordinates_seven
    (U : Finset (𝓞 (CyclotomicField 7 ℚ))ˣ) (hU : ∀ u ∈ U, ¬ IsOfFinOrder u)
    (W : Finset (𝓞 (CyclotomicField 7 ℚ))) (hW : ∀ x ∈ W, x ≠ 0)
    (M N : ℕ) (B : ℝ) :
    ∃ D : Finset ℕ, B < (∑ p ∈ D, 1 / ((p : ℝ) - 1)) ∧
      (∀ p ∈ D, p.Prime ∧ p ≡ 1 [MOD 7] ∧ N < p) ∧
      ∃ φ : ∀ p : D, 𝓞 (CyclotomicField 7 ℚ) →+* ZMod p.val,
        Function.Surjective (fun x => fun p : D => φ p x) ∧
        (∀ p : D, ∀ x ∈ W, φ p x ≠ 0) ∧
        ∀ p : D, ∀ u ∈ U, M < orderOf (Units.map (φ p).toMonoidHom u) := by
  let C := ∑ x ∈ W, Ideal.absNorm (Ideal.span {x})
  obtain ⟨D, hB, hD⟩ := exists_large_unit_order_seven U hU M (N + C) B
  have hcoord (p : D) : ∃ φ : 𝓞 (CyclotomicField 7 ℚ) →+* ZMod p.val,
      (∀ x ∈ W, φ x ≠ 0) ∧ ∀ u ∈ U, M < orderOf (Units.map φ.toMonoidHom u) := by
    obtain ⟨hp, _, hN, P, _, hn, horder⟩ := hD p.val p.property
    obtain ⟨φ, hφ, hφord⟩ := coordinate_of_ideal hp P hn
    refine ⟨φ, ?_, ?_⟩
    · intro x hx
      apply hφ x (hW x hx)
      have hle : Ideal.absNorm (Ideal.span {x}) ≤ C :=
        Finset.single_le_sum (f := fun y => Ideal.absNorm (Ideal.span {y}))
          (fun _ _ => Nat.zero_le _) hx
      exact lt_of_le_of_lt (hle.trans (Nat.le_add_left C N)) hN
    · intro u hu
      rw [hφord]
      exact horder u hu
  choose φ hφ ho using hcoord
  refine ⟨D, hB, ?_, φ, prime_coordinates_surjective (fun p hp => (hD p hp).1) φ, hφ, ho⟩
  intro p hp
  obtain ⟨h, hm, hN, _⟩ := hD p hp
  exact ⟨h, hm, lt_of_le_of_lt (Nat.le_add_right N C) hN⟩

/-- This is the weight for independent uniformly sampled nonzero coordinates. -/
theorem prime_coordinate_height (D : Finset ℕ) [h : ∀ p : D, Fact p.val.Prime] :
    (∑ p : D, 1 / (Fintype.card (ZMod p.val)ˣ : ℝ)) =
      ∑ p ∈ D, 1 / ((p : ℝ) - 1) := by
  rw [← Finset.sum_attach D (fun p => 1 / ((p : ℝ) - 1))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (h p).out,
    Nat.cast_sub (h p).out.one_lt.le, Nat.cast_one]

section UnitProjection

variable {ι G R : Type*} [Group G] [CommRing R] {F : ι → Type*} [∀ i, CommRing (F i)]

/-- Simultaneous reduction of a unit action. The original group may be infinite. -/
def coordinateGroupMap (u : G →* Rˣ) (φ : ∀ i, R →+* F i) :
    G →* (∀ i, (F i)ˣ) where
  toFun g i := Units.map (φ i).toMonoidHom (u g)
  map_one' := by funext i; simp
  map_mul' _ _ := by funext i; simp

/-- The finite image projects to each coordinate, with no independence
assumption on the original action. -/
def coordinateProjection (u : G →* Rˣ) (φ : ∀ i, R →+* F i) (i : ι) :
    (coordinateGroupMap u φ).range →* (F i)ˣ where
  toFun g := g.val i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coordinateProjection_apply (u : G →* Rˣ) (φ : ∀ i, R →+* F i) (i : ι) (g : G) :
    coordinateProjection u φ i ((coordinateGroupMap u φ).rangeRestrict g) =
      Units.map (φ i).toMonoidHom (u g) := rfl

theorem coordinateProjection_card [∀ i, Finite (F i)]
    (u : G →* Rˣ) (φ : ∀ i, R →+* F i) {M : ℕ} (g : G)
    (horder : ∀ i, M < orderOf (Units.map (φ i).toMonoidHom (u g))) (i : ι) :
    (M : ℝ) ≤ (Nat.card (coordinateProjection u φ i).range : ℝ) := by
  have hm : Units.map (φ i).toMonoidHom (u g) ∈ (coordinateProjection u φ i).range :=
    ⟨(coordinateGroupMap u φ).rangeRestrict g, rfl⟩
  have hc := (coordinateProjection u φ i).range.orderOf_le_card (Set.toFinite _) hm
  exact_mod_cast ((horder i).le.trans hc)

end UnitProjection

end
end Seven
end

-- ConeUnits
section
open NumberField NumberField.IsCMField
open scoped BigOperators
namespace Seven
noncomputable section

private theorem sevenCM : IsCMField K := by
  let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  exact IsCyclotomicExtension.Rat.isCMField K (S := {7}) ⟨7, by simp, by decide⟩

local instance : IsCMField K := sevenCM

/-- Complex conjugation in the integral model. -/
def starO : O ≃+* O := (ringOfIntegersComplexConj K).toRingEquiv

theorem starO_involutive : Function.Involutive starO := by
  intro x
  apply RingOfIntegers.ext
  exact complexConj_apply_apply K x

theorem starO_at_place (σ : K →+* ℂ) (x : O) :
    σ (starO x : K) = starRingEnd ℂ (σ (x : K)) :=
  complexEmbedding_complexConj K σ x

/-- The real units congruent to one at the fixed level. -/
def coneE (W : Ideal O) : Subgroup Oˣ :=
  realUnits K ⊓ (Units.map (Ideal.Quotient.mk W).toMonoidHom).ker

theorem coneE_finiteIndex (W : Ideal O) (hW : W ≠ ⊥) : (coneE W).FiniteIndex := by
  let : Finite (O ⧸ W) := (Ideal.absNorm_ne_zero_iff W).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hW)
  unfold coneE
  rw [← unitsMulComplexConjInv_ker]
  infer_instance

theorem coneE_mem (W : Ideal O) (u : Oˣ) :
    u ∈ coneE W ↔ starO (u : O) = (u : O) ∧ Ideal.Quotient.mk W (u : O) = 1 := by
  rw [coneE, Subgroup.mem_inf, ← unitsComplexConj_eq_self_iff, MonoidHom.mem_ker,
    Units.ext_iff, Units.ext_iff]
  rfl

theorem coneE_conjugate_coordinates {R : Type*} [CommRing R] (φ : O →+* R)
    {W : Ideal O} {u : Oˣ} (hu : u ∈ coneE W) :
    φ (starO (u : O)) = φ (u : O) :=
  congrArg φ ((coneE_mem W u).mp hu).1

section Event

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]

/-- Equality on a conjugate pair after dividing by z. The cross-product
form avoids divisions and is valid on all representatives. -/
def coneEvent (W : Ideal O) (b z : O) (φ : ∀ i, O →+* F i) (y : O) : Prop :=
  Ideal.Quotient.mk W y = Ideal.Quotient.mk W b ∧
    ∀ i, φ i y ≠ 0 ∧ φ i (starO y) ≠ 0 ∧
      φ i y * φ i (starO z) = φ i (starO y) * φ i z

theorem coneEvent_mul {W : Ideal O} {u : Oˣ} (hu : u ∈ coneE W)
    (b z : O) (φ : ∀ i, O →+* F i) (y : O) :
    coneEvent W b z φ ((u : O) * y) ↔ coneEvent W b z φ y := by
  obtain ⟨hs, hw⟩ := (coneE_mem _ _).mp hu
  unfold coneEvent
  rw [map_mul, hw, one_mul]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  have hne := (u.isUnit.map (φ i)).ne_zero
  rw [map_mul starO, hs, map_mul, map_mul, mul_assoc, mul_assoc, mul_right_inj' hne]
  simp only [ne_eq, mul_eq_zero, hne, false_or]

end Event

section Average
variable {U A : Type*} [CommGroup U] [CommGroup A]

/-- Events invariant under E descend to a transversal even when the
residue homomorphism itself does not descend. -/
lemma coset_event_eq (π : U →* A) (E : Subgroup U) (f : A → ℝ)
    (hf : ∀ e ∈ E, ∀ a, f (a * π e) = f a) (a : A) {u v : U}
    (h : QuotientGroup.mk' E u = QuotientGroup.mk' E v) :
    f (a * π u) = f (a * π v) := by
  obtain ⟨e, he, rfl⟩ := (QuotientGroup.mk'_eq_mk' E).mp h
  rw [map_mul, ← mul_assoc, hf e he]

theorem coset_event_average (π : U →* A) (E : Subgroup U)
    [Fintype (U ⧸ E)] [Fintype π.range] (f : A → ℝ)
    (hf : ∀ e ∈ E, ∀ a, f (a * π e) = f a) (a : A) :
    (𝔼 v : U ⧸ E, f (a * π v.out)) = 𝔼 h : π.range, f (a * (h : A)) := by
  have hv (v : U ⧸ E) : QuotientGroup.mk' E v.out = v := Quotient.out_eq v
  have h₁ (h : π.range) :
      (𝔼 v : U ⧸ E, f (a * π v.out)) =
      𝔼 v : U ⧸ E, f (a * (π v.out * (h : A))) := by
    obtain ⟨u, hu⟩ := h.property
    symm
    refine Fintype.expect_equiv (Equiv.mulRight (QuotientGroup.mk' E u)) _ _ fun v => ?_
    rw [← hu, ← map_mul]
    apply coset_event_eq π E f hf
    rw [map_mul, hv, hv]
    rfl
  have h₂ (v : U ⧸ E) :
      (𝔼 h : π.range, f (a * (π v.out * (h : A)))) =
      𝔼 h : π.range, f (a * (h : A)) := by
    exact Fintype.expect_equiv (Equiv.mulLeft (π.rangeRestrict v.out)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 h : π.range, 𝔼 v : U ⧸ E, f (a * (π v.out * (h : A))) := by
      simp_rw [← h₁]
      exact (Fintype.expect_const _).symm
    _ = _ := by
      rw [Finset.expect_comm]
      simp_rw [h₂]
      exact Fintype.expect_const _

end Average

open scoped nonZeroDivisors
open NumberField.mixedEmbedding.fundamentalCone

abbrev ConeIdeal := {I : (Ideal O)⁰ // Submodule.IsPrincipal I.val}
abbrev ConeTorsion := NumberField.Units.torsion K

local instance coneTorsionFinite : Fintype ConeTorsion := Fintype.ofFinite _

/-- One generator for every torsion label, in the original fundamental cone. -/
def conePoint (J : ConeIdeal) (ζ : ConeTorsion) : O :=
  preimageOfMemIntegerSet ((integerSetEquiv K).symm (J,ζ))

lemma conePoint_span (J : ConeIdeal) (ζ : ConeTorsion) :
    Ideal.span {conePoint J ζ} = J.val.val := by
  have h := integerSetEquiv_apply_fst ((integerSetEquiv K).symm (J,ζ))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

lemma conePoint_mem (J : ConeIdeal) (ζ : ConeTorsion) :
    mixedEmbedding K (conePoint J ζ : K) ∈ mixedEmbedding.fundamentalCone K := by
  rw [conePoint, mixedEmbedding_preimageOfMemIntegerSet]
  exact ((integerSetEquiv K).symm (J,ζ)).property.1

lemma conePoint_absNorm (J : ConeIdeal) (ζ : ConeTorsion) :
    (Algebra.norm ℤ (conePoint J ζ)).natAbs = Ideal.absNorm J.val.val := by
  rw [← Ideal.absNorm_span_singleton, conePoint_span]

lemma conePoint_injective :
    Function.Injective (fun p : ConeIdeal × ConeTorsion => conePoint p.1 p.2) := by
  intro p q h
  apply (integerSetEquiv K).symm.injective
  apply Subtype.ext
  rw [← mixedEmbedding_preimageOfMemIntegerSet, ← mixedEmbedding_preimageOfMemIntegerSet
    ((integerSetEquiv K).symm q)]
  exact congrArg (fun x : O => mixedEmbedding K (x : K)) h

lemma conePoint_complete {x : O} (hx : mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K) :
    ∃ J ζ, conePoint J ζ = x := by
  have ht : mixedEmbedding K (x : K) ∈ integerSet K := mem_integerSet.mpr ⟨hx,x,rfl⟩
  let a : integerSet K := ⟨_,ht⟩
  refine ⟨(integerSetEquiv K a).1,(integerSetEquiv K a).2,?_⟩
  unfold conePoint
  rw [Prod.mk.eta, Equiv.symm_apply_apply]
  exact preimageOfMemIntegerSet_mixedEmbedding ht

section Count

variable {R : Type*} [CommRing R]

def coneUnitMap (φ : O →+* R) : Oˣ →* Rˣ := Units.map φ.toMonoidHom

/-- The quotient of the unit group is averaged with multiplicities, one
translation for each coset. Only the event must be constant on E. -/
theorem cone_translate_average (φ : O →+* R) (E : Subgroup Oˣ)
    [Fintype (Oˣ ⧸ E)] [Fintype (coneUnitMap φ).range] (f : R → ℝ)
    (hf : ∀ e ∈ E, ∀ a, f (a * φ e) = f a) {x y : O}
    (hg : Ideal.span {x} = Ideal.span {y}) :
    (𝔼 v : Oˣ ⧸ E, f (φ (y * (v.out : O)))) =
      𝔼 h : (coneUnitMap φ).range, f (φ x * (h.val : R)) := by
  obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp hg
  let π := coneUnitMap φ
  let F := fun a : Rˣ => f (φ x * (a : R))
  have hF (e) (he : e ∈ E) (a : Rˣ) : F (a * π e) = F a := by
    unfold F
    rw [Units.val_mul, ← mul_assoc]
    exact hf e he _
  calc
    _ = 𝔼 v : Oˣ ⧸ E, F (π u * π v.out) := by
      unfold F
      simp only [map_mul, Units.val_mul, mul_assoc]
      rfl
    _ = 𝔼 h : π.range, F (π u * (h : Rˣ)) := coset_event_average π E F hF _
    _ = _ := Fintype.expect_equiv (Equiv.mulLeft (π.rangeRestrict u)) _ _ (fun _ => rfl)

/-- Exact event count w |U/E| |aH ∩ C| / |H| for any representative x
of the underlying principal ideal. Here H is the image of all units. -/
theorem cone_translate_count (φ : O →+* R) (E : Subgroup Oˣ)
    [Fintype (Oˣ ⧸ E)] [Fintype (coneUnitMap φ).range]
    (C : Set R) [DecidablePred (· ∈ C)] (hC : ∀ e ∈ E, ∀ a, a * φ e ∈ C ↔ a ∈ C)
    (J : ConeIdeal) {x : O} (hx : Ideal.span {x} = J.val.val) :
    (∑ ζ : ConeTorsion, ∑ v : Oˣ ⧸ E,
      if φ (conePoint J ζ * (v.out : O)) ∈ C then (1 : ℝ) else 0) =
      (Fintype.card ConeTorsion : ℝ) * Fintype.card (Oˣ ⧸ E) *
        ((Finset.univ.filter fun h : (coneUnitMap φ).range => φ x * (h.val : R) ∈ C).card : ℝ) /
        Fintype.card (coneUnitMap φ).range := by
  let f := fun r : R => if r ∈ C then (1 : ℝ) else 0
  have hf : ∀ e ∈ E, ∀ a, f (a * φ e) = f a := by
    intro e he a
    simp only [f, hC e he]
  let N := (Finset.univ.filter fun h : (coneUnitMap φ).range => φ x * (h.val : R) ∈ C).card
  have hζ (ζ : ConeTorsion) :
      (∑ v : Oˣ ⧸ E, f (φ (conePoint J ζ * (v.out : O)))) =
        (Fintype.card (Oˣ ⧸ E) : ℝ) * (N / (Fintype.card (coneUnitMap φ).range : ℝ)) := by
    have ha := cone_translate_average φ E f hf (hx.trans (conePoint_span J ζ).symm)
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_eq_iff
      (by positivity : (Fintype.card (Oˣ ⧸ E) : ℝ) ≠ 0)] at ha
    rw [ha, mul_comm]
    simp only [f, N, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (∑ ζ : ConeTorsion, ∑ v : Oˣ ⧸ E, f (φ (conePoint J ζ * (v.out : O)))) = _
  simp_rw [hζ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold N
  ring

end Count

open CMGold
open scoped Classical ComplexConjugate

section Ray

variable {d : O}

/-- The event is restricted to invertible classes. -/
def rayConeCoeff [Fintype (QMod d)ˣ] (C : Set (QMod d)) (χ : QChar d) : ℂ :=
  ∑ a : (QMod d)ˣ, if (a : QMod d) ∈ C then conj (χ (a : QMod d)) else 0

lemma rayConeCoeff_one [Fintype (QMod d)ˣ] (C : Set (QMod d)) :
    rayConeCoeff C 1 =
      ((Finset.univ.filter fun a : (QMod d)ˣ => (a : QMod d) ∈ C).card : ℂ) := by
  unfold rayConeCoeff
  simp only [MulChar.one_apply (Units.isUnit _), map_one, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

lemma rayConeCoeff_bound [Fintype (QMod d)ˣ] (hd : d ≠ 0) (C : Set (QMod d)) (χ : QChar d) :
    ‖rayConeCoeff C χ‖ ≤
      ((Finset.univ.filter fun a : (QMod d)ˣ => (a : QMod d) ∈ C).card : ℝ) := by
  rw [rayConeCoeff, ← Finset.sum_filter]
  apply (norm_sum_le _ _).trans
  simp only [Complex.norm_conj, norm_qChar_apply hd, Units.isUnit, ite_true, Finset.sum_const,
    nsmul_eq_mul, mul_one, le_refl]

lemma rayCone_fourier [Fintype (QMod d)ˣ] [Fintype (QChar d)]
    (hd : d ≠ 0) (C : Set (QMod d)) (hC : ∀ a ∈ C, IsUnit a) (r : QMod d) :
    (qTotient d : ℂ) * (↑(if r ∈ C then (1 : ℝ) else 0) : ℂ) =
      ∑ χ : QChar d, rayConeCoeff C χ * χ r := by
  let s := Finset.univ.filter fun a : (QMod d)ˣ => (a : QMod d) ∈ C
  simp_rw [rayConeCoeff, ← Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [sum_qChar_unit_orthog hd]
  by_cases hr : r ∈ C
  · obtain ⟨u, rfl⟩ := hC r hr
    have hu : u ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
    rw [Finset.sum_eq_single_of_mem u hu]
    · simp [hr]
    intro a _ hau
    exact ite_eq_right (fun h => hau (Units.val_injective h.symm))
  · rw [ite_eq_right hr, Complex.ofReal_zero, mul_zero]
    symm
    exact Finset.sum_eq_zero fun a ha => ite_eq_right
      (fun h : r = (a : QMod d) => hr (h.symm ▸ (Finset.mem_filter.mp ha).2))

abbrev coneUnitImage (d : O) := (coneUnitMap (qModMk d)).range

def rayUnitTrivial (χ : QChar d) : Prop :=
  ∀ u : Oˣ, qCharEval χ (u : O) = 1

lemma rayCone_unit_average [Fintype (coneUnitImage d)] (χ : QChar d) :
    (𝔼 h : coneUnitImage d, χ (h.val : QMod d)) =
      if rayUnitTrivial χ then 1 else 0 := by
  split_ifs with hχ
  · have he (h : coneUnitImage d) : χ (h.val : QMod d) = 1 := by
      obtain ⟨u, hu⟩ := h.property
      rw [← hu]
      exact hχ u
    simp_rw [he]
    exact Fintype.expect_const _
  unfold rayUnitTrivial at hχ
  obtain ⟨u, hu⟩ := not_forall.mp hχ
  apply eq_zero_of_mul_eq_self_left hu
  rw [Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.mulLeft ((coneUnitMap (qModMk d)).rangeRestrict u))
    _ _ (fun h => ?_)
  change χ (qModMk d (u : O)) * χ (h.val : QMod d) =
    χ (↑((coneUnitMap (qModMk d) u) * h.val) : QMod d)
  rw [Units.val_mul, map_mul]
  rfl

private lemma ofReal_expect {V : Type*} [Fintype V] (f : V → ℝ) :
    (↑(𝔼 v, f v) : ℂ) = 𝔼 v, (↑(f v) : ℂ) := by
  rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, Fintype.expect_eq_sum_div_card]

/-- Averages over the unit transversal keep exactly the unit-trivial
characters. The formula includes noninvertible generators, with zero weight. -/
theorem cone_ray_expansion [Fintype (QMod d)ˣ] [Fintype (QChar d)]
    [Fintype (coneUnitImage d)] (hd : d ≠ 0) (E : Subgroup Oˣ)
    [Fintype (Oˣ ⧸ E)] (C : Set (QMod d))
    (hC : ∀ a ∈ C, IsUnit a) (he : ∀ e ∈ E, ∀ a, a * qModMk d e ∈ C ↔ a ∈ C)
    {x y : O} (hg : Ideal.span {x} = Ideal.span {y}) :
    (qTotient d : ℂ) *
      (↑(𝔼 v : Oˣ ⧸ E, if qModMk d (y * (v.out : O)) ∈ C then (1 : ℝ) else 0) : ℂ) =
      ∑ χ : QChar d, if rayUnitTrivial χ then rayConeCoeff C χ * qCharEval χ x else 0 := by
  let f := fun r : QMod d => if r ∈ C then (1 : ℝ) else 0
  have hf : ∀ e ∈ E, ∀ a, f (a * qModMk d e) = f a := by
    intro e h a
    simp only [f, he e h]
  have hav := cone_translate_average (qModMk d) E f hf hg
  unfold f at hav
  rw [hav, ofReal_expect, Finset.mul_expect]
  simp_rw [rayCone_fourier hd C hC]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  simp_rw [map_mul χ, ← mul_assoc]
  rw [← Finset.mul_expect, rayCone_unit_average]
  unfold qCharEval
  split_ifs <;> simp

section Weighted
variable [Fintype (QMod d)ˣ]

def rayVolume (C : Set (QMod d)) : ℕ :=
  (Finset.univ.filter fun a : (QMod d)ˣ => (a : QMod d) ∈ C).card

/-- A character nontrivial along a direction that preserves the event
has zero coefficient, including for a deleted local constraint. -/
theorem rayConeCoeff_vanish (C : Set (QMod d)) (χ : QChar d)
    (v : (QMod d)ˣ) (hχ : χ (v : QMod d) ≠ 1)
    (hC : ∀ a, (v : QMod d) * a ∈ C ↔ a ∈ C) : rayConeCoeff C χ = 0 := by
  have hv : conj (χ (v : QMod d)) ≠ 1 := by
    intro h
    exact hχ (by simpa using congrArg (starRingEnd ℂ) h)
  apply eq_zero_of_mul_eq_self_left hv
  rw [rayConeCoeff, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun a => ?_
  rw [show Equiv.mulLeft v a = v * a by rfl]
  simp only [Units.val_mul, hC, map_mul, mul_ite, mul_zero]

def coneEventMean (d : O) (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)]
    (C : Set (QMod d)) (y : O) : ℝ :=
  𝔼 v : Oˣ ⧸ E, if qModMk d (y * (v.out : O)) ∈ C then 1 else 0

/-- The aggregate estimate accepts arbitrary weights, in particular the
von Mangoldt weight restricted to prime ideals in a norm interval. -/
theorem cone_ray_sum_error [Fintype (QChar d)] [Fintype (coneUnitImage d)]
    (hd : d ≠ 0) (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d))
    (hC : ∀ a ∈ C, IsUnit a) (he : ∀ e ∈ E, ∀ a, a * qModMk d e ∈ C ↔ a ∈ C)
    {ι : Type*} (T : Finset ι) (w : ι → ℂ) (x y : ι → O)
    (hg : ∀ i ∈ T, Ideal.span {x i} = Ideal.span {y i})
    {err : ℝ} (herr : 0 ≤ err)
    (hχ : ∀ χ : QChar d, χ ≠ 1 → rayUnitTrivial χ → rayConeCoeff C χ ≠ 0 →
      ‖∑ i ∈ T, w i * qCharEval χ (x i)‖ ≤ err) :
    ‖(qTotient d : ℂ) * (∑ i ∈ T, w i * (coneEventMean d E C (y i) : ℂ)) -
        (rayVolume C : ℂ) * (∑ i ∈ T, w i * qCharEval (1 : QChar d) (x i))‖ ≤
      (qTotient d : ℝ) * ((rayVolume C : ℝ) * err) := by
  let term := fun χ : QChar d =>
    if rayUnitTrivial χ then rayConeCoeff C χ * ∑ i ∈ T, w i * qCharEval χ (x i) else 0
  have hsum : (qTotient d : ℂ) * (∑ i ∈ T, w i * (coneEventMean d E C (y i) : ℂ)) =
      ∑ χ : QChar d, term χ := by
    rw [Finset.mul_sum]
    have hs (i) (hi : i ∈ T) :
        (qTotient d : ℂ) * (w i * (coneEventMean d E C (y i) : ℂ)) =
        ∑ χ : QChar d, if rayUnitTrivial χ then
          rayConeCoeff C χ * (w i * qCharEval χ (x i)) else 0 := by
      rw [mul_left_comm, coneEventMean, cone_ray_expansion hd E C hC he (hg i hi), Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    unfold term
    by_cases hu : rayUnitTrivial χ
    · simp only [ite_eq_left hu, Finset.mul_sum]
    · simp only [ite_eq_right hu, Finset.sum_const_zero]
  have ht : term 1 = (rayVolume C : ℂ) * ∑ i ∈ T, w i * qCharEval (1 : QChar d) (x i) := by
    have h₁ : rayUnitTrivial (1 : QChar d) := fun u => MulChar.one_apply (u.isUnit.map (qModMk d))
    unfold term
    rw [ite_eq_left h₁, rayConeCoeff_one]
    rfl
  rw [hsum, ← ht, ← Finset.sum_erase_eq_sub (Finset.mem_univ (1 : QChar d))]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _χ ∈ Finset.univ.erase (1 : QChar d), (rayVolume C : ℝ) * err)
  · refine Finset.sum_le_sum fun χ h => ?_
    have hne := (Finset.mem_erase.mp h).1
    unfold term
    split_ifs with hu
    · by_cases hc : rayConeCoeff C χ = 0
      · rw [hc, zero_mul, norm_zero]
        positivity
      rw [norm_mul]
      exact mul_le_mul (rayConeCoeff_bound hd C χ) (hχ χ hne hu hc)
        (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_zero]
      positivity
  · rw [Finset.sum_const, nsmul_eq_mul, ← card_qChar_eq_qTotient hd]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)

end Weighted

end Ray

section CRT

variable {R : Type*} [CommRing R] {W : Ideal O} {d : O}

/-- The chosen half of the conjugate coordinates is encoded by a single
ring map to R, which may itself be a product of residue fields. -/
def coneCoordinates (W : Ideal O) (φ : O →+* R) : O →+* (O ⧸ W) × R × R :=
  (Ideal.Quotient.mk W).prod (φ.prod (φ.comp starO.toRingHom))

def coneCRT (φ : O →+* R)
    (hker : spanI d = RingHom.ker (coneCoordinates W φ))
    (hs : Function.Surjective (coneCoordinates W φ)) :
    QMod d ≃+* (O ⧸ W) × R × R :=
  (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hs)

lemma coneCRT_apply (φ : O →+* R)
    (hker : spanI d = RingHom.ker (coneCoordinates W φ))
    (hs : Function.Surjective (coneCoordinates W φ)) (x : O) :
    coneCRT φ hker hs (qModMk d x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)) := by
  rw [coneCRT, RingEquiv.trans_apply, qModMk, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

variable (ε : QMod d ≃+* (O ⧸ W) × R × R)

def coneCRTUnits : (QMod d)ˣ ≃* (O ⧸ W)ˣ × Rˣ × Rˣ :=
  (Units.mapEquiv ε.toMulEquiv).trans
    (MulEquiv.prodUnits.trans ((MulEquiv.refl _).prodCongr MulEquiv.prodUnits))

include ε in
theorem coneCRT_card [Fintype (O ⧸ W)ˣ] [Fintype Rˣ] [Fintype (QMod d)ˣ] (hd : d ≠ 0) :
    qTotient d = Fintype.card (O ⧸ W)ˣ * Fintype.card Rˣ ^ 2 := by
  rw [← card_qMod_units_eq_qTotient hd, Fintype.card_congr (coneCRTUnits ε).toEquiv,
    Fintype.card_prod, Fintype.card_prod, sq]

def coneRays (b : (O ⧸ W)ˣ) (u v : Rˣ) : Set (QMod d) :=
  Set.range fun x : Rˣ => (↑((coneCRTUnits ε).symm (b,u*x,v*x)) : QMod d)

lemma coneRays_unit (b : (O ⧸ W)ˣ) (u v : Rˣ) : ∀ a ∈ coneRays ε b u v, IsUnit a := by
  rintro _ ⟨x,rfl⟩
  exact Units.isUnit _

theorem coneRays_volume [Fintype Rˣ] [Fintype (QMod d)ˣ] (b : (O ⧸ W)ˣ) (u v : Rˣ) :
    rayVolume (coneRays ε b u v) = Fintype.card Rˣ := by
  unfold rayVolume
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun x _ => (coneCRTUnits ε).symm (b,u*x,v*x)) ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩
  · intro x _ y _ h
    have h' := (coneCRTUnits ε).symm.injective h
    exact mul_left_cancel (Prod.mk.inj (Prod.mk.inj h').2).1
  · intro a ha
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨x,Finset.mem_univ _, Units.val_injective hx⟩

private lemma coneRays_mul_right (b : (O ⧸ W)ˣ) (u v : Rˣ) {e : (QMod d)ˣ}
    {k : Rˣ} (he : coneCRTUnits ε e = (1,k,k)) {a : QMod d} (ha : a ∈ coneRays ε b u v) :
    a * (e : QMod d) ∈ coneRays ε b u v := by
  obtain ⟨x,rfl⟩ := ha
  refine ⟨x * k, ?_⟩
  rw [← Units.val_mul]
  apply congrArg Units.val
  apply (coneCRTUnits ε).injective
  rw [map_mul, he, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  simp only [Prod.mk_mul_mk, mul_one, mul_assoc]

theorem coneRays_mul (b : (O ⧸ W)ˣ) (u v : Rˣ) {e : (QMod d)ˣ}
    {k : Rˣ} (he : coneCRTUnits ε e = (1,k,k)) (a : QMod d) :
    a * (e : QMod d) ∈ coneRays ε b u v ↔ a ∈ coneRays ε b u v := by
  refine ⟨fun ha => ?_, coneRays_mul_right ε b u v he⟩
  have he' : coneCRTUnits ε e⁻¹ = (1,k⁻¹,k⁻¹) := by
    rw [map_inv, he]
    simp
  have hh := coneRays_mul_right ε b u v he' ha
  rwa [mul_assoc, e.mul_inv, mul_one] at hh

theorem coneRays_stable (φ : O →+* R)
    (hε : ∀ x : O, ε (qModMk d x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)))
    (b : (O ⧸ W)ˣ) (u v : Rˣ) (e : Oˣ) (he : e ∈ coneE W) (a : QMod d) :
    a * qModMk d e ∈ coneRays ε b u v ↔ a ∈ coneRays ε b u v := by
  let k := Units.map φ.toMonoidHom e
  let e' := coneUnitMap (qModMk d) e
  have h : ε (qModMk d e) = (1,φ e,φ e) := by
    rw [hε, (coneE_mem W e).mp he |>.2, (coneE_mem W e).mp he |>.1]
  have he' : coneCRTUnits ε e' = (1,k,k) := by
    apply Prod.ext
    · apply Units.ext
      exact congrArg Prod.fst h
    apply Prod.ext
    · apply Units.ext
      exact congrArg (fun p => p.2.1) h
    · apply Units.ext
      exact congrArg (fun p => p.2.2) h
  exact coneRays_mul ε b u v he' a

lemma coneCoordinates_surjective (φ : O →+* R) (hφ : Function.Surjective φ)
    (h₁ : IsCoprime W (RingHom.ker φ))
    (h₂ : IsCoprime W (RingHom.ker (φ.comp starO.toRingHom)))
    (h₃ : IsCoprime (RingHom.ker φ) (RingHom.ker (φ.comp starO.toRingHom))) :
    Function.Surjective (coneCoordinates W φ) := by
  rintro ⟨a,b,c⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := hφ b
  obtain ⟨z, rfl⟩ := hφ c
  let ψ := φ.comp starO.toRingHom
  let J : Fin 3 → Ideal O := ![W, RingHom.ker φ, RingHom.ker ψ]
  let v : Fin 3 → O := ![x, y, starO z]
  have hj : Pairwise (fun i j => IsCoprime (J i) (J j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact h₁ | exact h₂ | exact h₃ |
        exact h₁.symm | exact h₂.symm | exact h₃.symm
  obtain ⟨t, ht⟩ := Ideal.pi_quotient_surjective (I := J) hj
    (fun i => Ideal.Quotient.mk (J i) (v i))
  have ht₁ : t - y ∈ RingHom.ker φ := Ideal.Quotient.eq.mp (ht 1)
  have ht₂ : t - starO z ∈ RingHom.ker ψ := Ideal.Quotient.eq.mp (ht 2)
  have he₁ : φ t = φ y := sub_eq_zero.mp ((map_sub φ _ _).symm.trans ht₁)
  have he₂ : ψ t = ψ (starO z) := sub_eq_zero.mp ((map_sub ψ _ _).symm.trans ht₂)
  change φ (starO t) = φ (starO (starO z)) at he₂
  rw [starO_involutive z] at he₂
  exact ⟨t, Prod.ext (ht 0) (Prod.ext he₁ he₂)⟩

lemma coneCoordinates_modulus (hpid : IsPrincipalIdealRing O)
    [Finite (O ⧸ W)] [Finite R] (φ : O →+* R) :
    ∃ d : O, d ≠ 0 ∧ spanI d = RingHom.ker (coneCoordinates W φ) := by
  let ψ := coneCoordinates W φ
  have hne : RingHom.ker ψ ≠ ⊥ := by
    intro he
    have hfin : Finite O := Finite.of_injective ψ ((RingHom.injective_iff_ker_eq_bot ψ).mpr he)
    exact Infinite.not_finite hfin
  refine ⟨Submodule.IsPrincipal.generator (RingHom.ker ψ), ?_,
    Ideal.span_singleton_generator (RingHom.ker ψ)⟩
  intro hz
  exact hne ((Ideal.span_singleton_generator (RingHom.ker ψ)).symm.trans
    (Ideal.span_singleton_eq_bot.mpr hz))

theorem coneRays_mem_iff (b : (O ⧸ W)ˣ) (u v : Rˣ) (a : QMod d) :
    a ∈ coneRays ε b u v ↔ ∃ x : Rˣ,
      ε a = ((b : O ⧸ W), (u : R) * (x : R), (v : R) * (x : R)) := by
  have h (x : Rˣ) :
      ε (↑((coneCRTUnits ε).symm (b,u*x,v*x)) : QMod d) =
        ((b : O ⧸ W), (u : R) * (x : R), (v : R) * (x : R)) := by
    have he := (coneCRTUnits ε).apply_symm_apply (b,u*x,v*x)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun p => p.1.val) he
    · exact congrArg (fun p => p.2.1.val) he
    · exact congrArg (fun p => p.2.2.val) he
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,h x⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, ε.injective ((h x).trans hx.symm)⟩

end CRT

/-- Over a tuple of fields, the parameter in the event is exactly y/z
on the chosen half. On the other half this same parameter is forced by
the cross-products in coneEvent. -/
theorem coneRays_event_iff {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]
    {d : O} {W : Ideal O} (φ : ∀ i, O →+* F i)
    (ε : QMod d ≃+* (O ⧸ W) × (∀ i, F i) × (∀ i, F i))
    (hε : ∀ y : O, ε (qModMk d y) =
      (Ideal.Quotient.mk W y, (fun i => φ i y), (fun i => φ i (starO y))))
    (b z : O) {b' : (O ⧸ W)ˣ} {u v : (∀ i, F i)ˣ}
    (hb : (b' : O ⧸ W) = Ideal.Quotient.mk W b)
    (hu : (u : ∀ i, F i) = fun i => φ i z)
    (hv : (v : ∀ i, F i) = fun i => φ i (starO z)) (y : O) :
    qModMk d y ∈ coneRays ε b' u v ↔ coneEvent W b z φ y := by
  have hu' (i : ι) : φ i z ≠ 0 := by
    have h : IsUnit ((u : ∀ i, F i) i) := u.isUnit.apply i
    rw [hu] at h
    exact h.ne_zero
  have hv' (i : ι) : φ i (starO z) ≠ 0 := by
    have h : IsUnit ((v : ∀ i, F i) i) := v.isUnit.apply i
    rw [hv] at h
    exact h.ne_zero
  rw [coneRays_mem_iff, hε, hb, hu, hv]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj hx
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₁
    refine ⟨h₀, fun i => ?_⟩
    have hx' : (x : ∀ i, F i) i ≠ 0 := (x.isUnit.apply i).ne_zero
    have hy : φ i y = φ i z * (x : ∀ i, F i) i := congrFun h₂ i
    have hys : φ i (starO y) = φ i (starO z) * (x : ∀ i, F i) i := congrFun h₃ i
    rw [hy, hys]
    exact ⟨mul_ne_zero (hu' i) hx', mul_ne_zero (hv' i) hx', by ring⟩
  · rintro ⟨h₀,h⟩
    let f : ∀ i, F i := fun i => φ i y / φ i z
    have hf : IsUnit f := Pi.isUnit_iff.mpr fun i =>
      isUnit_iff_ne_zero.mpr (div_ne_zero (h i).1 (hu' i))
    refine ⟨hf.unit, Prod.ext h₀ (Prod.ext ?_ ?_)⟩
    · funext i
      change φ i y = φ i z * (φ i y / φ i z)
      exact (mul_div_cancel₀ _ (hu' i)).symm
    · funext i
      change φ i (starO y) = φ i (starO z) * (φ i y / φ i z)
      rw [← mul_div_assoc, eq_div_iff (hu' i), mul_comm (φ i (starO z))]
      exact (h i).2.2.symm


section SplitPairs

theorem starO_root : starO root7 = root7 ^ 6 := by
  apply embedO_injective
  have h := primitive.map_of_injective embedO_injective
  have hs : embedO (starO root7) = conj (embedO root7) :=
    starO_at_place (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom root7
  rw [hs, ← Complex.inv_eq_conj (h.norm'_eq_one (by decide)), map_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h.pow_eq_one])

variable {p : ℕ}

lemma split_primitive (hp : p.Prime) (hp₇ : 7 < p) (φ : O →+* ZMod p) :
    IsPrimitiveRoot (φ root7) 7 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : φ root7 ^ 7 = 1 := by rw [← map_pow, primitive.pow_eq_one, map_one]
  have hne : φ root7 ≠ 1 := by
    intro he
    have heq := congrArg φ root_equation
    simp only [map_add, map_pow, map_one, map_zero, he, one_pow] at heq
    have hz : (↑(7 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_ofNat]
      convert heq using 1
      ring
    exact hp₇.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 7 p).mp hz))
  exact isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 7)
    ((Polynomial.mem_nthRootsFinset (by decide : 0 < 7) _).mpr h) hne

def splitHalf (φ : O →+* ZMod p) (i : Fin 3) : O →+* ZMod p :=
  ![φ, φ.comp periodRotate, (φ.comp periodRotate).comp periodRotate] i

def splitPair (φ : O →+* ZMod p) (i : Bool × Fin 3) : O →+* ZMod p :=
  if i.1 then (splitHalf φ i.2).comp starO.toRingHom else splitHalf φ i.2

def splitExponent (i : Bool × Fin 3) : ℕ :=
  if i.1 then ![6,5,3] i.2 else ![1,2,4] i.2

theorem splitPair_root (φ : O →+* ZMod p) (i : Bool × Fin 3) :
    splitPair φ i root7 = φ root7 ^ splitExponent i := by
  have h : φ root7 ^ 7 = 1 := by rw [← map_pow, primitive.pow_eq_one, map_one]
  obtain ⟨b,i⟩ := i
  cases b <;> fin_cases i <;>
    simp [splitPair, splitHalf, splitExponent, starO_root, periodRotate_root, map_pow,
      ← pow_mul]
  · rw [show 12 = 7 + 5 by decide, pow_add, h, one_mul]
  · rw [show 24 = 7 * 3 + 3 by decide, pow_add, pow_mul, h, one_pow, one_mul]

lemma splitPair_kernel_injective (hp : p.Prime) (hp₇ : 7 < p) (φ : O →+* ZMod p) :
    Function.Injective (fun i => RingHom.ker (splitPair φ i)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro i j he
  let a := (splitPair φ i root7).val
  have hi : root7 - a ∈ RingHom.ker (splitPair φ i) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  change RingHom.ker (splitPair φ i) = RingHom.ker (splitPair φ j) at he
  rw [he, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hi
  unfold a at hi
  rw [ZMod.natCast_zmod_val, splitPair_root, splitPair_root] at hi
  have ht : ∀ k, splitExponent k < 7 := by decide
  have hinj : ∀ k l, splitExponent k = splitExponent l → k = l := by decide
  exact hinj i j ((split_primitive hp hp₇ φ).pow_inj (ht i) (ht j) hi.symm)

lemma splitCoord_surjective (hp : p.Prime) (φ : O →+* ZMod p) :
    Function.Surjective φ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  intro x
  exact ⟨(x.val : O), (map_natCast _ _).trans (ZMod.natCast_zmod_val x)⟩

lemma splitCoord_coprime (hp : p.Prime) (φ : O →+* ZMod p)
    (W : Ideal O) (hW : ¬p ∣ W.absNorm) : IsCoprime W (RingHom.ker φ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : φ (W.absNorm : O) ≠ 0 := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr hW
  obtain ⟨x,hx⟩ := splitCoord_surjective hp φ (φ (W.absNorm : O))⁻¹
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  refine Submodule.mem_sup.mpr ⟨x * W.absNorm, W.mul_mem_left x W.absNorm_mem,
    1 - x * W.absNorm, ?_, by ring⟩
  rw [RingHom.mem_ker, map_sub, map_one, map_mul, hx, inv_mul_cancel₀ hne, sub_self]

end SplitPairs

section SplitTuple
variable {D : Finset ℕ}

/-- Product of the selected three places at each rational prime. -/
def splitTuple (φ : ∀ p : D, O →+* ZMod p.val) :
    O →+* (∀ i : D × Fin 3, ZMod i.1.val) :=
  RingHom.pi fun i => splitHalf (φ i.1) i.2

def pairIdeal (φ : ∀ p : D, O →+* ZMod p.val) (i : D × Bool × Fin 3) :=
  RingHom.ker (splitPair (φ i.1) i.2)

lemma pairIdeal_injective (φ : ∀ p : D, O →+* ZMod p.val)
    (hp : ∀ p : D, p.val.Prime) (hp₇ : ∀ p : D, 7 < p.val) :
    Function.Injective (pairIdeal φ) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  have hmem : (p.val : O) ∈ pairIdeal φ (p,i) := by
    unfold pairIdeal
    rw [RingHom.mem_ker, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  rw [he] at hmem
  change splitPair (φ q) j (p.val : O) = 0 at hmem
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hmem
  have heq : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hp q) (hp p)).mp hmem)
  subst q
  exact Prod.ext rfl (splitPair_kernel_injective (hp p) (hp₇ p) (φ p) he)

/-- All six places are independent, including after fixing the residue
modulo W. Within a conjugate pair the two entries use the same base map. -/
theorem splitTuple_surjective (φ : ∀ p : D, O →+* ZMod p.val)
    (hp : ∀ p : D, p.val.Prime) (hp₇ : ∀ p : D, 7 < p.val)
    (W : Ideal O) (hW : ∀ p : D, ¬p.val ∣ W.absNorm) :
    Function.Surjective (coneCoordinates W (splitTuple φ)) := by
  rintro ⟨a,b,c⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hl (i : D × Bool × Fin 3) : ∃ y : O,
      splitPair (φ i.1) i.2 y = if i.2.1 then c (i.1,i.2.2) else b (i.1,i.2.2) :=
    splitCoord_surjective (hp i.1) _ _
  choose y hy using hl
  let J : Option (D × Bool × Fin 3) → Ideal O := fun o => o.elim W (pairIdeal φ)
  let v : Option (D × Bool × Fin 3) → O := fun o => o.elim x y
  have hmax (i : D × Bool × Fin 3) : (pairIdeal φ i).IsMaximal := by
    let : Fact i.1.val.Prime := ⟨hp i.1⟩
    exact RingHom.ker_isMaximal_of_surjective (splitPair (φ i.1) i.2)
      (splitCoord_surjective (hp i.1) _)
  have hj : Pairwise (fun i j => IsCoprime (J i) (J j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact splitCoord_coprime (hp j.1) (splitPair (φ j.1) j.2) W (hW j.1)
    | some i =>
      cases j with
      | none => exact (splitCoord_coprime (hp i.1) (splitPair (φ i.1) i.2) W (hW i.1)).symm
      | some j =>
        let : (pairIdeal φ i).IsMaximal := hmax i
        let : (pairIdeal φ j).IsMaximal := hmax j
        exact Ideal.isCoprime_of_isMaximal (I := pairIdeal φ i) (J := pairIdeal φ j)
          (fun he => hij (congrArg some (pairIdeal_injective φ hp hp₇ he)))
  obtain ⟨t,ht⟩ := Ideal.pi_quotient_surjective (I := J) hj
    (fun i => Ideal.Quotient.mk (J i) (v i))
  have he (i : D × Bool × Fin 3) :
      splitPair (φ i.1) i.2 t = if i.2.1 then c (i.1,i.2.2) else b (i.1,i.2.2) := by
    have hz : t - y i ∈ pairIdeal φ i := Ideal.Quotient.eq.mp (ht (some i))
    rw [pairIdeal, RingHom.mem_ker, map_sub, sub_eq_zero] at hz
    exact hz.trans (hy i)
  refine ⟨t,Prod.ext (ht none) (Prod.ext ?_ ?_)⟩
  · funext i
    exact he (i.1,false,i.2)
  · funext i
    exact he (i.1,true,i.2)

end SplitTuple

section SplitData

abbrev HalfRing (D : Finset ℕ) := ∀ i : D × Fin 3, ZMod i.1.val

theorem split_base_map {p : ℕ} (hp : p.Prime) (hp₇ : 7 < p) (hr : p ≡ 1 [MOD 7]) :
    Nonempty (O →+* ZMod p) := by
  let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  obtain ⟨P, -, hP⟩ := exists_split_prime_seven (F := K) hp hr hp₇
  let : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (hP ▸ hp.ne_zero)
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (O ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card]
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hP
  exact ⟨(ZMod.ringEquivOfPrime _ hp hcard).symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem splitTuple_unit {D : Finset ℕ} (φ : ∀ p : D, O →+* ZMod p.val)
    (hp : ∀ p : D, p.val.Prime) {z : O} (hz : ∀ p : D, ¬p.val ∣ nrm z) :
    IsUnit (splitTuple φ z) ∧ IsUnit (splitTuple φ (starO z)) := by
  have h (p : D) (ψ : O →+* ZMod p.val) : IsUnit (ψ z) := by
    let : Fact p.val.Prime := ⟨hp p⟩
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have hle : Ideal.span {z} ≤ RingHom.ker ψ :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
    have hm := hle (Ideal.absNorm_mem (Ideal.span {z}))
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff,
      Ideal.absNorm_span_singleton] at hm
    exact hz p hm
  exact ⟨Pi.isUnit_iff.mpr fun i => h i.1 (splitHalf (φ i.1) i.2),
    Pi.isUnit_iff.mpr fun i => h i.1 ((splitHalf (φ i.1) i.2).comp starO.toRingHom)⟩

/-- Choose the actual common principal modulus, without excluding any
extra rational primes beyond the fixed level and the ramified prime. -/
theorem exists_coneCRT (hpid : IsPrincipalIdealRing O)
    (W : Ideal O) (hW : W ≠ ⊥) (D : Finset ℕ)
    (hp : ∀ p ∈ D, Nat.Prime p ∧ 7 < p ∧ p ≡ 1 [MOD 7] ∧ ¬p ∣ W.absNorm) :
    ∃ (d : O) (φ : ∀ p : D, O →+* ZMod p.val)
      (ε : QMod d ≃+* (O ⧸ W) × HalfRing D × HalfRing D),
      d ≠ 0 ∧ ∀ x : O, ε (qModMk d x) =
        (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x)) := by
  let : Finite (O ⧸ W) := (Ideal.absNorm_ne_zero_iff W).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hW)
  let : ∀ p : D, NeZero p.val := fun p => ⟨(hp _ p.property).1.ne_zero⟩
  let φ (p : D) := Classical.choice (split_base_map (hp _ p.property).1
    (hp _ p.property).2.1 (hp _ p.property).2.2.1)
  obtain ⟨d,hd,hker⟩ := coneCoordinates_modulus (W := W) hpid (splitTuple φ)
  have hs := splitTuple_surjective φ (fun p => (hp _ p.property).1)
    (fun p => (hp _ p.property).2.1) W (fun p => (hp _ p.property).2.2.2)
  exact ⟨d,φ,coneCRT _ hker hs,hd,coneCRT_apply _ hker hs⟩

theorem halfRing_card (D : Finset ℕ) (hp : ∀ p ∈ D, Nat.Prime p) :
    Nat.card (HalfRing D) = (∏ p ∈ D, p) ^ 3 := by
  let : ∀ p : D, NeZero p.val := fun p => ⟨(hp _ p.property).ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  unfold HalfRing
  rw [Fintype.card_pi, Fintype.prod_prod_type]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow]
  exact congrArg (fun z : ℕ => z ^ 3) (Finset.prod_attach D (fun p => p))

theorem halfRing_units_card (D : Finset ℕ) (hp : ∀ p ∈ D, Nat.Prime p) :
    Nat.card (HalfRing D)ˣ = (∏ p ∈ D, (p - 1)) ^ 3 := by
  let : ∀ p : D, NeZero p.val := fun p => ⟨(hp _ p.property).ne_zero⟩
  unfold HalfRing
  rw [Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi,
    Fintype.prod_prod_type]
  have ht (p : D) : p.val.totient = p.val - 1 := Nat.totient_prime (hp _ p.property)
  simp only [ZMod.card_units_eq_totient, ht, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.prod_pow]
  exact congrArg (fun z : ℕ => z ^ 3) (Finset.prod_attach D (fun p => p - 1))

theorem coneCRT_norm {D : Finset ℕ} (hp : ∀ p ∈ D, Nat.Prime p)
    {d : O} {W : Ideal O} (ε : QMod d ≃+* (O ⧸ W) × HalfRing D × HalfRing D) :
    nrm d = W.absNorm * (∏ p ∈ D, p) ^ 6 := by
  rw [← natCard_qMod, Nat.card_congr ε.toEquiv, Nat.card_prod, Nat.card_prod,
    halfRing_card D hp, ← pow_add]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

end SplitData

end
end Seven
end

-- PID
section
/- The Minkowski argument follows F711.Extraction.seven_pid in
   Conjectures.Goldbach.Anon16Fermat7p11.Part3Extraction. The norm congruence
   follows CMGold.cyclo_absNorm_prime in
   Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloPrimes. -/

open NumberField Ideal IsCyclotomicExtension.Rat
namespace Seven

theorem seven_absNorm_ge {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {7} ℚ K] (P : Ideal (𝓞 K)) (hp : P.IsPrime) (hne : P ≠ 0) :
    7 ≤ P.absNorm := by
  let : P.IsPrime := hp
  let : P.IsMaximal := hp.isMaximal hne
  obtain ⟨q, n, hn, hm, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hgt : 1 < P.absNorm := hnorm.symm ▸ one_lt_pow₀ hq.one_lt hn.ne'
  by_cases he : q = 7
  · rw [hnorm, he]
    exact Nat.le_pow hn
  let : Fact q.Prime := ⟨hq⟩
  let : P.LiesOver (span {(q : ℤ)}) := by
    have hmax : (span {(q : ℤ)}).IsMaximal := inferInstance
    refine ⟨hmax.eq_of_le (inferInstance : (under ℤ P).IsPrime).ne_top ?_⟩
    rw [span_singleton_le_iff_mem, mem_under, map_natCast]
    exact hm
  have hd : ¬ q ∣ 7 := mt (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp he
  have hcast : (P.absNorm : ZMod 7) = 1 := by
    rw [← Ideal.pow_inertiaDeg q P, inertiaDeg_eq_of_not_dvd q K P hd,
      Nat.cast_pow, pow_orderOf_eq_one]
  have hmod : P.absNorm % 7 = 1 := by
    let : Fact (1 < (7 : ℕ)) := ⟨by decide⟩
    rw [← ZMod.val_natCast, hcast, ZMod.val_one]
  omega

theorem seven_pid : IsPrincipalIdealRing (𝓞 (CyclotomicField 7 ℚ)) := by
  let K := CyclotomicField 7 ℚ
  let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  change IsPrincipalIdealRing (𝓞 K)
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hI
  have hlo := seven_absNorm_ge (I : Ideal (𝓞 K)) hi (nonZeroDivisors.coe_ne_zero I)
  have hf : Module.finrank ℚ K = 6 := by rw [IsCyclotomicExtension.Rat.finrank 7 K]; decide
  have hc : InfinitePlace.nrComplexPlaces K = 3 := by
    rw [nrComplexPlaces_eq_totient_div_two 7 (K := K)]; decide
  have hd : NumberField.discr K = -16807 := by rw [discr_prime 7 K]; norm_num
  rw [hf, hc, hd] at hI
  have hh : (absNorm (I : Ideal (𝓞 K)) : ℝ) < 5 := by
    refine lt_of_le_of_lt hI ?_
    norm_num [Nat.factorial]
    have hs : Real.sqrt 16807 ≤ 130 := by apply Real.sqrt_le_iff.mpr; norm_num
    calc
      _ ≤ (4 / (3 : ℝ)) ^ 3 * (5 / 324 * 130) := by
        gcongr
        exact Real.pi_gt_three.le
      _ < _ := by norm_num
  have hlt : absNorm (I : Ideal (𝓞 K)) < 5 := by exact_mod_cast hh
  omega

end Seven
end

-- ConeRays
section
/- Ray estimates specialized to the seventh cyclotomic field. -/
open NumberField CMGold Filter
open scoped Classical
noncomputable section
namespace Seven

local instance : IsPrincipalIdealRing O := seven_pid
local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

variable {d e a : O} {Y X : ℕ} {ε : ℝ}

lemma coneEventMean_nonneg (d : O) (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)]
    (C : Set (QMod d)) (x : O) : 0 ≤ coneEventMean d E C x := by
  rw [coneEventMean, Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num)) (by positivity)

/-- The same lower bound holds for every choice of the generator of
    each prime ideal, including each of the fundamental cone labels. -/
def ConeRayLower (d a : O) (ε : ℝ) (Y X : ℕ) : Prop :=
  ∀ [Fintype (QMod d)ˣ] (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d)),
    (∀ r ∈ C, IsUnit r) →
    (∀ v ∈ E, ∀ r, r * qModMk d v ∈ C ↔ r ∈ C) →
    (∀ z : O, IsCoprime z d → a ∣ z - 1 → ∀ r, qModMk d z * r ∈ C ↔ r ∈ C) →
    ∀ y : Ideal O → O, (∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) →
    (1 - 2*ε) * ((X:ℝ) - Y) * rayVolume C ≤
      (qTotient d:ℝ) * Real.log (X:ℝ) *
        ∑ I ∈ rayPrimes K Y X, coneEventMean d E C (y I)

private lemma ray_main_numeric {A W : ℂ} {q v Z : ℝ} (hq : 0 < q) (hv : 0 ≤ v)
    (hm : (1 - ε) * Z ≤ A.re)
    (he : ‖(q : ℂ) * W - (v : ℂ) * A‖ ≤ q * (v * (ε * Z / q))) :
    (1 - 2 * ε) * Z * v ≤ q * W.re := by
  have hl := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans he)
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    mul_left_comm q v, mul_div_cancel₀ _ hq.ne'] at hl
  linarith only [hl, mul_le_mul_of_nonneg_left hm hv]

private lemma lower_from_coefficients [Fintype (QMod d)ˣ]
    (hd : d ≠ 0) (he : 0 < ε) (hxy : Y ≤ X)
    (hmain : (1 - ε) * ((X:ℝ) - Y) ≤
      (∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval (1 : QChar d) (gen I)).re)
    (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d))
    (hc : ∀ r ∈ C, IsUnit r)
    (hE : ∀ v ∈ E, ∀ r, r * qModMk d v ∈ C ↔ r ∈ C)
    (hchi : ∀ χ : QChar d, χ ≠ 1 → rayUnitTrivial χ → rayConeCoeff C χ ≠ 0 →
      (qTotient d:ℝ) * ‖∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval χ (gen I)‖ ≤
        ε * ((X:ℝ) - Y))
    (y : Ideal O → O) (hy : ∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) :
    (1 - 2*ε) * ((X:ℝ) - Y) * rayVolume C ≤
      (qTotient d:ℝ) * Real.log (X:ℝ) *
        ∑ I ∈ rayPrimes K Y X, coneEventMean d E C (y I) := by
  let _ := fintypeQChar hd
  let _ : Fintype (coneUnitImage d) := Fintype.ofFinite _
  let T := rayPrimes K Y X
  let f := fun I => coneEventMean d E C (y I)
  have hq : (0:ℝ) < qTotient d := by exact_mod_cast qTotient_pos hd
  have hz : 0 ≤ (X:ℝ) - Y := sub_nonneg.mpr (by exact_mod_cast hxy)
  have hsum := cone_ray_sum_error hd E C hc hE T (fun I => (vm I:ℂ)) gen y
    (fun I hi => (spanI_gen I).trans (hy I hi).symm)
    (show 0 ≤ ε * ((X:ℝ) - Y) / qTotient d by positivity)
    (fun χ hχ hu hv => (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact hchi χ hχ hu hv))
  have hm := ray_main_numeric hq (Nat.cast_nonneg (α := ℝ) (rayVolume C)) hmain
    (W := ∑ I ∈ T, (vm I : ℂ) * (f I:ℂ)) (by simpa only [Complex.ofReal_natCast] using hsum)
  refine hm.trans ?_
  rw [Complex.re_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I hi => ?_
  rw [Complex.re_ofReal_mul,Complex.ofReal_re]
  obtain ⟨hi',hn⟩ := mem_idealBall.mp (Finset.mem_filter.mp hi).1
  exact mul_le_mul_of_nonneg_right ((vm_le_log_absNorm I).trans (Real.log_le_log
    (by exact_mod_cast absNorm_pos hi') (by exact_mod_cast hn))) (coneEventMean_nonneg _ _ _ _)

theorem RayWindow.select_events (h : RayWindow d e ε Y X)
    (hd : d ≠ 0) (he : 0 < ε) (hxy : Y ≤ X)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → O)
    (hc : (s:Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hf : d = e * ∏ i ∈ s, f i) :
    ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ t.card + 1 ∧
      ConeRayLower d (e * ∏ i ∈ t, f i) ε Y X := by
  obtain ⟨B,hsub,hχ⟩ := h.other
  obtain ⟨t,ht,hn,hs⟩ := ray_select s f hc hd hf hsub
  refine ⟨t,ht,hn,?_⟩
  intro _ E _ C hC hE ha y hy
  refine lower_from_coefficients hd he hxy h.principal E C hC hE ?_ y hy
  intro χ h1 hu hv
  apply hχ χ h1 hu
  intro hb
  by_contra hne
  obtain ⟨z,hz,hdv,hm⟩ := hs χ hb hne
  have hz' := isUnit_qModMk_iff.mpr hz
  exact hv (rayConeCoeff_vanish C χ hz'.unit hm (ha z hz hdv))

private lemma rays_change_level (hd : d ≠ 0) (hdy : nrm d ≤ Y)
    (ha : a ∣ d) (χ : QChar a) :
    (∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval (qChangeLevel ha χ) (gen I)) =
      ∑ I ∈ rayPrimes K Y X, (vm I : ℂ) * qCharEval χ (gen I) := by
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [qChangeLevel_eval_of_isCoprime ha χ (rayPrimes_coprime hd hdy hi)]

private lemma totient_le_of_dvd (hd : d ≠ 0) (ha : a ∣ d) : qTotient a ≤ qTotient d := by
  have ha0 : a ≠ 0 := by intro hz; rw [hz,zero_dvd_iff] at ha; exact hd ha
  let _ := fintypeQMod hd
  let _ := fintypeQMod ha0
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  let _ : Fintype (QMod a)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient ha0,← card_qMod_units_eq_qTotient hd]
  exact Fintype.card_le_of_surjective _ (qModUnitsMap_surjective hd ha)

/-- The prime interval is coprime to the full level. Thus we may lower
    the level after isolating a possible exceptional character, retaining
    exactly the same precision for every event on the smaller quotient. -/
theorem RayWindow.select_level (h : RayWindow d e ε Y X)
    (hd : d ≠ 0) (hdy : nrm d ≤ Y) (he : 0 < ε) (hxy : Y ≤ X)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → O)
    (hc : (s:Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hf : d = e * ∏ i ∈ s, f i) :
    ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ t.card + 1 ∧
      ∀ a : O, a = e * (∏ i ∈ t, f i) → a ≠ 0 ∧ ConeRayLower a a ε Y X := by
  obtain ⟨B,hsub,hχ⟩ := h.other
  obtain ⟨t,ht,hn,hs⟩ := ray_select s f hc hd hf hsub
  refine ⟨t,ht,hn,?_⟩
  intro a ha
  have had : a ∣ d := by
    rw [ha,hf]
    exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ f ht)
  have ha0 : a ≠ 0 := by intro hz; rw [hz,zero_dvd_iff] at had; exact hd had
  refine ⟨ha0,?_⟩
  intro _ E _ C hC hE _ y hy
  have hm := h.principal
  rw [← qChangeLevel_one had, rays_change_level hd hdy had] at hm
  refine lower_from_coefficients ha0 he hxy hm E C hC hE ?_ y hy
  intro χ h1 hu _
  have hη : qChangeLevel had χ ≠ 1 :=
    fun h => h1 (qChangeLevel_injective hd had (h.trans (qChangeLevel_one had).symm))
  have hunit : ∀ u : Oˣ, qCharEval (qChangeLevel had χ) (u : O) = 1 := by
    intro u
    rw [qChangeLevel_eval_of_isCoprime had χ (qIsCoprime_unit d u)]
    exact hu u
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (totient_le_of_dvd hd had))
    (norm_nonneg _)).trans ?_
  rw [← rays_change_level hd hdy had]
  refine hχ _ hη hunit ?_
  intro hb
  by_contra hne
  obtain ⟨z,hz,hdv,hz'⟩ := hs _ hb hne
  have hv : a ∣ z - 1 := ha.symm ▸ hdv
  apply hz'
  rw [qChangeLevel_eval_of_isCoprime had χ hz,qCharEval,qModMk_eq_iff.mpr hv,map_one,map_one]

theorem ConeRayLower.apply_level (h : ConeRayLower d d ε Y X)
    [Fintype (QMod d)ˣ] (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d))
    (hc : ∀ r ∈ C, IsUnit r) (hE : ∀ v ∈ E, ∀ r, r * qModMk d v ∈ C ↔ r ∈ C)
    (y : Ideal O → O) (hy : ∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) :
    (1 - 2*ε) * ((X:ℝ) - Y) * rayVolume C ≤
      (qTotient d:ℝ) * Real.log (X:ℝ) *
        ∑ I ∈ rayPrimes K Y X, coneEventMean d E C (y I) := by
  exact h E C hc hE (fun z _ hz r => by rw [qModMk_eq_iff.mpr hz,map_one,one_mul]) y hy

private lemma small_modulus_le (hY : 3 ≤ Y) (hlog : 1 ≤ Real.log (Y:ℝ))
    (hn : (nrm d:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ))) : nrm d ≤ Y := by
  have hy : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hh : (Real.log (Y:ℝ)) ^ (1/120:ℝ) ≤ Real.log (Y:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (1/120:ℝ) ≤ 1)
  have ht := hn.trans ((Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log hy))
  exact_mod_cast ht

/-- The fixed part e is retained. This statement is uniform in the
    finite family of pairwise coprime new factors and in the event. -/
theorem cone_levels_eventually (he : 0 < ε) (he0 : e ≠ 0) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2 * Y ≤ X → X ≤ 3 * Y →
      ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → O),
      (s:Set ι).Pairwise (fun i j => IsCoprime (f i) (f j)) →
      ∀ d : O, d ≠ 0 → d = e * (∏ i ∈ s, f i) →
      (nrm d:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) →
      ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ t.card + 1 ∧
        ∀ a : O, a = e * (∏ i ∈ t, f i) → a ≠ 0 ∧ ConeRayLower a a ε Y X := by
  let _ : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {7}) ⟨7,by simp,by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨δ,C,k,hδ,hδ',hC,_,hg⟩ := grid_bound K
  obtain ⟨A,hA,hl⟩ := lattice_bound_of_grid hδ hδ' hC hg
  have hu := rayWindow_eventually 7 (by positivity : 0 < δ/2)
    (by linarith only [hδ']) hA hl he he0
  have hv := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hu,hv,eventually_ge_atTop 3] with Y h hlog hY
  intro X hx hx' ι _ s f hc d hd hf hn
  exact (h X hx hx' d hd hn).select_level hd (small_modulus_le hY hlog hn)
    he (by omega) s f hc hf

section Diagonal

variable {W : Ideal O} {S : Finset ℕ}

def coneLevel (W : Ideal O) (S : Finset ℕ) : O := gen W * (↑(∏ p ∈ S, p) : O)

theorem coneLevel_norm (W : Ideal O) (S : Finset ℕ) :
    nrm (coneLevel W S) = W.absNorm * (∏ p ∈ S, p)^6 := by
  have hf : Module.finrank ℚ K = 6 := by rw [IsCyclotomicExtension.Rat.finrank 7 K]; decide
  rw [coneLevel,nrm_mul,← absNorm_spanI,spanI_gen,nrm_natCast,deg_eq,hf]

private lemma coneLevel_dvd {p : S} (ψ : O →+* ZMod p.val) (W : Ideal O) :
    ψ (coneLevel W S) = 0 := by
  rw [coneLevel,map_mul,map_natCast]
  have hz : (↑(∏ q ∈ S, q) : ZMod p.val) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem (fun q => q) p.property)
  rw [hz,mul_zero]

theorem coneLevel_CRT (hW : W ≠ ⊥)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ 7 < p ∧ p ≡ 1 [MOD 7] ∧ ¬p ∣ W.absNorm) :
    ∃ (φ : ∀ p : S, O →+* ZMod p.val)
      (A : QMod (coneLevel W S) ≃+* (O ⧸ W) × HalfRing S × HalfRing S),
      ∀ x : O, A (qModMk (coneLevel W S) x) =
        (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x)) := by
  obtain ⟨d,φ,A,hd,hA⟩ := exists_coneCRT seven_pid W hW S hp
  have hnorm : nrm (coneLevel W S) = nrm d := by
    rw [coneLevel_norm,coneCRT_norm (fun p h => (hp p h).1) A]
  have hdv : d ∣ coneLevel W S := by
    apply qModMk_eq_zero_iff.mp
    apply A.injective
    rw [hA,map_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Ideal.Quotient.mk W (coneLevel W S) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [coneLevel]
      exact W.mul_mem_right _ (by
        have hg : gen W ∈ spanI (gen W) := Ideal.subset_span (Set.mem_singleton _)
        rwa [spanI_gen] at hg)
    · funext i
      exact coneLevel_dvd (p := i.1) (splitHalf (φ i.1) i.2) _
    · funext i
      exact coneLevel_dvd (p := i.1) ((splitHalf (φ i.1) i.2).comp starO.toRingHom) _
  obtain ⟨z,hz⟩ := hdv
  have hunit : IsUnit z := by
    have hdz : nrm z = 1 := by
      rw [hz,nrm_mul] at hnorm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd))
        (hnorm.trans (mul_one _).symm)
    rw [← absNorm_spanI,Ideal.absNorm_eq_one_iff,spanI,Ideal.span_singleton_eq_top] at hdz
    exact hdz
  have hspan : spanI (coneLevel W S) = spanI d :=
    Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨hunit.unit,hz.symm⟩)
  refine ⟨φ,(Ideal.quotEquivOfEq hspan).trans A,fun x => ?_⟩
  rw [RingEquiv.trans_apply,qModMk,Ideal.quotEquivOfEq_mk]
  exact hA x

/-- All growth factors are rational primes, with all six places
    included. The same subset and the same maps work for every event. -/
theorem cone_split_eventually (he : 0 < ε) (hW : W ≠ ⊥) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2 * Y ≤ X → X ≤ 3 * Y →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ 7 < p ∧ p ≡ 1 [MOD 7] ∧ ¬p ∣ W.absNorm) →
      (↑(W.absNorm * (∏ p ∈ S, p)^6) : ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) →
      ∃ T : Finset ℕ, T ⊆ S ∧ S.card ≤ T.card + 1 ∧
        coneLevel W T ≠ 0 ∧ ConeRayLower (coneLevel W T) (coneLevel W T) ε Y X ∧
        ∃ (φ : ∀ p : T, O →+* ZMod p.val)
          (A : QMod (coneLevel W T) ≃+* (O ⧸ W) × HalfRing T × HalfRing T),
          ∀ x : O, A (qModMk (coneLevel W T) x) =
            (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x)) := by
  have hg := gen_ne_zero (show W ≠ 0 from hW)
  filter_upwards [cone_levels_eventually he hg] with Y h
  intro X hx hx' S hp hn
  have hc : (S:Set ℕ).Pairwise (fun i j => IsCoprime (i:O) (j:O)) := by
    intro i hi j hj hij
    exact ((hp i hi).1.coprime_iff_not_dvd.mpr
      (fun h => hij ((Nat.prime_dvd_prime_iff_eq (hp i hi).1 (hp j hj).1).mp h))).cast
  have hd : coneLevel W S ≠ 0 := by
    apply nrm_eq_zero.not.mp
    rw [coneLevel_norm]
    exact mul_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hW)
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).1.ne_zero)))
  have hf (T : Finset ℕ) : coneLevel W T = gen W * ∏ i ∈ T, (i:O) := by
    rw [coneLevel,Nat.cast_prod]
  obtain ⟨T,ht,hc',ht'⟩ := h X hx hx' S (fun i => (i:O)) hc (coneLevel W S)
    hd (hf S) (by rw [coneLevel_norm]; exact hn)
  obtain ⟨ha,hb⟩ := ht' _ (hf T)
  exact ⟨T,ht,hc',ha,hb,coneLevel_CRT hW (fun p h => hp p (ht h))⟩

theorem ConeRayLower.diagonal (h : ConeRayLower d d ε Y X)
    (hd : d ≠ 0) (hW : W ≠ ⊥) [Fintype (Oˣ ⧸ coneE W)]
    (hp : ∀ p ∈ S, Nat.Prime p)
    (φ : ∀ p : S, O →+* ZMod p.val)
    (A : QMod d ≃+* (O ⧸ W) × HalfRing S × HalfRing S)
    (hA : ∀ x : O, A (qModMk d x) =
        (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x)))
    (b : (O ⧸ W)ˣ) (u v : (HalfRing S)ˣ)
    (y : Ideal O → O) (hy : ∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) :
    (1 - 2*ε) * ((X:ℝ) - Y) ≤
      (Nat.card (O ⧸ W)ˣ:ℝ) * ((∏ p ∈ S, (p-1):ℕ):ℝ)^3 * Real.log (X:ℝ) *
        ∑ I ∈ rayPrimes K Y X, coneEventMean d (coneE W) (coneRays A b u v) (y I) := by
  let _ : Finite (O ⧸ W) := (Ideal.absNorm_ne_zero_iff W).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hW)
  let _ : Fintype (O ⧸ W)ˣ := Fintype.ofFinite _
  let _ := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  let _ : ∀ p : S, NeZero p.val := fun p => ⟨(hp _ p.property).ne_zero⟩
  let _ : Fintype (HalfRing S)ˣ := Fintype.ofFinite _
  have hs := h.apply_level (coneE W) (coneRays A b u v) (coneRays_unit A b u v)
    (coneRays_stable A (splitTuple φ) hA b u v) y hy
  rw [coneRays_volume,coneCRT_card A hd,Nat.cast_mul,Nat.cast_pow] at hs
  rw [Nat.card_eq_fintype_card,← Nat.cast_pow,← halfRing_units_card S hp,
    Nat.card_eq_fintype_card]
  apply le_of_mul_le_mul_right _
    (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (HalfRing S)ˣ)
  exact hs.trans_eq (by ring)

end Diagonal

section Upper

private lemma cone_total_eventually :
    ∀ᶠ X : ℕ in atTop, ∑ I ∈ idealBall K X, vm I ≤ 2 * (X:ℝ) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨C,hC,hp⟩ := cyclo_prime_ideal_theorem K 7 1 zero_lt_one
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop 2,hl] with X hx hlog
  change C ≤ Real.log (X:ℝ) at hlog
  have ht := (abs_le.mp (hp X hx)).2
  rw [Real.rpow_one] at ht
  have hm : C * X / Real.log (X:ℝ) ≤ X := by
    rw [div_le_iff₀ (hC.trans_le hlog),mul_comm C]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith only [ht,hm]

def ConeRayUpper (d : O) (Y X : ℕ) : Prop :=
  ∀ [Fintype (QMod d)ˣ] (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d)),
    (∀ r ∈ C, IsUnit r) →
    (∀ v ∈ E, ∀ r, r * qModMk d v ∈ C ↔ r ∈ C) →
    ∀ y : Ideal O → O, (∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) →
    (qTotient d:ℝ) * Real.log (Y:ℝ) *
        (∑ I ∈ rayPrimes K Y X, coneEventMean d E C (y I)) ≤
      5 * X * (rayVolume C:ℝ)

private theorem RayWindow.upper (h : RayWindow d 1 1 Y X) (hd : d ≠ 0)
    (hY : 2 ≤ Y) (ht : ∑ I ∈ idealBall K X, vm I ≤ 2 * (X:ℝ)) :
    ConeRayUpper d Y X := by
  intro _ E _ C hC he y hy
  let _ := fintypeQChar hd
  let _ : Fintype (coneUnitImage d) := Fintype.ofFinite _
  let T := rayPrimes K Y X
  let f := fun I => coneEventMean d E C (y I)
  let vol := (rayVolume C:ℝ)
  let q := (qTotient d:ℝ)
  have hv : 0 ≤ vol := Nat.cast_nonneg _
  have hq : 0 < q := by dsimp [q]; exact_mod_cast qTotient_pos hd
  let F := fun χ : QChar d => ∑ I ∈ T, (vm I : ℂ) * qCharEval χ (gen I)
  let term := fun χ : QChar d => if rayUnitTrivial χ then rayConeCoeff C χ * F χ else 0
  have hsum : (qTotient d : ℂ) * (∑ I ∈ T, (vm I:ℂ) * (f I:ℂ)) = ∑ χ, term χ := by
    rw [Finset.mul_sum]
    have hs (I) (hi : I ∈ T) :
        (qTotient d:ℂ) * ((vm I:ℂ) * (f I:ℂ)) =
        ∑ χ : QChar d, if rayUnitTrivial χ then
          rayConeCoeff C χ * ((vm I:ℂ) * qCharEval χ (gen I)) else 0 := by
      have hg := (spanI_gen I).trans (hy I hi).symm
      dsimp [f]
      rw [mul_left_comm, coneEventMean, cone_ray_expansion hd E C hC he hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    unfold term F
    by_cases hu : rayUnitTrivial χ
    · simp only [ite_eq_left hu, Finset.mul_sum]
    · simp only [ite_eq_right hu, Finset.sum_const_zero]
  obtain ⟨B,hsub,hχ⟩ := h.other
  obtain ⟨β,hβ⟩ : ∃ β : QChar d, ∀ χ, Exceptional B χ → χ = β := by
    by_cases hh : ∃ χ : QChar d, Exceptional B χ
    · obtain ⟨β,hb⟩ := hh
      exact ⟨β, fun _ ha => hsub ha hb⟩
    exact ⟨1, fun χ ha => (hh ⟨χ,ha⟩).elim⟩
  have hbound (χ : QChar d) : ‖F χ‖ ≤ 2 * (X:ℝ) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ ht)
    refine le_trans (b := ∑ I ∈ T, vm I) (Finset.sum_le_sum fun I _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun I _ _ => vm_nonneg I))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vm_nonneg I)]
    exact mul_le_of_le_one_right (vm_nonneg I) (norm_qCharEval_le_one hd _ _)
  have heach (χ : QChar d) : ‖term χ‖ ≤ vol * ((X:ℝ) / q +
      (if χ = 1 then 2 * (X:ℝ) else 0) + (if χ = β then 2 * (X:ℝ) else 0)) := by
    have hq' : 0 ≤ (X:ℝ)/q := by positivity
    unfold term
    by_cases hu : rayUnitTrivial χ
    case neg => rw [ite_eq_right hu,norm_zero]; split_ifs <;> positivity
    rw [ite_eq_left hu,norm_mul]
    apply mul_le_mul (rayConeCoeff_bound hd C χ) _ (norm_nonneg _) hv
    by_cases h1 : χ = 1
    · rw [ite_eq_left h1]
      split <;> exact (hbound χ).trans (by linarith only [hq',Nat.cast_nonneg (α:=ℝ) X])
    rw [ite_eq_right h1, add_zero]
    by_cases h2 : χ = β
    · rw [ite_eq_left h2]; exact (hbound χ).trans (le_add_of_nonneg_left hq')
    rw [ite_eq_right h2,add_zero,le_div_iff₀ hq,mul_comm]
    have hh := hχ χ h1 hu (fun hh => (h2 (hβ χ hh)).elim)
    exact hh.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) Y])
  have hm : ‖∑ χ, term χ‖ ≤ 5 * X * vol := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun χ _ => heach χ)).trans_eq ?_)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,card_qChar_eq_qTotient hd]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change vol * (q * (X / q) + 2 * X + 2 * X) = _
    rw [mul_div_cancel₀ _ hq.ne']; ring
  refine le_trans ?_ ((Complex.re_le_norm _).trans hm)
  rw [← hsum,← Complex.ofReal_natCast,Complex.re_ofReal_mul,Complex.re_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I hi => ?_
  rw [Complex.re_ofReal_mul,Complex.ofReal_re,vm_prime (Finset.mem_filter.mp hi).2.1]
  exact mul_le_mul_of_nonneg_right (Real.log_le_log
    (by exact_mod_cast (show 0 < Y by omega)) (by exact_mod_cast (Finset.mem_filter.mp hi).2.2.le))
    (coneEventMean_nonneg _ _ _ _)

theorem cone_upper_eventually :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2 * Y ≤ X → X ≤ 3 * Y → ∀ d : O, d ≠ 0 →
      (nrm d:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) → ConeRayUpper d Y X := by
  let _ : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {7}) ⟨7,by simp,by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨δ,C,k,hδ,hδ',hC,_,hg⟩ := grid_bound K
  obtain ⟨A,hA,hl⟩ := lattice_bound_of_grid hδ hδ' hC hg
  have hu := rayWindow_eventually 7 (by positivity : 0 < δ/2)
    (by linarith only [hδ']) hA hl zero_lt_one (one_ne_zero : (1:O) ≠ 0)
  obtain ⟨N,hN⟩ := eventually_atTop.mp cone_total_eventually
  filter_upwards [hu,eventually_ge_atTop N,eventually_ge_atTop 2] with Y h hny hy
  intro X hx hx' d hd hn
  exact (h X hx hx' d hd hn).upper hd hy (hN X (by omega))

end Upper
end Seven
end
end

-- Positions
section
/- Six positions in the order generated by the real period of a seventh root. -/
namespace Seven

noncomputable section

variable {R : Type*} [CommRing R]

def cofactorA (x y z : R) := (x + 2*z)*(x-y+3*z) - (2*y-z)*(y-z)
def cofactorB (x y z : R) := (2*y-z)*z - y*(x-y+3*z)
def cofactorC (x y z : R) := y*(y-z) - (x+2*z)*z

def cubicNorm (x y z : R) :=
  x * cofactorA x y z + z * cofactorB x y z + (y-z) * cofactorC x y z

lemma cubic_product (c x y z : R) (hc : c^3 + c^2 - 2*c - 1 = 0) :
    (x + y*c + z*c^2) * (cofactorA x y z + cofactorB x y z*c + cofactorC x y z*c^2)
      = cubicNorm x y z := by
  unfold cubicNorm cofactorA cofactorB cofactorC
  linear_combination
    (z * (y*(y-z)-(x+2*z)*z)*c + (y-z)*(y*(y-z)-(x+2*z)*z) +
      z*((2*y-z)*z-y*(x-y+3*z))) * hc

theorem cubic_unit (c : R) (hc : c^3 + c^2 - 2*c - 1 = 0)
    (x y z : ℤ) (h : cubicNorm x y z = 1 ∨ cubicNorm x y z = -1) :
    IsUnit ((x : R) + y*c + z*c^2) := by
  have d := cubic_product c x y z hc
  have hnorm : cubicNorm (x : R) y z = (cubicNorm x y z : ℤ) := by
    simp only [cubicNorm, cofactorA, cofactorB, cofactorC]
    push_cast
    rfl
  rw [hnorm] at d
  rw [isUnit_iff_dvd_one]
  let w := cofactorA (x : R) y z + cofactorB (x : R) y z*c + cofactorC (x : R) y z*c^2
  rcases h with h|h
  · rw [h, Int.cast_one] at d
    exact ⟨w, d.symm⟩
  · rw [h, Int.cast_neg, Int.cast_one] at d
    refine ⟨-w, ?_⟩
    rw [mul_neg]
    exact neg_eq_iff_eq_neg.mp d.symm

def boxX : Fin 6 → ℤ := ![0,1,-4,-2,-2,-1]
def boxY : Fin 6 → ℤ := ![0,0,1,0,1,0]
def boxZ : Fin 6 → ℤ := ![0,0,2,1,1,1]

def positions (c : R) (i : Fin 6) : R :=
  (boxX i : R) + boxY i * c + boxZ i * c^2

private theorem position_norm : ∀ i j : Fin 6, i ≠ j →
    cubicNorm (boxX j - boxX i) (boxY j - boxY i) (boxZ j - boxZ i) = 1 ∨
    cubicNorm (boxX j - boxX i) (boxY j - boxY i) (boxZ j - boxZ i) = -1 := by
  decide

theorem positions_units (c : R) (hc : c^3 + c^2 - 2*c - 1 = 0) :
    ∀ i j : Fin 6, i ≠ j → IsUnit (positions c j - positions c i) := by
  intro i j hij
  have h := cubic_unit c hc _ _ _ (position_norm i j hij)
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub] at h
  convert h using 1
  unfold positions
  ring

end
end Seven
end

