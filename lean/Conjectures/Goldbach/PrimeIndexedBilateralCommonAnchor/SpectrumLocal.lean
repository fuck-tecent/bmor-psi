import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSampling
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PrimeResidues

open Finset

namespace BilateralAnchor

variable {q Q : ℕ} [NeZero q] [NeZero Q]

/-- Reduction along a divisor preserves the uniform average. -/
theorem spec_average_cast (h : q ∣ Q) (f : ZMod q → ℝ) :
    (∑ r : ZMod Q, f (ZMod.castHom h (ZMod q) r)) / Q =
      (∑ r : ZMod q, f r) / q := by
  let π := ZMod.castHom h (ZMod q)
  have hs (a : ZMod q) : (∑ r : ZMod Q, f (π r + a)) = ∑ r : ZMod Q, f (π r) := by
    have he : π (a.val : ZMod Q) = a := by rw [map_natCast, ZMod.natCast_zmod_val]
    simpa only [Equiv.coe_addRight, map_add, he] using
      Equiv.sum_comp (Equiv.addRight (a.val : ZMod Q)) (fun r => f (π r))
  have hr (r : ZMod Q) : (∑ a : ZMod q, f (π r + a)) = ∑ a : ZMod q, f a :=
    Equiv.sum_comp (Equiv.addLeft (π r)) f
  have ht : (∑ a : ZMod q, ∑ r : ZMod Q, f (π r + a)) =
      ∑ r : ZMod Q, ∑ a : ZMod q, f (π r + a) := sum_comm
  simp only [hs, hr, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at ht
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne Q))
    (Nat.cast_ne_zero.mpr (NeZero.ne q)), mul_comm, mul_comm _ (Q : ℝ)]
  exact ht

private theorem spec_pair_iter (f : ZMod q → ZMod q → ℝ) :
    (∑ r : ZMod q, ∑ s : ZMod q, f r s) / (q : ℝ)^2 =
      (∑ r : ZMod q, (∑ s : ZMod q, f r s) / (q : ℝ)) / (q : ℝ) := by
  rw [← Finset.sum_div, div_div, sq]

theorem spec_pair_average_cast (h : q ∣ Q) (f : ZMod q → ZMod q → ℝ) :
    (∑ r : ZMod Q, ∑ s : ZMod Q,
      f (ZMod.castHom h (ZMod q) r) (ZMod.castHom h (ZMod q) s)) / (Q : ℝ)^2 =
    (∑ r : ZMod q, ∑ s : ZMod q, f r s) / (q : ℝ)^2 := by
  rw [spec_pair_iter, spec_pair_iter]
  simp_rw [spec_average_cast h (f _)]
  exact spec_average_cast h (fun r => (∑ s, f r s) / (q : ℝ))

/-- Uniform averaging at a product of coprime moduli makes the two
residue coordinates independent. -/
theorem spec_average_crt (h : Nat.Coprime q Q) (f : ZMod q → ℝ) (g : ZMod Q → ℝ) :
    (∑ r : ZMod (q * Q), f (ZMod.castHom (dvd_mul_right q Q) (ZMod q) r) *
      g (ZMod.castHom (dvd_mul_left Q q) (ZMod Q) r)) / ((q * Q : ℕ) : ℝ) =
    ((∑ r : ZMod q, f r) / (q : ℝ)) * ((∑ r : ZMod Q, g r) / (Q : ℝ)) := by
  have he (r : ZMod (q * Q)) : ZMod.chineseRemainder h r =
      (ZMod.castHom (dvd_mul_right q Q) (ZMod q) r,
       ZMod.castHom (dvd_mul_left Q q) (ZMod Q) r) := by
    rw [← ZMod.natCast_zmod_val r]
    simp only [map_natCast]
    rfl
  have hs := (ZMod.chineseRemainder h).toEquiv.sum_comp
    (fun p : ZMod q × ZMod Q => f p.1 * g p.2)
  change (∑ r, f (ZMod.chineseRemainder h r).1 * g (ZMod.chineseRemainder h r).2) = _ at hs
  simp_rw [he] at hs
  rw [hs, Fintype.sum_prod_type, Nat.cast_mul, div_mul_div_comm]
  simp_rw [← mul_sum, ← sum_mul]

theorem spec_pair_average_crt (h : Nat.Coprime q Q)
    (f : ZMod q → ZMod q → ℝ) (g : ZMod Q → ZMod Q → ℝ) :
    (∑ r : ZMod (q * Q), ∑ s : ZMod (q * Q),
      f (ZMod.castHom (dvd_mul_right q Q) (ZMod q) r)
        (ZMod.castHom (dvd_mul_right q Q) (ZMod q) s) *
      g (ZMod.castHom (dvd_mul_left Q q) (ZMod Q) r)
        (ZMod.castHom (dvd_mul_left Q q) (ZMod Q) s)) / ((q * Q : ℕ) : ℝ)^2 =
    ((∑ r : ZMod q, ∑ s : ZMod q, f r s) / (q : ℝ)^2) *
      ((∑ r : ZMod Q, ∑ s : ZMod Q, g r s) / (Q : ℝ)^2) := by
  rw [spec_pair_iter, spec_pair_iter f, spec_pair_iter g]
  simp_rw [spec_average_crt h (f _) (g _)]
  exact spec_average_crt h (fun r => (∑ s, f r s) / (q : ℝ))
    (fun r => (∑ s, g r s) / (Q : ℝ))

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def specLocalProd (F : ∀ p : ℕ, ZMod p → ℝ) (Q : ℕ) [NeZero Q] (r : ZMod Q) : ℝ :=
  ∏ p ∈ Q.primeFactors.attach, F p.val
    (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) r)

noncomputable def specLocalPair (F : ∀ p : ℕ, ZMod p → ZMod p → ℝ)
    (Q : ℕ) [NeZero Q] (r s : ZMod Q) : ℝ :=
  ∏ p ∈ Q.primeFactors.attach, F p.val
    (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) r)
    (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) s)

noncomputable def specPrimeAvg (F : ∀ p : ℕ, ZMod p → ℝ) (p : ℕ) : ℝ :=
  if hp : 0 < p then
    letI : NeZero p := ⟨hp.ne'⟩
    (∑ x : ZMod p, F p x) / (p : ℝ)
  else 0

noncomputable def specPrimePairAvg (F : ∀ p : ℕ, ZMod p → ZMod p → ℝ) (p : ℕ) : ℝ :=
  if hp : 0 < p then
    letI : NeZero p := ⟨hp.ne'⟩
    (∑ x : ZMod p, ∑ y : ZMod p, F p x y) / (p : ℝ)^2
  else 0

theorem specPrimeAvg_eq (F : ∀ p : ℕ, ZMod p → ℝ) (p : ℕ) [NeZero p] :
    specPrimeAvg F p = (∑ x : ZMod p, F p x) / (p : ℝ) := by
  rw [specPrimeAvg, dite_eq_left (NeZero.pos p)]

theorem specPrimePairAvg_eq (F : ∀ p : ℕ, ZMod p → ZMod p → ℝ) (p : ℕ) [NeZero p] :
    specPrimePairAvg F p = (∑ x : ZMod p, ∑ y : ZMod p, F p x y) / (p : ℝ)^2 := by
  rw [specPrimePairAvg, dite_eq_left (NeZero.pos p)]

section

variable (Q : ℕ) [NeZero Q]

local instance specFactor_neZero (p : Q.primeFactors) : NeZero p.val :=
  ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

private theorem spec_factor_average (F : ∀ p : Q.primeFactors, ZMod p.val → ℝ) :
    (∑ r : ZMod Q, ∏ p : Q.primeFactors,
      F p (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) r)) / (Q : ℝ) =
      ∏ p : Q.primeFactors, (∑ x : ZMod p.val, F p x) / (p.val : ℝ) := by
  let R := ∏ p : Q.primeFactors, p.val
  have hd : R ∣ Q := by
    have he : R = ∏ p ∈ Q.primeFactors, p := prod_attach Q.primeFactors id
    rw [he]
    exact Nat.prod_primeFactors_dvd Q
  let : NeZero R := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos Q)).ne'⟩
  let e : ZMod R ≃+* (∀ p : Q.primeFactors, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : Q.primeFactors => p.val) (by
      intro p q hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors q.property)).mpr (fun h => hpq (Subtype.ext h)))
  have he (r : ZMod Q) (p : Q.primeFactors) :
      e (ZMod.castHom hd (ZMod R) r) p =
        ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) r := by
    rw [← ZMod.natCast_zmod_val r]
    simp only [map_natCast]
    rfl
  have hs := spec_average_cast hd (fun r => ∏ p, F p (e r p))
  simp_rw [he] at hs
  refine hs.trans ?_
  rw [prod_div_distrib, Fintype.prod_sum, ← Nat.cast_prod]
  exact congrArg (fun t : ℝ => t / (R : ℝ))
    (e.toEquiv.sum_comp (fun z => ∏ p, F p (z p)))

end

theorem spec_average_prod (F : ∀ p : ℕ, ZMod p → ℝ) (Q : ℕ) [NeZero Q] :
    (∑ r : ZMod Q, specLocalProd F Q r) / (Q : ℝ) =
      ∏ p ∈ Q.primeFactors, specPrimeAvg F p := by
  rw [← prod_attach Q.primeFactors (specPrimeAvg F)]
  refine (spec_factor_average Q (fun p => F p.val)).trans ?_
  refine prod_congr rfl fun p _ => ?_
  let : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  exact (specPrimeAvg_eq F p.val).symm

theorem spec_pair_average_prod (F : ∀ p : ℕ, ZMod p → ZMod p → ℝ) (Q : ℕ) [NeZero Q] :
    (∑ r : ZMod Q, ∑ s : ZMod Q, specLocalPair F Q r s) / (Q : ℝ)^2 =
      ∏ p ∈ Q.primeFactors, specPrimePairAvg F p := by
  let : ∀ p : Q.primeFactors, NeZero p.val := fun p =>
    ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let G (p : Q.primeFactors) (x : ZMod p.val) := (∑ y, F p.val x y) / (p.val : ℝ)
  have hs (r : ZMod Q) :
      (∑ s : ZMod Q, specLocalPair F Q r s) / (Q : ℝ) =
        ∏ p : Q.primeFactors,
          G p (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) r) :=
    spec_factor_average Q (fun p => F p.val
      (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) r))
  rw [sq, ← div_div, Finset.sum_div, ← prod_attach Q.primeFactors (specPrimePairAvg F)]
  simp_rw [hs]
  refine (spec_factor_average Q G).trans ?_
  refine prod_congr rfl fun p _ => ?_
  unfold G
  rw [specPrimePairAvg_eq, ← Finset.sum_div, div_div, sq]

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem specLocalPair_natCast (F : ∀ p : ℕ, ZMod p → ZMod p → ℝ) (Q : ℕ) [NeZero Q]
    (r s : ℕ) :
    specLocalPair F Q (r : ZMod Q) (s : ZMod Q) =
      ∏ p ∈ Q.primeFactors, F p (r : ZMod p) (s : ZMod p) := by
  rw [specLocalPair, ← prod_attach Q.primeFactors (fun p => F p (r : ZMod p) (s : ZMod p))]
  simp only [map_natCast]

/-- Cross-multiplication gives compatibility even when some local factors vanish. -/
theorem spec_average_condition (F : ∀ p : ℕ, ZMod p → ZMod p → ℝ)
    {q Q : ℕ} [NeZero q] [NeZero Q] (h : q ∣ Q) (f : ZMod q → ZMod q → ℝ) :
    (∑ r : ZMod Q, ∑ s : ZMod Q, specLocalPair F Q r s *
      f (ZMod.castHom h (ZMod q) r) (ZMod.castHom h (ZMod q) s)) / (Q : ℝ)^2 *
        (∏ p ∈ q.primeFactors, specPrimePairAvg F p) =
    ((∑ r : ZMod q, ∑ s : ZMod q, specLocalPair F q r s * f r s) / (q : ℝ)^2) *
      (∏ p ∈ Q.primeFactors, specPrimePairAvg F p) := by
  let T := Q.primeFactors \ q.primeFactors
  let t := ∏ p ∈ T, p
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have ht : t ∣ Q :=
    (prod_dvd_prod_of_subset T Q.primeFactors id sdiff_subset).trans (Nat.prod_primeFactors_dvd Q)
  let : NeZero t := ⟨(Nat.pos_of_dvd_of_pos ht (NeZero.pos Q)).ne'⟩
  have hc : q.Coprime t := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => Nat.Coprime.symm ?_
    exact (hT p hp).coprime_iff_not_dvd.mpr fun hd =>
      (mem_sdiff.mp hp).2 ((hT p hp).mem_primeFactors' hd)
  have hd : q * t ∣ Q := hc.mul_dvd_of_dvd_of_dvd h ht
  have hprod (a : ℕ → ℝ) : (∏ p ∈ Q.primeFactors, a p) =
      (∏ p ∈ q.primeFactors, a p) * (∏ p ∈ t.primeFactors, a p) := by
    have he : t.primeFactors = T := Nat.primeFactors_prod hT
    rw [he, mul_comm]
    exact (prod_sdiff (Nat.primeFactors_mono h (NeZero.ne Q))).symm
  let G (r s : ZMod q) := specLocalPair F q r s * f r s
  let H (r s : ZMod (q * t)) :=
    G (ZMod.castHom (dvd_mul_right q t) (ZMod q) r)
      (ZMod.castHom (dvd_mul_right q t) (ZMod q) s) *
    specLocalPair F t (ZMod.castHom (dvd_mul_left t q) (ZMod t) r)
      (ZMod.castHom (dvd_mul_left t q) (ZMod t) s)
  have he (r s : ZMod Q) :
      specLocalPair F Q r s * f (ZMod.castHom h (ZMod q) r) (ZMod.castHom h (ZMod q) s) =
        H (ZMod.castHom hd (ZMod (q * t)) r) (ZMod.castHom hd (ZMod (q * t)) s) := by
    rw [← ZMod.natCast_zmod_val r, ← ZMod.natCast_zmod_val s]
    simp only [G, H, map_natCast, specLocalPair_natCast]
    rw [hprod (fun p => F p (r.val : ZMod p) (s.val : ZMod p))]
    ring
  have hs := (spec_pair_average_cast hd H).trans (spec_pair_average_crt hc G (specLocalPair F t))
  simp_rw [he]
  rw [hs, spec_pair_average_prod F t, hprod (specPrimePairAvg F)]
  unfold G
  ring

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

noncomputable def specCylinder (Q : ℕ) [NeZero Q] (r : ZMod Q)
    (p : specResidueGroup) : ℂ :=
  if specMod Q p = r then 1 else 0

noncomputable def specPairCylinder (Q : ℕ) [NeZero Q] (r s : ZMod Q)
    (p : specPair) : ℂ :=
  specCylinder Q r p.1 * specCylinder Q s p.2

theorem specCylinder_continuous (Q : ℕ) [NeZero Q] (r : ZMod Q) :
    Continuous (specCylinder Q r) :=
  (show Continuous (fun x : ZMod Q => if x = r then (1 : ℂ) else 0) from
    continuous_of_discreteTopology).comp (specMod_continuous Q)

theorem specPairCylinder_continuous (Q : ℕ) [NeZero Q] (r s : ZMod Q) :
    Continuous (specPairCylinder Q r s) :=
  ((specCylinder_continuous Q r).comp continuous_fst).mul
    ((specCylinder_continuous Q s).comp continuous_snd)

theorem specCylinder_integral (μ : Measure specResidueGroup) [IsFiniteMeasure μ]
    (Q : ℕ) [NeZero Q] (r : ZMod Q) :
    (∫ p, specCylinder Q r p ∂μ) = (μ.real {p | specMod Q p = r} : ℂ) := by
  have hm : MeasurableSet {p | specMod Q p = r} :=
    (isClosed_eq (specMod_continuous Q) continuous_const).measurableSet
  have he : specCylinder Q r = {p | specMod Q p = r}.indicator (fun _ => (1 : ℂ)) := by
    ext p : 1
    simp [specCylinder, Set.indicator_apply]
  rw [he, integral_indicator hm, setIntegral_const, Complex.real_smul, mul_one]

theorem specPairCylinder_integral (μ : Measure specPair) [IsFiniteMeasure μ]
    (Q : ℕ) [NeZero Q] (r s : ZMod Q) :
    (∫ p, specPairCylinder Q r s p ∂μ) =
      (μ.real {p | specMod Q p.1 = r ∧ specMod Q p.2 = s} : ℂ) := by
  have hm : MeasurableSet {p : specPair | specMod Q p.1 = r ∧ specMod Q p.2 = s} :=
    (isClosed_eq ((specMod_continuous Q).comp continuous_fst) continuous_const).measurableSet.inter
      (isClosed_eq ((specMod_continuous Q).comp continuous_snd) continuous_const).measurableSet
  have he : specPairCylinder Q r s =
      {p : specPair | specMod Q p.1 = r ∧ specMod Q p.2 = s}.indicator (fun _ => (1 : ℂ)) := by
    funext p
    by_cases hr : specMod Q p.1 = r <;>
      simp [specPairCylinder, specCylinder, Set.indicator_apply, hr]
  rw [he, integral_indicator hm, setIntegral_const, Complex.real_smul, mul_one]

/-- A sequence of refining finite partitions which separates points detects
measure domination. Each compact set is the intersection of its saturated
neighbourhoods, by compactness of the nested fibres. -/
private theorem spec_partition_le {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (Y : ℕ → Type) [∀ n, Finite (Y n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)]
    (f : ∀ n, X → Y n) (hf : ∀ n, Continuous (f n))
    (hd : ∀ n x y, f (n + 1) x = f (n + 1) y → f n x = f n y)
    (he : ∀ x y, (∀ n, f n x = f n y) → x = y)
    (h : ∀ n r, μ.real {x | f n x = r} ≤ ν.real {x | f n x = r}) : μ ≤ ν := by
  classical
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [hS.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  let D (n : ℕ) := f n ⁻¹' (f n '' K)
  have hD (n : ℕ) : MeasurableSet (D n) :=
    ((hc.image (hf n)).isClosed.preimage (hf n)).measurableSet
  have ha : Antitone D := by
    apply antitone_nat_of_succ_le
    rintro n x ⟨y, hy, heq⟩
    exact ⟨y, hy, hd n y x heq⟩
  have hi : (⋂ n, D n) ⊆ K := by
    intro x hx
    let E (n : ℕ) := K ∩ {y | f n y = f n x}
    have hn (n : ℕ) : (E n).Nonempty := by
      obtain ⟨y, hy, hyx⟩ := Set.mem_iInter.mp hx n
      exact ⟨y, hy, hyx⟩
    have hl (n : ℕ) : IsClosed (E n) :=
      hc.isClosed.inter (isClosed_eq (hf n) continuous_const)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
      (fun n y hy => ⟨hy.1, hd n y x hy.2⟩) hn
      (hc.of_isClosed_subset (hl 0) Set.inter_subset_left) hl
    have hxy := he y x (fun n => (Set.mem_iInter.mp hy n).2)
    exact hxy ▸ (Set.mem_iInter.mp hy 0).1
  refine le_trans ?_ (measure_mono (μ := ν) (hi.trans hK))
  rw [ha.measure_iInter (fun n => (hD n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n => le_trans (measure_mono (show K ⊆ D n from
    fun x hx => ⟨x, hx, rfl⟩)) ?_
  have hfib (r : Y n) : MeasurableSet (f n ⁻¹' {r}) :=
    (isClosed_eq (hf n) continuous_const).measurableSet
  have hs (ρ : Measure X) :
      (∑ r ∈ (f n '' K).toFinite.toFinset, ρ (f n ⁻¹' {r})) = ρ (D n) := by
    rw [sum_measure_preimage_singleton _ (fun r _ => hfib r), Set.Finite.coe_toFinset]
  rw [← hs μ, ← hs ν]
  exact Finset.sum_le_sum fun r _ =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h n r)

private theorem spec_factorial_ext {x y : specResidueGroup}
    (he : ∀ n : ℕ, specMod n.factorial x = specMod n.factorial y) : x = y := by
  apply specMod_ext
  intro Q hQ
  exact specMod_compatible (Nat.dvd_factorial (NeZero.pos Q) le_rfl) (he Q)

private theorem spec_factorial_step (n : ℕ) {x y : specResidueGroup}
    (he : specMod (n + 1).factorial x = specMod (n + 1).factorial y) :
    specMod n.factorial x = specMod n.factorial y :=
  specMod_compatible (show n.factorial ∣ (n + 1).factorial by
    rw [Nat.factorial_succ]
    exact dvd_mul_left _ _) he

theorem spec_le_iff_cylinder (μ ν : Measure specResidueGroup)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : μ ≤ ν ↔
    ∀ (Q : ℕ) [NeZero Q] (r : ZMod Q),
      μ.real {p | specMod Q p = r} ≤ ν.real {p | specMod Q p = r} := by
  constructor
  · intro h Q _ r
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (h _)
  · intro h
    exact spec_partition_le μ ν (fun n => ZMod n.factorial) (fun n => specMod n.factorial)
      (fun n => specMod_continuous n.factorial) (fun n _ _ => spec_factorial_step n)
      (fun _ _ => spec_factorial_ext) (fun n => h n.factorial)

theorem specPair_le_iff_cylinder (μ ν : Measure specPair)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : μ ≤ ν ↔
    ∀ (Q : ℕ) [NeZero Q] (r s : ZMod Q),
      μ.real {p | specMod Q p.1 = r ∧ specMod Q p.2 = s} ≤
        ν.real {p | specMod Q p.1 = r ∧ specMod Q p.2 = s} := by
  constructor
  · intro h Q _ r s
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (h _)
  · intro h
    refine spec_partition_le μ ν (fun n => ZMod n.factorial × ZMod n.factorial)
      (fun n p => (specMod n.factorial p.1, specMod n.factorial p.2))
      (fun n => ((specMod_continuous n.factorial).comp continuous_fst).prodMk
        ((specMod_continuous n.factorial).comp continuous_snd)) ?_ ?_ ?_
    · intro n x y he
      exact Prod.ext (spec_factorial_step n (congrArg Prod.fst he))
        (spec_factorial_step n (congrArg Prod.snd he))
    · intro x y he
      exact Prod.ext (spec_factorial_ext (fun n => congrArg Prod.fst (he n)))
        (spec_factorial_ext (fun n => congrArg Prod.snd (he n)))
    · rintro n ⟨r, s⟩
      simp only [Prod.mk.injEq]
      exact h n.factorial r s

theorem specPair_eq_iff_cylinder (μ ν : Measure specPair)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : μ = ν ↔
    ∀ (Q : ℕ) [NeZero Q] (r s : ZMod Q),
      μ.real {p | specMod Q p.1 = r ∧ specMod Q p.2 = s} =
        ν.real {p | specMod Q p.1 = r ∧ specMod Q p.2 = s} := by
  constructor
  · rintro rfl Q _ r s
    rfl
  · intro h
    exact le_antisymm
      ((specPair_le_iff_cylinder μ ν).mpr (fun Q _ r s => (h Q r s).le))
      ((specPair_le_iff_cylinder ν μ).mpr (fun Q _ r s => (h Q r s).ge))

end BilateralAnchor

open MeasureTheory Filter Topology

namespace BilateralAnchor

theorem specMarginal_set (μ : Measure specResidueGroup) [IsFiniteMeasure μ]
    (Q : ℕ) [NeZero Q] (A : Finset (ZMod Q)) :
    μ.real {r | specMod Q r ∈ A} = (∑ x ∈ A, specMarginal μ Q x) / (Q : ℝ) := by
  have hQ : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  unfold specMarginal
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hQ]
  exact (sum_measureReal_preimage_singleton (μ := μ) (f := specMod Q) A
    (fun x _ => (isClosed_eq (specMod_continuous Q) continuous_const).measurableSet)).symm

/-- The saturated neighbourhoods of a compact set at factorial moduli
decrease to the set. This lets a uniform square bound pass to null sets. -/
theorem spec_cylinder_ac (μ ν : Measure specResidueGroup) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (C : ℝ) (h : ∀ (Q : ℕ) [NeZero Q] (A : Finset (ZMod Q)),
      (μ.real {r | specMod Q r ∈ A})^2 ≤ C * ν.real {r | specMod Q r ∈ A}) : μ ≪ ν := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun S hS hs => ?_
  apply nonpos_iff_eq_zero.mp
  rw [hS.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  let f (n : ℕ) := specMod n.factorial
  let D (n : ℕ) := f n ⁻¹' (f n '' K)
  have hf (n : ℕ) : Continuous (f n) := specMod_continuous _
  have hd (n : ℕ) (x y : specResidueGroup) (he : f (n + 1) x = f (n + 1) y) :
      f n x = f n y :=
    specMod_compatible (show n.factorial ∣ (n+1).factorial by
      rw [Nat.factorial_succ]
      exact dvd_mul_left _ _) he
  have hD (n : ℕ) : MeasurableSet (D n) :=
    ((hc.image (hf n)).isClosed.preimage (hf n)).measurableSet
  have ha : Antitone D := by
    apply antitone_nat_of_succ_le
    rintro n x ⟨y, hy, heq⟩
    exact ⟨y, hy, hd n y x heq⟩
  have hi : (⋂ n, D n) ⊆ K := by
    intro x hx
    let E (n : ℕ) := K ∩ {y | f n y = f n x}
    have hn (n : ℕ) : (E n).Nonempty := by
      obtain ⟨y, hy, hyx⟩ := Set.mem_iInter.mp hx n
      exact ⟨y, hy, hyx⟩
    have hl (n : ℕ) : IsClosed (E n) :=
      hc.isClosed.inter (isClosed_eq (hf n) continuous_const)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
      (fun n y hy => ⟨hy.1, hd n y x hy.2⟩) hn
      (hc.of_isClosed_subset (hl 0) Set.inter_subset_left) hl
    have hxy : y = x := by
      apply specMod_ext
      intro Q _
      exact specMod_compatible (Nat.dvd_factorial (NeZero.pos Q) le_rfl)
        (Set.mem_iInter.mp hy Q).2
    exact hxy ▸ (Set.mem_iInter.mp hy 0).1
  have ht : Tendsto (fun n => ν.real (D n)) atTop (𝓝 0) := by
    have ht' := tendsto_measure_iInter_atTop (μ := ν)
      (fun n => (hD n).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
    rw [measure_mono_null (hi.trans hK) hs] at ht'
    simpa only [ENNReal.toReal_zero, Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht'
  have hb (n : ℕ) : (μ.real K)^2 ≤ C * ν.real (D n) := by
    refine (pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (μ := μ)
      (show K ⊆ D n from fun x hx => ⟨x, hx, rfl⟩)) 2).trans ?_
    have he : {r | specMod n.factorial r ∈ (f n '' K).toFinite.toFinset} = D n := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
      rfl
    rw [← he]
    exact h n.factorial _
  have hz := ge_of_tendsto' (ht.const_mul C) hb
  rw [mul_zero] at hz
  exact ((measureReal_eq_zero_iff (measure_ne_top μ K)).mp (by nlinarith only [hz])).le

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {p : ℕ}

def specSlope (i : Fin 3) : ZMod p := ![-6, 6, 0] i

def specAllows (a b r s : ZMod p) : Prop := r - 6*s ≠ a ∧ r + 6*s ≠ a ∧ r ≠ b

instance specAllows_decidable (a b r s : ZMod p) : Decidable (specAllows a b r s) := by
  unfold specAllows
  infer_instance

def specLocalSteps [NeZero p] (a b : ZMod p) (i : Fin 3) (x : ZMod p)
    (c : Bool) : Finset (ZMod p) :=
  univ.filter fun s => specAllows a b (x - specSlope i * s) s ∧ (c = true → s ≠ 0)

theorem specLocalSteps_succ [NeZero p] (a b : ZMod p) (i : Fin 3) (x : ZMod p) :
    (specLocalSteps a b i x false).card ≤ (specLocalSteps a b i x true).card + 1 := by
  refine (card_le_card ?_).trans (card_insert_le 0 (specLocalSteps a b i x true))
  intro s hs
  rcases eq_or_ne s 0 with rfl | h
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1, fun _ => h⟩)

theorem specLocalSteps_empty [NeZero p] (a b : ZMod p) (i : Fin 3) (c : Bool) :
    specLocalSteps a b i (if i = 2 then b else a) c = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  have h := (mem_filter.mp hs).2.1
  fin_cases i
  · apply h.1
    change a - -6*s - 6*s = a
    ring
  · apply h.2.1
    change a - 6*s + 6*s = a
    ring
  · apply h.2.2
    change b - 0*s = b
    ring

variable [Fact p.Prime]

private theorem spec_exclusion (u x s d : ZMod p) (hd : d ≠ 0) :
    x + s*d ≠ u ↔ s ≠ (u-x)/d := by
  rw [ne_eq, ne_eq, eq_div_iff hd, eq_sub_iff_add_eq, add_comm]

/-- Once the fixed node is allowed, exactly two affine equations remain. -/
private theorem spec_cuts (hp : 3 < p) (a b : ZMod p) (i : Fin 3) :
    ∃ u v d e : ZMod p, d ≠ 0 ∧ e ≠ 0 ∧ d ≠ e ∧
      ∀ x, x ≠ (if i = 2 then b else a) → ∀ s,
      specAllows a b (x - specSlope i * s) s ↔ s ≠ (u-x)/d ∧ s ≠ (v-x)/e := by
  obtain ⟨hn6, hne, h6'⟩ := affine_six_distinct p hp
  have h6 := h6'.symm
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 6 - (-6) by ring]
    exact sub_ne_zero.mpr hne.symm
  have h126 : (12 : ZMod p) ≠ 6 := by
    intro he
    apply h6
    linear_combination he
  fin_cases i
  · refine ⟨a, b, 12, 6, h12, h6, h126, ?_⟩
    intro x hx s
    change x ≠ a at hx
    change specAllows a b (x - -6*s) s ↔ _
    rw [specAllows, show x - -6*s - 6*s = x by ring,
      show x - -6*s + 6*s = x + s*12 by ring, show x - -6*s = x + s*6 by ring,
      and_iff_right hx, spec_exclusion _ _ _ _ h12, spec_exclusion _ _ _ _ h6]
  · refine ⟨a, b, -12, -6, neg_ne_zero.mpr h12, hn6, fun h => h126 (neg_inj.mp h), ?_⟩
    intro x hx s
    change x ≠ a at hx
    change specAllows a b (x - 6*s) s ↔ _
    rw [specAllows, show x - 6*s - 6*s = x + s*(-12) by ring,
      show x - 6*s + 6*s = x by ring, show x - 6*s = x + s*(-6) by ring,
      and_iff_right hx, spec_exclusion _ _ _ _ (neg_ne_zero.mpr h12),
      spec_exclusion _ _ _ _ hn6]
  · refine ⟨a, a, -6, 6, hn6, h6, hne, ?_⟩
    intro x hx s
    change x ≠ b at hx
    change specAllows a b (x - 0*s) s ↔ _
    rw [specAllows, zero_mul, sub_zero, and_iff_left hx, show x - 6*s = x + s*(-6) by ring,
      show x + 6*s = x + s*6 by ring, spec_exclusion _ _ _ _ hn6, spec_exclusion _ _ _ _ h6]

private theorem spec_double_cut (a b : ZMod p) (i : Fin 3) (x u v : ZMod p)
    (he : ∀ s, specAllows a b (x - specSlope i * s) s ↔ s ≠ u ∧ s ≠ v) :
    (specLocalSteps a b i x false).card = p - ({u,v} : Finset (ZMod p)).card ∧
    (specLocalSteps a b i x true).card = p - ({u,v,0} : Finset (ZMod p)).card := by
  have h₀ : specLocalSteps a b i x false = univ \ {u,v} := by
    ext s
    simp [specLocalSteps, he]
  have h₁ : specLocalSteps a b i x true = univ \ {u,v,0} := by
    ext s
    simp [specLocalSteps, he, and_assoc]
  rw [h₀, h₁, card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
    card_univ, ZMod.card]
  exact ⟨rfl, rfl⟩

theorem specLocalSteps_lower (hp : 3 < p) (a b : ZMod p) (i : Fin 3) (x : ZMod p)
    (hx : x ≠ (if i = 2 then b else a)) :
    p - 3 ≤ (specLocalSteps a b i x true).card := by
  obtain ⟨u, v, d, e, _, _, _, h⟩ := spec_cuts hp a b i
  rw [(spec_double_cut a b i x _ _ (h x hx)).2]
  exact Nat.sub_le_sub_left card_le_three _

theorem specLocalSteps_exact_false (hp : 3 < p) (a b : ZMod p) (i : Fin 3) :
    ∃ S : Finset (ZMod p), S.card ≤ 1 ∧ ∀ x, x ≠ (if i = 2 then b else a) →
      x ∉ S → (specLocalSteps a b i x false).card = p - 2 := by
  obtain ⟨u, v, d, e, hd, he, hde, h⟩ := spec_cuts hp a b i
  refine ⟨{(v*d-u*e)/(d-e)}, by simp, ?_⟩
  intro x hx hs
  rw [(spec_double_cut a b i x _ _ (h x hx)).1, card_pair]
  intro heq
  apply hs
  rw [mem_singleton, eq_div_iff (sub_ne_zero.mpr hde)]
  linear_combination (div_eq_div_iff hd he).mp heq

theorem specLocalSteps_exact_true (hp : 3 < p) (a b : ZMod p) (i : Fin 3) :
    ∃ S : Finset (ZMod p), S.card ≤ 3 ∧ ∀ x, x ≠ (if i = 2 then b else a) →
      x ∉ S → (specLocalSteps a b i x true).card = p - 3 := by
  obtain ⟨u, v, d, e, hd, he, hde, h⟩ := spec_cuts hp a b i
  refine ⟨{(v*d-u*e)/(d-e), u, v}, card_le_three, ?_⟩
  intro x hx hs
  rw [(spec_double_cut a b i x _ _ (h x hx)).2, card_triple_eq_three_iff.mpr]
  simp only [mem_insert, mem_singleton, not_or] at hs
  refine ⟨?_, div_ne_zero (sub_ne_zero.mpr (Ne.symm hs.2.1)) hd,
    div_ne_zero (sub_ne_zero.mpr (Ne.symm hs.2.2)) he⟩
  intro heq
  apply hs.1
  rw [eq_div_iff (sub_ne_zero.mpr hde)]
  linear_combination (div_eq_div_iff hd he).mp heq

theorem specLocalSteps_ratio (hp : 3 < p) (a b : ZMod p) (i : Fin 3) (x : ZMod p) :
    ((specLocalSteps a b i x false).card : ℝ) ≤
      (1 + 6/(p:ℝ)^2) * ((p:ℝ)/(p-1:ℝ)) * ((specLocalSteps a b i x true).card : ℝ) := by
  by_cases hx : x = (if i = 2 then b else a)
  · rw [hx, specLocalSteps_empty, specLocalSteps_empty, card_empty, Nat.cast_zero, mul_zero]
  have hp5 : (5:ℝ) ≤ p := by
    have hp4 : p ≠ 4 := by
      intro h
      have hprime : p.Prime := Fact.out
      rw [h] at hprime
      exact (by decide : ¬ Nat.Prime 4) hprime
    exact_mod_cast (show 5 ≤ p by omega)
  let t : ℝ := (specLocalSteps a b i x true).card
  have ht : (p:ℝ) - 3 ≤ t := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (specLocalSteps_lower hp a b i x hx)
    rwa [Nat.cast_sub hp.le, Nat.cast_ofNat] at h
  have hf : ((specLocalSteps a b i x false).card : ℝ) ≤ t + 1 := by
    unfold t
    exact_mod_cast specLocalSteps_succ a b i x
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ) - 1 := by linarith
  have he : (1 + 6/(p:ℝ)^2) * ((p:ℝ)/(p-1:ℝ)) =
      ((p:ℝ)^2 + 6) / ((p:ℝ) * (p-1:ℝ)) := by
    field_simp
  refine hf.trans ?_
  change t + 1 ≤ _ * t
  rw [he, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hp0 hp1)]
  linarith only [hp5, mul_nonneg (by linarith : 0 ≤ (p:ℝ) + 6) (sub_nonneg.mpr ht)]

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {p : ℕ}

noncomputable def specUnit (a x : ZMod p) : ℝ :=
  if x = a then 0 else (p:ℝ)/(p-1:ℝ)

noncomputable def specLocalTriple (a b : ZMod p) (c : Bool) (r s : ZMod p) : ℝ :=
  specUnit a (r-6*s) * specUnit a (r+6*s) * specUnit b r * (if c then specUnit 0 s else 1)

noncomputable def specLine [NeZero p] (a b : ZMod p) (c : Bool) (i : Fin 3) (x : ZMod p) : ℝ :=
  (∑ s : ZMod p, specLocalTriple a b c (x - specSlope i * s) s) / (p:ℝ)

noncomputable def specLocalTotal [NeZero p] (a b : ZMod p) (c : Bool) : ℝ :=
  (∑ r : ZMod p, ∑ s : ZMod p, specLocalTriple a b c r s) / (p:ℝ)^2

theorem specUnit_nonneg (a x : ZMod p) : 0 ≤ specUnit a x := by
  unfold specUnit
  split
  · exact le_rfl
  · by_cases h : p = 0
    · simp [h]
    have hp : 1 ≤ (p:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp)

theorem specLocalTriple_nonneg (a b : ZMod p) (c : Bool) (r s : ZMod p) :
    0 ≤ specLocalTriple a b c r s := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (specUnit_nonneg _ _) (specUnit_nonneg _ _))
    (specUnit_nonneg _ _)) (by split; exact specUnit_nonneg _ _; exact zero_le_one)

variable [NeZero p]

theorem specLine_nonneg (a b : ZMod p) (c : Bool) (i : Fin 3) (x : ZMod p) :
    0 ≤ specLine a b c i x :=
  div_nonneg (sum_nonneg fun _ _ => specLocalTriple_nonneg _ _ _ _ _) (Nat.cast_nonneg _)

theorem specLocalTotal_nonneg (a b : ZMod p) (c : Bool) :
    0 ≤ specLocalTotal a b c :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => specLocalTriple_nonneg _ _ _ _ _)
    (sq_nonneg _)

theorem specLine_average (a b : ZMod p) (c : Bool) (i : Fin 3) :
    (∑ x : ZMod p, specLine a b c i x) / p = specLocalTotal a b c := by
  have he (s : ZMod p) : (∑ x : ZMod p, specLocalTriple a b c (x - specSlope i * s) s) =
      ∑ r : ZMod p, specLocalTriple a b c r s :=
    Equiv.sum_comp (Equiv.subRight (specSlope i * s)) (fun r => specLocalTriple a b c r s)
  unfold specLine specLocalTotal
  rw [← Finset.sum_div, div_div, sq, sum_comm]
  simp_rw [he]
  rw [sum_comm]

theorem specLine_card (a b : ZMod p) (c : Bool) (i : Fin 3) (x : ZMod p) :
    specLine a b c i x =
      ((specLocalSteps a b i x c).card:ℝ) * ((p:ℝ)/(p-1:ℝ))^3 *
        (if c then (p:ℝ)/(p-1:ℝ) else 1) / p := by
  let C := ((p:ℝ)/(p-1:ℝ))^3 * (if c then (p:ℝ)/(p-1:ℝ) else 1)
  have he (r s : ZMod p) :
      specLocalTriple a b c r s = if specAllows a b r s ∧ (c = true → s ≠ 0) then C else 0 := by
    unfold specLocalTriple specAllows specUnit C
    by_cases h₀ : r-6*s = a
    · simp [h₀]
    by_cases h₁ : r+6*s = a
    · simp [h₁]
    by_cases h₂ : r = b
    · simp [h₂]
    simp only [h₀, h₁, h₂, ne_eq, not_false_eq_true, true_and]
    cases c <;> by_cases h₃ : s = 0 <;> simp [h₃,pow_succ]
  unfold specLine
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
  rfl

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {p : ℕ} [Fact p.Prime]

private theorem spec_total_count (a b : ZMod p) (c : Bool) :
    specLocalTotal a b c =
      (∑ x ∈ univ.erase b, ((specLocalSteps a b 2 x c).card : ℝ)) *
        ((p:ℝ)/(p-1:ℝ))^3 * (if c then (p:ℝ)/(p-1:ℝ) else 1) / (p:ℝ)^2 := by
  have hb : specLocalSteps a b 2 b c = ∅ := specLocalSteps_empty a b 2 c
  rw [← specLine_average a b c 2]
  simp_rw [specLine_card]
  rw [← sum_div, ← sum_mul, ← sum_mul, div_div, sq,
    ← sum_erase_add _ _ (mem_univ b), hb, card_empty, Nat.cast_zero, add_zero]

private theorem spec_total_large_count (hp : 3 < p) (a b : ZMod p) (c : Bool) :
    let T := ∑ x ∈ univ.erase b, ((specLocalSteps a b 2 x c).card : ℝ)
    (p-1:ℝ) * (p-3:ℝ) ≤ T ∧
      |T - (p-1:ℝ) * ((p:ℝ) - if c then 3 else 2)| ≤ 9 := by
  let g (x : ZMod p) := ((specLocalSteps a b 2 x c).card : ℝ)
  let m : ℝ := (p:ℝ) - if c then 3 else 2
  let I : Finset (ZMod p) := univ.erase b
  have hc : (I.card : ℝ) = (p:ℝ) - 1 := by
    rw [show I = univ.erase b from rfl, card_erase_of_mem (mem_univ b), card_univ,
      ZMod.card, Nat.cast_sub (by omega), Nat.cast_one]
  have hl (x) (hx : x ∈ I) : (p:ℝ) - 3 ≤ g x := by
    have ht := specLocalSteps_lower hp a b 2 x (mem_erase.mp hx).1
    have hi : specLocalSteps a b 2 x true ⊆ specLocalSteps a b 2 x c := by
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1, fun _ => (mem_filter.mp hs).2.2 rfl⟩
    have h := Nat.cast_le (α := ℝ) |>.mpr (ht.trans (card_le_card hi))
    rwa [Nat.cast_sub hp.le, Nat.cast_ofNat] at h
  have hu (x) : g x ≤ (p:ℝ) := by
    have h := card_le_univ (specLocalSteps a b 2 x c)
    rw [ZMod.card] at h
    exact Nat.cast_le.mpr h
  have he : ∃ S : Finset (ZMod p), S.card ≤ 3 ∧ ∀ x ∈ I, x ∉ S → g x = m := by
    cases c
    · obtain ⟨S,hS,h⟩ := specLocalSteps_exact_false hp a b 2
      refine ⟨S, by omega, fun x hx hs => ?_⟩
      simp only [g, h x (mem_erase.mp hx).1 hs, Nat.cast_sub (by omega : 2 ≤ p),
        Nat.cast_ofNat, m, Bool.false_eq_true, ite_false]
    · obtain ⟨S,hS,h⟩ := specLocalSteps_exact_true hp a b 2
      refine ⟨S, hS, fun x hx hs => ?_⟩
      simp only [g, h x (mem_erase.mp hx).1 hs, Nat.cast_sub hp.le, Nat.cast_ofNat, m, ite_true]
  change (p-1:ℝ) * (p-3:ℝ) ≤ (∑ x ∈ I, g x) ∧ |(∑ x ∈ I, g x) - (p-1:ℝ)*m| ≤ 9
  constructor
  · simpa only [sum_const, nsmul_eq_mul, hc] using sum_le_sum hl
  obtain ⟨S,hS,h⟩ := he
  rw [← hc, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ I, |g x - m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ I, if x ∈ S then (3:ℝ) else 0 := by
      refine sum_le_sum fun x hx => ?_
      split
      · have hm : (p:ℝ) - 3 ≤ m ∧ m ≤ (p:ℝ) := by
          unfold m
          split <;> constructor <;> linarith
        rw [abs_le]
        constructor <;> linarith [hl x hx, hu x]
      · rename_i hs
        simp [h x hx hs]
    _ ≤ 9 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : (I.filter fun x => x ∈ S).card ≤ 3 :=
        (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans hS
      linarith [show (((I.filter fun x => x ∈ S).card : ℝ)) ≤ 3 by exact_mod_cast hcard]

private theorem spec_total_numeric (x T : ℝ) (c : Bool) (hx : 4 ≤ x)
    (hl : (x-1) * (x-3) ≤ T) (he : |T - (x-1) * (x - if c then 3 else 2)| ≤ 9) :
    let A := T * (x/(x-1))^3 * (if c then x/(x-1) else 1) / x^2
    1/10 ≤ A ∧ |A - 1| ≤ 200/x^2 := by
  let K := (x/(x-1))^3 * (if c then x/(x-1) else 1) / x^2
  let B := (x-1) * (x - if c then 3 else 2)
  have x0 : 0 < x := by linarith
  have x1 : 0 < x-1 := by linarith
  have hK : 0 ≤ K := by unfold K; split <;> positivity
  have hT : B-9 ≤ T ∧ T ≤ B+9 := by
    change |T-B| ≤ 9 at he
    rw [abs_le] at he
    constructor <;> linarith
  have hA : T * (x/(x-1))^3 * (if c then x/(x-1) else 1) / x^2 = T*K := by
    unfold K
    ring
  let y := x-4
  have hy : 0 ≤ y := sub_nonneg.mpr hx
  have hyx : x = y + 4 := by unfold y; ring
  dsimp only
  rw [hA, abs_le]
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right hl hK), ?_, ?_⟩
  · unfold K
    split <;> field_simp <;> rw [← sub_nonneg, hyx] <;> ring_nf <;> positivity
  · rw [le_sub_iff_add_le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hT.1 hK)
    unfold B K
    split <;> field_simp <;> rw [← sub_nonneg, hyx] <;> ring_nf <;> positivity
  · rw [sub_le_iff_le_add]
    refine le_trans (mul_le_mul_of_nonneg_right hT.2 hK) ?_
    unfold B K
    split <;> field_simp <;> rw [← sub_nonneg, hyx] <;> ring_nf <;> positivity

private theorem spec_total_small (a b : ZMod p) (c : Bool) (hp : p = 2 → a = b)
    (hp' : p ≤ 3) :
    1/10 ≤ specLocalTotal a b c ∧ |specLocalTotal a b c - 1| ≤ 200/(p:ℝ)^2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h6 : (6 : ZMod p) = 0 := by
    rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    interval_cases p <;> decide
  have h (x : ZMod p) (hx : x ∈ univ.erase b) :
      ((specLocalSteps a b 2 x c).card : ℝ) =
        if x ≠ a then ((p:ℝ) - if c then 1 else 0) else 0 := by
    have hb := (mem_erase.mp hx).1
    by_cases ha : x = a
    · simp [specLocalSteps, specAllows, specSlope, h6, ha]
    cases c
    · simp [specLocalSteps, specAllows, specSlope, h6, ha, hb, ZMod.card]
    · have hs : specLocalSteps a b 2 x true = univ.erase 0 := by
        ext s
        simp [specLocalSteps, specAllows, specSlope, h6, ha, hb]
      rw [hs, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
        Nat.cast_sub (by omega), Nat.cast_one, ite_eq_left ha, ite_eq_left rfl]
  rw [spec_total_count, sum_congr rfl h, ← sum_filter, sum_const, nsmul_eq_mul]
  have hI : ((univ.erase b).filter fun x => x ≠ a) = univ \ {a,b} := by
    ext x
    simp [and_comm]
  rw [hI, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  by_cases hab : a = b
  · rw [hab, insert_eq_of_mem (mem_singleton_self b), card_singleton]
    interval_cases p <;> cases c <;> norm_num
  · rw [card_pair hab]
    have h3 : p = 3 := by
      have h2 : p ≠ 2 := fun h2 => hab (hp h2)
      omega
    subst p
    cases c <;> norm_num

theorem specLocalTotal_bounds (a b : ZMod p) (c : Bool) (hp : p = 2 → a = b) :
    1/10 ≤ specLocalTotal a b c ∧ |specLocalTotal a b c - 1| ≤ 200/(p:ℝ)^2 := by
  rcases le_or_gt p 3 with h | h
  · exact spec_total_small a b c hp h
  obtain ⟨hl, he⟩ := spec_total_large_count h a b c
  rw [spec_total_count]
  exact spec_total_numeric _ _ c (by exact_mod_cast (show 4 ≤ p by omega)) hl he

theorem specLocalTotal_error (a b : ZMod p) (c : Bool) (hp : p = 2 → a = b) :
    |specLocalTotal a b c - 1| ≤ 200/(p:ℝ)^2 :=
  (specLocalTotal_bounds a b c hp).2

theorem specLocalTotal_lower (a b : ZMod p) (c : Bool) (hp : p = 2 → a = b) :
    1/10 ≤ specLocalTotal a b c :=
  (specLocalTotal_bounds a b c hp).1

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {p : ℕ}

noncomputable def specSquare [NeZero p] (a b : ZMod p) (i : Fin 3) (x : ZMod p) : ℝ :=
  (specLine a b true i x)^2 * ((p-1:ℝ)/p)

theorem specSquare_nonneg [NeZero p] (a b : ZMod p) (i : Fin 3) (x : ZMod p) :
    0 ≤ specSquare a b i x := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast NeZero.pos p
  exact mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _))

variable [Fact p.Prime]

theorem specLine_ratio (hp : 3 < p) (a b : ZMod p) (i : Fin 3) (x : ZMod p) :
    specLine a b false i x ≤ (1 + 6/(p:ℝ)^2) * specLine a b true i x := by
  have h : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp1 : 0 < (p : ℝ) - 1 := sub_pos.mpr h
  rw [specLine_card, specLine_card]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (specLocalSteps_ratio hp a b i x)
      (by positivity : 0 ≤ ((p : ℝ) / (p - 1 : ℝ)) ^ 3)) (Nat.cast_nonneg p)) ?_
  exact le_of_eq (by ring)

private theorem spec_steps_le (a b : ZMod p) (i : Fin 3) (x : ZMod p) :
    ((specLocalSteps a b i x true).card : ℝ) ≤ (p : ℝ) := by
  exact_mod_cast (card_le_univ (specLocalSteps a b i x true)).trans_eq (ZMod.card p)

/-- The forbidden node is absent even at an exceptional residue. At each
of the at most three exceptions the square of the count costs at most 6p
above the generic square. -/
private theorem spec_steps_square (hp : 3 < p) (a b : ZMod p) (i : Fin 3) :
    (∑ x, ((specLocalSteps a b i x true).card : ℝ)^2) ≤
      ((p : ℝ) - 1) * (p - 3 : ℝ)^2 + 18 * p := by
  obtain ⟨S, hs, he⟩ := specLocalSteps_exact_true hp a b i
  let z := if i = 2 then b else a
  let u : ℝ := (p - 3 : ℝ)^2
  have h (x : ZMod p) :
      ((specLocalSteps a b i x true).card : ℝ)^2 ≤
        (u - if x = z then u else 0) + (if x ∈ S then (6:ℝ)*p else 0) := by
    by_cases hx : x = z
    · rw [ite_eq_left hx, sub_self, hx]
      unfold z
      rw [specLocalSteps_empty, card_empty, Nat.cast_zero, zero_pow (by decide), zero_add]
      split <;> positivity
    rw [ite_eq_right hx, sub_zero]
    by_cases hx' : x ∈ S
    · rw [ite_eq_left hx']
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (spec_steps_le a b i x) 2).trans ?_
      unfold u
      linarith only
    rw [he x hx hx', Nat.cast_sub hp.le, Nat.cast_ofNat, ite_eq_right hx', add_zero]
  refine (sum_le_sum (s := univ) (fun x _ => h x)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, sum_ite_eq', ite_eq_left (mem_univ z), ← sum_filter,
    show (univ.filter fun x => x ∈ S) = S by ext; simp,
    sum_const, nsmul_eq_mul]
  have hs' : (S.card : ℝ) ≤ 3 := by exact_mod_cast hs
  unfold u
  linarith only [mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) p)]

private theorem spec_square_main {x : ℝ} (hx : 3 < x) :
    ((x-1)*(x-3)^2 + 18*x) * (x^4/(x-1)^7) ≤ 1 + 2000/x^2 := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h3 : 0 < x - 3 := by linarith
  have ht : (x-3)*x^2/(x-1)^3 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hx]
  have hr : x/(x-1) ≤ 3/2 := by rw [div_le_iff₀ h1]; linarith
  rw [show ((x-1)*(x-3)^2 + 18*x) * (x^4/(x-1)^7) =
    ((x-3)*x^2/(x-1)^3)^2 + (18*(x/(x-1))^7)/x^2 by field_simp]
  refine add_le_add (pow_le_one₀ (by positivity) ht)
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hr 7) (by norm_num)) ?_
  norm_num

theorem specSquare_average (a b : ZMod p) (i : Fin 3) :
    (∑ x, specSquare a b i x) / p ≤ 1 + 2000/(p:ℝ)^2 := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have he (x : ZMod p) : specSquare a b i x / p =
      ((specLocalSteps a b i x true).card : ℝ)^2 * ((p:ℝ)^4/(p-1:ℝ)^7) := by
    rw [specSquare, specLine_card, ite_eq_left rfl]
    field_simp
  rw [Finset.sum_div]
  simp_rw [he]
  rw [← sum_mul]
  by_cases h : 3 < p
  · exact (mul_le_mul_of_nonneg_right (spec_steps_square h a b i)
      (by positivity)).trans (spec_square_main (by exact_mod_cast h))
  have hp3 : (p : ℝ) ≤ 3 := by exact_mod_cast le_of_not_gt h
  have ht : (∑ x, ((specLocalSteps a b i x true).card : ℝ)^2) ≤ (p:ℝ)^3 := by
    refine (sum_le_sum (fun x _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
      (spec_steps_le a b i x) 2)).trans ?_
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  rw [show (p:ℝ)^3 * ((p:ℝ)^4/(p-1:ℝ)^7) = ((p:ℝ)/(p-1:ℝ))^7 by field_simp]
  have hr : (p:ℝ)/(p-1:ℝ) ≤ 2 := by rw [div_le_iff₀ hp1]; linarith
  refine (pow_le_pow_left₀ (by positivity) hr 7).trans ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ hp0.le hp3 2]

end BilateralAnchor

open Finset MeasureTheory Filter Topology
namespace BilateralAnchor

abbrev specForbidden := ∀ p : ℕ, ZMod p

noncomputable def specSingle (a : specForbidden) (p : ℕ) := specUnit (a p)

noncomputable def specJointWeight (a b : specForbidden) (c : ℕ → Bool) (p : ℕ) :=
  specLocalTriple (a p) (b p) (c p)

def specProfile (a : specForbidden) (ρ : Measure specResidueGroup) : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (x : ZMod Q),
    specMarginal ρ Q x = specLocalProd (specSingle a) Q x

def specSift (P p : ℕ) : Bool := decide (p ≤ P)

variable {Q : ℕ} [NeZero Q]

theorem specRough_factor (P : ℕ) (h : specPeriod P ∣ Q) (s : ZMod Q) :
    specRough P s = specLocalProd (fun p x => if specSift P p then specUnit 0 x else 1) Q s := by
  have hP : primesTo P = Q.primeFactors.filter (fun p => p ≤ P) := by
    ext p
    simp only [primesTo,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,hp'⟩,hpr⟩
      exact ⟨⟨hpr,(specPeriod_dvd P (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hp'⟩,hpr⟩)).trans h,
        NeZero.ne Q⟩,hp'⟩
    · rintro ⟨⟨hp,_,_⟩,hp'⟩
      exact ⟨⟨hp.two_le,hp'⟩,hp⟩
  have he : specRough P s = ∏ p ∈ primesTo P, specUnit (0:ZMod p) s.val := by
    unfold specRough roughWeight
    split
    · rename_i ht
      exact prod_congr rfl (fun p hp => by simp only [specUnit,ht p hp,ite_false])
    · rename_i ht
      push Not at ht
      obtain ⟨p,hp,he⟩ := ht
      exact (prod_eq_zero hp (by simp [specUnit,he])).symm
  rw [he,hP,prod_filter,← prod_attach]
  unfold specLocalProd
  refine prod_congr rfl fun p _ => ?_
  have hcast : ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) s =
      (s.val : ZMod p.val) := by rw [ZMod.castHom_apply,ZMod.natCast_val]
  simp [specSift,hcast]

theorem specJoint_factor {a b : specForbidden} {ρ ξ : Measure specResidueGroup}
    (hρ : specProfile a ρ) (hξ : specProfile b ξ) (P : ℕ)
    (h : specPeriod P ∣ Q) (r s : ZMod Q) :
    specMarginal ρ Q (r-6*s) * specMarginal ρ Q (r+6*s) * specMarginal ξ Q r * specRough P s =
      specLocalPair (specJointWeight a b (specSift P)) Q r s := by
  rw [hρ,hρ,hξ,specRough_factor P h]
  unfold specLocalProd specLocalPair
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  simp only [map_sub,map_add,map_mul,map_ofNat]
  rfl

noncomputable def specFactorMass (a b : specForbidden) (c : ℕ → Bool) (Q : ℕ) : ℝ :=
  ∏ p ∈ Q.primeFactors, specPrimePairAvg (specJointWeight a b c) p

theorem specJoint_mass {a b : specForbidden} {ρ ξ : Measure specResidueGroup}
    (hρ : specProfile a ρ) (hξ : specProfile b ξ) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, (specJoint ρ ξ P n).real Set.univ =
      specFactorMass a b (specSift P) n.factorial := by
  filter_upwards [eventually_ge_atTop (specPeriod P)] with n hn
  rw [specJoint,specSampleMeasure_mass _ _ _ (spec_marginal_nonneg _ _) (spec_marginal_nonneg _ _)]
  simp_rw [specJoint_factor hρ hξ P (Nat.dvd_factorial (specPeriod_pos P) hn)]
  exact spec_pair_average_prod _ _

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

/-- A common constant for all finite products of the local error bounds. -/
noncomputable def specCeil : ℝ := Real.exp (∑' n : ℕ, 2000 / (n:ℝ)^2)

theorem specCeil_pos : 0 < specCeil := Real.exp_pos _

theorem spec_prod_bound (S : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1 + 2000/(p:ℝ)^2) :
    ∏ p ∈ S, f p ≤ specCeil := by
  have hs : Summable (fun n : ℕ => 2000/(n:ℝ)^2) := by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (2000:ℝ))
  refine le_trans ?_ (Real.exp_le_exp.mpr (hs.sum_le_tsum S (fun _ _ => by positivity)))
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun p hp => (h p hp).1) fun p hp => (h p hp).2.trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

variable {a b : specForbidden}

theorem specFactorMass_bounds (ha : a 2 = b 2) (c : ℕ → Bool) (Q : ℕ) :
    specCeil⁻¹ ≤ specFactorMass a b c Q ∧ specFactorMass a b c Q ≤ specCeil := by
  let f := specPrimePairAvg (specJointWeight a b c)
  have he (p : ℕ) (hp : p ∈ Q.primeFactors) :
      1/10 ≤ f p ∧ |f p - 1| ≤ 200/(p:ℝ)^2 := by
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    unfold f
    rw [specPrimePairAvg_eq]
    exact specLocalTotal_bounds (a p) (b p) (c p) (fun h => by subst p; exact ha)
  have hf (p : ℕ) (hp : p ∈ Q.primeFactors) : 0 < f p :=
    lt_of_lt_of_le (by norm_num) (he p hp).1
  have hin : (∏ p ∈ Q.primeFactors, f p)⁻¹ ≤ specCeil := by
    rw [← prod_inv_distrib]
    refine spec_prod_bound _ _ fun p hp => ⟨(inv_pos.mpr (hf p hp)).le,?_⟩
    rw [inv_le_iff_one_le_mul₀ (hf p hp)]
    have hi := mul_le_mul_of_nonneg_left (he p hp).1
      (by positivity : 0 ≤ 2000/(p:ℝ)^2)
    rw [show 2000/(p:ℝ)^2 * (1/10) = 200/(p:ℝ)^2 by ring] at hi
    linarith only [hi,(abs_le.mp (he p hp).2).1]
  refine ⟨(inv_le_iff_one_le_mul₀ specCeil_pos).mpr ?_,?_⟩
  · exact (inv_le_iff_one_le_mul₀ (prod_pos hf)).mp hin |>.trans_eq (mul_comm ..)
  · refine spec_prod_bound _ f fun p hp => ⟨(hf p hp).le,?_⟩
    have hi : 200/(p:ℝ)^2 ≤ 2000/(p:ℝ)^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith only [(abs_le.mp (he p hp).2).2,hi]

theorem specCluster.exists_of_profile {ρ ξ : Measure specResidueGroup}
    (ha : a 2 = b 2) (hρ : specProfile a ρ) (hξ : specProfile b ξ) (P : ℕ) :
    ∃ τ : Measure specPair, IsFiniteMeasure τ ∧ specCluster ρ ξ P τ := by
  apply specCluster.exists_of_bound ρ ξ P specCeil
  filter_upwards [specJoint_mass hρ hξ P] with n hn
  exact hn.trans_le (specFactorMass_bounds ha _ _).2

end BilateralAnchor
