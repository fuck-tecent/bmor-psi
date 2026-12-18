import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic
import Conjectures.QuantumProblems.SicAllDimensions.P032
import Conjectures.QuantumProblems.SicAllDimensions.P044
import Conjectures.QuantumProblems.SicAllDimensions.P048
import Conjectures.QuantumProblems.SicAllDimensions.P049

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups NNReal
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F}
private theorem cyclic_summand_order {p s : ℕ} [Fact p.Prime] {z : K} (hs : 0 < s)
    (hz : (p : K) ^ s * z ∈ B.submodule)
    (hy : (p : K) ^ (s - 1) * z ∉ B.submodule) :
    addOrderOf (Submodule.Quotient.mk z : K ⧸ B.submodule) = p ^ s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  apply addOrderOf_eq_prime_pow
  · intro hzero
    apply hy
    apply (Submodule.Quotient.mk_eq_zero B.submodule).mp
    simpa only [Nat.succ_sub_one, ← Submodule.Quotient.mk_smul, nsmul_eq_mul,
      Nat.cast_pow] using hzero
  · apply (Submodule.Quotient.mk_eq_zero B.submodule).mpr
    simpa only [← Submodule.Quotient.mk_smul, nsmul_eq_mul, Nat.cast_pow] using hz
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem cyclic_summand_unique (I : Submodule ℤ K) {z : K} {n a b : ℕ}
    (horder : addOrderOf (Submodule.Quotient.mk z : K ⧸ I) = n)
    (ha : a < n) (hb : b < n) (hab : (a : K) * z - (b : K) * z ∈ I) : a = b := by
  let q : K ⧸ I := Submodule.Quotient.mk z
  have heq : a • q = b • q := by
    apply (Submodule.Quotient.eq I).mpr
    simpa only [q, ← Submodule.Quotient.mk_smul, nsmul_eq_mul] using hab
  have hdvd (c d : ℕ) (hdc : d ≤ c) (hcd : c • q = d • q) : n ∣ c - d := by
    have hzero : (c - d) • q = 0 := by
      have hadd : (c - d) • q + d • q = d • q := by
        simpa only [← add_nsmul, Nat.sub_add_cancel hdc] using hcd
      exact add_right_cancel (by simpa only [zero_add] using hadd)
    rw [← horder]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hzero
  by_cases hba : b ≤ a
  · have hdiff : a - b = 0 := Nat.eq_zero_of_dvd_of_lt (hdvd a b hba heq) (by omega)
    omega
  · have hab' : a ≤ b := le_of_not_ge hba
    have hdiff : b - a = 0 := Nat.eq_zero_of_dvd_of_lt (hdvd b a hab' heq.symm) (by omega)
    omega
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem cyclic_summand_image_inj (I : Submodule ℤ K) {z : K} {n : ℕ}
    (horder : addOrderOf (Submodule.Quotient.mk z : K ⧸ I) = n) :
    Set.InjOn (fun m : ℕ => (m : K) * z) (Finset.range n) := by
  intro m hm m' hm' heq
  apply cyclic_summand_unique I horder
    (Finset.mem_range.mp hm) (Finset.mem_range.mp hm')
  change (m : K) * z = (m' : K) * z at heq
  rw [heq, sub_self]
  exact I.zero_mem
open scoped Classical in
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem cyclic_summand_transversal (I : Submodule ℤ K) {z : K} {n : ℕ}
    (hn : 0 < n) (horder : addOrderOf (Submodule.Quotient.mk z : K ⧸ I) = n) :
    IsQuotientTransversal I (I ⊔ Submodule.span ℤ {z})
      ((Finset.range n).image fun m : ℕ => (m : K) * z) := by
  classical
  let q : K ⧸ I := Submodule.Quotient.mk z
  constructor
  · intro w hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
    apply Submodule.mem_sup_right
    exact Submodule.mem_span_singleton.mpr ⟨(m : ℤ), by simp [zsmul_eq_mul]⟩
  · intro w hw w' hw' hww'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hw'
    have hmm' : m = m' := cyclic_summand_unique I horder
      (Finset.mem_range.mp hm) (Finset.mem_range.mp hm') hww'
    simp [hmm']
  · intro w hw
    obtain ⟨i, hi, a, ha, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp ha
    let r : ℕ := (m % (n : ℤ)).toNat
    have hr0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
    have hr : r < n := by
      have := Int.emod_lt_of_pos m (show (0 : ℤ) < n by exact_mod_cast hn)
      omega
    have hmod : (r : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hr0
    have heq : (r : ℤ) • q = m • q := by
      have hq : addOrderOf q = n := horder
      simpa only [hq, ← hmod] using mod_addOrderOf_zsmul q m
    refine ⟨(r : K) * z, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩, ?_⟩
    apply (Submodule.Quotient.mk_eq_zero I).mp
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero I).mpr hi, zero_add]
    simpa only [q, ← Submodule.Quotient.mk_smul, zsmul_eq_mul, nsmul_eq_mul,
      Int.cast_natCast] using sub_eq_zero.mpr heq.symm
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem cyclic_summand_p_torsion (I : Submodule ℤ K) {p t : ℕ} [Fact p.Prime]
    {z w : K} (horder : addOrderOf (Submodule.Quotient.mk z : K ⧸ I) = p ^ (t + 1))
    (hw : w ∈ I ⊔ Submodule.span ℤ {z}) (hpw : (p : K) * w ∈ I) :
    ∃ c : ℤ, w - (c : K) * ((p : K) ^ t * z) ∈ I := by
  let q : K ⧸ I := Submodule.Quotient.mk z
  obtain ⟨i, hi, a, ha, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp ha
  have hpi : (p : K) * i ∈ I := by
    simpa only [zsmul_eq_mul, Int.cast_natCast] using I.smul_mem (p : ℤ) hi
  have hpmz : (p : K) * ((m : K) * z) ∈ I := by
    have hsub := I.sub_mem hpw hpi
    convert hsub using 1
    simp only [zsmul_eq_mul]
    ring
  have hzero : ((p : ℤ) * m) • q = 0 := by
    apply (Submodule.Quotient.mk_eq_zero I).mpr
    simpa only [q, ← Submodule.Quotient.mk_smul, zsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, mul_assoc] using hpmz
  have hdiv : ((p : ℤ) ^ (t + 1)) ∣ (p : ℤ) * m := by
    have hq : addOrderOf q = p ^ (t + 1) := horder
    simpa only [hq, Nat.cast_pow] using
      (addOrderOf_dvd_iff_zsmul_eq_zero).mpr hzero
  have hdiv' : (p : ℤ) * (p : ℤ) ^ t ∣ (p : ℤ) * m := by
    simpa only [pow_succ, mul_comm] using hdiv
  have hm : (p : ℤ) ^ t ∣ m :=
    (Int.mul_dvd_mul_iff_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mp hdiv'
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, ?_⟩
  convert hi using 1
  rw [hc]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  ring
private theorem cyclic_summand_not_scalar {p t : ℕ} [Fact p.Prime] {η T z : K}
    (hT : η - 1 = (p : K) ^ (t + 1) * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule)
    (hz : (p : K) ^ (t + 1) * z ∈ B.submodule)
    (hzT : ∀ c : ℤ, T * ((p : K) ^ t * z) - c * ((p : K) ^ t * z) ∉ B.submodule)
    (horder : addOrderOf (Submodule.Quotient.mk z : K ⧸ B.submodule) = p ^ (t + 1)) :
    ∃ w ∈ B.submodule ⊔ Submodule.span ℤ {z},
      (η - 1) / p * w ∉ B.submodule ⊔ Submodule.span ℤ {z} := by
  let J := B.submodule ⊔ Submodule.span ℤ {z}
  have hzJ : z ∈ J :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
  have hpy : (p : K) * (T * ((p : K) ^ t * z)) ∈ B.submodule := by
    convert hTI _ hz using 1
    ring
  have hyJ : T * ((p : K) ^ t * z) ∉ J := by
    intro hy
    obtain ⟨c, hc⟩ := cyclic_summand_p_torsion B.submodule horder hy hpy
    exact hzT c hc
  refine ⟨z, hzJ, ?_⟩
  have hpne : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have heq : (η - 1) / (p : K) * z = T * ((p : K) ^ t * z) := by
    rw [hT, pow_succ]
    field_simp
  simpa only [heq] using hyJ
private theorem cyclic_summand_z_period {p t : ℕ} {η T z : K}
    (hT : η - 1 = (p : K) ^ (t + 1) * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule)
    (hz : (p : K) ^ (t + 1) * z ∈ B.submodule) :
    (η - 1) * z ∈ B.submodule := by
  rw [hT]
  convert hTI _ hz using 1
  ring
private theorem cyclic_summand_lattice {p t : ℕ} [Fact p.Prime] {η T z : K}
    (h : B.IsPeriod η) (hT : η - 1 = (p : K) ^ (t + 1) * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule)
    (hz : (p : K) ^ (t + 1) * z ∈ B.submodule) :
    ∃ B' : PseudolatticeBasis F,
      B'.submodule = B.submodule ⊔ Submodule.span ℤ {z} ∧
        ∀ w ∈ B'.submodule, (η - 1) * w ∈ B.submodule := by
  let J : Submodule ℤ K := B.submodule ⊔ Submodule.span ℤ {z}
  have hle : B.submodule ≤ J := le_sup_left
  have hzperiod : (η - 1) * z ∈ B.submodule :=
    cyclic_summand_z_period hT hTI hz
  have hJ : ∀ w ∈ J, (η - 1) * w ∈ B.submodule := by
    intro w hw
    obtain ⟨i, hi, a, ha, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hi' : (η - 1) * i ∈ B.submodule := by
      convert B.submodule.sub_mem (h.mul_mem hi) hi using 1
      ring
    have hz' : (η - 1) * (m • z) ∈ B.submodule := by
      convert B.submodule.smul_mem m hzperiod using 1
      simp only [zsmul_eq_mul]
      ring
    convert B.submodule.add_mem hi' hz' using 1
    ring
  have hJbound : ∀ w ∈ J, ((p ^ (t + 1) : ℕ) : K) * w ∈ B.submodule := by
    intro w hw
    obtain ⟨i, hi, a, ha, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hi' : ((p ^ (t + 1) : ℕ) : K) * i ∈ B.submodule := by
      simpa only [zsmul_eq_mul, Int.cast_natCast] using
        B.submodule.smul_mem ((p ^ (t + 1) : ℕ) : ℤ) hi
    have hz' : ((p ^ (t + 1) : ℕ) : K) * (m • z) ∈ B.submodule := by
      convert B.submodule.smul_mem m hz using 1
      simp only [zsmul_eq_mul, Nat.cast_pow]
      ring
    convert B.submodule.add_mem hi' hz' using 1
    ring
  have hn : p ^ (t + 1) ≠ 0 :=
    pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨B', hB'⟩ := B.exists_submodule_eq hle hn hJbound
  exact ⟨B', hB', by simpa only [hB'] using hJ⟩
private theorem cyclic_summand_prime_dvd_order {p t : ℕ} [Fact p.Prime] {η z : K}
    {T : K} (h : B.IsPeriod η) (hT : η - 1 = (p : K) ^ (t + 1) * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule)
    (hz : (p : K) ^ (t + 1) * z ∈ B.submodule)
    (hy : (p : K) ^ t * z ∉ B.submodule) :
    p ∣ finiteDilogOrder h.matrix := by
  have hzperiod : (η - 1) * z ∈ B.submodule :=
    cyclic_summand_z_period hT hTI hz
  let gz : finiteDilogGroup h.matrix :=
    h.residueHom (⟨z, hzperiod⟩ : B.torsionLattice η)
  have hgnot : p ^ t • gz ≠ 0 := by
    intro heq
    apply hy
    simpa only [Nat.cast_pow] using (h.residueHom_nsmul_eq_zero_iff
      (⟨z, hzperiod⟩ : B.torsionLattice η) (p ^ t)).mp heq
  have hgfin : p ^ (t + 1) • gz = 0 := by
    change p ^ (t + 1) • h.residueHom
      (⟨z, hzperiod⟩ : B.torsionLattice η) = 0
    exact (h.residueHom_nsmul_eq_zero_iff
      (⟨z, hzperiod⟩ : B.torsionLattice η) (p ^ (t + 1))).mpr (by
        simpa only [Nat.cast_pow] using hz)
  have hgorder : addOrderOf gz = p ^ (t + 1) :=
    addOrderOf_eq_prime_pow hgnot hgfin
  have : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  have hcard : Fintype.card (finiteDilogGroup h.matrix) =
      finiteDilogOrder h.matrix :=
    card_fixedCharacteristics h.matrix _
      (det_sub_one_eq_neg_finiteDilogOrder h.isAttractiveFixedPoint)
  rw [← hcard]
  exact (dvd_pow_self p (by omega : t + 1 ≠ 0)).trans
    (by simpa only [hgorder] using (addOrderOf_dvd_card :
      addOrderOf gz ∣ Fintype.card (finiteDilogGroup h.matrix)))
private theorem cyclic_summand_shift_period {p t : ℕ} {η T u : K}
    (hT : η - 1 = (p : K) ^ (t + 1) * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule)
    (hu : (p : K) * u ∈ B.submodule) :
    (η - 1) * u ∈ B.submodule := by
  have hTu := hTI _ hu
  have hm : (p : K) ^ t * (T * ((p : K) * u)) ∈ B.submodule := by
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using
      B.submodule.smul_mem ((p ^ t : ℕ) : ℤ) hTu
  convert hm using 1
  rw [hT, pow_succ]
  ring
private theorem pseudolatticeDilog_translation_congr (v : Valuation ℂ ℝ≥0) {p : ℕ}
    [Fact p.Prime] (hvp : v (p : ℂ) < 1) {η : K} {B' : PseudolatticeBasis F}
    (h' : B'.IsPeriod η)
    (hcard : Nat.card {g : finiteDilogGroup h'.matrix // p • g = 0} = p)
    {x u : K} (hx : (η - 1) * x ∈ B'.submodule)
    (hxu : (η - 1) * (x + u) ∈ B'.submodule)
    (hu : (p : K) * u ∈ B'.submodule) :
    v (pseudolatticeDilog h' (x + u) - pseudolatticeDilog h' x) < 1 := by
  have : NeZero (finiteDilogOrder h'.matrix) :=
    finiteDilogOrder_neZero h'.isAttractiveFixedPoint
  have huJ : (η - 1) * u ∈ B'.submodule := by
    convert B'.submodule.sub_mem hxu hx using 1
    ring
  let a := h'.residueHom (⟨u, huJ⟩ : B'.torsionLattice η)
  let t := h'.residueHom (⟨x, hx⟩ : B'.torsionLattice η)
  have ha : p • a = 0 := by
    change p • h'.residueHom (⟨u, huJ⟩ : B'.torsionLattice η) = 0
    exact (h'.residueHom_nsmul_eq_zero_iff _ p).mpr hu
  have hG : (Finset.univ.filter fun g : finiteDilogGroup h'.matrix => p • g = 0).card = p := by
    simpa only [← Fintype.card_subtype, Nat.card_eq_fintype_card] using hcard
  have hratio := h'.finiteQuantumDilog.translationRatio_unit v hvp hG ha t
  have htval : h'.finiteQuantumDilog.toFun t = pseudolatticeDilog h' x := by
    exact h'.finiteQuantumDilog_residueHom _
  have hatval : h'.finiteQuantumDilog.toFun (a + t) =
      pseudolatticeDilog h' (x + u) := by
    have hadd : a + t = h'.residueHom (⟨x + u, hxu⟩ : B'.torsionLattice η) := by
      calc
        a + t = h'.residueHom
            ((⟨u, huJ⟩ : B'.torsionLattice η) + ⟨x, hx⟩) :=
          (h'.residueHom.map_add _ _).symm
        _ = h'.residueHom ⟨x + u, hxu⟩ := by
          congr 1
          apply Subtype.ext
          change u + x = x + u
          abel
    rw [hadd]
    exact h'.finiteQuantumDilog_residueHom _
  have hvx : v (pseudolatticeDilog h' x) = 1 :=
    pseudolatticeDilog_valuation_eq_one v hvp h' hx
  have hr : v (pseudolatticeDilog h' (x + u) / pseudolatticeDilog h' x - 1) < 1 := by
    simpa only [hatval, htval] using hratio.2
  have hne : pseudolatticeDilog h' x ≠ 0 :=
    v.pos_iff.mp (by rw [hvx]; exact one_pos)
  have heq : pseudolatticeDilog h' (x + u) - pseudolatticeDilog h' x =
      (pseudolatticeDilog h' (x + u) / pseudolatticeDilog h' x - 1) *
        pseudolatticeDilog h' x := by
    field_simp
  rw [heq, map_mul, hvx, mul_one]
  exact hr
open scoped Classical in
private theorem pseudolatticeDilog_transversal_congr (v : Valuation ℂ ℝ≥0) {p : ℕ}
    [Fact p.Prime] (hvp : v (p : ℂ) < 1) {η : K} (h : B.IsPeriod η)
    {B' : PseudolatticeBasis F} (h' : B'.IsPeriod η)
    (hle : B.submodule ≤ B'.submodule)
    (hJ : ∀ y ∈ B'.submodule, (η - 1) * y ∈ B.submodule)
    {S : Finset K} (hS : IsQuotientTransversal B.submodule B'.submodule S)
    (hcard : Nat.card {g : finiteDilogGroup h'.matrix // p • g = 0} = p)
    {x u : K} (hx : (η - 1) * x ∈ B.submodule)
    (hxu : (η - 1) * (x + u) ∈ B.submodule)
    (hu : (p : K) * u ∈ B'.submodule) :
    v ((∏ t ∈ S, pseudolatticeDilog h (x + u + t)) -
      ∏ t ∈ S, pseudolatticeDilog h (x + t)) < 1 := by
  have hxJ : (η - 1) * x ∈ B'.submodule := hle hx
  have hxuJ : (η - 1) * (x + u) ∈ B'.submodule := hle hxu
  have hvdiff := pseudolatticeDilog_translation_congr v hvp h' hcard hxJ hxuJ hu
  let C : ℂ := etaMultiplier h.matrix ^ S.card / etaMultiplier h'.matrix
  have hC : v C = 1 := by
    dsimp [C]
    rw [map_div₀, map_pow,
      PseudolatticeBasis.IsPeriod.valuation_etaMultiplier v
        h.isAttractiveFixedPoint.trace_pos,
      PseudolatticeBasis.IsPeriod.valuation_etaMultiplier v
        h'.isAttractiveFixedPoint.trace_pos]
    simp
  have hd₀ := pseudolatticeDilog_distribution h hle hJ hS hx
  have hd₁ := pseudolatticeDilog_distribution h hle hJ hS hxu
  change C * pseudolatticeDilog h' x =
    ∏ t ∈ S, pseudolatticeDilog h (x + t) at hd₀
  change C * pseudolatticeDilog h' (x + u) =
    ∏ t ∈ S, pseudolatticeDilog h (x + u + t) at hd₁
  rw [← hd₁, ← hd₀, ← mul_sub, map_mul, hC, one_mul]
  exact hvdiff
theorem pseudolatticeDilog_prod_summand_congr (v : Valuation ℂ ℝ≥0) {p : ℕ} [Fact p.Prime]
    (hvp : v (p : ℂ) < 1) {η : K} (h : B.IsPeriod η) {s : ℕ} {T : K}
    (hT : η - 1 = (p : K) ^ s * T) (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule) {z : K}
    (hz : (p : K) ^ s * z ∈ B.submodule)
    (hzT : ∀ c : ℤ, T * ((p : K) ^ (s - 1) * z) - c * ((p : K) ^ (s - 1) * z) ∉ B.submodule)
    {x u : K} (hx : (η - 1) * x ∈ B.submodule) (hu : (p : K) * u ∈ B.submodule) :
    v (∏ m ∈ Finset.range (p ^ s), pseudolatticeDilog h (x + u + (m : K) * z) -
      ∏ m ∈ Finset.range (p ^ s), pseudolatticeDilog h (x + (m : K) * z)) < 1 := by
  classical
  cases s with
  | zero =>
    have hzI : z ∈ B.submodule := by simpa only [pow_zero, one_mul] using hz
    exact False.elim ((hzT 0) (by simpa only [Nat.zero_sub, pow_zero, one_mul,
      Int.cast_zero, zero_mul, sub_zero] using hTI z hzI))
  | succ t =>
    let J : Submodule ℤ K := B.submodule ⊔ Submodule.span ℤ {z}
    have hyI : (p : K) ^ t * z ∉ B.submodule := by
      intro hy
      exact hzT 0 (by simpa only [Nat.succ_sub_one, Int.cast_zero, zero_mul,
        sub_zero] using hTI _ hy)
    have horder : addOrderOf (Submodule.Quotient.mk z : K ⧸ B.submodule) =
        p ^ (t + 1) := cyclic_summand_order (Nat.zero_lt_succ t) hz hyI
    obtain ⟨B', hB', hJ'⟩ := cyclic_summand_lattice h hT hTI hz
    have hle' : B.submodule ≤ B'.submodule := by
      rw [hB']
      exact le_sup_left
    let h' : B'.IsPeriod η := h.of_le hle' hJ'
    obtain ⟨w, hw, hwne⟩ := cyclic_summand_not_scalar hT hTI hz hzT horder
    have hε : ∃ w ∈ B'.submodule, (η - 1) / p * w ∉ B'.submodule :=
      ⟨w, by simpa only [hB'] using hw, by simpa only [hB'] using hwne⟩
    have hpI : p ∣ finiteDilogOrder h.matrix :=
      cyclic_summand_prime_dvd_order h hT hTI hz hyI
    have hpJ : p ∣ finiteDilogOrder h'.matrix := by
      rw [← h.finiteDilogOrder_eq h']
      exact hpI
    have hcard := h'.card_torsion_eq_prime hpJ hε
    let S : Finset K := (Finset.range (p ^ (t + 1))).image
      (fun m : ℕ => (m : K) * z)
    have hS : IsQuotientTransversal B.submodule B'.submodule S := by
      rw [hB']
      exact cyclic_summand_transversal B.submodule
        (pow_pos (Fact.out : p.Prime).pos _) horder
    have heu : (η - 1) * u ∈ B.submodule :=
      cyclic_summand_shift_period hT hTI hu
    have hxu : (η - 1) * (x + u) ∈ B.submodule := by
      simpa only [mul_add] using B.submodule.add_mem hx heu
    have hprod := pseudolatticeDilog_transversal_congr v hvp h h' hle' hJ' hS
      hcard hx hxu (hle' hu)
    have hinj := cyclic_summand_image_inj B.submodule horder
    simpa only [S, Finset.prod_image hinj] using hprod
end SIC
end
end

section
namespace SIC
private abbrev H (p s : ℕ) := Fin 2 → ZMod (p ^ s)
private theorem nonunit_eq_p_mul {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {c : ZMod (p ^ s)} (hc : ¬IsUnit c) :
    ∃ d : ZMod (p ^ s), c = (p : ZMod (p ^ s)) * d := by
  have hpdiv : p ∣ c.val := by
    by_contra hn
    apply hc
    rw [← ZMod.natCast_zmod_val c]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out hs).mpr hn
  obtain ⟨d, hd⟩ := hpdiv
  refine ⟨d, ?_⟩
  rw [← ZMod.natCast_zmod_val c, hd]
  push_cast
  ring
private theorem coord_unit_of_nontrivial_torsion {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (c a : H p s) (ha : p • a = 0) (hχa : residueCoordinateChar (p ^ s) c a ≠ 1) :
    IsUnit (c 0) ∨ IsUnit (c 1) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨d₀, hd₀⟩ := nonunit_eq_p_mul hs h.1
  obtain ⟨d₁, hd₁⟩ := nonunit_eq_p_mul hs h.2
  have ha₀ : (p : ZMod (p ^ s)) * a 0 = 0 := by
    simpa only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] using congrFun ha 0
  have ha₁ : (p : ZMod (p ^ s)) * a 1 = 0 := by
    simpa only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] using congrFun ha 1
  have hc : c 0 * a 0 + c 1 * a 1 = 0 := by
    rw [hd₀, hd₁]
    calc
      (p : ZMod (p ^ s)) * d₀ * a 0 + (p : ZMod (p ^ s)) * d₁ * a 1 =
          d₀ * ((p : ZMod (p ^ s)) * a 0) + d₁ * ((p : ZMod (p ^ s)) * a 1) := by ring
      _ = 0 := by rw [ha₀, ha₁]; ring
  apply hχa
  change ZMod.stdAddChar (c 0 * a 0 + c 1 * a 1) = 1
  rw [hc, AddChar.map_zero_eq_one]
private def cyclicLine (p s : ℕ) (z : H p s) : Finset (H p s) :=
  (Finset.range (p ^ s)).image (fun m => m • z)
private def fstKernelGenerator {p s : ℕ} (c : H p s) : H p s :=
  ![-(c 0)⁻¹ * c 1, 1]
private theorem fstKernelGenerator_order {p s : ℕ} (c : H p s) :
    addOrderOf (fstKernelGenerator c) = p ^ s := by
  have hqz : (p ^ s) • fstKernelGenerator c = 0 := by
    funext i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    rw [ZMod.natCast_self, zero_mul]
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqz
  · have h := addOrderOf_apply_dvd_addOrderOf (x := fstKernelGenerator c) 1
    simpa [fstKernelGenerator, ZMod.addOrderOf_one] using h
private theorem fstKernelGenerator_dot_zero {p s : ℕ} (c : H p s)
    (hc : IsUnit (c 0)) :
    c 0 * (fstKernelGenerator c) 0 + c 1 * (fstKernelGenerator c) 1 = 0 := by
  have hc0 : c 0 * (c 0)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hc
  simp only [fstKernelGenerator, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  calc
    c 0 * (-(c 0)⁻¹ * c 1) + c 1 = -(c 0 * (c 0)⁻¹) * c 1 + c 1 := by ring
    _ = 0 := by rw [hc0]; ring
private theorem fst_eq_of_dot_zero {p s : ℕ} (c v : H p s)
    (hc : IsUnit (c 0)) (hzero : c 0 * v 0 + c 1 * v 1 = 0) :
    v 0 = (-(c 0)⁻¹ * c 1) * v 1 := by
  have hc0 : c 0 * (c 0)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hc
  have hca : c 0 * v 0 = -(c 1 * v 1) := eq_neg_of_add_eq_zero_left hzero
  calc
    v 0 = ((c 0)⁻¹ * c 0) * v 0 := by rw [mul_comm (c 0)⁻¹ (c 0), hc0, one_mul]
    _ = (c 0)⁻¹ * (c 0 * v 0) := by ring
    _ = (-(c 0)⁻¹ * c 1) * v 1 := by rw [hca]; ring
private theorem mem_fstKernelGenerator_iff {p s : ℕ} [Fact p.Prime]
    (c : H p s) (hc : IsUnit (c 0)) (v : H p s) :
    v ∈ cyclicLine p s (fstKernelGenerator c) ↔ residueCoordinateChar (p ^ s) c v = 1 := by
  classical
  let z := fstKernelGenerator c
  have hz := fstKernelGenerator_dot_zero c hc
  constructor
  · intro hv
    obtain ⟨m, hm, hmv⟩ := Finset.mem_image.mp hv
    have hzchar : residueCoordinateChar (p ^ s) c z = 1 := by
      change ZMod.stdAddChar (c 0 * z 0 + c 1 * z 1) = 1
      rw [hz, AddChar.map_zero_eq_one]
    rw [← hmv, (residueCoordinateChar (p ^ s) c).map_nsmul_eq_pow, hzchar, one_pow]
  · intro hv
    have hdot : c 0 * v 0 + c 1 * v 1 = 0 := by
      apply ZMod.injective_stdAddChar
      change ZMod.stdAddChar (c 0 * v 0 + c 1 * v 1) = 1 at hv
      simpa only [AddChar.map_zero_eq_one] using hv
    have hv0 := fst_eq_of_dot_zero c v hc hdot
    apply Finset.mem_image.mpr
    refine ⟨(v 1).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    funext i
    fin_cases i
    · change (v 1).val • z 0 = v 0
      calc
        (v 1).val • z 0 = (v 1) * (-(c 0)⁻¹ * c 1) := by
          simp [z, fstKernelGenerator, nsmul_eq_mul]
        _ = v 0 := by rw [mul_comm]; exact hv0.symm
    · simp [fstKernelGenerator, Pi.smul_apply, nsmul_eq_mul]
private theorem kernel_line_of_unit_fst {p s : ℕ} [Fact p.Prime]
    (c : H p s) (hc : IsUnit (c 0)) :
    ∃ z : H p s, addOrderOf z = p ^ s ∧
      ∀ v : H p s, v ∈ cyclicLine p s z ↔ residueCoordinateChar (p ^ s) c v = 1 :=
  ⟨fstKernelGenerator c, fstKernelGenerator_order c, mem_fstKernelGenerator_iff c hc⟩
private def swapCoords {p s : ℕ} : H p s ≃+ H p s where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp
private theorem residueChar_swap {p s : ℕ} [NeZero (p ^ s)]
    (c v : H p s) :
    residueCoordinateChar (p ^ s) (swapCoords c) (swapCoords v) =
      residueCoordinateChar (p ^ s) c v := by
  change ZMod.stdAddChar ((swapCoords c) 0 * (swapCoords v) 0 +
    (swapCoords c) 1 * (swapCoords v) 1) =
    ZMod.stdAddChar (c 0 * v 0 + c 1 * v 1)
  change ZMod.stdAddChar (c 1 * v 1 + c 0 * v 0) =
    ZMod.stdAddChar (c 0 * v 0 + c 1 * v 1)
  rw [add_comm]
private theorem swapCoords_swap {p s : ℕ} (v : H p s) : swapCoords (swapCoords v) = v :=
  swapCoords.left_inv v
private theorem swapCoords_nsmul {p s : ℕ} (n : ℕ) (v : H p s) :
    swapCoords (n • v) = n • swapCoords v := by
  funext i
  fin_cases i <;> simp [swapCoords, Pi.smul_apply]
private theorem mem_cyclicLine_swap {p s : ℕ} (z v : H p s) :
    v ∈ cyclicLine p s z ↔ swapCoords v ∈ cyclicLine p s (swapCoords z) := by
  classical
  constructor
  · intro hv
    obtain ⟨m, hm, hmv⟩ := Finset.mem_image.mp hv
    apply Finset.mem_image.mpr
    refine ⟨m, hm, ?_⟩
    rw [← hmv]
    exact (swapCoords_nsmul m z).symm
  · intro hv
    obtain ⟨m, hm, hmv⟩ := Finset.mem_image.mp hv
    apply Finset.mem_image.mpr
    refine ⟨m, hm, ?_⟩
    apply swapCoords.injective
    rw [swapCoords_nsmul]
    exact hmv
private theorem kernel_line_of_unit_snd {p s : ℕ} [Fact p.Prime]
    (c : H p s) (hc : IsUnit (c 1)) :
    ∃ z : H p s, addOrderOf z = p ^ s ∧
      ∀ v : H p s, v ∈ cyclicLine p s z ↔ residueCoordinateChar (p ^ s) c v = 1 := by
  have hc' : IsUnit ((swapCoords c) 0) := by simpa [swapCoords] using hc
  obtain ⟨z, hz, hker⟩ := kernel_line_of_unit_fst (swapCoords c) hc'
  refine ⟨swapCoords z, ?_, ?_⟩
  · simpa only [swapCoords.addOrderOf_eq] using hz
  · intro v
    have hswap := hker (swapCoords v)
    rw [residueChar_swap c v] at hswap
    simpa only [swapCoords_swap] using
      (mem_cyclicLine_swap (swapCoords z) v).trans
        (by simpa only [swapCoords_swap] using hswap)
private theorem exists_char_kernel_line {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (a : H p s) (ha : p • a = 0) (χ : AddChar (H p s) ℂ) (hχa : χ a ≠ 1) :
    ∃ z : H p s, addOrderOf z = p ^ s ∧
      ∀ v : H p s, v ∈ cyclicLine p s z ↔ χ v = 1 := by
  obtain ⟨c, rfl⟩ := exists_residueCoordinateChar (p ^ s) χ
  rcases coord_unit_of_nontrivial_torsion hs c a ha hχa with hc | hc
  · exact kernel_line_of_unit_fst c hc
  · exact kernel_line_of_unit_snd c hc
private theorem nsmul_eq_zero_of_char_eq_one {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] {a : G} (ha : p • a = 0)
    (χ : AddChar G ℂ) (hχa : χ a ≠ 1) {n : ℕ} (hn : χ (n • a) = 1) :
    n • a = 0 := by
  have hχpow : χ a ^ p = 1 := by
    rw [← χ.map_nsmul_eq_pow, ha, AddChar.map_zero_eq_one]
  have hporder : orderOf (χ a) = p := orderOf_eq_prime hχpow hχa
  have hpn : p ∣ n := by
    rw [← hporder, orderOf_dvd_iff_pow_eq_one]
    simpa only [χ.map_nsmul_eq_pow] using hn
  obtain ⟨m, rfl⟩ := hpn
  rw [mul_comm p m, mul_smul, ha, smul_zero]
private theorem generator_torsion_ne_zero {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {z : H p s} (hz : addOrderOf z = p ^ s) : p ^ (s - 1) • z ≠ 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  intro h
  have hdvd : p ^ (t + 1) ∣ p ^ t := by
    rw [← hz]
    simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  have hlt : p ^ t < p ^ (t + 1) :=
    pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (by omega)
  have hle : p ^ (t + 1) ≤ p ^ t := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) hdvd
  omega
private theorem char_kernel_line_good {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {a b z : H p s} (ha : p • a = 0) (hb : p • b = 0)
    (χ : AddChar (H p s) ℂ) (hχa : χ a ≠ 1) (hχb : χ b ≠ 1)
    (hz : addOrderOf z = p ^ s) (hker : ∀ v, v ∈ cyclicLine p s z ↔ χ v = 1) :
    (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) ∧
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) := by
  have htmem : p ^ (s - 1) • z ∈ cyclicLine p s z := by
    apply Finset.mem_image.mpr
    refine ⟨p ^ (s - 1), Finset.mem_range.mpr ?_, rfl⟩
    exact pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (Nat.sub_lt hs (by omega))
  have htchar := (hker _).mp htmem
  constructor
  · intro n hn
    have hna : χ (n • a) = 1 := by rw [← hn]; exact htchar
    have hn0 := nsmul_eq_zero_of_char_eq_one ha χ hχa hna
    exact generator_torsion_ne_zero hs (by rw [hz]) (hn.trans hn0)
  · intro n hn
    have hnb : χ (n • b) = 1 := by rw [← hn]; exact htchar
    have hn0 := nsmul_eq_zero_of_char_eq_one hb χ hχb hnb
    exact generator_torsion_ne_zero hs (by rw [hz]) (hn.trans hn0)
private theorem cyclicLine_injective {p s : ℕ} {z : H p s}
    (hz : addOrderOf z = p ^ s) :
    Set.InjOn (fun m : ℕ => m • z) (Finset.range (p ^ s) : Set ℕ) := by
  intro m hm n hn hmn
  have hm' : m < p ^ s := Finset.mem_range.mp hm
  have hn' : n < p ^ s := Finset.mem_range.mp hn
  have hmod := (nsmul_inj_mod.mp hmn)
  rw [hz, Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hn'] at hmod
  exact hmod
private theorem cyclicLine_card {p s : ℕ} {z : H p s}
    (hz : addOrderOf z = p ^ s) : (cyclicLine p s z).card = p ^ s := by
  classical
  rw [cyclicLine, Finset.card_image_iff.mpr (cyclicLine_injective hz)]
  simp
private theorem char_sum_cyclicLine {p s : ℕ} {z : H p s}
    (hz : addOrderOf z = p ^ s) (χ : AddChar (H p s) ℂ) :
    ∑ v ∈ cyclicLine p s z, χ v = if χ z = 1 then (p ^ s : ℂ) else 0 := by
  classical
  have hinj := cyclicLine_injective hz
  rw [cyclicLine, Finset.sum_image hinj]
  simp_rw [χ.map_nsmul_eq_pow]
  split_ifs with hχ
  · simp [hχ]
  · have hpow : χ z ^ (p ^ s) = 1 := by
      have hqz : p ^ s • z = 0 := by simpa only [hz] using addOrderOf_nsmul_eq_zero z
      calc
        χ z ^ (p ^ s) = χ (p ^ s • z) := (χ.map_nsmul_eq_pow _ _).symm
        _ = 1 := by rw [hqz, AddChar.map_zero_eq_one]
    rw [geom_sum_eq hχ (p ^ s), hpow, sub_self, zero_div]
private noncomputable def goodLines {p s : ℕ} [Fact p.Prime]
    (a b : H p s) : Finset (Finset (H p s)) := by
  classical
  exact Finset.univ.filter fun L => ∃ z : H p s,
    addOrderOf z = p ^ s ∧ L = cyclicLine p s z ∧
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) ∧
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b)
private theorem char_kernel_good {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {a b : H p s} (ha : p • a = 0) (hb : p • b = 0)
    (χ : AddChar (H p s) ℂ) (hχa : χ a ≠ 1) (hχb : χ b ≠ 1) :
    ∃ K ∈ goodLines a b, ∀ v : H p s, v ∈ K ↔ χ v = 1 := by
  obtain ⟨z, hz, hker⟩ := exists_char_kernel_line hs a ha χ hχa
  obtain ⟨hgooda, hgoodb⟩ := char_kernel_line_good hs ha hb χ hχa hχb hz hker
  refine ⟨cyclicLine p s z, ?_, hker⟩
  simp only [goodLines, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨z, hz, rfl, hgooda, hgoodb⟩
private theorem cyclicLine_eq_char_kernel {p s : ℕ} {z : H p s}
    (hz : addOrderOf z = p ^ s) (χ : AddChar (H p s) ℂ)
    {K : Finset (H p s)} (hK : ∀ v, v ∈ K ↔ χ v = 1)
    (hcard : K.card = p ^ s) (hχz : χ z = 1) : cyclicLine p s z = K := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    apply (hK _).mpr
    rw [χ.map_nsmul_eq_pow, hχz, one_pow]
  · rw [cyclicLine_card hz, hcard]
private theorem sum_goodLine_char {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {a b : H p s} (ha : p • a = 0) (hb : p • b = 0)
    (χ : AddChar (H p s) ℂ) (hχa : χ a ≠ 1) (hχb : χ b ≠ 1) :
    ∑ L ∈ goodLines a b, ∑ v ∈ L, χ v = (p ^ s : ℂ) := by
  classical
  obtain ⟨K, hKgood, hK⟩ := char_kernel_good hs ha hb χ hχa hχb
  have hKcard : K.card = p ^ s := by
    obtain ⟨z, hz, rfl, _, _⟩ : ∃ z : H p s, addOrderOf z = p ^ s ∧
        K = cyclicLine p s z ∧ (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) ∧
        (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) := by
      simpa only [goodLines, Finset.mem_filter, Finset.mem_univ, true_and] using hKgood
    exact cyclicLine_card hz
  rw [Finset.sum_eq_single_of_mem K hKgood]
  · have hsum : (∑ v ∈ K, χ v) = ∑ v ∈ K, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (hK v).mp hv
    rw [hsum]
    simp [hKcard]
  · intro L hL hLK
    obtain ⟨z, hz, rfl, _, _⟩ : ∃ z : H p s, addOrderOf z = p ^ s ∧
        L = cyclicLine p s z ∧ (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) ∧
        (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) := by
      simpa only [goodLines, Finset.mem_filter, Finset.mem_univ, true_and] using hL
    have hχz : χ z ≠ 1 := by
      intro hχz
      exact hLK (cyclicLine_eq_char_kernel hz χ hK hKcard hχz)
    rw [char_sum_cyclicLine hz χ]
    simp [hχz]
private noncomputable def lineWeight {p s : ℕ} [Fact p.Prime]
    (a b : H p s) (v : H p s) : ℕ :=
  ∑ L ∈ goodLines a b, if v ∈ L then 1 else 0
private theorem char_sum_lineWeight {p s : ℕ} [Fact p.Prime]
    (a b : H p s) (χ : AddChar (H p s) ℂ) :
    ∑ v : H p s, (lineWeight a b v : ℂ) * χ v =
      ∑ L ∈ goodLines a b, ∑ v ∈ L, χ v := by
  classical
  simp only [lineWeight, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L hL
  simp
private theorem char_sum_pointMass {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G]
    (u : G) (χ : AddChar G ℂ) :
    ∑ v : G, (if v = u then (1 : ℂ) else 0) * χ v = χ u := by
  classical
  simp
private theorem char_sum_two_pointMass {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (u v : G) (q : ℂ) (χ : AddChar G ℂ) :
    ∑ x : G, q * ((if x = u then 1 else 0) + (if x = v then 1 else 0)) * χ x =
      q * (χ u + χ v) := by
  calc
    _ = q * (∑ x : G, ((if x = u then (1 : ℂ) else 0) * χ x +
        (if x = v then (1 : ℂ) else 0) * χ x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = q * ((∑ x : G, (if x = u then (1 : ℂ) else 0) * χ x) +
        ∑ x : G, (if x = v then (1 : ℂ) else 0) * χ x) := by
      rw [Finset.sum_add_distrib]
    _ = q * (χ u + χ v) := by rw [char_sum_pointMass, char_sum_pointMass]
private theorem lineWeight_identity_complex {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {a b : H p s} (ha : p • a = 0) (hb : p • b = 0)
    (y : H p s) :
    (lineWeight a b (y - a - b) : ℂ) + (lineWeight a b y : ℂ) +
        (p ^ s : ℂ) * ((if y = a then (1 : ℂ) else 0) +
          (if y = b then (1 : ℂ) else 0)) =
      (lineWeight a b (y - a) : ℂ) + (lineWeight a b (y - b) : ℂ) +
        (p ^ s : ℂ) * ((if y = a + b then (1 : ℂ) else 0) +
          (if y = 0 then (1 : ℂ) else 0)) := by
  classical
  let w : H p s → ℂ := fun v => (lineWeight a b v : ℂ)
  let d : H p s → ℂ := fun v =>
    w (v - a - b) + w v + (p ^ s : ℂ) *
      ((if v = a then 1 else 0) + (if v = b then 1 else 0)) -
      (w (v - a) + w (v - b) + (p ^ s : ℂ) *
        ((if v = a + b then 1 else 0) + (if v = 0 then 1 else 0)))
  have hχ (χ : AddChar (H p s) ℂ) : ∑ v, d v * χ v = 0 := by
    have hshift_ab :
        (∑ v, w (v - a - b) * χ v) = χ (a + b) * ∑ v, w v * χ v := by
      simpa only [sub_add_eq_sub_sub] using charSum_translate w (a + b) χ
    have hshift_a := charSum_translate w a χ
    have hshift_b := charSum_translate w b χ
    have hpoints_ab := char_sum_two_pointMass a b (p ^ s : ℂ) χ
    have hpoints_ab0 := char_sum_two_pointMass (a + b) (0 : H p s) (p ^ s : ℂ) χ
    have hweight : (∑ v, w v * χ v) =
        ∑ L ∈ goodLines a b, ∑ v ∈ L, χ v := char_sum_lineWeight a b χ
    have htransform : (∑ v, d v * χ v) =
        (χ a - 1) * (χ b - 1) * ((∑ v, w v * χ v) - (p ^ s : ℂ)) := by
      simp only [d]
      simp_rw [sub_mul, add_mul]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hshift_ab, hshift_a, hshift_b, hpoints_ab, hpoints_ab0]
      rw [χ.map_add_eq_mul, χ.map_zero_eq_one]
      ring
    rw [htransform]
    by_cases hχa : χ a = 1
    · simp [hχa]
    by_cases hχb : χ b = 1
    · simp [hχb]
    rw [hweight, sum_goodLine_char hs ha hb χ hχa hχb, sub_self, mul_zero]
  have hd : d = 0 := by
    apply eq_zero_of_forall_charCoeff_eq_zero
    intro χ
    simpa only [charCoeff, AddChar.neg_apply] using hχ (-χ)
  have hdy := congrFun hd y
  exact sub_eq_zero.mp hdy
private theorem lineWeight_identity {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {a b : H p s} (ha : p • a = 0) (hb : p • b = 0) (y : H p s) :
    lineWeight a b (y - a - b) + lineWeight a b y +
        p ^ s * ((if y = a then 1 else 0) + (if y = b then 1 else 0)) =
      lineWeight a b (y - a) + lineWeight a b (y - b) +
        p ^ s * ((if y = a + b then 1 else 0) + (if y = 0 then 1 else 0)) := by
  exact_mod_cast lineWeight_identity_complex hs ha hb y
private theorem prod_pow_lineWeight {p s : ℕ} [Fact p.Prime]
    {k : Type*} [CommMonoid k] (a b : H p s) (g : H p s → k) (x : H p s) :
    ∏ v : H p s, g (x + v) ^ lineWeight a b v =
      ∏ L ∈ goodLines a b, ∏ v ∈ L, g (x + v) := by
  classical
  calc
    _ = ∏ v : H p s, ∏ L ∈ goodLines a b,
        g (x + v) ^ (if v ∈ L then 1 else 0) := by
      apply Finset.prod_congr rfl
      intro v hv
      exact (Finset.prod_pow_eq_pow_sum (goodLines a b)
        (fun L => if v ∈ L then 1 else 0) (g (x + v))).symm
    _ = ∏ L ∈ goodLines a b, ∏ v : H p s,
        g (x + v) ^ (if v ∈ L then 1 else 0) := Finset.prod_comm
    _ = ∏ L ∈ goodLines a b, ∏ v ∈ L, g (x + v) := by
      apply Finset.prod_congr rfl
      intro L hL
      simp
private theorem prod_cyclicLine {p s : ℕ} {z : H p s}
    (hz : addOrderOf z = p ^ s) {k : Type*} [CommMonoid k]
    (g : H p s → k) (x : H p s) :
    ∏ v ∈ cyclicLine p s z, g (x + v) =
      ∏ m ∈ Finset.range (p ^ s), g (x + m • z) := by
  classical
  rw [cyclicLine, Finset.prod_image (cyclicLine_injective hz)]
private theorem goodLine_prod_invariant {p s : ℕ} [Fact p.Prime]
    {k : Type*} [CommMonoid k] {a b : H p s} (g : H p s → k)
    (hL : ∀ z : H p s, addOrderOf z = p ^ s →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) →
        ∀ x u : H p s, p • u = 0 →
          ∏ m ∈ Finset.range (p ^ s), g (x + u + m • z) =
            ∏ m ∈ Finset.range (p ^ s), g (x + m • z))
    {L : Finset (H p s)} (hgood : L ∈ goodLines a b)
    (x u : H p s) (hu : p • u = 0) :
    (∏ v ∈ L, g (x + u + v)) = ∏ v ∈ L, g (x + v) := by
  classical
  obtain ⟨z, hz, rfl, hza, hzb⟩ : ∃ z : H p s, addOrderOf z = p ^ s ∧
      L = cyclicLine p s z ∧ (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) ∧
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) := by
    simpa only [goodLines, Finset.mem_filter, Finset.mem_univ, true_and] using hgood
  rw [prod_cyclicLine hz, prod_cyclicLine hz]
  exact hL z hz hza hzb x u hu
private theorem goodLines_prod_invariant {p s : ℕ} [Fact p.Prime]
    {k : Type*} [CommMonoid k] {a b : H p s} (g : H p s → k)
    (hL : ∀ z : H p s, addOrderOf z = p ^ s →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) →
        ∀ x u : H p s, p • u = 0 →
          ∏ m ∈ Finset.range (p ^ s), g (x + u + m • z) =
            ∏ m ∈ Finset.range (p ^ s), g (x + m • z))
    (x u : H p s) (hu : p • u = 0) :
    (∏ L ∈ goodLines a b, ∏ v ∈ L, g (x + u + v)) =
      ∏ L ∈ goodLines a b, ∏ v ∈ L, g (x + v) := by
  classical
  apply Finset.prod_congr rfl
  intro L hgood
  exact goodLine_prod_invariant g hL hgood x u hu
private theorem prod_translate_weight {G : Type*} [AddCommGroup G] [Fintype G]
    {k : Type*} [CommMonoid k] (g : G → k) (w : G → ℕ) (x u : G) :
    (∏ v : G, g (x + v) ^ w (v - u)) =
      ∏ v : G, g (x + u + v) ^ w v := by
  classical
  symm
  apply Fintype.prod_equiv (Equiv.addRight u)
  intro v
  simp [add_comm, add_left_comm]
private theorem prod_pointMass {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k : Type*} [CommMonoid k] (g : G → k) (x u : G) (q : ℕ) :
    (∏ v : G, g (x + v) ^ (if v = u then q else 0)) = g (x + u) ^ q := by
  simp
private theorem prod_two_pointMass {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k : Type*} [CommMonoid k] (g : G → k) (x u v : G) (q : ℕ) :
    (∏ y : G, g (x + y) ^ (q * ((if y = u then 1 else 0) +
      (if y = v then 1 else 0)))) = (g (x + u) * g (x + v)) ^ q := by
  simp_rw [mul_add, pow_add]
  rw [Finset.prod_mul_distrib]
  have hu : (∏ y : G, g (x + y) ^ (q * if y = u then 1 else 0)) =
      g (x + u) ^ q := by
    convert prod_pointMass g x u q using 1
    apply Finset.prod_congr rfl
    intro y hy
    split_ifs <;> simp
  have hv : (∏ y : G, g (x + y) ^ (q * if y = v then 1 else 0)) =
      g (x + v) ^ q := by
    convert prod_pointMass g x v q using 1
    apply Finset.prod_congr rfl
    intro y hy
    split_ifs <;> simp
  rw [hu, hv, mul_pow]
private theorem mixed_product_pow_eq {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {k : Type*} [Field k] {a b : H p s} (ha : p • a = 0) (hb : p • b = 0)
    (g : H p s → k) (hg : ∀ x, g x ≠ 0)
    (hL : ∀ z : H p s, addOrderOf z = p ^ s →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) →
        ∀ x u : H p s, p • u = 0 →
          ∏ m ∈ Finset.range (p ^ s), g (x + u + m • z) =
            ∏ m ∈ Finset.range (p ^ s), g (x + m • z))
    (x : H p s) :
    (g (x + a + b) * g x) ^ (p ^ s) =
      (g (x + a) * g (x + b)) ^ (p ^ s) := by
  classical
  let P : k := ∏ L ∈ goodLines a b, ∏ v ∈ L, g (x + v)
  have hP : P ≠ 0 := by
    dsimp [P]
    apply Finset.prod_ne_zero_iff.mpr
    intro L hLgood
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    exact hg (x + v)
  have hshift (u : H p s) (hu : p • u = 0) :
      (∏ v : H p s, g (x + v) ^ lineWeight a b (v - u)) = P := by
    calc
      _ = ∏ v : H p s, g (x + u + v) ^ lineWeight a b v :=
        prod_translate_weight g (lineWeight a b) x u
      _ = ∏ L ∈ goodLines a b, ∏ v ∈ L, g (x + u + v) := by
        simpa only [add_assoc] using prod_pow_lineWeight a b g (x + u)
      _ = P := goodLines_prod_invariant g hL x u hu
  have hzero : (∏ v : H p s, g (x + v) ^ lineWeight a b v) = P :=
    prod_pow_lineWeight a b g x
  have hab : p • (a + b) = 0 := by rw [smul_add, ha, hb, zero_add]
  have hshiftab :
      (∏ v : H p s, g (x + v) ^ lineWeight a b (v - a - b)) = P := by
    simpa only [sub_add_eq_sub_sub] using hshift (a + b) hab
  have hcoeff :
      (∏ v : H p s, g (x + v) ^
        (lineWeight a b (v - a - b) + lineWeight a b v +
          p ^ s * ((if v = a then 1 else 0) + (if v = b then 1 else 0)))) =
      (∏ v : H p s, g (x + v) ^
        (lineWeight a b (v - a) + lineWeight a b (v - b) +
          p ^ s * ((if v = a + b then 1 else 0) + (if v = 0 then 1 else 0)))) := by
    apply Finset.prod_congr rfl
    intro v hv
    rw [lineWeight_identity hs ha hb v]
  simp only [pow_add, Finset.prod_mul_distrib] at hcoeff
  rw [hshiftab, hzero, hshift a ha, hshift b hb,
    prod_two_pointMass g x a b (p ^ s),
    prod_two_pointMass g x (a + b) 0 (p ^ s)] at hcoeff
  have hpow : (g (x + a) * g (x + b)) ^ (p ^ s) =
      (g (x + a + b) * g x) ^ (p ^ s) := by
    apply mul_left_cancel₀ (mul_ne_zero hP hP)
    simpa only [mul_assoc, P, add_assoc, add_zero] using hcoeff
  exact hpow.symm
theorem mul_eq_mul_of_prod_summand_invariant {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {k : Type*} [Field k] [CharP k p] {a b : Fin 2 → ZMod (p ^ s)} (ha : p • a = 0)
    (hb : p • b = 0) (g : (Fin 2 → ZMod (p ^ s)) → k) (hg : ∀ x, g x ≠ 0)
    (hL : ∀ z : Fin 2 → ZMod (p ^ s), addOrderOf z = p ^ s →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) → (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) →
        ∀ x u : Fin 2 → ZMod (p ^ s), p • u = 0 →
          ∏ m ∈ Finset.range (p ^ s), g (x + u + m • z) =
            ∏ m ∈ Finset.range (p ^ s), g (x + m • z))
    (x : Fin 2 → ZMod (p ^ s)) : g (x + a + b) * g x = g (x + a) * g (x + b) := by
  have hpow := mixed_product_pow_eq hs ha hb g hg hL x
  have hzero : (g (x + a + b) * g x - g (x + a) * g (x + b)) ^ p ^ s = 0 := by
    rw [sub_pow_char_pow, hpow, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)
end SIC
end

section
open scoped NNReal
namespace SIC
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {L : Type*} [Field L]
namespace FiniteQuantumDilog
variable {M : MetricGroup G L} (E : FiniteQuantumDilog M) (v : Valuation L ℝ≥0)
omit [Fintype G] [DecidableEq G] in
private theorem separated_of_mixed {k : Type*} [Field k] (f : G → k)
    (hf : ∀ x, f x ≠ 0) {a b : G}
    (hm : ∀ x, f (x + a + b) * f x = f (x + a) * f (x + b))
    (c : G) (i j : ℕ) :
    f (c + i • a + j • b) * f c = f (c + i • a) * f (c + j • b) := by
  have hi (i : ℕ) (x : G) :
      f (x + i • a + b) * f x = f (x + i • a) * f (x + b) := by
    induction i with
    | zero => simpa only [zero_smul, add_zero] using (mul_comm (f (x + b)) (f x))
    | succ i ih =>
      have h := hm (x + i • a)
      have h' := ih
      have heq :
          f (x + (i + 1) • a + b) * f (x + i • a) =
            f (x + (i + 1) • a) * f (x + i • a + b) := by
        convert h using 1 <;> congr 1 <;> simp only [succ_nsmul] <;> abel_nf
      apply (mul_left_cancel₀ (hf (x + i • a)))
      calc
        f (x + i • a) * (f (x + (i + 1) • a + b) * f x) =
            f (x + (i + 1) • a + b) * f (x + i • a) * f x := by ring
        _ = f (x + (i + 1) • a) * (f (x + i • a + b) * f x) := by rw [heq]; ring
        _ = f (x + i • a) *
            (f (x + (i + 1) • a) * f (x + b)) := by rw [h']; ring
  induction j with
  | zero =>
      simp only [zero_smul, add_zero]
  | succ j ih =>
    have h := hi i (c + j • b)
    have heq :
        f (c + i • a + (j + 1) • b) * f (c + j • b) =
          f (c + i • a + j • b) * f (c + (j + 1) • b) := by
      simpa only [succ_nsmul, add_assoc, add_comm, add_left_comm] using h
    apply (mul_left_cancel₀ (hf (c + j • b)))
    calc
      f (c + j • b) * (f (c + i • a + (j + 1) • b) * f c) =
          f (c + i • a + (j + 1) • b) * f (c + j • b) * f c := by ring
      _ = f (c + i • a + j • b) * f c * f (c + (j + 1) • b) := by rw [heq]; ring
      _ = f (c + j • b) * (f (c + i • a) * f (c + (j + 1) • b)) := by
        rw [ih]; ring
omit [Fintype G] [DecidableEq G] in
private theorem separated_div {k : Type*} [Field k] (f d : G → k)
    {a b : G} (c : G) (hfsep : ∀ i j : ℕ,
      f (c + i • a + j • b) * f c = f (c + i • a) * f (c + j • b))
    (hdsep : ∀ i j : ℕ,
      d (c + i • a + j • b) * d c = d (c + i • a) * d (c + j • b))
    (i j : ℕ) :
    (f (c + i • a + j • b) / d (c + i • a + j • b)) * (f c / d c) =
      (f (c + i • a) / d (c + i • a)) * (f (c + j • b) / d (c + j • b)) := by
  rw [div_mul_div_comm, div_mul_div_comm, hfsep i j, hdsep i j]
private def SummandProductsInvariant (p s : ℕ) (a b : G) : Prop :=
  ∀ z : G, addOrderOf z = p ^ s → (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) →
    (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) → ∀ x u : G, p • u = 0 →
      v (∏ m ∈ Finset.range (p ^ s), E (x + u + m • z) -
        ∏ m ∈ Finset.range (p ^ s), E (x + m • z)) < 1
omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem residue_prod (n : ℕ) (F : ℕ → L) (hF : ∀ m, v (F m) ≤ 1)
    (hP : v (∏ m ∈ Finset.range n, F m) ≤ 1) :
    (IsLocalRing.residue v.valuationSubring)
        (⟨∏ m ∈ Finset.range n, F m, hP⟩ : v.valuationSubring) =
      ∏ m ∈ Finset.range n,
        (IsLocalRing.residue v.valuationSubring)
          (⟨F m, hF m⟩ : v.valuationSubring) := by
  rw [← map_prod]
  congr 1
  apply Subtype.ext
  simp
private theorem residue_summand_products {p : ℕ} [Fact p.Prime]
    (hunit : ∀ x, v (E x) = 1) {s : ℕ}
    (e : (Fin 2 → ZMod (p ^ s)) →+ G) (he : Function.Injective e)
    {a b : G} (aa bb : Fin 2 → ZMod (p ^ s))
    (haa : e aa = a) (hbb : e bb = b)
    (hL : E.SummandProductsInvariant v p s a b) :
    let R := v.valuationSubring
    let g : G → IsLocalRing.ResidueField R :=
      fun x => (IsLocalRing.residue R) (⟨E x, (hunit x).le⟩ : R)
    ∀ (c : G) (z : Fin 2 → ZMod (p ^ s)), addOrderOf z = p ^ s →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • aa) →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • bb) →
      ∀ (x u : Fin 2 → ZMod (p ^ s)), p • u = 0 →
        ∏ m ∈ Finset.range (p ^ s), g (c + e (x + u + m • z)) =
          ∏ m ∈ Finset.range (p ^ s), g (c + e (x + m • z)) := by
  classical
  intro R g c z hz hza hzb x u hu
  have hprodVal (c : G) (x u z : Fin 2 → ZMod (p ^ s)) :
      v (∏ m ∈ Finset.range (p ^ s), E (c + e (x + u + m • z))) ≤ 1 := by
    rw [map_prod]
    simp [hunit]
  have hzG : addOrderOf (e z) = p ^ s := (addOrderOf_injective e he z).trans hz
  have hzaG (n : ℕ) : p ^ (s - 1) • e z ≠ n • a := by
    intro h
    exact hza n (he (by simpa only [map_nsmul, haa] using h))
  have hzbG (n : ℕ) : p ^ (s - 1) • e z ≠ n • b := by
    intro h
    exact hzb n (he (by simpa only [map_nsmul, hbb] using h))
  have huG : p • e u = 0 := by rw [← map_nsmul, hu, map_zero]
  have hval := hL (e z) hzG hzaG hzbG (c + e x) (e u) huG
  have hval' : v ((∏ m ∈ Finset.range (p ^ s), E (c + e (x + u + m • z))) -
      ∏ m ∈ Finset.range (p ^ s), E (c + e (x + m • z))) < 1 := by
    simpa only [map_add, map_nsmul, add_assoc, add_comm, add_left_comm] using hval
  have hright : v (∏ m ∈ Finset.range (p ^ s), E (c + e (x + m • z))) ≤ 1 := by
    simpa only [add_zero] using hprodVal c x 0 z
  have hred := (valuation_residue_eq_iff v (hprodVal c x u z)
    hright).mpr hval'
  calc
    (∏ m ∈ Finset.range (p ^ s), g (c + e (x + u + m • z))) =
        (IsLocalRing.residue R)
          (⟨∏ m ∈ Finset.range (p ^ s), E (c + e (x + u + m • z)),
            hprodVal c x u z⟩ : R) := by
      simpa only [g] using (residue_prod v (p ^ s) (fun m => E (c + e (x + u + m • z)))
        (fun m => (hunit _).le) (hprodVal c x u z)).symm
    _ = (IsLocalRing.residue R)
          (⟨∏ m ∈ Finset.range (p ^ s), E (c + e (x + m • z)), hright⟩ : R) := hred
    _ = ∏ m ∈ Finset.range (p ^ s), g (c + e (x + m • z)) := by
      simpa only [g] using residue_prod v (p ^ s) (fun m => E (c + e (x + m • z)))
        (fun m => (hunit _).le) hright
private theorem separation_on_coset {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (hunit : ∀ x, v (E x) = 1) {s : ℕ} (hs : 1 ≤ s)
    (e : (Fin 2 → ZMod (p ^ s)) →+ G) (he : Function.Injective e)
    (hH : ∀ (x : G) (n : ℕ), p ^ n • x = 0 → x ∈ Set.range e)
    {a b : G} (ha : p • a = 0) (hb : p • b = 0)
    (hL : E.SummandProductsInvariant v p s a b)
    (c : G) (i j : ℕ) :
    v (E (c + i • a + j • b) * E c - E (c + i • a) * E (c + j • b)) < 1 := by
  classical
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  let g : G → k := fun x => (IsLocalRing.residue R) (⟨E x, (hunit x).le⟩ : R)
  have : CharP k p := valuation_residue_charP v hvp
  have hg (x : G) : g x ≠ 0 := by
    intro hx
    have h := (valuation_residue_eq_zero_iff v (hunit x).le).mp hx
    exact (lt_irrefl (1 : ℝ≥0)) ((hunit x).symm ▸ h)
  obtain ⟨aa, haa⟩ := hH a 1 (by simpa using ha)
  obtain ⟨bb, hbb⟩ := hH b 1 (by simpa using hb)
  have haa0 : p • aa = 0 := he (by simpa only [map_nsmul, haa, map_zero] using ha)
  have hbb0 : p • bb = 0 := he (by simpa only [map_nsmul, hbb, map_zero] using hb)
  have hlines := E.residue_summand_products v hunit e he aa bb haa hbb hL
  have hmixed (c : G) : g (c + a + b) * g c = g (c + a) * g (c + b) := by
    let f : (Fin 2 → ZMod (p ^ s)) → k := fun x => g (c + e x)
    have hf (x : Fin 2 → ZMod (p ^ s)) : f x ≠ 0 := hg _
    have h := mul_eq_mul_of_prod_summand_invariant hs haa0 hbb0 f hf
      (fun z hz hza hzb x u hu => hlines c z hz hza hzb x u hu) 0
    simpa only [f, map_add, map_zero, zero_add, add_zero, haa, hbb, add_assoc] using h
  have hsep (c : G) (i j : ℕ) :
      g (c + i • a + j • b) * g c = g (c + i • a) * g (c + j • b) :=
    separated_of_mixed g hg hmixed c i j
  have hvalMul (x y : G) : v (E x * E y) ≤ 1 := by
    rw [map_mul, hunit x, hunit y]
    norm_num
  have hredMul (x y : G) :
      (IsLocalRing.residue R) (⟨E x * E y, hvalMul x y⟩ : R) = g x * g y := by
    calc
      _ = (IsLocalRing.residue R) ((⟨E x, (hunit x).le⟩ : R) *
          (⟨E y, (hunit y).le⟩ : R)) := rfl
      _ = _ := by rw [map_mul]
  have hsepVal (c : G) (i j : ℕ) :
      v (E (c + i • a + j • b) * E c - E (c + i • a) * E (c + j • b)) < 1 := by
    apply (valuation_residue_eq_iff v (hvalMul _ _) (hvalMul _ _)).mp
    rw [hredMul, hredMul]
    exact hsep c i j
  exact hsepVal c i j
private theorem constant_on_each_coset {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (hunit : ∀ x, v (E x) = 1) {s : ℕ} (hs : 1 ≤ s)
    (e : (Fin 2 → ZMod (p ^ s)) →+ G) (he : Function.Injective e)
    (hH : ∀ (x : G) (n : ℕ), p ^ n • x = 0 → x ∈ Set.range e)
    {a b : G} (ha : p • a = 0) (hb : p • b = 0)
    (hab : ∀ i j : ZMod p, i.val • a + j.val • b = 0 → i = 0 ∧ j = 0)
    (hsepVal : ∀ (c : G) (i j : ℕ),
      v (E (c + i • a + j • b) * E c - E (c + i • a) * E (c + j • b)) < 1) :
    let R := v.valuationSubring
    let g : G → IsLocalRing.ResidueField R :=
      fun x => (IsLocalRing.residue R) (⟨E x, (hunit x).le⟩ : R)
    ∀ c : G, (∀ i : ℕ, g (c + i • a) = g c) ∨
      ∀ j : ℕ, g (c + j • b) = g c := by
  classical
  let R := v.valuationSubring
  let g : G → IsLocalRing.ResidueField R :=
    fun x => (IsLocalRing.residue R) (⟨E x, (hunit x).le⟩ : R)
  have hgeq (x y : G) : g x = g y ↔ v (E x - E y) < 1 :=
    valuation_residue_eq_iff v (hunit x).le (hunit y).le
  have hfiE : M.IsFourierIntegral v E := E.isFourierIntegral v hvp (fun x => (hunit x).le)
  have hfiInv : M.IsFourierIntegral v (fun x => (E x)⁻¹) :=
    E.isFourierIntegral_inv v hvp hunit
  change ∀ c : G, (∀ i : ℕ, g (c + i • a) = g c) ∨
    ∀ j : ℕ, g (c + j • b) = g c
  intro c
  rcases hfiE.forall_or_forall_of_separated hvp hs e he hH hunit hfiInv ha hb hab c
    (hsepVal c) with hca | hcb
  · exact Or.inl (fun i => (hgeq _ _).mpr (hca i))
  · exact Or.inr (fun j => (hgeq _ _).mpr (hcb j))
private theorem residue_translation_ratio (hunit : ∀ x, v (E x) = 1) (h t : G)
    (hQunit : v (E (h + t) / E t) = 1) :
    (IsLocalRing.residue v.valuationSubring)
      (⟨E (h + t) / E t, hQunit.le⟩ : v.valuationSubring) =
      (IsLocalRing.residue v.valuationSubring)
        (⟨E (h + t), (hunit (h + t)).le⟩ : v.valuationSubring) /
        (IsLocalRing.residue v.valuationSubring)
          (⟨E t, (hunit t).le⟩ : v.valuationSubring) := by
  let R := v.valuationSubring
  have hQinv : v (E t)⁻¹ ≤ 1 := by
    rw [map_inv₀, hunit]
    norm_num
  have heq : (⟨E (h + t) / E t, hQunit.le⟩ : R) =
      (⟨E (h + t), (hunit (h + t)).le⟩ : R) *
        (⟨(E t)⁻¹, hQinv⟩ : R) := by
    apply Subtype.ext
    simp [div_eq_mul_inv]
  rw [heq, map_mul, valuation_residue_inv_eq v (hunit t).le hQinv (E.ne_zero t)]
  rfl
private theorem translation_ratio_separated (hunit : ∀ x, v (E x) = 1)
    {a b : G} (c₁ c₂ : G)
    (hsep : let R := v.valuationSubring
      let g : G → IsLocalRing.ResidueField R :=
        fun x => (IsLocalRing.residue R) (⟨E x, (hunit x).le⟩ : R)
      ∀ (c : G) (i j : ℕ),
        g (c + i • a + j • b) * g c = g (c + i • a) * g (c + j • b))
    (i j : ℕ) :
    let h := c₂ - c₁
    let Q : G → L := fun t => E (h + t) / E t
    v (Q (c₁ + i • a + j • b) * Q c₁ -
      Q (c₁ + i • a) * Q (c₁ + j • b)) < 1 := by
  classical
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  let g : G → k := fun x => (IsLocalRing.residue R) (⟨E x, (hunit x).le⟩ : R)
  change ∀ (c : G) (i j : ℕ),
    g (c + i • a + j • b) * g c = g (c + i • a) * g (c + j • b) at hsep
  let h : G := c₂ - c₁
  let Q : G → L := fun t => E (h + t) / E t
  let q : G → k := fun t => g (h + t) / g t
  have hQunit (t : G) : v (Q t) = 1 := by
    change v (E (h + t) / E t) = 1
    rw [map_div₀, hunit, hunit]
    norm_num
  have hQred (t : G) :
      (IsLocalRing.residue R) (⟨Q t, (hQunit t).le⟩ : R) = q t := by
    simpa only [Q, q, g] using E.residue_translation_ratio v hunit h t (hQunit t)
  have hshiftSep (i j : ℕ) :
      g (h + (c₁ + i • a + j • b)) * g (h + c₁) =
        g (h + (c₁ + i • a)) * g (h + (c₁ + j • b)) := by
    convert hsep c₂ i j using 1 <;> congr 1 <;> dsimp [h] <;> abel_nf
  have hQsep (i j : ℕ) :
      q (c₁ + i • a + j • b) * q c₁ =
        q (c₁ + i • a) * q (c₁ + j • b) := by
    simpa only [q] using separated_div (fun t => g (h + t)) g c₁
      hshiftSep (hsep c₁) i j
  have hQvalMul (x y : G) : v (Q x * Q y) ≤ 1 := by
    rw [map_mul, hQunit x, hQunit y]
    norm_num
  have hQredMul (x y : G) :
      (IsLocalRing.residue R) (⟨Q x * Q y, hQvalMul x y⟩ : R) = q x * q y := by
    calc
      _ = (IsLocalRing.residue R) ((⟨Q x, (hQunit x).le⟩ : R) *
          (⟨Q y, (hQunit y).le⟩ : R)) := rfl
      _ = _ := by rw [map_mul, hQred, hQred]
  apply (valuation_residue_eq_iff v (hQvalMul _ _) (hQvalMul _ _)).mp
  rw [hQredMul, hQredMul]
  exact hQsep i j
omit [Fintype G] [DecidableEq G] in
private theorem opposite_cosets_impossible {k : Type*} [Field k] (g : G → k)
    (hg : ∀ x, g x ≠ 0) {a b c₁ c₂ : G}
    (hconstA : g (c₁ + a) = g c₁) (hconstB : g (c₂ + b) = g c₂)
    (hbadA : g (c₂ + a) ≠ g c₂) (hbadB : g (c₁ + b) ≠ g c₁)
    (hcomp : g (c₂ + a) / g (c₁ + a) = g c₂ / g c₁ ∨
      g (c₂ + b) / g (c₁ + b) = g c₂ / g c₁) : False := by
  rcases hcomp with hqa | hqb
  · rw [hconstA] at hqa
    exact hbadA ((div_left_inj₀ (hg c₁)).mp hqa)
  · rw [hconstB] at hqb
    apply hbadB
    have hinv : (g (c₁ + b))⁻¹ = (g c₁)⁻¹ :=
      mul_left_cancel₀ (hg c₂) (by simpa only [div_eq_mul_inv] using hqb)
    exact inv_injective hinv
private theorem compare_cosets_via_ratio {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (hunit : ∀ x, v (E x) = 1) {s : ℕ} (hs : 1 ≤ s)
    (e : (Fin 2 → ZMod (p ^ s)) →+ G) (he : Function.Injective e)
    (hH : ∀ (x : G) (n : ℕ), p ^ n • x = 0 → x ∈ Set.range e)
    {a b : G} (ha : p • a = 0) (hb : p • b = 0)
    (hab : ∀ i j : ZMod p, i.val • a + j.val • b = 0 → i = 0 ∧ j = 0)
    (g : G → IsLocalRing.ResidueField v.valuationSubring)
    (hgdef : g = fun x => (IsLocalRing.residue v.valuationSubring)
      (⟨E x, (hunit x).le⟩ : v.valuationSubring))
    (hg : ∀ x, g x ≠ 0)
    (hsep : ∀ (c : G) (i j : ℕ),
      g (c + i • a + j • b) * g c = g (c + i • a) * g (c + j • b))
    (c₁ c₂ : G) (hconstA : g (c₁ + a) = g c₁)
    (hconstB : g (c₂ + b) = g c₂)
    (hbadA : g (c₂ + a) ≠ g c₂) (hbadB : g (c₁ + b) ≠ g c₁) : False := by
  classical
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  let h : G := c₂ - c₁
  have hshift (t : G) : h + (c₁ + t) = c₂ + t := by dsimp [h]; abel_nf
  have hbase : h + c₁ = c₂ := by dsimp [h]; abel_nf
  have hh : h ≠ 0 := by
    intro hzero
    have hc : c₂ = c₁ := sub_eq_zero.mp hzero
    apply hbadA
    rw [hc]
    exact hconstA
  let Q : G → L := fun t => E (h + t) / E t
  let q : G → k := fun t => g (h + t) / g t
  have hQunit (t : G) : v (Q t) = 1 := by
    change v (E (h + t) / E t) = 1
    rw [map_div₀, hunit, hunit]
    norm_num
  have hQred (t : G) :
      (IsLocalRing.residue R) (⟨Q t, (hQunit t).le⟩ : R) = q t := by
    simpa only [Q, q, hgdef] using E.residue_translation_ratio v hunit h t (hQunit t)
  have hQeq (x y : G) : q x = q y ↔ v (Q x - Q y) < 1 := by
    rw [← hQred, ← hQred]
    exact valuation_residue_eq_iff v (hQunit x).le (hQunit y).le
  have hQsepVal (i j : ℕ) := E.translation_ratio_separated v hunit c₁ c₂ (by
      simpa only [hgdef] using hsep) i j
  obtain ⟨hfiQ, hfiInvQ⟩ := E.translationRatio_fourierIntegral v hh hQunit
  have hcomp : g (c₂ + a) / g (c₁ + a) = g c₂ / g c₁ ∨
      g (c₂ + b) / g (c₁ + b) = g c₂ / g c₁ := by
    rcases hfiQ.forall_or_forall_of_separated hvp hs e he hH hQunit hfiInvQ
      ha hb hab c₁ hQsepVal with hQa | hQb
    · left
      have hqa : q (c₁ + a) = q c₁ := (hQeq _ _).mpr (by simpa only [one_nsmul] using hQa 1)
      change g (h + (c₁ + a)) / g (c₁ + a) = g (h + c₁) / g c₁ at hqa
      simpa only [hshift a, hbase] using hqa
    · right
      have hqb : q (c₁ + b) = q c₁ := (hQeq _ _).mpr (by simpa only [one_nsmul] using hQb 1)
      change g (h + (c₁ + b)) / g (c₁ + b) = g (h + c₁) / g c₁ at hqb
      simpa only [hshift b, hbase] using hqb
  exact opposite_cosets_impossible g hg hconstA hconstB hbadA hbadB hcomp
private theorem same_line_on_all_cosets {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (hunit : ∀ x, v (E x) = 1) {s : ℕ} (hs : 1 ≤ s)
    (e : (Fin 2 → ZMod (p ^ s)) →+ G) (he : Function.Injective e)
    (hH : ∀ (x : G) (n : ℕ), p ^ n • x = 0 → x ∈ Set.range e)
    {a b : G} (ha : p • a = 0) (hb : p • b = 0)
    (hab : ∀ i j : ZMod p, i.val • a + j.val • b = 0 → i = 0 ∧ j = 0)
    (g : G → IsLocalRing.ResidueField v.valuationSubring)
    (hgdef : g = fun x => (IsLocalRing.residue v.valuationSubring)
      (⟨E x, (hunit x).le⟩ : v.valuationSubring))
    (hg : ∀ x, g x ≠ 0)
    (hgeq : ∀ x y : G, g x = g y ↔ v (E x - E y) < 1)
    (hsep : ∀ (c : G) (i j : ℕ),
      g (c + i • a + j • b) * g c = g (c + i • a) * g (c + j • b))
    (hlocal : ∀ c : G,
      (∀ i : ℕ, g (c + i • a) = g c) ∨ ∀ j : ℕ, g (c + j • b) = g c) :
    (∀ x, v (E (x + a) - E x) < 1) ∨ ∀ x, v (E (x + b) - E x) < 1 := by
  classical
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  by_contra hn
  obtain ⟨hna, hnb⟩ := not_or.mp hn
  obtain ⟨c₂, hc₂⟩ := not_forall.mp hna
  obtain ⟨c₁, hc₁⟩ := not_forall.mp hnb
  have hbadA : g (c₂ + a) ≠ g c₂ := fun h => hc₂ ((hgeq _ _).mp h)
  have hbadB : g (c₁ + b) ≠ g c₁ := fun h => hc₁ ((hgeq _ _).mp h)
  have hconstA : ∀ i : ℕ, g (c₁ + i • a) = g c₁ := by
    rcases hlocal c₁ with hA | hB
    · exact hA
    · exact (hbadB (by simpa only [one_nsmul] using hB 1)).elim
  have hconstB : ∀ j : ℕ, g (c₂ + j • b) = g c₂ := by
    rcases hlocal c₂ with hA | hB
    · exact (hbadA (by simpa only [one_nsmul] using hA 1)).elim
    · exact hB
  exact E.compare_cosets_via_ratio v hvp hunit hs e he hH ha hb hab g hgdef hg hsep
    c₁ c₂ (by simpa only [one_nsmul] using hconstA 1)
    (by simpa only [one_nsmul] using hconstB 1) hbadA hbadB
theorem translation_invariant_of_summands {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (hunit : ∀ x, v (E x) = 1) {s : ℕ} (hs : 1 ≤ s) (e : (Fin 2 → ZMod (p ^ s)) →+ G)
    (he : Function.Injective e) (hH : ∀ (x : G) (n : ℕ), p ^ n • x = 0 → x ∈ Set.range e)
    {a b : G} (ha : p • a = 0) (hb : p • b = 0)
    (hab : ∀ i j : ZMod p, i.val • a + j.val • b = 0 → i = 0 ∧ j = 0)
    (hL : ∀ z : G, addOrderOf z = p ^ s → (∀ n : ℕ, p ^ (s - 1) • z ≠ n • a) →
      (∀ n : ℕ, p ^ (s - 1) • z ≠ n • b) → ∀ x u : G, p • u = 0 →
        v (∏ m ∈ Finset.range (p ^ s), E (x + u + m • z) -
          ∏ m ∈ Finset.range (p ^ s), E (x + m • z)) < 1) :
    (∀ x, v (E (x + a) - E x) < 1) ∨ ∀ x, v (E (x + b) - E x) < 1 := by
  classical
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  let g : G → k := fun x => (IsLocalRing.residue R) (⟨E x, (hunit x).le⟩ : R)
  have : CharP k p := valuation_residue_charP v hvp
  have hg (x : G) : g x ≠ 0 := by
    intro hx
    have h := (valuation_residue_eq_zero_iff v (hunit x).le).mp hx
    exact (lt_irrefl (1 : ℝ≥0)) ((hunit x).symm ▸ h)
  have hgeq (x y : G) : g x = g y ↔ v (E x - E y) < 1 :=
    valuation_residue_eq_iff v (hunit x).le (hunit y).le
  have hsepVal (c : G) (i j : ℕ) :=
    E.separation_on_coset v hvp hunit hs e he hH ha hb hL c i j
  have hvalMul (x y : G) : v (E x * E y) ≤ 1 := by
    rw [map_mul, hunit x, hunit y]
    norm_num
  have hredMul (x y : G) :
      (IsLocalRing.residue R) (⟨E x * E y, hvalMul x y⟩ : R) = g x * g y := by
    calc
      _ = (IsLocalRing.residue R) ((⟨E x, (hunit x).le⟩ : R) *
          (⟨E y, (hunit y).le⟩ : R)) := rfl
      _ = _ := by rw [map_mul]
  have hsep (c : G) (i j : ℕ) :
      g (c + i • a + j • b) * g c = g (c + i • a) * g (c + j • b) := by
    have h := (valuation_residue_eq_iff v (hvalMul _ _) (hvalMul _ _)).mpr
      (hsepVal c i j)
    rwa [hredMul, hredMul] at h
  have hlocal := E.constant_on_each_coset v hvp hunit hs e he hH ha hb hab hsepVal
  exact E.same_line_on_all_cosets v hvp hunit hs e he hH ha hb hab g rfl hg hgeq
    hsep hlocal
end FiniteQuantumDilog
end SIC
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NNReal
namespace SIC
variable {L : Type*} [Field L] [NumberField L]
theorem exists_valuation_complex_isEquiv (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : Valuation ℂ ℝ≥0, (v.comap ι).IsEquiv (w.valuation L) := by
  let alg : Algebra L ℂ := ι.toAlgebra
  let e : ℝ≥0 := 2
  have he : 1 < e := by norm_num [e]
  let f := WithZeroMulInt.toNNReal (ne_of_gt (lt_trans zero_lt_one he))
  have hf : StrictMono f := WithZeroMulInt.toNNReal_strictMono he
  let fo : WithZero (Multiplicative ℤ) →*₀o ℝ≥0 :=
    { f with monotone' := hf.monotone }
  let u := (w.valuation L).map fo
  obtain ⟨v, hv⟩ := @exists_valuation_comap_eq L ℂ _ _ alg u
  refine ⟨v, ?_⟩
  change v.comap ι = u at hv
  rw [hv]
  exact Valuation.isEquiv_map_self_of_strictMono fo hf.injective
theorem exists_valuation_complex_lt_one_iff (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : Valuation ℂ ℝ≥0, ∀ a : 𝓞 L, v (ι a) ≤ 1 ∧ (v (ι a) < 1 ↔ a ∈ w.asIdeal) := by
  obtain ⟨v, hv⟩ := exists_valuation_complex_isEquiv ι w
  refine ⟨v, fun a => ⟨?_, ?_⟩⟩
  · exact hv.le_one_iff_le_one.mpr (w.valuation_le_one a)
  · exact hv.lt_one_iff_lt_one.trans (w.valuation_lt_one_iff_mem a)
theorem isIntegral_of_forall_valuation_le_one (ι : L →+* ℂ) {z : L}
    (hz : ∀ v : Valuation ℂ ℝ≥0, ∀ p : ℕ, p.Prime → v (p : ℂ) < 1 → v (ι z) ≤ 1) :
    IsIntegral ℤ z := by
  have hval : ∀ w : HeightOneSpectrum (𝓞 L), (w.valuation L) z ≤ 1 := by
    intro w
    have : w.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot w.asIdeal w.ne_bot
    obtain ⟨p, _, _, hpw, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
    obtain ⟨v, hv⟩ := exists_valuation_complex_isEquiv ι w
    have hwp : (w.valuation L) (p : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (p : 𝓞 L)).mpr hpw
    have hvp : v (p : ℂ) < 1 := by
      have := hv.lt_one_iff_lt_one.mpr hwp
      simpa using this
    exact hv.le_one_iff_le_one.mp (hz v p hp hvp)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L z hval
  rw [← ha]
  exact NumberField.RingOfIntegers.isIntegral_coe a
end SIC
end
end
