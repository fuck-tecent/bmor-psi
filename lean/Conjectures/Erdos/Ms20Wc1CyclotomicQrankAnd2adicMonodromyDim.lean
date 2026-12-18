import Conjectures.Erdos.Ms20Wc1ChowlaMilnorSameParityCotangentQRank
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLConditionalValueSeries

/-
SPDX-License-Identifier: Apache-2.0
OurGoldbachProofs Manuscript 20 (Dec 2026), Sinnott and Dirichlet.
Cyclotomic generator: Conjectures.Erdos.Ms20Wc1ChowlaMilnorSameParityCotangentQRank.
Prime valuations adapted from Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs,
OpenAI/math, Shared/PrimeLogs.lean. Ordered series from UyNewNas,
Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLConditionalValueSeries.
-/

noncomputable section
namespace WcOne
open NumberField Finset Module Polynomial Filter
open scoped NumberField Topology

variable {Q : ℕ} [NeZero Q]

def row (index : ZMod Q) (unit : (ZMod Q)ˣ) : ℝ :=
  Real.log ‖1 - ZMod.stdAddChar (index * unit.val)‖

def space (Q : ℕ) [NeZero Q] := Submodule.span ℚ (Set.range (row (Q := Q)))

instance finiteSpace : Module.Finite ℚ (space Q) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))

lemma row_mem (index : ZMod Q) : row index ∈ space Q :=
  Submodule.subset_span (Set.mem_range_self index)

lemma char_pow (index : ZMod Q) (num : ℕ) :
    ZMod.stdAddChar ((num : ZMod Q) * index) = ZMod.stdAddChar index ^ num := by
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

lemma char_prim (unit : (ZMod Q)ˣ) : IsPrimitiveRoot (ZMod.stdAddChar unit.val) Q := by
  have hbase : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod Q)) Q := by
    rw [← Nat.cast_one (R := ZMod Q), ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
      Nat.cast_one, mul_one]
    change IsPrimitiveRoot (Es2Aux.zt Q) Q
    exact Complex.isPrimitiveRoot_exp Q (NeZero.ne _)
  simpa only [← char_pow, ZMod.natCast_zmod_val, mul_one] using
    hbase.pow_of_coprime unit.val.val (ZMod.val_coe_unit_coprime unit)

lemma assoc_eval {Ring : Type*} [CommRing Ring] [IsDomain Ring] {root : Ring}
    {order : ℕ} [NeZero order] (prim : IsPrimitiveRoot root order) :
    Associated (eval 1 (cyclotomic order Ring)) ((1 - root) ^ order.totient) := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots prim, eval_prod, ← prim.card_primitiveRoots,
    ← Finset.prod_const]
  apply Associated.prod
  intro value hval
  obtain ⟨num, -, hcop, rfl⟩ := prim.isPrimitiveRoot_iff.mp
    (isPrimitiveRoot_of_mem_primitiveRoots hval)
  rw [eval_sub, eval_X, eval_C, ← neg_sub (root ^ num), ← neg_sub root,
    Associated.neg_left_iff, Associated.neg_right_iff]
  exact (prim.associated_sub_one_pow_sub_one_of_coprime hcop).symm

lemma eval_form {Ring : Type*} [CommRing Ring] [IsDomain Ring]
    {order : ℕ} (hord : 1 < order) (hdvd : order ∣ Q) :
    eval 1 (cyclotomic order Ring) = 1 ∨
      ∃ prime : Q.primeFactors, eval 1 (cyclotomic order Ring) = (prime.val : Ring) := by
  by_cases hyp : ∀ {prime : ℕ}, prime.Prime → ∀ num : ℕ, prime ^ num ≠ order
  · exact Or.inl (eval_one_cyclotomic_not_prime_pow hyp)
  push Not at hyp
  obtain ⟨prime, hp, num, rfl⟩ := hyp
  cases num with
  | zero => simp at hord
  | succ num =>
    let : Fact prime.Prime := ⟨hp⟩
    exact Or.inr ⟨⟨prime, Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self prime
      (Nat.succ_ne_zero num)) hdvd, NeZero.ne _⟩⟩, eval_one_cyclotomic_prime_pow num⟩

variable {FieldK : Type*} [Field FieldK] [NumberField FieldK]

def logMap (emb : (ZMod Q)ˣ → (FieldK →ₐ[ℚ] ℂ)) :
    Additive (𝓞 FieldK)ˣ →ₗ[ℤ] ((ZMod Q)ˣ → ℝ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun unit place => Real.log ‖emb place (unit.toMul : FieldK)‖
    map_zero' := by ext; simp
    map_add' := by
      intro left right
      funext place
      change Real.log ‖emb place ((left.toMul : FieldK) * (right.toMul : FieldK))‖ = _
      rw [map_mul, norm_mul, Real.log_mul (by simp) (by simp)]
      rfl }

def constLog (prime : Q.primeFactors) : (ZMod Q)ˣ → ℝ := fun _ => Real.log prime.val

set_option maxHeartbeats 800000 in
lemma upper_aux (emb : (ZMod Q)ˣ → (FieldK →ₐ[ℚ] ℂ)) (root : 𝓞 FieldK)
    (prim : IsPrimitiveRoot root Q) (spec : ∀ place, emb place root = ZMod.stdAddChar place.val) :
    finrank ℚ (space Q) ≤ NumberField.Units.rank FieldK + Q.primeFactors.card := by
  classical
  let base := (logMap emb).range
  let units := Submodule.span ℚ (base : Set ((ZMod Q)ˣ → ℝ))
  let primes := Submodule.span ℚ (Set.range (constLog (Q := Q)))
  have fg : base.FG := Module.Finite.iff_fg.mp (by unfold base; infer_instance)
  have : Module.Finite ℚ units := Module.Finite.iff_fg.mpr (Submodule.FG.span fg)
  have : Module.Finite ℚ primes := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have bound : finrank ℚ units ≤ NumberField.Units.rank FieldK := by
    rw [← NumberField.Units.finrank_eq]
    exact (base.finrank_span_le_finrank fg).trans (logMap emb).finrank_range_le
  have incl : space Q ≤ units ⊔ primes := by
    apply Submodule.span_le.mpr
    rintro _ ⟨index, rfl⟩
    by_cases hz : index = 0
    · rw [hz, show row (0 : ZMod Q) = 0 by funext place; simp [row]]; exact Submodule.zero_mem _
    let order := orderOf (root ^ index.val)
    have hd : order ∣ Q := orderOf_dvd_of_pow_eq_one (by rw [pow_right_comm, prim.pow_eq_one, one_pow])
    have : NeZero order := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos Q)).ne'⟩
    have hne : root ^ index.val ≠ 1 := prim.pow_ne_one_of_pos_of_lt
      (by simpa using hz) index.val_lt
    have ho : 1 < order := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨NeZero.ne _, fun he => hne (orderOf_eq_one_iff.mp he)⟩
    let value := eval 1 (cyclotomic order (𝓞 FieldK))
    have aux : (fun place => Real.log ‖emb place (value : FieldK)‖) ∈ primes := by
      rcases eval_form (Ring := 𝓞 FieldK) ho hd with he|⟨prime, he⟩
      · have eq : (fun place => Real.log ‖emb place (value : FieldK)‖) = 0 := by
          funext place; simp [value, he]
        rw [eq]; exact primes.zero_mem
      · have eq : (fun place => Real.log ‖emb place (value : FieldK)‖) = constLog prime := by
          funext place; simp [value, he, constLog]
        rw [eq]; exact Submodule.subset_span (Set.mem_range_self prime)
    obtain ⟨factor, hfactor⟩ := assoc_eval (IsPrimitiveRoot.orderOf (root ^ index.val))
    have hn : (order.totient : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos order)).ne'
    apply ((units ⊔ primes : Submodule ℚ _).smul_mem_iff hn).mp
    refine Submodule.mem_sup.mpr ⟨logMap emb (Additive.ofMul factor),
      Submodule.subset_span (show logMap emb (Additive.ofMul factor) ∈ base from
        LinearMap.mem_range_self _ _), _, aux, ?_⟩
    funext place
    have he : value * (factor : 𝓞 FieldK) = (1 - root ^ index.val) ^ order.totient := hfactor
    have hv : value ≠ 0 := fun hv => by
      rw [hv, zero_mul] at he
      exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hne)) he.symm
    have he' := congrArg (fun elem : 𝓞 FieldK => Real.log ‖emb place (elem : FieldK)‖) he
    simp only [map_mul, map_pow, map_sub, map_one,
      show emb place (algebraMap (𝓞 FieldK) FieldK root) = _ from spec place, norm_mul,
      norm_pow, Real.log_pow, ← char_pow, ZMod.natCast_zmod_val] at he'
    rw [Real.log_mul (by simp [hv]) (by simp), add_comm] at he'
    rw [Nat.cast_smul_eq_nsmul, Pi.smul_apply, nsmul_eq_mul]
    exact he'
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq units primes
  have hp : finrank ℚ primes ≤ Q.primeFactors.card := by
    simpa only [Set.finrank, Fintype.card_coe] using (finrank_range_le_card (R := ℚ) (constLog (Q := Q)))
  have hle := Submodule.finrank_mono incl
  omega

set_option maxHeartbeats 800000 in
lemma upper (hq : 3 ≤ Q) : finrank ℚ (space Q) ≤ Q.totient / 2 - 1 + Q.primeFactors.card := by
  let FieldK := CyclotomicField Q ℚ
  have : IsCyclotomicExtension {Q} ℚ FieldK := CyclotomicField.isCyclotomicExtension Q ℚ
  have prim := IsCyclotomicExtension.zeta_spec Q ℚ FieldK
  let equiv := prim.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat (NeZero.pos Q))
  let roots : (ZMod Q)ˣ → primitiveRoots Q ℂ := fun place =>
    ⟨_, (mem_primitiveRoots (NeZero.pos Q)).mpr (char_prim place)⟩
  have hr : NumberField.Units.rank FieldK = Q.totient / 2 - 1 := by
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero FieldK (n := Q) hq,
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two Q FieldK, zero_add]
  rw [← hr]
  exact upper_aux (fun place => equiv.symm (roots place)) prim.toInteger
    prim.toInteger_isPrimitiveRoot (fun place => congrArg Subtype.val (equiv.apply_symm_apply (roots place)))

lemma valuation (prime : Nat.Primes) (family : Finset Nat.Primes) (vals : Nat.Primes → ℚ)
    (hne : ∀ idx, vals idx ≠ 0) :
    padicValRat prime (∏ idx ∈ family, vals idx) = ∑ idx ∈ family, padicValRat prime (vals idx) := by
  classical
  let : Fact prime.val.Prime := ⟨prime.prop⟩
  induction family using Finset.induction with
  | empty => simp
  | insert idx family hidx ih =>
    rw [prod_insert hidx, sum_insert hidx, padicValRat.mul (hne idx)
      (Finset.prod_ne_zero_iff.mpr fun other _ => hne other), ih]

lemma prime_indep : LinearIndependent ℚ (fun prime : Nat.Primes => Real.log (prime.val : ℝ)) := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro family coeff he prime hp
  have hc : ∏ idx ∈ family, (idx.val : ℂ) ^ coeff idx = 1 := by
    have hyp := congrArg (fun val : ℝ => Complex.exp val) he
    have expLog (idx : Nat.Primes) : Real.exp (Real.log (idx.val : ℝ)) = idx.val :=
      Real.exp_log (by exact_mod_cast idx.prop.pos)
    simp only [zsmul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.exp_sum, Complex.exp_int_mul, ← Complex.ofReal_exp, Complex.ofReal_zero,
      Complex.exp_zero, expLog, Complex.ofReal_natCast] at hyp
    exact hyp
  have hr : ∏ idx ∈ family, (idx.val : ℚ) ^ coeff idx = 1 := by
    apply Rat.cast_injective (α := ℂ); push_cast; exact hc
  let : Fact prime.val.Prime := ⟨prime.prop⟩
  have hv := congrArg (padicValRat prime.val) hr
  rw [valuation prime family _ (fun idx => zpow_ne_zero _ (by exact_mod_cast idx.prop.ne_zero)),
    padicValRat.one] at hv
  simp only [padicValRat.zpow] at hv
  rw [sum_eq_single_of_mem prime hp, padicValRat.self prime.prop.one_lt, mul_one] at hv
  · exact hv
  · intro other _ hne
    let : Fact other.val.Prime := ⟨other.prop⟩
    have ne : prime.val ≠ other.val := mt Subtype.ext hne.symm
    simp [multiplicity_primes ne]

lemma prime_mem (prime : Q.primeFactors) : constLog prime ∈ space Q := by
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp prime.prop
  obtain ⟨num, hnum⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  let step := Q / prime.val
  have hprod : Q = step * (num + 1) := by rw [← Nat.succ_eq_add_one, ← hnum]; exact (Nat.div_mul_cancel hd).symm
  have he : constLog prime = ∑ idx ∈ range num, row (((idx + 1 : ℕ) : ZMod Q) * (step : ZMod Q)) := by
    funext place
    have hroot := IsPrimitiveRoot.pow (NeZero.pos Q) (char_prim place) hprod
    simp only [Finset.sum_apply, row, mul_assoc, char_pow]
    rw [← Real.log_prod (fun idx hidx => norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (Ne.symm (hroot.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero idx)
        (Nat.succ_lt_succ (mem_range.mp hidx)))))), ← norm_prod, hroot.prod_one_sub_pow_eq_order]
    rw [← Nat.cast_succ, Complex.norm_natCast, ← hnum]; rfl
  rw [he]
  exact Submodule.sum_mem _ fun _ _ => row_mem _

def project : space Q →ₗ[ℚ] ((ZMod Q)ˣ → ℂ) where
  toFun vec place := (vec.val place : ℂ) - vec.val 1
  map_add' := by intros; funext place; simp; ring
  map_smul' := by intros; funext place; simp [Rat.smul_def, mul_sub]

lemma ker_bound : Q.primeFactors.card ≤ finrank ℚ (project (Q := Q)).ker := by
  let primeVec : Q.primeFactors → (project (Q := Q)).ker := fun prime =>
    ⟨⟨constLog prime, prime_mem prime⟩, by ext; simp [project, constLog]⟩
  let readout : (project (Q := Q)).ker →ₗ[ℚ] ℝ :=
    (LinearMap.proj 1).comp ((space Q).subtype.comp (LinearMap.ker project).subtype)
  have li : LinearIndependent ℚ primeVec := by
    apply LinearIndependent.of_comp readout
    exact prime_indep.comp (fun prime : Q.primeFactors =>
      ⟨prime.val, (Nat.mem_primeFactors.mp prime.prop).1⟩) (fun _ _ he => Subtype.ext (congrArg (fun idx : Nat.Primes => idx.val) he))
  simpa using li.fintype_card_le_finrank

open scoped ComplexConjugate
open DirichletLConditionalValueSeries

def weight (chi : DirichletCharacter ℂ Q) := ZMod.dft (fun idx => chi idx)

lemma transform (chi : DirichletCharacter ℂ Q) (idx : ZMod Q) :
    ∑ arg : ZMod Q, weight chi arg * ZMod.stdAddChar (arg * idx) = (Q : ℂ) * chi idx := by
  have he := congrFun (ZMod.dft_dft (fun arg => chi arg)) (-idx)
  simpa only [ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul, weight, mul_comm] using he

def radial (arg : ZMod Q) (rad : ℝ) : ℂ :=
  ↑(Real.log ‖1 - (rad : ℂ) * ZMod.stdAddChar arg‖)

lemma radial_sum (arg : ZMod Q) {rad : ℝ} (hr : rad ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun num : ℕ => (ZMod.stdAddChar ((num : ZMod Q) * arg) +
      ZMod.stdAddChar (-((num : ZMod Q) * arg))) * (rad : ℂ) ^ num / num)
      (-2 * radial arg rad) := by
  have hc : conj (ZMod.stdAddChar arg) = ZMod.stdAddChar (-arg) := by
    rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ZMod.stdAddChar_apply,
      AddChar.map_neg_eq_inv]
  have hn : ‖(rad : ℂ) * ZMod.stdAddChar arg‖ < 1 := by
    simpa [norm_mul, ZMod.stdAddChar_apply, abs_of_pos hr.1] using hr.2
  have hs := Complex.hasSum_taylorSeries_neg_log hn
  have ht := hs.add (hs.map (starRingEnd ℂ) Complex.continuous_conj)
  rw [map_neg, ← neg_add, Complex.add_conj, Complex.log_re, Complex.ofReal_mul,
    Complex.ofReal_ofNat, ← neg_mul] at ht
  refine ht.congr_fun ?_
  intro num
  simp only [Function.comp_apply, map_div₀, map_pow, map_mul, Complex.conj_ofReal,
    map_natCast, hc, ← mul_neg, char_pow, mul_pow]
  ring

set_option maxHeartbeats 600000 in
lemma radial_identity (chi : DirichletCharacter ℂ Q) (even : chi.Even) (place : (ZMod Q)ˣ)
    {rad : ℝ} (hr : rad ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ arg, weight chi arg * (-2 * radial (arg * place.val) rad)) =
      (2 * (Q : ℂ) * chi place.val) *
        ∑' num : ℕ, ((num : ℂ)⁻¹ * chi (num : ZMod Q)) * (rad : ℂ) ^ num := by
  have hs := hasSum_sum (s := univ) (fun arg _ =>
    (radial_sum (arg * place.val) hr).mul_left (weight chi arg))
  have ht : HasSum (fun num : ℕ => (2 * (Q : ℂ) * chi place.val) *
      (((num : ℂ)⁻¹ * chi (num : ZMod Q)) * (rad : ℂ) ^ num))
      (∑ arg, weight chi arg * (-2 * radial (arg * place.val) rad)) := by
    apply hs.congr_fun
    intro num
    have key (arg : ZMod Q) : (num : ZMod Q) * (arg * place.val) =
        arg * ((num : ZMod Q) * place.val) := mul_left_comm ..
    simp only [key, ← mul_neg, ← mul_div_assoc, ← mul_assoc (G := ℂ), ← sum_div, ← sum_mul,
      mul_add, sum_add_distrib]
    rw [transform chi, transform chi, map_mul, map_mul, even.eval_neg]
    ring
  rw [← tsum_mul_left]
  exact ht.tsum_eq.symm

lemma abel (chi : DirichletCharacter ℂ Q) (hne : chi ≠ 1) :
    Tendsto (fun rad : ℝ => ∑' num : ℕ, ((num : ℂ)⁻¹ * chi (num : ZMod Q)) * (rad : ℂ) ^ num)
      (𝓝[<] 1) (𝓝 (chi.LFunction 1)) := by
  have hs := tendsto_sum_range_orderedValueSeries chi hne 1 (by simp)
  rw [orderedValueSeries_eq_LFunction_of_re_pos] at hs
  simp only [cpowWeight_nat_eq, Complex.cpow_neg, Complex.cpow_one] at hs
  exact tendsto_map'_iff.mp (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hs)

lemma fourier (chi : DirichletCharacter ℂ Q) (even : chi.Even) (hne : chi ≠ 1)
    (place : (ZMod Q)ˣ) :
    (∑ arg, weight chi arg * (-2 * (row arg place : ℂ))) =
      (2 * (Q : ℂ) * chi place.val) * chi.LFunction 1 := by
  have hs : Tendsto (fun rad => ∑ arg, weight chi arg * (-2 * radial (arg * place.val) rad))
      (𝓝[<] 1) (𝓝 (∑ arg, weight chi arg * (-2 * (row arg place : ℂ)))) := by
    apply tendsto_finsetSum
    intro arg _
    by_cases hz : arg = 0
    · have hw : weight chi 0 = 0 := by
        rw [weight, ZMod.dft_apply_zero]; exact MulChar.sum_eq_zero_of_ne_one hne
      simp [hz, hw]
    have hn : 1 - ZMod.stdAddChar (arg * place.val) ≠ 0 := by
      rw [sub_ne_zero, ← (ZMod.stdAddChar (N := Q)).map_zero_eq_one,
        Ne, ZMod.injective_stdAddChar.eq_iff]
      exact fun he => hz (place.isUnit.mul_right_cancel (by rw [← he, zero_mul]))
    have hc : ContinuousAt (fun rad => radial (arg * place.val) rad) 1 := by
      unfold radial
      apply Complex.continuous_ofReal.continuousAt.comp
      apply ContinuousAt.log (by fun_prop)
      simpa using hn
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) hc.tendsto
    simpa [radial, row] using (ht.const_mul (-2 : ℂ)).const_mul (weight chi arg)
  apply tendsto_nhds_unique hs
  apply ((abel chi hne).const_mul (2 * (Q : ℂ) * chi place.val)).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with rad hr
  exact (radial_identity chi even place hr).symm

def projected (Q : ℕ) [NeZero Q] :=
  Submodule.span ℂ ((project (Q := Q)).range : Set ((ZMod Q)ˣ → ℂ))

lemma char_mem (chi : DirichletCharacter ℂ Q) (even : chi.Even) (hne : chi ≠ 1) :
    (fun place : (ZMod Q)ˣ => chi place.val - 1) ∈ projected Q := by
  have hn : 2 * (Q : ℂ) * chi.LFunction 1 ≠ 0 :=
    mul_ne_zero (by exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne Q)))
      (DirichletCharacter.LFunction_apply_one_ne_zero hne)
  apply ((projected Q).smul_mem_iff hn).mp
  have he : (2 * (Q : ℂ) * chi.LFunction 1) • (fun place : (ZMod Q)ˣ => chi place.val - 1) =
      ∑ arg, (weight chi arg * -2) • project ⟨row arg, row_mem arg⟩ := by
    funext place
    have hyp := congrArg₂ (· - ·) (fourier chi even hne place) (fourier chi even hne 1)
    rw [← Finset.sum_sub_distrib, Units.val_one, map_one] at hyp
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = 2 * (Q : ℂ) * chi place.val * chi.LFunction 1 - 2 * (Q : ℂ) * 1 * chi.LFunction 1 := by ring
      _ = _ := by
        rw [← hyp]
        apply Finset.sum_congr rfl
        intro arg _
        simp only [Pi.smul_apply, smul_eq_mul, project, LinearMap.coe_mk, AddHom.coe_mk]
        ring
  rw [he]
  exact Submodule.sum_mem _ fun arg _ => Submodule.smul_mem _ _
    (Submodule.subset_span (LinearMap.mem_range_self _ _))

open scoped Classical in
lemma count_even (hq : 3 ≤ Q) :
    Fintype.card {chi : DirichletCharacter ℂ Q // chi.Even} = Q.totient / 2 := by
  have : Fact (2 < Q) := ⟨hq⟩
  have hs := DirichletCharacter.sum_characters_eq_zero ℂ (ZMod.neg_one_ne_one (n := Q))
  have he : (2 : ℂ) * (Fintype.card {chi : DirichletCharacter ℂ Q // chi.Even} : ℂ) =
      (Q.totient : ℂ) := by
    rw [Fintype.card_subtype, ← Finset.sum_boole, Finset.mul_sum]
    calc
      _ = ∑ chi : DirichletCharacter ℂ Q, (1 + chi (-1)) := by
        apply Finset.sum_congr rfl
        intro chi _
        rcases chi.even_or_odd with he|ho
        · rw [ite_eq_left he, show chi (-1) = 1 from he]; ring
        · rw [ite_eq_right ho.not_even, show chi (-1) = -1 from ho]; ring
      _ = _ := by
        rw [sum_add_distrib, hs, add_zero, sum_const, card_univ, nsmul_eq_mul, mul_one,
          ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have ht : 2 * Fintype.card {chi : DirichletCharacter ℂ Q // chi.Even} = Q.totient := by
    exact_mod_cast he
  omega

set_option maxHeartbeats 700000 in
lemma lower (hq : 3 ≤ Q) : Q.totient / 2 - 1 + Q.primeFactors.card ≤ finrank ℚ (space Q) := by
  classical
  let const := Submodule.span ℂ ({1} : Set ((ZMod Q)ˣ → ℂ))
  let full := projected Q ⊔ const
  let family : {chi : DirichletCharacter ℂ Q // chi.Even} → full := fun chi =>
    ⟨fun place => chi.val place.val, by
      have hc : (1 : (ZMod Q)ˣ → ℂ) ∈ const := Submodule.mem_span_singleton_self _
      by_cases he : chi.val = 1
      · have ht : (fun place : (ZMod Q)ˣ => chi.val place.val) = 1 := by
          funext place; rw [he]; exact MulChar.one_apply place.isUnit
        rw [ht]; exact Submodule.mem_sup_right hc
      · exact Submodule.mem_sup.mpr ⟨_, char_mem chi.val chi.prop he, _, hc,
          by funext place; simp⟩⟩
  let chars : {chi : DirichletCharacter ℂ Q // chi.Even} → ((ZMod Q)ˣ →* ℂ) :=
    fun chi => chi.val.toMonoidHom.comp (Units.coeHom (ZMod Q))
  have inj : Function.Injective chars := by
    intro left right he
    exact Subtype.ext (MulChar.ext fun place => DFunLike.congr_fun he place)
  have hi : LinearIndependent ℂ family := by
    apply LinearIndependent.of_comp full.subtype
    exact (linearIndependent_monoidHom (ZMod Q)ˣ ℂ).comp chars inj
  have hr := hi.fintype_card_le_finrank
  rw [count_even hq] at hr
  have hu := Submodule.finrank_add_le_finrank_add_finrank (projected Q) const
  have hc : finrank ℂ const = 1 := finrank_span_singleton (by exact one_ne_zero)
  have hv : finrank ℂ (projected Q) ≤ finrank ℚ (project (Q := Q)).range :=
    Submodule.finrank_span_le_finrank _ (Module.Finite.iff_fg.mp inferInstance)
  have hk := ker_bound (Q := Q)
  have hd := (project (Q := Q)).finrank_range_add_finrank_ker
  unfold full at hr
  omega

lemma frozen_span :
    let zeta : ℕ → ℂ := fun num => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (num : ℂ) / (Q : ℂ))
    let vec : ℕ → (ZMod Q)ˣ → ℝ := fun num place =>
      Real.log ‖(1 : ℂ) - zeta ((num * place.val.val) % Q)‖
    Submodule.span ℚ (Set.image vec ((Finset.Icc 1 (Q - 1) : Finset ℕ) : Set ℕ)) = space Q := by
  intro zeta vec
  have hv (num : ℕ) (hnum : num < Q) : vec num = row (num : ZMod Q) := by
    funext place
    simp only [vec, zeta, row, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
      ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hnum]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨num, hn, rfl⟩
    have := Finset.mem_Icc.mp hn
    rw [hv num (by omega)]
    exact row_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨arg, rfl⟩
    by_cases hz : arg = 0
    · rw [hz, show row (0 : ZMod Q) = 0 by funext place; simp [row]]; exact Submodule.zero_mem _
    have hn : arg.val ≠ 0 := by simpa using hz
    have ht := arg.val_lt
    exact Submodule.subset_span ⟨arg.val, Finset.mem_Icc.mpr (by omega), by
      rw [hv arg.val ht, ZMod.natCast_zmod_val]⟩

end WcOne

theorem Conjectures.Erdos.Ms20Wc1CyclotomicQrankAnd2adicMonodromyDim : ((∀ (Q : ℕ) [NeZero Q],
  3 ≤ Q →
  let zeta : ℕ → ℂ := fun c =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) / (Q : ℂ))
  let v_log : ℕ → (ZMod Q)ˣ → ℝ := fun a b =>
    Real.log ‖(1 : ℂ) - zeta ((a * ((b : ZMod Q).val)) % Q)‖
  Module.finrank ℚ
    (Submodule.span ℚ (Set.image v_log ((Finset.Icc 1 (Q - 1) : Finset ℕ) : Set ℕ))) =
    Nat.totient Q / 2 - 1 + Q.primeFactors.card) ∧
(∀ (F : Type) [Field F] [CharZero F] (Gamma : Type) [CommGroup Gamma]
   (V : Type) [AddCommGroup V] [Module F V]
   (chi : Gamma →* Fˣ) (j : ℕ) (c : Gamma → V),
  1 ≤ j →
  (∃ g0 : Gamma, (((chi g0 : Fˣ) : F) ^ j) ≠ 1) →
  (∀ g h : Gamma, c (g * h) = c g + ((((chi g : Fˣ) : F) ^ j) • c h)) →
  ∃! v0 : V, ∀ g : Gamma, c g = (((((chi g : Fˣ) : F) ^ j) - 1) • v0))) := by
  constructor
  · intro Q inst hq
    dsimp only
    rw [WcOne.frozen_span]
    exact le_antisymm (WcOne.upper hq) (WcOne.lower hq)
  · intro F field charZero Gamma group V addGroup modF chi j c _ hne hc
    obtain ⟨base, hb⟩ := hne
    have hz := sub_ne_zero.mpr hb
    refine ⟨((chi base : F) ^ j - 1)⁻¹ • c base, ?_, ?_⟩
    · intro elem
      have he := (hc (elem) base).symm.trans ((congrArg c (mul_comm elem base)).trans (hc base elem))
      have ht : ((chi base : F) ^ j - 1) • c elem = ((chi elem : F) ^ j - 1) • c base := by
        rw [sub_smul, sub_smul, one_smul, one_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ← he, add_comm])
      rw [smul_comm, ← ht, inv_smul_smul₀ hz]
    · intro vec hv
      rw [hv base, inv_smul_smul₀ hz]
