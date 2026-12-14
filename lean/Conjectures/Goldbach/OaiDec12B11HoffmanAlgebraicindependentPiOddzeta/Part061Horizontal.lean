import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part034Game
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.Logs
section

/-!
# Complex logarithms of algebraic numbers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

/-- Complex logarithms of (nonzero) algebraic numbers; all branches. -/
def logSpace : Submodule ℚ ℂ := {
  carrier := {z | exp z ∈ qbar}
  zero_mem' := show exp 0 ∈ qbar by rw [exp_zero]; exact qbar.one_mem
  , add_mem' {x y} hx hy :=
    show exp (x + y) ∈ qbar by rw [exp_add]; exact qbar.mul_mem hx hy
  smul_mem' r z hz := by
    change IsIntegral ℚ (exp (r • z))
    apply IsIntegral.of_pow r.den_pos
    rw [← exp_nat_mul, Rat.smul_def, ← mul_assoc,
      show (r.den : ℂ) * r = (r.num : ℂ) by exact_mod_cast r.den_mul_eq_num]
    rw [exp_int_mul]
    exact zpow_mem (show exp z ∈ qbar from hz) _ }

@[simp] theorem mem_logSpace (z : ℂ) : z ∈ logSpace ↔ exp z ∈ qbar := Iff.rfl

theorem two_pi_I_mem_logSpace : (2 * Real.pi * I : ℂ) ∈ logSpace := by simp

/-- Field generated over the algebraic numbers by all logarithms of algebraic numbers. -/
def logField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | exp z ∈ qbar}

theorem mem_logField {z : ℂ} (h : exp z ∈ qbar) : z ∈ logField :=
  IntermediateField.subset_adjoin qbar _ h

theorem logField_le {F : IntermediateField qbar ℂ} :
    logField ≤ F ↔ ∀ ⦃z : ℂ⦄, exp z ∈ qbar → z ∈ F :=
  IntermediateField.adjoin_le_iff

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
section

/-!
# A finite-level Kummer bound

We need uniform openness of Kummer+cyclotomic image attached to a multiplicatively
independent tuple `a` in a number field. We give the two parts separately:
`cyclotomic` and `kummer`. The latter says that, among automorphisms fixing roots
of unity, all `D`-th power translations of chosen N-th roots are realized, for
a fixed positive `D` independent of the level N. This will suffice in particular
for Zariski density on the Betti side. `joint` combines the two.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer

variable (F L : Type*) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

/-- A uniform way to return to a number field's Galois group. -/
theorem pow_factorial_fixed [CharZero L] (σ : Gal(L/ℚ)) (x : F) :
    (σ ^ (Module.finrank ℚ F).factorial) (algebraMap F L x) = algebraMap F L x := by
  classical
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let ρ : Gal(L/ℚ) →* Equiv.Perm (F →ₐ[ℚ] L) :=
    { toFun := AlgEquiv.arrowCongr 1
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  have h : ρ (σ ^ (Module.finrank ℚ F).factorial) = 1 := by
    rw [map_pow, ← AlgHom.card ℚ F L, ← Fintype.card_perm]
    apply pow_card_eq_one
  exact congrArg (fun f => f (IsScalarTower.toAlgHom ℚ F L) x) h

/-- The cyclotomic image contains all `[F:ℚ]!`-th powers. -/
theorem cyclotomic {n c : ℕ} (hn : 0 < n) (hc : c.Coprime n) :
    ∃ σ : Gal(L/F), ∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ (Module.finrank ℚ F).factorial) := by
  have : CharZero L := Algebra.charZero_of_charZero F L
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ L := IsAlgClosure.ofAlgebraic ℚ F L
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have h : IsConjRoot ℚ (ζ ^ c) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn,
      Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime c hc) hn]
  obtain ⟨σ, hσ⟩ := h.exists_algEquiv
  refine ⟨{ (σ ^ (Module.finrank ℚ F).factorial).toRingEquiv with
    commutes' := pow_factorial_fixed F L σ }, fun z hz => ?_⟩
  change (σ ^ (Module.finrank ℚ F).factorial) z = _
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  suffices ∀ d : ℕ, (σ ^ d) ζ = ζ ^ (c ^ d) from by
    rw [map_pow, this, pow_right_comm]
  intro d
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_pow, ih, ← pow_mul, pow_succ]

/-- A central element factor: choose c acting as 3 on the two-primary roots
and as 2 on the odd part. -/
private lemma central_factor (d : ℕ) (hd : 0 < d) :
    ∃ B > 0, ∀ n : ℕ, 0 < n → ∃ c r : ℕ, c.Coprime n ∧ c ^ d * r ≡ r + B [MOD n] := by
  obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le (show 2 ≤ 2 ^ d from
    Nat.le_self_pow hd.ne' _)
  obtain ⟨C, hC⟩ := Nat.exists_eq_add_of_le (show 3 ≤ 3 ^ d from
    Nat.le_self_pow hd.ne' _)
  refine ⟨(1+A)*(2+C), by positivity, fun n hn => ?_⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have co := hm.coprime_two_left.pow_left k
  obtain ⟨c, hc, hc'⟩ := Nat.chineseRemainder co 3 2
  obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder co (1+A) (2+C)
  refine ⟨c, r, ?_, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_, ?_⟩⟩
  · apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, hc.gcd_eq]
      exact Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
    · rw [Nat.Coprime, hc'.gcd_eq]
      exact hm.coprime_two_left
  · apply ((hc.pow d).mul hr).trans
    convert hr.symm.add_right ((1+A)*(2+C)) using 1
    rw [hC]; ring
  · apply ((hc'.pow d).mul hr').trans
    convert hr'.symm.add_right ((1+A)*(2+C)) using 1
    rw [hA]; ring

/-- The central-element argument killing abelian cohomology up to bounded torsion.
If y = a^(1/n) has abelian conjugation, use an appropriate conjugate σ y
to eliminate the cocycle explicitly. -/
private lemma descend_power :
    ∃ B > 0, ∀ (n : ℕ), 0 < n → ∀ (y : L) (a : F), y ≠ 0 → y ^ n = algebraMap F L a →
      (∀ σ τ : Gal(L/F), τ (σ y) = σ (τ y)) → ∃ x : F, x ^ n = a ^ B := by
  let d := (Module.finrank ℚ F).factorial
  obtain ⟨B, hB, h⟩ := central_factor d (Nat.factorial_pos _)
  refine ⟨B, hB, fun n hn y a hy ya hcomm => ?_⟩
  obtain ⟨c, r, hc, hcr⟩ := h n hn
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  have hy' : ∀ τ : Gal(L/F), (τ y) ^ n = y ^ n := fun τ => by
    rw [← map_pow, ya, τ.commutes]
  have fixed : y ^ (r+B) / (σ y) ^ r ∈ Set.range (algebraMap F L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    have hz : (τ y / y) ^ n = 1 := by
      rw [div_pow, hy', div_self (pow_ne_zero _ hy)]
    have ratio : (τ y / y) ^ (r+B) = (σ (τ y) / σ y) ^ r := by
      rw [← map_div₀, hσ _ hz, ← pow_mul, pow_eq_pow_mod _ hz,
        pow_eq_pow_mod (_ * r) hz, show c ^ d * r % n = (r+B) % n from hcr]
    rw [map_div₀, map_pow, map_pow, hcomm]
    rw [div_pow, div_pow] at ratio
    rw [div_eq_div_iff (by simp [hy]) (by simp [hy])] at ratio ⊢
    exact ratio.trans (mul_comm _ _)
  obtain ⟨x, hx⟩ := fixed
  refine ⟨x, (algebraMap F L).injective ?_⟩
  rw [map_pow, hx, div_pow, map_pow, ← ya, pow_right_comm y, pow_right_comm (σ y), hy',
    pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]

open Height

variable {F} {ι : Type*} [Fintype ι]

/-- Bounded radicals in the field itself, via Northcott. -/
private lemma denominator (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) (B : ℕ) (hB : 0 < B) :
    ∃ D > 0, ∀ (x : F) (n : ℕ), 0 < n → ∀ e : ι → ℕ, (∀ i, e i < n) →
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * D := by
  have one_x (x : F) : ∃ d > 0, ∀ n : ℕ, 0 < n → ∀ e : ι → ℕ,
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * d := by
    by_cases h : ∃ d > 0, ∃ e : ι → ℕ, x ^ d = (∏ i, a i ^ e i) ^ B
    · obtain ⟨d, hd, f, hf⟩ := h
      refine ⟨d, hd, fun n _ e he i => ⟨f i, ?_⟩⟩
      have hz : (fun j => (↑(e j * B * d) : ℤ) - ↑(f j * B * n)) = 0 := by
        apply hi
        simp only [zpow_sub₀ (ha _), zpow_natCast, pow_mul, Finset.prod_div_distrib,
          Finset.prod_pow]
        have hne : (∏ j, a j ^ f j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)
        rw [← he, pow_right_comm x, hf, div_self (pow_ne_zero _ (pow_ne_zero _ hne))]
      have hz' := Int.ofNat_inj.mp (sub_eq_zero.mp (congrFun hz i))
      rw [mul_right_comm (e i), mul_right_comm (f i)] at hz'
      rw [mul_right_cancel₀ hB.ne' hz', mul_comm]
    · exact ⟨1, Nat.zero_lt_one, fun n hn e he => (h ⟨n, hn, e, he⟩).elim⟩
  choose d hd hd' using one_x
  let C : ℝ := B * ∑ i, logHeight₁ (a i)
  have fin := NumberField.finite_setOfPred_logHeight₁_le F C
  refine ⟨∏ x ∈ fin.toFinset, d x, Finset.prod_pos fun x _ => hd x,
    fun x n hn e he eq i => ?_⟩
  refine (hd' x n hn e eq i).trans
    (mul_dvd_mul_left _ (Finset.dvd_prod_of_mem d (a := x) ?_))
  rw [fin.mem_toFinset]
  change logHeight₁ x ≤ B * ∑ i, logHeight₁ (a i)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [← logHeight₁_pow, eq, logHeight₁_pow, mul_left_comm (n:ℝ), Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (logHeight₁_prod_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [logHeight₁_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (he j).le) (zero_le_logHeight₁ _)

private lemma root_character [CharZero L] [IsAlgClosed L] {n : ℕ} [NeZero n]
    (φ : (ι → rootsOfUnity n L) →* L) :
    ∃ e : ι → ℕ, (∀ i, e i < n) ∧ ∀ y, φ y = ∏ i, ((y i).val : L) ^ e i := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  let z := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  have zn : z ^ n = 1 :=
    rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z n).trans hζ.pow_eq_one)
  have hn (i : ι) : φ (Pi.mulSingle i z) ^ n = 1 := by
    rw [← map_pow, ← Pi.mulSingle_pow, zn, Pi.mulSingle_one, map_one]
  choose e he he' using fun i => hζ.eq_pow_of_pow_eq_one (hn i)
  refine ⟨e, he, fun y => ?_⟩
  calc
    _ = φ (∏ i : ι, Pi.mulSingle i (y i)) := by
      congr 1
      funext i
      rw [Finset.prod_apply, Finset.prod_pi_mulSingle, ite_eq_left (Finset.mem_univ _)]
    _ = _ := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp (y i).2)
      have h : z ^ k = y i :=
        rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z k).trans hk)
      rw [← h, Pi.mulSingle_pow, map_pow, ← he', rootsOfUnity.coe_pow, pow_right_comm]
      rfl

/-- Subgroup fixing all roots of unity. -/
private def rootFix (F L : Type*) [Field F] [Field L] [Algebra F L] : Subgroup Gal(L/F) where
  carrier := {σ | ∀ n : ℕ, 0 < n → ∀ z : L, z ^ n = 1 → σ z = z}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' {σ τ} h k n hn z hz := by rw [AlgEquiv.mul_apply, k n hn z hz, h n hn z hz]
  inv_mem' {σ} h n hn z hz := σ.symm_apply_eq.mpr (h n hn z hz).symm

omit [NumberField F] [IsAlgClosure F L] in
private lemma rootFix_commute (y : L) (h : ∀ σ : rootFix F L, σ.val y = y)
    (σ τ : Gal(L/F)) : τ (σ y) = σ (τ y) := by
  have hm : (σ * τ).symm * (τ * σ) ∈ rootFix F L := by
    intro n hn z hz
    rw [AlgEquiv.mul_apply, AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, σ z = z ^ a :=
      map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq z hz)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, τ z = z ^ b :=
      map_rootsOfUnity_eq_pow_self τ (rootsOfUnity.mkOfPowEq z hz)
    rw [ha, hb, map_pow, map_pow, ha, hb, pow_right_comm]
  exact (σ * τ).symm_apply_eq.mp (h ⟨_, hm⟩)

omit [NumberField F] [IsAlgClosure F L] [Fintype ι] in
private lemma kummer_hom (a : ι → F) (b : ι → L) {n : ℕ} [NeZero n] (hb : ∀ i, b i ≠ 0)
    (hb' : ∀ i, b i ^ n = algebraMap F L (a i)) :
    ∃ κ : rootFix F L →* (ι → rootsOfUnity n L),
      ∀ σ i, ((κ σ i).val : L) = σ.val (b i) / b i := by
  have h (σ : rootFix F L) (i : ι) : (σ.val (b i) / b i) ^ n = 1 := by
    have hfix : (σ.val (b i)) ^ n = b i ^ n := by rw [← map_pow, hb', σ.val.commutes]
    rw [div_pow, hfix, div_self (pow_ne_zero _ (hb _))]
  refine ⟨{ toFun := fun σ i => rootsOfUnity.mkOfPowEq _ (h σ i)
            map_one' := ?_
            map_mul' := ?_ }, fun _ _ => rfl⟩
  · exact funext fun i => rootsOfUnity.coe_injective (div_self (hb i))
  · intro σ τ
    funext i
    apply rootsOfUnity.coe_injective
    change σ.val (τ.val (b i)) / b i = (σ.val (b i) / b i) * (τ.val (b i) / b i)
    rw [mul_comm, ← σ.property n (NeZero.pos n) _ (h τ i), map_div₀,
      div_mul_div_cancel₀ (by simp [hb])]

/-- Kummer openness. For a multiplicatively independent tuple `a` in a number field,
there is a fixed positive `D` such that for every `n > 0`, chosen nth roots `b i`
can be sent to `b i * (y i)^D` simultaneously for any nth roots of unity `y i`,
by an automorphism fixing the field and all roots of unity. -/
theorem kummer (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ m : ℕ, 0 < m → ∀ z : L, z ^ m = 1 → σ z = z) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := Algebra.charZero_of_charZero F L
  obtain ⟨B, hB, hdesc⟩ := descend_power F L
  obtain ⟨D, hD, hden⟩ := denominator a ha hi B hB
  refine ⟨D, hD, fun n hn b hb y hy => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom L a b hb0 hb
  let v : ι → rootsOfUnity n L := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ D ∈ κ.range by
    obtain ⟨σ, hσ⟩ := this
    refine ⟨σ.val, fun i => ?_, σ.property⟩
    rw [mul_comm, ← div_eq_iff (hb0 i), ← hκ, hσ, Pi.pow_apply, rootsOfUnity.coe_pow]
    rfl
  -- Dualize the range problem.
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff L _ _).mp
  intro φ hφ
  obtain ⟨e, he, he'⟩ := root_character L ((Units.coeHom L).comp φ)
  change ∀ z, (φ z : L) = ∏ i, ((z i).val : L) ^ e i at he'
  -- The radical with these exponents is fixed over the cyclotomic tower.
  let u := ∏ i, b i ^ e i
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have hun : u ^ n = algebraMap F L (∏ i, a i ^ e i) := by
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_right_comm, hb, map_pow]
  have fixed (σ : rootFix F L) : σ.val u = u := by
    have h := (he' (κ σ)).symm
    simp only [hκ, div_pow, ← map_pow, Finset.prod_div_distrib, ← map_prod] at h
    rw [hφ (κ σ) ⟨_, rfl⟩] at h
    exact (div_eq_one_iff_eq hu).mp h
  obtain ⟨x, hx⟩ := hdesc n hn u _ hu hun (rootFix_commute L u fixed)
  -- Descending and using the denominator bound forces n ∣ D * e i.
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨k, hk⟩ := hden x n hn e he hx i
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, ← pow_mul, mul_comm, hk, pow_mul]
  change ((y i) ^ n) ^ k = 1
  rw [hy, one_pow]

omit [NumberField F] [IsAlgClosure F L] in
private lemma pow_fix_roots (a : ι → F) {d : ℕ} (hd : 0 < d) :
    ∃ m > 0, ∀ (σ : Gal(L/F)) (i : ι) (x : L),
      x ^ d = algebraMap F L (a i) → (σ ^ m) x = x := by
  classical
  let s : Set L := {x | ∃ i, x ^ d = algebraMap F L (a i)}
  have fs : s.Finite := by
    simp only [s, Set.ofPred_exists]
    refine Set.finite_iUnion fun i => ?_
    apply (Polynomial.nthRoots d (algebraMap F L (a i))).toFinset.finite_toSet.subset
    intro x hx
    simpa [Polynomial.mem_nthRoots hd] using hx
  have : Finite s := fs
  have inv (σ : Gal(L/F)) (x : L) : x ∈ s ↔ σ.toEquiv x ∈ s := by
    refine exists_congr fun i => ?_
    change _ ↔ σ x ^ d = _
    rw [← map_pow]
    exact σ.injective.eq_iff.symm.trans (by rw [σ.commutes])
  let ρ : Gal(L/F) →* Equiv.Perm s :=
    { toFun := fun σ => σ.toEquiv.subtypeEquiv (inv σ)
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  let m := Nat.card (Equiv.Perm s)
  refine ⟨m, Nat.card_pos, fun σ i x h => ?_⟩
  have e : ρ (σ ^ m) = 1 := (map_pow _ _ _).trans pow_card_eq_one'
  exact congrArg (fun p : Equiv.Perm s => (p ⟨x, i, h⟩).val) e

/-- Joint Kummer and cyclotomic conclusion: one can prescribe translations and homothety,
up to uniform powers. -/
theorem joint (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∃ E > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) → ∀ c : ℕ, c.Coprime n →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ E)) := by
  obtain ⟨D, hD, h⟩ := kummer L a ha hi
  obtain ⟨m, hm, hm'⟩ := pow_fix_roots L a hD
  let d := (Module.finrank ℚ F).factorial
  refine ⟨D, hD, d*m, Nat.mul_pos (Nat.factorial_pos _) hm,
    fun n hn b hb y hy c hc => ?_⟩
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  let τ := σ ^ m
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (b i) hD
  have bx (i : ι) : b i ≠ 0 := by
    intro he
    simpa [he, zero_pow hn.ne', ha] using (hb i).symm
  have hy' (i : ι) : (x i / τ (x i) * y i) ^ n = 1 := by
    have hxn : (x i ^ n) ^ D = algebraMap F L (a i) := by rw [pow_right_comm, hx, hb]
    have h0 : x i ^ n ≠ 0 := by
      intro he
      simpa [he, zero_pow hD.ne', ha] using hxn.symm
    rw [mul_pow, hy, mul_one, div_pow, ← map_pow, show τ (x i ^ n) = _ from hm' σ i _ hxn,
      div_self h0]
  obtain ⟨ρ, hρ, hρ'⟩ := h n hn (fun i => τ (b i))
    (fun i => by rw [← map_pow, hb, τ.commutes]) _ hy'
  refine ⟨ρ * τ, fun i => ?_, fun z hz => ?_⟩
  · rw [AlgEquiv.mul_apply, hρ, mul_pow, div_pow, ← map_pow, hx, ← mul_assoc,
      mul_div_cancel₀ _ (by simp [bx])]
  · rw [AlgEquiv.mul_apply, hρ' n hn _ (by rw [← map_pow, hz, map_one]), pow_mul]
    suffices ∀ t : ℕ, (σ ^ t) z = z ^ ((c ^ d) ^ t) from this _
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ z hz, map_pow, ih, ← pow_mul, pow_succ]

end OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.LogData
section

/-!
# Kummer cocycles of logarithms

We bundle logarithms of tuples of algebraic numbers; attach Kummer cocycles at each
finite level, with compatibility across levels; deduce joint openness in the independent,
finite, number field case (`LogData.exists_gal`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

/-- An indexed family of complex logarithms of algebraic numbers in a given field. -/
structure LogData (K : IntermediateField ℚ ℂ) (I : Type*) where
  alpha : I → qbar
  mem (i : I) : (alpha i : ℂ) ∈ K
  ell : I → ℂ
  exp_ell (i : I) : Complex.exp (ell i) = alpha i

namespace LogData

@[simp] alias projb190p0 := exp_ell

variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)

theorem ell_mem_logSpace (i : I) : L.ell i ∈ logSpace := by
  rw [mem_logSpace, exp_ell]
  exact (L.alpha i).property

@[simp] theorem alpha_ne_zero (i : I) : L.alpha i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [L.exp_ell i, h]; rfl)

@[simp] theorem gal_alpha (σ : GK K) (i : I) : (σ : GQ) (L.alpha i) = L.alpha i :=
  (mem_GK K).mp σ.property _ (L.mem i)

/-- Chosen n-th roots. -/
def root (n : ℕ) (i : I) : qbar :=
  ⟨Complex.exp (L.ell i / n), by
    rw [← mem_logSpace, div_eq_inv_mul]
    simpa [Rat.smul_def] using logSpace.smul_mem (n : ℚ)⁻¹ (L.ell_mem_logSpace i)⟩

theorem coe_root (n : ℕ) (i : I) :
    (L.root n i : ℂ) = Complex.exp (L.ell i / n) := rfl

@[simp] theorem root_ne_zero (n : ℕ) (i : I) : L.root n i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [← L.coe_root n i, h]; rfl)

@[simp] theorem root_pow (n : ℕ) [NeZero n] (i : I) :
    L.root n i ^ n = L.alpha i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ n = _
  rw [coe_root, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), exp_ell]

theorem root_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (i : I) :
    L.root n i ^ (n / m) = L.root m i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ (n / m) = _
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne n) h
  rw [coe_root, coe_root, ← Complex.exp_nat_mul, Nat.cast_div h hm]
  congr 1
  field_simp

theorem exists_kum (n : ℕ) [NeZero n] (σ : GK K) (i : I) :
    ∃ a, (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  have h : ((σ : GQ) (L.root n i) / L.root n i) ^ n = 1 := by
    rw [div_pow, ← map_pow, root_pow, gal_alpha, div_self (L.alpha_ne_zero i)]
  obtain ⟨a, ha⟩ := exists_tateChar h
  exact ⟨a, by rw [ha, mul_div_cancel₀ _ (L.root_ne_zero n i)]⟩

/-- Kummer cocycle. -/
def kum (n : ℕ) (σ : GK K) (i : I) : ZMod n :=
  if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    (L.exists_kum n σ i).choose

@[simp] theorem kum_level_zero (σ : GK K) : L.kum 0 σ = 0 :=
  funext fun _ => dite_eq_left rfl

theorem gal_root (n : ℕ) (σ : GK K) (i : I) :
    (σ : GQ) (L.root n i) = L.root n i * tateChar n (L.kum n σ i) := by
  by_cases h : n = 0
  · subst n
    have h : L.root 0 i = 1 := Subtype.ext (by simp [coe_root])
    simp [h]
  have : NeZero n := ⟨h⟩
  rw [kum, dite_eq_right h]
  exact (L.exists_kum n σ i).choose_spec

theorem kum_eq_iff {n : ℕ} [NeZero n] (σ : GK K) (i : I) (a : ZMod n) :
    L.kum n σ i = a ↔ (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  rw [gal_root, mul_right_inj' (L.root_ne_zero n i), (injective_tateChar n).eq_iff]

@[simp] theorem kum_one (n : ℕ) : L.kum n 1 = 0 := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  exact funext fun i => (L.kum_eq_iff 1 i _).mpr (by simp)

theorem kum_mul (n : ℕ) (σ τ : GK K) :
    L.kum n (σ * τ) = L.kum n σ + (modCyc n σ).val • L.kum n τ := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff, Subgroup.coe_mul, AlgEquiv.mul_apply, gal_root, map_mul, gal_root,
      gal_tateChar, mul_assoc, Pi.add_apply, AddChar.map_add_eq_mul]
  rfl

theorem cast_kum {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) (i : I) :
    (L.kum n σ i).cast = L.kum m σ i := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  symm
  rw [kum_eq_iff, ← tateChar_pow_div h, ← L.root_pow_div h i,
      map_pow, gal_root, mul_pow]

theorem isLocallyConstant_kum [Finite I] (n : ℕ) : IsLocallyConstant (L.kum n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  simp only [funext_iff, Filter.eventually_all]
  intro i
  filter_upwards [(continuous_subtype_val.tendsto σ).eventually (eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (L.root n i)) (σ : GQ))] with τ hτ
  exact (L.kum_eq_iff τ i _).mpr (hτ.trans (L.gal_root _ σ i))

/-- Trivial logarithms. -/
def zero (K : IntermediateField ℚ ℂ) (I : Type*) : LogData K I where
  alpha := 1
  mem _ := K.one_mem
  ell := 0
  exp_ell := by simp

variable (K I) in
@[simp] theorem zero_alpha : (zero K I).alpha = 1 := rfl

variable (K I) in
@[simp] theorem zero_ell : (zero K I).ell = 0 := rfl

variable (K I) in
@[simp] theorem zero_root (n : ℕ) : (zero K I).root n = 1 := by
  funext i
  exact Subtype.ext (by simp [coe_root])

variable (I) in
@[simp] theorem zero_kum (n : ℕ) (σ : GK K) : (zero K I).kum n σ = 0 := by
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff]
  simp

/-- Finite-level Kummer-cyclotomic openness, uniform in the level. -/
theorem exists_gal [NumberField K] [Fintype I]
    (hi : ∀ e : I → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0) :
    ∃ D > (0 : ℕ), ∃ E > (0 : ℕ),
      ∀ (n : ℕ), 0 < n → ∀ (b : I → ZMod n) (c : (ZMod n)ˣ),
        ∃ σ : GK K, L.kum n σ = D • b ∧ modCyc n σ = c ^ E := by
  have : IsAlgClosure (qPart K) qbar := ⟨inferInstance, inferInstance⟩
  let a : I → qPart K := fun i => ⟨_, L.mem i⟩
  have ha (i : I) : a i ≠ 0 := fun h => L.alpha_ne_zero i (congrArg Subtype.val h)
  have hi' : ∀ e : I → ℤ, ∏ i, a i ^ e i = 1 → e = 0 := by
    intro e he
    apply hi
    simpa only [map_prod, map_zpow₀, map_one] using! congrArg (qPart K).val he
  obtain ⟨D, hD, E, hE, h⟩ := Kummer.joint qbar a ha hi'
  refine ⟨D, hD, E, hE, fun n hn b c => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ, hσ, hσ'⟩ := h n hn (L.root n) (fun i => L.root_pow n i)
    (fun i => tateChar n (b i)) (fun i => tateChar_pow _) _ (ZMod.val_coe_unit_coprime c)
  have hs : σ.restrictScalars ℚ ∈ GK K := (mem_GK K).mpr fun x hx => σ.commutes ⟨x, hx⟩
  refine ⟨⟨_, hs⟩, funext fun i => ?_, ?_⟩
  · rw [kum_eq_iff, Pi.smul_apply, AddChar.map_nsmul_eq_pow]
    exact hσ i
  · apply Units.ext
    apply injective_tateChar
    rw [← gal_tateRoot]
    refine (hσ' _ (tateRoot_pow n)).trans ?_
    rw [← tateChar_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl

end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.AffRep
section

/-!
# Affine representation with probes

Interface used on both sides of the logarithm argument: the mobile system works for
any representation of this type; the application uses a particular one containing
all multinomial coordinates in a box of bounded degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix

/-- Integral representation of the group `x ↦ c*x + a` of affine homotheties.
Equipped with probes: selected integral translations such that pulling back
a distinguished weight-0 coordinate under them gives a basis in characteristic zero. -/
structure AffRep (I B : Type) [Fintype B] [DecidableEq B] where
  mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) : Matrix B B R
  map_mat {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Rˣ) (a : I → R) :
    (mat c a).map f = mat (Units.map f.toMonoidHom c) (fun i => f (a i))
  mat_one {R : Type} [CommRing R] : mat (1 : Rˣ) 0 = 1
  mul_mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    mat c a * mat d b = mat (c * d) (a + (c : R) • b)
  reader : B
  read_mat {R : Type} [CommRing R] (c : Rˣ) (x : B → R) : (mat c 0 *ᵥ x) reader = x reader
  probe : B → I → ℤ
  probe_det : (Matrix.of fun b b' => mat 1 (probe b) reader b').det ≠ 0

namespace AffRep

@[simp] alias projb306p0 := mat_one
@[simp] alias projb306p1 := read_mat

variable {I B : Type} [Fintype B] [DecidableEq B] (A : AffRep I B)
variable {R S : Type} [CommRing R] [CommRing S]

lemma map_mat_apply (f : R →+* S) (c : Rˣ) (a : I → R) (b b' : B) :
    f (A.mat c a b b') =
      A.mat (Units.map f.toMonoidHom c) (fun i => f (a i)) b b' :=
  congrFun (congrFun (A.map_mat f c a) b) b'

def gl (c : Rˣ) (a : I → R) : Matrix.GeneralLinearGroup B R where
  val := A.mat c a
  inv := A.mat c⁻¹ (-((↑(c⁻¹) : R) • a))
  val_inv := by rw [mul_mat]; simp [smul_smul]
  inv_val := by rw [mul_mat]; simp

@[simp] lemma val_gl (c : Rˣ) (a : I → R) : (A.gl c a).val = A.mat c a := rfl

lemma isUnit_mat (c : Rˣ) (a : I → R) : IsUnit (A.mat c a) := ⟨_, val_gl A c a⟩

@[simp] lemma gl_one : A.gl (1 : Rˣ) 0 = 1 := Units.ext A.mat_one

lemma mul_gl (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    A.gl c a * A.gl d b = A.gl (c * d) (a + (c : R) • b) :=
  Units.ext (A.mul_mat c a d b)

lemma inv_gl (c : Rˣ) (a : I → R) :
    (A.gl c a)⁻¹ = A.gl c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  Units.ext rfl

lemma inv_mat (c : Rˣ) (a : I → R) :
    (A.mat c a)⁻¹ = A.mat c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  (Matrix.GeneralLinearGroup.coe_inv (A.gl c a)).symm

lemma map_gl (f : R →+* S) (c : Rˣ) (a : I → R) :
    Matrix.GeneralLinearGroup.map f (A.gl c a) =
      A.gl (Units.map f.toMonoidHom c) (fun i => f (a i)) :=
  Units.ext (A.map_mat f c a)

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
section

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
 theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)

theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]

theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]

variable (n k)

theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm], add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

/-- `hasseSeries p` is `p(X + Y)` as a polynomial in `Y` with coefficients
polynomials in `X`. -/
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

/-- The multivariate Hasse derivative indexed by `k`. -/
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl

theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]

theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [ite_eq_right hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]

@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]

@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]

theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply

theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]

theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]

theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]

theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]

section Support
variable {k n p}

theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩

theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)

variable (k p)

theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))

theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)

end Support

section Taylor

theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p

/-- Multivariate Taylor formula. -/
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]

theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b

theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b

theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b

theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl

end Taylor

section Translate

/-- Translate the variables by a constant vector. -/
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]

theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl

theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl

theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b

theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]

theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]

theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..

theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]

theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)

end Translate

end MvPolynomial

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.PolyRep
section

/-!
# Box of monomials representation

This is a cyclic (also dual-cyclic) variant of the total-degree representation on
monomials (`OAI.NumberTheory.Transcendence.PolyAction`). We need the box instead of a total-degree
truncation to probe all coordinates with a **single** top entry. We also twist by
a character to make this top entry weight zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix
open MvPolynomial

variable {I : Type}

/-- Box of monomials dividing d. -/

structure Box (d : I →₀ ℕ) where
  val : I →₀ ℕ
  le : val ≤ d

lemma Box.ext {d : I →₀ ℕ} {u v : Box d} (h0 : @u.val = @v.val) : u = v := by
  cases u; cases v; cases h0; rfl

namespace Box

variable {d : I →₀ ℕ}

lemma val_injective : Function.Injective (val (d := d)) := fun _ _ => Box.ext

instance : Zero (Box d) := ⟨⟨0, bot_le⟩⟩

instance : Top (Box d) := ⟨⟨d, le_rfl⟩⟩

@[simp] lemma val_zero : (0 : Box d).val = 0 := rfl

@[simp] lemma val_top : (⊤ : Box d).val = d := rfl

instance : Inhabited (Box d) := ⟨0⟩

instance : DecidableEq (Box d) := Classical.typeDecidableEq _

theorem finite : Finite (Box d) := by
  classical
  let e : Set.Iic d ≃ Box d :=
    ⟨fun x => ⟨x, x.property⟩, fun x => ⟨x.val, x.le⟩, fun _ => rfl, fun _ => rfl⟩
  exact Finite.of_equiv _ e

instance : Fintype (Box d) := @Fintype.ofFinite _ finite

variable {R S : Type} [CommRing R] [CommRing S]

/-- Coordinates of the evaluation column. -/
def pt (d : I →₀ ℕ) (x : I → R) (u : Box d) : R :=
  u.val.prod (fun i n => x i ^ n)

@[simp] lemma pt_apply_zero (x : I → R) : pt d x 0 = 1 := by simp [pt]

lemma pt_smul (c : R) (x : I → R) (u : Box d) :
    pt d (c • x) u = c ^ u.val.degree * pt d x u := by
  simp [pt, mul_pow, Finsupp.prod, Finsupp.degree_apply,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

@[simp] lemma pt_zero : pt d (0 : I → R) = Pi.single 0 1 := by
  ext u
  by_cases hu : u = 0
  · simp [hu]
  have hu' : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
  simpa [hu, zero_pow hu'] using pt_smul (0 : R) 0 u

/-- Recover a polynomial with bounded support from its coefficients in the box. -/
def poly (v : Box d → R) : MvPolynomial I R :=
  ∑ u : Box d, monomial u.val (v u)

lemma coeff_poly (v : Box d → R) (u : Box d) : coeff u.val (poly v) = v u := by
  classical
  simp [poly, coeff_sum, coeff_monomial, val_injective.eq_iff]

lemma coeff_poly_eq_zero (v : Box d → R) {m : I →₀ ℕ} (hm : ¬ m ≤ d) : coeff m (poly v) = 0 := by
  classical
  rw [poly, coeff_sum_apply]
  exact Finset.sum_eq_zero fun u _ => by
    rw [coeff_monomial_apply, ite_eq_right]
    exact fun h => hm (h ▸ u.le)

lemma poly_coeff {f : MvPolynomial I R} (hf : ∀ m, ¬ m ≤ d → coeff m f = 0) :
    poly (fun u : Box d => coeff u.val f) = f := by
  ext m
  change coeff m (poly fun u => coeff u.val f) = coeff m f
  by_cases hm : m ≤ d
  · exact coeff_poly _ ⟨m, hm⟩
  · rw [coeff_poly_eq_zero _ hm, hf _ hm]

lemma eval₂Hom_poly (v : Box d → R) (f : R →+* S) (x : I → S) :
    eval₂Hom f x (poly v) = (fun u => f (v u)) ⬝ᵥ pt d x := by
  simp only [poly, map_sum, eval₂Hom_monomial]; rfl

lemma eval_poly (v : Box d → R) (x : I → R) :
    eval x (poly v) = v ⬝ᵥ pt d x :=
  eval₂Hom_poly _ (.id _) _

lemma poly_eq (v : Box d → R) :
    poly v = (fun u => C (v u)) ⬝ᵥ pt d X := by
  simp only [poly, monomial_eq]; rfl

lemma eq_of_pt {v w : Box d → R}
    (h : (fun u => C (v u)) ⬝ᵥ pt d X = (fun u => C (w u)) ⬝ᵥ pt d X) : v = w := by
  rw [← poly_eq, ← poly_eq] at h
  ext u
  rw [← coeff_poly v u, h, coeff_poly]

lemma matrix_ext {M N : Matrix (Box d) (Box d) R}
    (h : (M.map C) *ᵥ pt d X = (N.map C) *ᵥ pt d X) : M = N :=
  Matrix.ext fun u v => congrFun (eq_of_pt (v := M u) (w := N u) (congrFun h u)) v

/-- Matrix of x ↦ a+c*x, without the scalar twist. -/
def raw (d : I →₀ ℕ) (c : R) (a : I → R) : Matrix (Box d) (Box d) R :=
  .of fun u v => coeff v.val (translate a (monomial u.val 1)) * c ^ v.val.degree

lemma raw_apply (c : R) (a : I → R) (u v : Box d) :
    raw d c a u v =
      u.val.choose v.val * ((u.val - v.val).prod fun i n => a i ^ n) * c ^ v.val.degree := by
  simp [raw, coeff_translate_monomial]

lemma map_raw (f : R →+* S) (c : R) (a : I → R) :
    (raw d c a).map f = raw d (f c) (fun i => f (a i)) := by
  ext u v
  simp [raw_apply, Finsupp.prod]

lemma raw_mulVec_pt (c : R) (a x : I → R) :
    raw d c a *ᵥ pt d x = pt d (a + c • x) := by
  ext u
  let p := translate a (monomial u.val 1)
  have hp : poly (fun v : Box d => coeff v.val p) = p := by
    apply poly_coeff
    intro m hm
    have : ¬ m ≤ u.val := fun h => hm (h.trans u.le)
    simp [p, coeff_translate_monomial, Finsupp.choose_eq_zero_iff.mpr this]
  have h := congrArg (eval (c • x)) hp
  rw [eval_poly] at h
  unfold p at h
  rw [eval_translate, eval_monomial, one_mul] at h
  unfold Matrix.mulVec dotProduct
  simp only [dotProduct, pt_smul] at h
  simpa only [raw, Matrix.of_apply, mul_assoc] using! h

lemma mul_raw (c : R) (a : I → R) (c' : R) (a' : I → R) :
    raw d c a * raw d c' a' = raw d (c*c') (a + c • a') := by
  apply matrix_ext
  rw [Matrix.map_mul, map_raw, map_raw, map_raw, ← Matrix.mulVec_mulVec]
  rw [raw_mulVec_pt, raw_mulVec_pt, raw_mulVec_pt]
  congr 1
  ext
  simp [mul_assoc, add_assoc]

lemma raw_diag (c : R) :
    raw d c 0 = Matrix.diagonal (fun u => c ^ u.val.degree) := by
  classical
  ext u v
  by_cases h : u = v <;>
    simp [raw, coeff_monomial, val_injective.eq_iff, h]

@[simp] lemma raw_one : raw d (1 : R) 0 = 1 := by
  ext
  simp [raw_diag, Matrix.diagonal_apply, Matrix.one_apply]

lemma raw_const (a : I → R) (x : Box d → R) :
    raw d 0 a *ᵥ x = x 0 • pt d a := by
  rw [show raw d 0 a = raw d 0 a * raw d 0 0 by simp [mul_raw],
    ← Matrix.mulVec_mulVec]
  have h : raw d 0 0 *ᵥ x = x 0 • pt d 0 := by
    ext u
    rw [raw_diag, Matrix.mulVec_diagonal]
    by_cases hu : u = 0
    · simp [hu]
    have : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
    simp [hu, zero_pow this]
  rw [h, Matrix.mulVec_smul, raw_mulVec_pt, zero_smul, add_zero]

/-- The degree box itself supplies integral probes. -/
def grid (u : Box d) (i : I) : ℤ := u.val i

lemma eq_zero_of_pt [IsDomain R] [Infinite R] {v : Box d → R}
    (h : ∀ x, v ⬝ᵥ pt d x = 0) : v = 0 := by
  have hp : poly v = 0 := MvPolynomial.funext fun x => by rw [eval_poly, h, map_zero]
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]

private lemma eq_zero_of_grid [Finite I] {v : Box d → ℤ}
    (h : ∀ u : Box d, v ⬝ᵥ pt d (grid u) = 0) : v = 0 := by
  have hp : poly v = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun i => Finset.Icc 0 (d i : ℤ))
    · intro i
      rw [Int.card_Icc]
      suffices degreeOf i (poly v) ≤ d i by omega
      apply degreeOf_le_iff.mpr
      intro m hm
      have : m ≤ d := by
        by_contra hmd; exact (mem_support_iff.mp hm) (coeff_poly_eq_zero _ hmd)
      exact this i
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      let m : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (x i).toNat
      have hm : m ≤ d := by
        intro i
        simpa [m] using Int.toNat_le.mpr (hx i).2
      have hg : grid (d := d) ⟨m, hm⟩ = x := by
        ext i; simpa [grid, m] using Int.toNat_of_nonneg (hx i).1
      rw [eval_poly, ← hg]
      exact h _
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]

lemma probe_det [Finite I] :
    (Matrix.of fun u v : Box d => raw d 1 (grid u) ⊤ v).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let r (v : Box d) : Box d := ⟨d - v.val, tsub_le_self⟩
  have hr : Function.Involutive r := fun v => Box.ext (tsub_tsub_cancel_of_le v.le)
  let y (v : Box d) := (d.choose (r v).val : ℤ) * x (r v)
  have hy : y = 0 := by
    apply eq_zero_of_grid
    intro u
    rw [dotProduct, ← Equiv.sum_comp (hr.toPerm r)]
    refine Eq.trans ?_ (congrFun hx' u)
    apply Finset.sum_congr rfl
    intro v _
    change ((d.choose (r (r v)).val : ℤ) * x (r (r v))) * pt d (grid u) (r v) =
      raw d 1 (grid u) ⊤ v * x v
    rw [hr, mul_right_comm, raw_apply, one_pow, mul_one]
    rfl
  apply hx
  ext v
  have hv : (d.choose v.val : ℤ) * x v = 0 := by
    simpa [y, hr v] using congrFun hy (r v)
  have : (d.choose v.val : ℤ) ≠ 0 := by
    exact_mod_cast Finsupp.choose_ne_zero_iff.mpr v.le
  exact (mul_eq_zero.mp hv).resolve_left this

variable [Finite I]

def rep (d : I →₀ ℕ) : AffRep I (Box d) where
  mat {R} _ c a := (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a
  map_mat f c a := by
    rw [← map_inv]
    change _ = (f ↑(c⁻¹)) ^ d.degree • raw d (f c) _
    rw [← map_raw f]
    ext u v
    simp
  mat_one := by simp
  mul_mat c a c' a' := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_raw, smul_smul, mul_inv, Units.val_mul, mul_pow]
    rfl
  reader := ⊤
  read_mat c x := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, raw_diag, Matrix.mulVec_diagonal,
      smul_eq_mul, val_top, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  probe := grid
  probe_det := by simpa using probe_det (d := d)

lemma mat_eq (c : Rˣ) (a : I → R) :
    (rep d).mat c a = (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a := rfl

lemma raw_eq (c : Rˣ) (a : I → R) :
    raw d (c : R) a = (c : R) ^ d.degree • (rep d).mat c a := by
  rw [mat_eq, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

lemma mat_mulVec_origin (c : Rˣ) (a : I → R) :
    (rep d).mat c a *ᵥ Pi.single 0 1 = (↑(c⁻¹) : R) ^ d.degree • pt d a := by
  rw [mat_eq, Matrix.smul_mulVec, ← pt_zero, raw_mulVec_pt, smul_zero, add_zero]

/-- Cube containing all monomials up to a total degree cutoff. -/
def cube (I : Type) [Finite I] (k : ℕ) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k

@[simp] lemma cube_apply (k : ℕ) (i : I) : cube I k i = k := by simp [cube]

lemma poly_coeff_cube {k : ℕ} {f : MvPolynomial I R} (hf : f.totalDegree ≤ k) :
    poly (fun u : Box (cube I k) => coeff u.val f) = f := by
  apply poly_coeff
  intro m hm
  by_contra h
  apply hm
  intro i
  rw [cube_apply]
  exact (Finsupp.le_degree i m).trans ((le_totalDegree (mem_support_iff.mpr h)).trans hf)

instance {k : ℕ} [NeZero k] [Nonempty I] : Nontrivial (Box (cube I k)) := by
  refine ⟨⊤, 0, fun h => NeZero.ne k ?_⟩
  simpa using DFunLike.congr_fun (congrArg val h) (Classical.ofNonempty : I)

omit [Finite I] in
lemma map_dot_raw (f : R →+* S) (v w : Box d → R) (c : R) (a : I → R) :
    f (v ⬝ᵥ raw d c a *ᵥ w) =
      (fun i => f (v i)) ⬝ᵥ raw d (f c) (fun i => f (a i)) *ᵥ (fun i => f (w i)) := by
  rw [RingHom.map_dotProduct, ← map_raw]
  congr 1
  exact funext (f.map_mulVec _ _)

omit [Finite I] in
lemma dot_raw_eq_zero [IsDomain R] {v w : Box d → R}
    {s t : Set R} (hs : s.Infinite) (ht : t.Infinite)
    (h : ∀ c ∈ s, ∀ a, (∀ i, a i ∈ t) → v ⬝ᵥ raw d c a *ᵥ w = 0)
    (c : R) (a : I → R) : v ⬝ᵥ raw d c a *ᵥ w = 0 := by
  let p : MvPolynomial (Option I) R :=
    (fun i => C (v i)) ⬝ᵥ raw d (X none) (fun i => X (some i)) *ᵥ (fun i => C (w i))
  have he (x : Option I → R) :
      eval x p = v ⬝ᵥ raw d (x none) (fun i => x (some i)) *ᵥ w := by simp [p, map_dot_raw]
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (Option.elim · s (fun _ => t)) (by rintro (_|i); exact hs; exact ht)
    intro x hx
    rw [he, map_zero]
    exact h _ (hx none (Set.mem_univ _)) _ fun i => hx (some i) (Set.mem_univ _)
  simpa only [hp, map_zero] using! (he (Option.elim · c a)).symm

end Box
end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.TorusData
section

/-!
# Period, finite-level Galois and splitting data

The period matrix is in the direction from the Betti to de Rham vectors.
Under a finite-place embedding compatible with small p-adic logarithms, we compare
with the split data in which the torus points are all 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Matrix

variable {K : IntermediateField ℚ ℂ} {I B : Type}

/-- Compare to trivial logarithms at a chosen finite-place embedding. -/
structure LogData.Split (L : LogData K I) (p : ℕ) [Fact p.Prime] (n : ℕ) where
  tau : qbar →+* ℂ_[p]
  ell : I → ℂ_[p]
  shift : I → ZMod n
  small (i : I) : ‖ell i‖ < ((p : ℝ) ^ 4)⁻¹
  exp_ell (i : I) : NormedSpace.exp (ell i) = tau (L.alpha i)
  root (i : I) : tau (L.root n i) =
    NormedSpace.exp (ell i / (n : ℂ_[p])) * tau (tateChar n (shift i))
  coprime : n.Coprime p

namespace AffRep

variable [Fintype B] [DecidableEq B] (A : AffRep I B) (L : LogData K I)

def period : GL B ℂ := A.gl tatePeriodUnit L.ell

def gal (n : ℕ) : GK K →* GL B (ZMod n) where
  toFun σ := A.gl (modCyc n σ) (L.kum n σ)
  map_one' := by simp
  map_mul' σ τ := by rw [Subgroup.coe_mul, map_mul, LogData.kum_mul, mul_gl]

theorem gal_apply (n : ℕ) (σ : GK K) :
    A.gal L n σ = A.gl (modCyc n σ) (L.kum n σ) := rfl

theorem isLocallyConstant_gal [Finite I] (n : ℕ) :
    IsLocallyConstant (A.gal L n) := by
  have h := L.isLocallyConstant_kum n
  have h' := isLocallyConstant_modCyc n
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro σ
  filter_upwards [h σ, (continuous_subtype_val.tendsto σ).eventually (h' σ)] with τ hτ hτ'
  rw [gal_apply, gal_apply, hτ, hτ']

theorem map_gal {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (A.gal L n σ) = A.gal L m σ := by
  rw [gal_apply, gal_apply, map_gl]
  congr 1
  · exact Units.ext (cast_modCyc h _)
  · exact funext fun _ => L.cast_kum h _ _

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Trial
section

/-!
# Setup of a hypothetical counterexample

We reduce the local law to excluding a single kind of configuration. It includes
a sequence of bad polynomials. We will use these as de Rham rows on the monomial
representation; they almost kill the evaluation vector at the p-adic log.

Convenient harmless features: row zeroes in the constant coordinate (multiply
by a variable); and a height budget tending to infinity so all constants can
be absorbed into it.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Filter
open Real (exp)
open Box

variable {I : Type} [Fintype I]

structure Trial (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) (d : I →₀ ℕ) where
  logData : LogData K I
  independent : ∀ e : I → ℤ, ∏ i, logData.alpha i ^ e i = 1 → e = 0
  z : I → ℂ_[p]
  tau : qbar →+* ℂ_[p]
  small (i : I) : ‖z i‖ < ((p : ℝ)^4)⁻¹
  exp_z (i : I) : NormedSpace.exp (z i) = tau (logData.alpha i)
  b : ℕ → ℝ
  tendsto_b : Tendsto b atTop atTop
  f : ℕ → Box d → ℤ
  f_ne (m) : f m ≠ 0
  f_zero (m) : f m 0 = 0
  f_bound (m u) : ‖f m u‖ ≤ exp (b m)
  tiny (C : ℝ) : ∀ᶠ m in atTop, ‖(fun i => (f m i : ℂ_[p])) ⬝ᵥ pt d z‖ ≤ exp (-(C * b m))

namespace Trial

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ ℂ} {d : I →₀ ℕ}
variable (T : Trial p K d)

def row (R : Type) [CommRing R] (m : ℕ) : Box d → R := fun i => T.f m i

lemma row_apply (R : Type) [CommRing R] (m : ℕ) (i : Box d) :
    T.row R m i = T.f m i := rfl

lemma map_row {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (i : Box d) :
    f (T.row R m i) = T.row S m i := by simp [row_apply]

lemma row_ne (R : Type) [CommRing R] [CharZero R] (m : ℕ) : T.row R m ≠ 0 := by
  intro h
  apply T.f_ne
  ext i; simpa [row_apply] using congrFun h i

@[simp] lemma row_zero (R : Type) [CommRing R] (m : ℕ) : T.row R m 0 = 0 := by
  simp [row_apply, f_zero]

/-- Period of the box representation. -/
def P := (rep d).period T.logData

include hp in
private lemma radius_le : ((p : ℝ)^4)⁻¹ ≤ PadicComplex.expRadius p := by
  refine le_trans ?_ (PadicComplex.inv_p_le_expRadius p)
  have : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  exact inv_anti₀ (by positivity) (le_self_pow₀ this.le (by decide))

lemma norm_z_lt_one (i : I) : ‖T.z i‖ < 1 :=
  (T.small i).trans (radius_le.trans_lt (PadicComplex.expRadius_lt_one p))

lemma exists_split (n : ℕ) (hn : n.Coprime p) :
    ∃ S : T.logData.Split p n, S.tau = T.tau ∧ S.ell = T.z := by
  have : NeZero n := by
    refine ⟨fun h => ?_⟩
    subst n; exact hp.out.ne_one (by simpa using hn)
  have hnorm : ‖(n : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact hn.symm
  suffices h : ∀ i, ∃ s, T.tau (T.logData.root n i) =
      NormedSpace.exp (T.z i / n) * T.tau (tateChar n s) by
    choose shift hs using h
    exact ⟨⟨_, _, shift, T.small, T.exp_z, hs, hn⟩, rfl, rfl⟩
  intro i
  have hi : ‖T.z i / (n : ℂ_[p])‖ < PadicComplex.expRadius p := by
    rw [norm_div, hnorm, div_one]; exact (T.small i).trans_le radius_le
  have h : (T.tau (T.logData.root n i) / NormedSpace.exp (T.z i / n)) ^ n = 1 := by
    rw [div_pow, ← PadicComplex.LogTheory.exp_nat_mul hi, ← map_pow,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), LogData.root_pow, exp_z]
    simp
  obtain ⟨s, -, hs⟩ := ((isPrimitiveRoot_tateRoot n).map_of_injective
    T.tau.injective).eq_pow_of_pow_eq_one h
  exact ⟨s, by rw [tateChar_natCast, map_pow, hs,
    mul_div_cancel₀ _ (PadicComplex.exp_ne_zero hi)]⟩

private lemma exists_log (a : I → ℂ_[p]) (ha : ∀ i, IsAlgebraic ℚ (a i)) (hn : ∀ i, a i ≠ 0) :
    ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧
      ∃ (L : LogData K I) (tau : qbar →+* ℂ_[p]), ∀ i, tau (L.alpha i) = a i := by
  let F := algebraicClosure ℚ ℂ_[p]
  have : IsAlgClosure ℚ F := algebraicClosure.isAlgClosure ..
  let e := IsAlgClosure.equiv ℚ qbar F
  let tau := (F.val.comp e.toAlgHom).toRingHom
  let α (i : I) := e.symm ⟨_, mem_algebraicClosure_iff.mpr (ha i)⟩
  have he (i : I) : tau (α i) = a i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let K := IntermediateField.adjoin ℚ (Set.range (fun i => (α i : ℂ)))
  have hK : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact (α i).property
  refine ⟨K, @NumberField.mk _ _ _ hK, ⟨α, ?_, fun i => Complex.log (α i), ?_⟩, tau, he⟩
  · exact fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · intro i; refine Complex.exp_log fun h => hn i ?_
    have : α i = 0 := Subtype.ext h
    rw [← he, this, map_zero]

open MvPolynomial

private lemma bad_step [Nonempty I] (z : I → ℂ_[p]) (hz : ∀ i, ‖z i‖ ≤ 1) (k : ℕ)
    (h : ∀ C : ℝ, 0 < C → ∃ H : ℝ, 2 ≤ H ∧ ∃ A : MvPolynomial I ℤ, A ≠ 0 ∧
      A.totalDegree ≤ k ∧ (∀ m, ‖A.coeff m‖ ≤ H) ∧ ‖aeval z A‖ < H ^ (-C))
    (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, r ≤ b ∧ ∃ f : Box (cube I (k+1)) → ℤ, f ≠ 0 ∧ f 0 = 0 ∧
      (∀ u, ‖f u‖ ≤ exp b) ∧ ‖(fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z‖ ≤ exp (-(r*b)) := by
  classical
  let s := 1 + r / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  obtain ⟨H, hH, A, hA, hd, ha, hv⟩ := h (r * s) (by positivity)
  have hH' : 0 < H := by linarith
  have hl := Real.log_le_log (by norm_num) hH
  let i : I := Classical.ofNonempty
  have hdeg : totalDegree (X i * A) ≤ k + 1 := by
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_X, add_comm]
    omega
  let f (u : Box (cube I (k+1))) := coeff u.val (X i * A)
  have hf : poly f = X i * A := poly_coeff_cube hdeg
  refine ⟨s * Real.log H, ?_, f, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s))
    unfold s; rw [add_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  · intro h0
    apply mul_ne_zero (X_ne_zero i) hA
    rw [← hf, h0]
    simp [poly]
  · simp [f, coeff_X_mul_apply]
  · intro u
    have : H ≤ exp (s * Real.log H) := by
      rw [← Real.log_le_iff_le_exp hH']
      exact le_mul_of_one_le_left (by linarith) hs
    unfold f; rw [coeff_X_mul_apply]
    split
    · exact (ha _).trans this
    · rw [norm_zero]; positivity
  · have he : aeval z (poly f) = (fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z := by
      simpa using! eval₂Hom_poly f (algebraMap ℤ ℂ_[p]) z
    rw [← he, hf, map_mul, aeval_X, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hz i)).trans (hv.le.trans ?_)
    rw [Real.rpow_def_of_pos hH', mul_comm, neg_mul, mul_assoc]

end Trial

theorem localLaw_of_no_trial
    (h : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) [NumberField K]
        (I : Type) [Fintype I] [DecidableEq I] (d : I →₀ ℕ) [Nontrivial (Box d)],
        Trial p K d → False) :
    LocalLaw := by
  intro p hp s hs a ha hsmall hind k _
  by_contra! hbad
  have hrad i := (hsmall i).trans_le Trial.radius_le
  have hn (i) : a i ≠ 0 := by
    have := (hrad i).trans (PadicComplex.expRadius_lt_one p)
    intro he; simp [he] at this
  obtain ⟨K, hK, L, tau, he⟩ := Trial.exists_log a ha hn
  let z := PadicComplex.log ∘ a
  have hz (i) : ‖z i‖ < ((p : ℝ) ^ 4)⁻¹ :=
    (PadicComplex.norm_log (hrad i)).trans_lt (hsmall i)
  have hz' (i) : ‖z i‖ ≤ 1 :=
    (hz i).le.trans (Trial.radius_le.trans (PadicComplex.expRadius_lt_one p).le)
  have : NeZero s := ⟨hs.ne'⟩
  choose b hb f hf hf0 hfbd hv using
    (fun m : ℕ => Trial.bad_step z hz' k hbad (m+1) (by positivity))
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine h p K _ (cube _ (k+1)) ⟨L, ?_, z, tau, hz, ?_, b, tendsto_atTop_mono hb hlim,
    f, hf, hf0, hfbd, ?_⟩
  · intro e heq
    apply hind
    simpa only [map_prod, map_zpow₀, he, map_one] using congrArg tau heq
  · intro i; rw [he]; exact PadicComplex.exp_log (hrad i)
  · intro C
    filter_upwards [hlim.eventually (eventually_ge_atTop C)] with m hm
    exact (hv m).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hm
      (le_trans (by positivity) (hb m)))))

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Horizontal
section

/-!
# Horizontal directions

For a hypothetical trial sequence we define a submodule W of the Betti lattice:
those vectors whose periods are always very nearly killed by the de Rham rows.
The rigidity argument will imply a certain invariance (`Stable`) of this lattice.
From it we derive

* W is exactly killed by all these rows in the tail (ultrafilter sense),
* the constant coordinate vanishes everywhere on W,
* the augmented lattice W' (adding the constant direction) has useful stability properties.

We need W at the good evaluation to get many separated planes;
we need W' at terminal evaluations to get few planes. The transition to W'
can be made after a local bridge: after p-adic splitting change of coordinates,
our row already very nearly kills W'. The stability of W' is what ensures that
on return to archimedean places we won't lose this gain.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Filter Matrix Box
open Real (exp)

section Cast

variable {A B : Type}

/-- Cast an integral vector. -/
def ivec (R : Type) [CommRing R] : (B → ℤ) →+ (B → R) where
  toFun v i := v i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable (R : Type) [CommRing R]

lemma ivec_apply (v : B → ℤ) (i : B) : ivec R v i = v i := rfl

lemma ivec_int (v : B → ℤ) : ivec ℤ v = v := by ext; simp [ivec_apply]

lemma ivec_single [DecidableEq B] (i : B) (x : ℤ) :
    ivec R (Pi.single i x) = Pi.single i (x : R) := by
  ext j
  by_cases h : j = i <;> simp [ivec_apply, h]

lemma ivec_dot [Fintype B] (x y : B → ℤ) :
    ivec R x ⬝ᵥ ivec R y = (x ⬝ᵥ y : ℤ) := by
  simp [ivec_apply, dotProduct]

lemma ivec_mulVec [Fintype B] (M : Matrix A B ℤ) (x : B → ℤ) :
    ivec R (M *ᵥ x) = M.map (Int.castRingHom R) *ᵥ ivec R x :=
  funext ((Int.castRingHom R).map_mulVec M x)

variable {R} [Fintype B]

def Kills (W : Submodule ℤ (B → ℤ)) (f : B → R) : Prop :=
  ∀ x ∈ W, f ⬝ᵥ ivec R x = 0

lemma kills_ivec (W : Submodule ℤ (B → ℤ)) (f : B → ℤ)
    (h : ∀ x ∈ W, f ⬝ᵥ x = 0) : Kills W (ivec R f) :=
  fun x hx => by rw [ivec_dot, h x hx, Int.cast_zero]

end Cast

namespace Trial

/-- Our tail filter. -/
def tail : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

instance : tail.NeBot := by unfold tail; infer_instance

lemma tail_le : tail ≤ atTop := Ultrafilter.of_le atTop

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ}
variable (T : Trial p K d)

lemma tail_b : Tendsto T.b tail atTop := T.tendsto_b.mono_left tail_le

private lemma absorb (A C : ℝ) :
    ∀ᶠ m in tail, A * exp (-((C+1)*T.b m)) ≤ exp (-(C*T.b m)) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp T.tail_b).eventually
    (eventually_ge_atTop A)] with m hm
  apply le_trans (mul_le_mul_of_nonneg_right (show A ≤ exp (T.b m) from hm) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_mul]
  exact le_of_eq (congrArg exp (by ring))

def horizontal : Submodule ℂ (Box d → ℂ) := {
  carrier := {x | ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ x‖ ≤ exp (-(C*T.b m))}
  zero_mem' _ := Eventually.of_forall fun _ => by simpa using (Real.exp_pos _).le
  , add_mem' {x y} hx hy C := by
    filter_upwards [hx (C+1), hy (C+1), T.absorb 2 C] with m hm hn hb
    rw [mulVec_add, dotProduct_add]
    exact (norm_add_le _ _).trans ((add_le_add hm hn).trans (by rwa [← two_mul]))
  smul_mem' c x hx C := by
    filter_upwards [hx (C+1), T.absorb ‖c‖ C] with m hm hb
    rw [mulVec_smul, dotProduct_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans hb }

/-- Horizontal lattice. -/
def W : Submodule ℤ (Box d → ℤ) :=
  Submodule.comap (ivec ℂ).toIntLinearMap (T.horizontal.restrictScalars ℤ)

lemma mem_W (x : Box d → ℤ) : x ∈ T.W ↔
    ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ ≤ exp (-(C*T.b m)) := Iff.rfl

lemma separation {x : Box d → ℤ} (hx : x ∉ T.W) :
    ∃ C, ∀ᶠ m in tail, exp (-(C*T.b m)) ≤ ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ := by
  rw [mem_W, not_forall] at hx
  obtain ⟨C, h⟩ := hx
  unfold tail at h
  exact ⟨C, (Ultrafilter.eventually_not.mpr h).mono fun m hm => (not_le.mp hm).le⟩

/-- Stability under a Zariski dense set. -/
def Stable : Prop :=
  ∃ s t : Set ℤ, s.Infinite ∧ t.Infinite ∧
    ∀ c ∈ s, ∀ a : I → ℤ, (∀ i, a i ∈ t) →
      ∀ x ∈ T.W, raw d c a *ᵥ x ∈ T.W

variable {T} {R : Type} [CommRing R] [IsDomain R] [CharZero R]

lemma Stable.kills_raw (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : R) (a : I → R) : Kills T.W (f ᵥ* raw d c a) := by
  obtain ⟨s, t, hs, ht, hw⟩ := h
  intro x hx
  rw [← dotProduct_mulVec]
  have hi : Function.Injective (Int.castRingHom R) := Int.cast_injective
  refine dot_raw_eq_zero (hs.image hi.injOn) (ht.image hi.injOn) ?_ c a
  rintro _ ⟨c, hc, rfl⟩ a ha
  choose b hb hb' using ha
  rw [← funext hb', ← map_raw, ← ivec_mulVec]
  exact hf _ (hw c hc b hb x hx)

lemma Stable.kills_mat (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : Rˣ) (a : I → R) : Kills T.W (f ᵥ* (rep d).mat c a) := by
  intro x hx
  rw [mat_eq, vecMul_smul, smul_dotProduct, h.kills_raw hf _ _ _ hx, smul_zero]

private lemma Stable.inverse_mem (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    (T.P⁻¹).val *ᵥ ivec ℂ x ∈ T.horizontal := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ (Box d)).surjective f
  have hv : Kills T.W v := fun y hy => (Submodule.mem_dualAnnihilator _).mp hf _ hy
  change v ⬝ᵥ _ = 0
  rw [dotProduct_mulVec, P, AffRep.period, AffRep.inv_gl, AffRep.val_gl]
  exact h.kills_mat hv _ _ _ hx

private lemma Stable.eventually_dot_eq_zero (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    ∀ᶠ m in tail, T.f m ⬝ᵥ x = 0 := by
  filter_upwards [h.inverse_mem hx 1, T.tail_b.eventually (eventually_gt_atTop 0)] with m hm hb
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec, show T.row ℂ m = ivec ℂ (T.f m) by rfl,
    ivec_dot, one_mul, Complex.norm_intCast] at hm
  have hlt := hm.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  by_contra hn
  apply hlt.not_ge
  exact_mod_cast Int.one_le_abs hn

lemma Stable.eventually_kills (h : T.Stable) :
    ∀ᶠ m in tail, ∀ x ∈ T.W, T.f m ⬝ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := isNoetherian_def.mp inferInstance T.W
  have : ∀ᶠ m in tail, ∀ x : s, T.f m ⬝ᵥ x.val = 0 :=
    eventually_all.mpr fun x =>
      h.eventually_dot_eq_zero (hs ▸ Submodule.subset_span x.property)
  filter_upwards [this] with m hm
  rw [← hs]
  change Submodule.span ℤ _ ≤ LinearMap.ker (dotProductEquiv ℤ (Box d) (T.f m))
  exact Submodule.span_le.mpr fun x hx => hm ⟨x, hx⟩

lemma Stable.zero_coord (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) : x 0 = 0 := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  have hf : Kills T.W (T.f m) := fun y hy => by rw [ivec_int]; exact hm _ hy
  by_contra hn
  apply T.f_ne m
  apply eq_zero_of_pt
  intro a
  have := h.kills_raw hf 0 a x hx
  rw [ivec_int, ← dotProduct_mulVec, raw_const, dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hn

variable (T)

def zap : (Box d → ℤ) →ₗ[ℤ] (Box d → ℤ) :=
  LinearMap.id - (LinearMap.single ℤ (fun _ : Box d => ℤ) 0).comp (LinearMap.proj 0)

/-- W plus the constant direction (in the stable situation). -/
def W' : Submodule ℤ (Box d → ℤ) := T.W.comap zap

lemma mem_W' (x : Box d → ℤ) : x ∈ T.W' ↔ x - Pi.single 0 (x 0) ∈ T.W := Iff.rfl

lemma single_mem_W' (a : ℤ) : Pi.single 0 a ∈ T.W' := by simp [mem_W']

variable {T}

lemma Stable.W_le_W' (h : T.Stable) : T.W ≤ T.W' := by
  intro x hx
  simpa [mem_W', h.zero_coord hx] using hx

omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_iff (h : T.Stable) (f : Box d → R) :
    Kills T.W' f ↔ Kills T.W f ∧ f 0 = 0 := by
  constructor
  · intro hf
    exact ⟨fun x hx => hf _ (h.W_le_W' hx),
      by simpa [ivec_single] using hf _ (T.single_mem_W' 1)⟩
  · rintro ⟨hf, h0⟩ x hx
    simpa [ivec_single, h0] using hf _ ((T.mem_W' x).mp hx)

omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_zap (h : T.Stable) {f : Box d → R} (hf : Kills T.W f) :
    Kills T.W' (f - Pi.single 0 (f 0)) := by
  rw [h.kills_W'_iff]
  refine ⟨fun x hx => ?_, by simp⟩
  rw [sub_dotProduct, hf x hx, single_dotProduct, ivec_apply, h.zero_coord hx]
  simp

lemma Stable.kills_W'_mat (h : T.Stable) {f : Box d → R}
    (hf : Kills T.W' f) (c : Rˣ) :
    Kills T.W' (f ᵥ* (rep d).mat c 0) := by
  rw [h.kills_W'_iff] at *
  refine ⟨h.kills_mat hf.1 _ _, ?_⟩
  rw [mat_eq, raw_diag, vecMul_smul, Pi.smul_apply, vecMul_diagonal, hf.2, zero_mul, smul_zero]

lemma Stable.exists_nonzero_kills (h : T.Stable) :
    ∃ f : Box d → ℂ, f ≠ 0 ∧ Kills T.W' f := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  exact ⟨T.row ℂ m, T.row_ne ℂ m, (h.kills_W'_iff _).mpr
    ⟨kills_ivec _ _ hm, T.row_zero _ _⟩⟩

variable (T)

lemma free_W' : Module.Free ℤ ((Box d → ℤ) ⧸ T.W') := by
  let f := (T.horizontal.mkQ.toAddMonoidHom.comp
    ((ivec ℂ).comp zap.toAddMonoidHom)).toIntLinearMap
  have hf : T.W' = LinearMap.ker f := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero T.horizontal (x := ivec ℂ (zap x))).symm
  rw [hf]
  have : Module.IsTorsionFree ℤ ((Box d → ℂ) ⧸ T.horizontal) := Module.IsTorsionFree.trans ℂ
  have : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv f.quotKerEquivRange.symm

end Trial

section Frame

variable {B : Type} [Fintype B] [DecidableEq B] {W : Submodule ℤ (B → ℤ)} {r : ℕ}

/-- A quotient lattice coordinate system. -/
structure Frame (W : Submodule ℤ (B → ℤ)) (r : ℕ) where
  proj : Matrix (Fin r) B ℤ
  lift : Matrix B (Fin r) ℤ
  proj_lift : proj * lift = 1
  ker (x) : proj *ᵥ x = 0 ↔ x ∈ W

lemma Frame.exists_of_free (W : Submodule ℤ (B → ℤ)) [Module.Free ℤ ((B → ℤ) ⧸ W)] :
    ∃ r, Nonempty (Frame W r) := by
  have : Module.Finite ℤ ((B → ℤ) ⧸ W) := Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  let e := (Module.finBasis ℤ ((B → ℤ) ⧸ W)).equivFun
  let f := e.toLinearMap.comp W.mkQ
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id
    (e.surjective.comp W.mkQ_surjective)
  refine ⟨_, ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    change e (Submodule.Quotient.mk x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Submodule.Quotient.mk_eq_zero]

variable (F : Frame W r) {R : Type} [CommRing R]

omit [DecidableEq B] in
lemma Frame.kills (κ : Fin r → R) :
    Kills W (κ ᵥ* F.proj.map (Int.castRingHom R)) := by
  intro x hx
  rw [← dotProduct_mulVec, ← ivec_mulVec, (F.ker x).mpr hx, map_zero, dotProduct_zero]

lemma Frame.factor {f : B → R} (hf : Kills W f) :
    ∃ κ, f = κ ᵥ* F.proj.map (Int.castRingHom R) := by
  use f ᵥ* F.lift.map (Int.castRingHom R)
  have h (x : B → ℤ) := hf (x - F.lift *ᵥ (F.proj *ᵥ x)) ((F.ker _).mp (by
    rw [mulVec_sub, mulVec_mulVec, F.proj_lift, one_mulVec, sub_self]))
  ext i
  specialize h (Pi.single i 1)
  rw [map_sub, ivec_mulVec, ivec_mulVec, ivec_single, dotProduct_sub, dotProduct_mulVec,
    dotProduct_mulVec] at h
  simpa [sub_eq_zero] using h

end Frame

lemma Trial.exists_frame {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
    {I : Type} [Fintype I] {d : I →₀ ℕ} (T : Trial p K d) :
    ∃ r, Nonempty (Frame T.W' r) :=
  have := T.free_W'
  Frame.exists_of_free T.W'

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end
end
