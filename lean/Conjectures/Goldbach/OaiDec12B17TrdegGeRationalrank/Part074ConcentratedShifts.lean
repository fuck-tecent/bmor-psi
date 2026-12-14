import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part094Lehmer
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part002ConcentrationSpec
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part016CalibrationGrid
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part040PoweredLocus
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part041TangentDimension
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part062JointWeights

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer.BoundedRelations
section

-- For the private Kummer and character helpers.

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

open OAI.NumberTheory.Transcendence.Schanuel IntermediateField

variable {L : ℕ}

section Descent

open OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer Orbit

variable {ι : Type} [Fintype ι] {a : ι → ℂ}
variable {F : IntermediateField ℚ ℂ} {R : ℕ}

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
private lemma root_character {ι : Type*} [Fintype ι] (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] {n : ℕ} [NeZero n]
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

private lemma rootFix_commute {F : Type*} [Field F] (L : Type*) [Field L] [Algebra F L] (y : L) (h : ∀ σ : rootFix F L, σ.val y = y)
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

private lemma kummer_hom {ι F : Type*} [Field F] (L : Type*) [Field L] [Algebra F L] (a : ι → F) (b : ι → L) {n : ℕ} [NeZero n] (hb : ∀ i, b i ≠ 0)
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


theorem small_gcd (hL : Nat.Prime L) {t b : ℕ} (ht : 0 < t) (hle : t ≤ L ^ b) (n : ℕ) :
    t.gcd (L ^ n) ∣ L ^ b := by
  obtain ⟨j, -, eq⟩ := (Nat.dvd_prime_pow hL).mp (Nat.gcd_dvd_right t (L ^ n))
  rw [eq]
  apply pow_dvd_pow
  rw [← Nat.pow_le_pow_iff_right hL.one_lt, ← eq]
  exact (Nat.le_of_dvd ht (Nat.gcd_dvd_left ..)).trans hle

lemma pow_invariant {n : ℕ} {x : ℂ} (hx : x ^ n ∈ F) (σ : Gal(ℂ/F)) :
    σ x ^ n = x ^ n := by
  rw [← map_pow]
  exact σ.commutes ⟨_, hx⟩

/-- Descent for powers in the abelian extension. -/
lemma descend {n B : ℕ} {σ : Gal(ℂ/F)}
    (hσ : ∀ z : ℂ, z ^ n = 1 → σ z = z ^ (B + 1))
    {y : ℂ} (hy : y ≠ 0) (hyn : y ^ n ∈ F)
    (h : ∀ τ : rootFix F ℂ, τ.val y = y) :
    ∃ x ∈ F, x ^ n = (y ^ n) ^ B := by
  refine ⟨y ^ (B + 1) / σ y, (Fields.fixed_iff_mem F _).mp ?_, ?_⟩
  · intro τ
    have hroot : (τ y / y) ^ n = 1 := by
      rw [div_pow, pow_invariant hyn, div_self (pow_ne_zero _ hy)]
    have he := hσ _ hroot
    rw [map_div₀, div_pow, div_eq_div_iff (by simp [hy]) (by simp [hy])] at he
    rw [map_div₀, map_pow, rootFix_commute ℂ y h σ τ,
      div_eq_div_iff (by simp [hy]) (by simp [hy]), ← he]
    exact mul_comm _ _
  · rw [div_pow, pow_right_comm y, pow_invariant hyn, pow_succ,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]

lemma expChar {n : ℕ} (hn : 0 < n) (σ : Gal(ℂ/F)) :
    ∃ B : ℕ, ∀ z : ℂ, z ^ n = 1 → σ z = z ^ (B + 1) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
  obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one
    (show σ ζ ^ n = 1 by rw [← map_pow, hζ.pow_eq_one, map_one])
  refine ⟨m + n - 1, fun z hz => ?_⟩
  rw [Nat.sub_add_cancel (by omega), pow_add, hz, mul_one]
  obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← hm, pow_right_comm]

/-- Pure Kummer shifts, obtained by duality. -/
theorem pure_shift (hL : Nat.Prime L) (sep : Separated F a R) (hi : Free a) {N s : ℕ}
    (hs : R ^ (Fintype.card ι + 1) ≤ L ^ s) :
    let D := L ^ s
    let n := L ^ N
    ∀ b : ι → ℂ, (∀ i, b i ^ n = a i) →
      ∀ y : ι → ℂ, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(ℂ/F), (∀ i, σ (b i) = b i * y i ^ (D * D)) ∧
          (∀ m : ℕ, 0 < m → ∀ z : ℂ, z ^ m = 1 → σ z = z) := by
  intro D n b hb y hy
  have hn : 0 < n := pow_pos hL.pos _
  have ha := sep.nz
  let a' (i : ι) : F := ⟨_, sep.mem i⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom ℂ a' b hb0 hb
  let v : ι → rootsOfUnity n ℂ := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ (D * D) ∈ κ.range by
    obtain ⟨σ, hσ⟩ := this
    refine ⟨σ.val, fun i => ?_, σ.property⟩
    rw [mul_comm, ← div_eq_iff (hb0 i), ← hκ, hσ, Pi.pow_apply, rootsOfUnity.coe_pow]
    rfl
  -- Dualize the range problem.
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ _ _).mp
  intro φ hφ
  obtain ⟨e, he, he'⟩ := root_character ℂ ((Units.coeHom ℂ).comp φ)
  change ∀ z, (φ z : ℂ) = ∏ i, ((z i).val : ℂ) ^ e i at he'
  -- The radical with these exponents is fixed over the cyclotomic tower.
  let u := ∏ i, b i ^ e i
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have hun : u ^ n = ∏ i, a i ^ e i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_right_comm, hb]
  have hum : u ^ n ∈ F := by
    rw [hun]
    exact prod_mem fun i _ => pow_mem (sep.mem i) _
  have fixed (σ : rootFix F ℂ) : σ.val u = u := by
    have h := (he' (κ σ)).symm
    simp only [hκ, div_pow, ← map_pow, Finset.prod_div_distrib, ← map_prod] at h
    rw [hφ (κ σ) ⟨_, rfl⟩] at h
    exact (div_eq_one_iff_eq hu).mp h
  -- Descend for every automorphism: n ∣ B * e i * D for every
  -- B as obtained below. Thus raising y i to e i * D returns to
  -- F, and one more D kills this torsion.
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, pow_right_comm, pow_mul, ← pow_mul _ (e i)]
  let ξ := y i ^ (e i * D)
  change ξ ^ D = 1
  have hξ : ξ ^ n = 1 := by unfold ξ; rw [pow_right_comm, hy, one_pow]
  have hξF : ξ ∈ F := by
    apply (Fields.fixed_iff_mem F _).mp
    intro σ
    obtain ⟨B, hc⟩ := expChar hn σ
    obtain ⟨x, hx, hx'⟩ := descend hc hu hum fixed
    have hx'' : x ^ n = ∏ i, a i ^ (e i * B) := by
      simp only [pow_mul, Finset.prod_pow]
      rw [← hun]
      exact hx'
    obtain ⟨t, ht, ht', hden⟩ := sep.denominator hi hx hn _ hx''
    obtain ⟨k, hk⟩ : n ∣ e i * B * D := by
      apply dvd_trans _ (mul_dvd_mul_left _ (small_gcd hL ht (ht'.trans hs) N))
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (hden i) (dvd_mul_left ..)
    rw [hc ξ hξ, pow_succ]
    have : ξ ^ B = 1 := by
      unfold ξ
      rw [← pow_mul, mul_right_comm (e i), hk, pow_mul, hy, one_pow]
    rw [this, one_mul]
  obtain ⟨t, ht, ht', he⟩ := sep.tiny hξF hn 0 (by simp [hξ]) (by simp [hn])
  have hR : R ≤ R ^ (Fintype.card ι + 1) := Nat.le_self_pow (by simp) _
  rw [← orderOf_dvd_iff_pow_eq_one]
  apply dvd_trans _ (small_gcd hL ht (ht'.trans (hR.trans hs)) N)
  exact orderOf_dvd_iff_pow_eq_one.mpr (pow_gcd_eq_one.mpr ⟨he, hξ⟩)

end Descent

lemma add_alg {K : Type} [Field K] [Algebra ℚ K] (F : IntermediateField ℚ K)
    {t : K} (ht : IsAlgebraic ℚ t) :
    ∃ E : IntermediateField ℚ K, F ≤ E ∧ t ∈ E ∧ F.relrank E ≤ (minpoly ℚ t).natDegree := by
  have h : F ≤ F⟮t⟯.restrictScalars ℚ :=
    fun _ hx => F⟮t⟯.algebraMap_mem ⟨_, hx⟩
  refine ⟨_, h, mem_adjoin_simple_self F t, ?_⟩
  rw [relrank_eq_rank_of_le h]
  have hi : IsIntegral F t := ht.isIntegral.tower_top
  have := adjoin.finiteDimensional hi
  change Module.rank F F⟮t⟯ ≤ _
  rw [← Module.finrank_eq_rank, adjoin.finrank hi]
  apply Nat.cast_le.mpr
  have hM := minpoly.monic ht.isIntegral
  rw [← hM.natDegree_map (algebraMap ℚ F)]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ..) (hM.map _).ne_zero

section Chart
variable {ι : Type} [Fintype ι] {n : ℕ}

lemma row_of_relation {J : Finset (Fin n)} (y : Fin n → ℂ) (hy : ∀ j, y j ≠ 0)
    {i : Fin n} (hi : i ∉ J) {d N : ℕ} (hd : 0 < d) (hd' : d ≤ N)
    (e : J → ℤ) (he : ∀ j, (e j).natAbs ≤ N)
    (h : y i ^ d = ∏ j : J, y j ^ e j) :
    ∃ r : Fin n → ℤ, (∀ j, (r j).natAbs ≤ N) ∧ r i ≠ 0 ∧
      (∀ j ∉ J, j ≠ i → r j = 0) ∧ ∏ j, y j ^ r j = 1 := by
  let g (j : Fin n) := if h : j ∈ J then e ⟨j, h⟩ else 0
  refine ⟨fun j => (if j = i then (d : ℤ) else 0) - g j, fun j => ?_, ?_, ?_, ?_⟩
  · by_cases hji : j = i
    · simpa [g, hji, hi] using hd'
    by_cases hj : j ∈ J
    · simpa [g, hji, hj] using he ⟨j, hj⟩
    simp [g, hji, hj]
  · simp [g, hi, hd.ne']
  · intro j hj hji
    simp [g, hj, hji]
  · have eq : ∏ j, y j ^ g j = y i ^ d := by
      simp only [g, apply_dite, Fintype.prod_dite, zpow_zero,
        Finset.prod_const_one, mul_one, h]
      apply Finset.prod_congr (by ext; simp)
      intros; rfl
    simp only [zpow_sub₀ (hy _), Finset.prod_div_distrib, eq]
    simp [apply_ite, hy]

section

/-- Multiplicatively independent coordinates of `y` indexed by `J`, with bounded
multiplicative relations for the other coordinates. For every radical order
`L^N`, Galois shifts of the selected roots in steps of size `u` fix the tuple `b`
and the marker `t`. -/
structure Chart (b : ι → ℂ) (y : Fin n → ℂ) (t : ℂ)
    (L u B : ℕ) (J : Finset (Fin n)) : Prop where
  nonempty : J.Nonempty
  pos : 0 < u
  le : u ≤ B
  row : ∀ i ∉ J, ∃ r : Fin n → ℤ,
    (∀ j, (r j).natAbs ≤ B) ∧ r i ≠ 0 ∧
      (∀ j ∉ J, j ≠ i → r j = 0) ∧ ∏ j, y j ^ r j = 1
  shift (N : ℕ) {ζ : ℂ} (hζ : ζ ^ (L ^ N) = 1)
      (z : J → ℂ) (hz : ∀ j, z j ^ (L ^ N) = y j) (α : J → ℕ) :
    ∃ σ : Gal(ℂ/ℚ), (∀ i, σ (b i) = b i) ∧ σ t = t ∧ σ ζ = ζ ∧
      ∀ j, σ (z j) = z j * ζ ^ (u * α j)

/-- One explicit polynomial bound. -/
def cost (s n L C D H : ℕ) : ℕ :=
  (((2 + H + H ^ s * D) ^ C) ^ (n + 1) * L) ^ 2

/-- Bounded multiplicative relations and Galois shifts for a tuple of bounded
algebraic complexity over a rational function field. A transcendental coordinate
ensures that the pivot set is nonempty. -/
theorem exists_chart (sep : Orbit.Separation)
    {m : ℕ} (A : Fin m → ℂ) (hA : AlgebraicIndependent ℚ A)
    {t : ℂ} (ht : IsAlgebraic ℚ t)
    (a : Fin n → ι) (hL : L.Prime) :
    ∃ C D : ℕ, ∀ H : ℕ, ∀ b : ι → ℂ, (∀ i, PolynomialGap.SizedRoot A H (b i)) →
      (∀ j, b (a j) ≠ 0) → (∃ j, Transcendental ℚ (b (a j))) →
      ∃ u J, Chart b (b ∘ a) t L u (cost (Fintype.card ι) n L C D H) J := by
  obtain ⟨C, hC⟩ := sep m n
  let D := (minpoly ℚ t).natDegree
  refine ⟨C, D, ?_⟩
  rintro H b hroot hnz ⟨i, hi⟩
  let K := adjoin ℚ (Set.range A)
  let K' := adjoin ℚ (Set.range A ∪ Set.range b)
  have hK : K ≤ K' := adjoin.mono _ _ _ Set.subset_union_left
  obtain ⟨F, hF, htF, hr⟩ := add_alg K' ht
  have hb (j) : b j ∈ F := hF (subset_adjoin _ _ (Or.inr ⟨j, rfl⟩))
  let H' := 2 + H + H ^ Fintype.card ι * D
  let R := H' ^ C
  let B := cost (Fintype.card ι) n L C D H
  have hr' : K.relrank F ≤ H' := by
    rw [← relrank_mul_relrank hK hF]
    refine (mul_le_mul' (PolynomialGap.root_relrank b hroot hA) hr).trans ?_
    have h : H ^ Fintype.card ι * D ≤ H' := Nat.le_add_left ..
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact Nat.cast_le.mpr h
  have hsep (J : Finset (Fin n)) : Orbit.Separated F (fun j : J => b (a j)) R :=
    hC H' A F (by unfold H'; omega) hA (hK.trans hF) hr'
      (by simpa using Fintype.card_subtype_le (fun j => j ∈ J))
      _ (fun _ => hb _) (fun _ => hnz _)
      fun _ => (hroot _).mono (by unfold H'; omega)
  obtain ⟨J, hfree, hJ⟩ := Orbit.exists_basis (y := b ∘ a) hsep
  rw [Fintype.card_fin] at hJ
  have hR := (hsep J).pos
  let Q := R ^ (n + 1)
  have hQ : 1 ≤ Q := pow_pos hR _
  obtain ⟨s, hs, hs'⟩ := exists_nat_pow_near hQ hL.one_lt
  let T := L ^ (s + 1)
  have hT : 0 < T := pow_pos hL.pos _
  have hle : T * T ≤ B := by
    change T * T ≤ (Q * L) ^ 2
    rw [← sq]
    exact Nat.pow_le_pow_left (by unfold T; rw [pow_succ]; gcongr) _
  have hQB : Q ≤ B := hs'.le.trans ((Nat.le_mul_of_pos_right _ hT).trans hle)
  refine ⟨T * T, J, ?_, mul_pos hT hT, hle, ?_, ?_⟩
  · by_contra he
    have : IsEmpty (↥J) := ⟨fun j => he ⟨j, j.property⟩⟩
    obtain ⟨d, hd, -, _, -, he⟩ := hJ i
    rw [Fintype.prod_empty] at he
    apply hi.pow hd
    change IsAlgebraic ℚ ((b ∘ a) i ^ d)
    rw [he]
    exact isAlgebraic_one
  · intro j hj
    obtain ⟨d, hd, hd', e, he, he'⟩ := hJ j
    exact row_of_relation _ hnz hj hd (hd'.trans hQB) e (fun _ => (he _).trans hQB) he'
  · intro N ζ hζ z hz α
    have hc : R ^ (Fintype.card (↥J) + 1) ≤ T := by
      refine le_trans ?_ hs'.le
      apply Nat.pow_le_pow_right hR
      exact Nat.succ_le_succ (by simpa using Fintype.card_subtype_le (fun j => j ∈ J))
    obtain ⟨σ, hσ, hfix⟩ := pure_shift (N := N) hL (hsep J) hfree hc z hz
      (fun j => ζ ^ (α j)) (fun _ => by rw [pow_right_comm, hζ, one_pow])
    refine ⟨σ.restrictScalars ℚ, fun j => σ.commutes ⟨_, hb j⟩,
      σ.commutes ⟨_, htF⟩, hfix _ (pow_pos hL.pos _) _ hζ, fun j => ?_⟩
    rw [mul_comm _ (α j), pow_mul]
    exact hσ j

end

end Chart
end OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer.RootCoordinates
section

/-!
# Root coordinates for Kummer shifts

Over a family of approximation points, the ultrafilter allows one common set
of pivot coordinates. Bounded multiplicative and additive relations determine
the remaining coordinates. A Galois shift changes the selected roots in
increments given by the quantitative Kummer bound.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

open Filter OAI.NumberTheory.Transcendence.Schanuel

variable {p n : ℕ} [Fact p.Prime] {z : Fin n → ℂ_[p]}
variable (s : Source z) (e : ProductFormula.PadicAlgEquiv p)

/-- The approximation point transported to the complex numbers. -/
def Source.base (i : ℕ) : Coord n → ℂ := e.symm ∘ s.family.w i

/-- The transported approximation point after powering. -/
def Source.center (j i : ℕ) : Coord n → ℂ := power (p ^ j) (s.base e i)

lemma Source.center_eq (j i) :
    s.center e j i = e.symm ∘ power (p ^ j) (s.family.w i) :=
  (power_map ..).symm

lemma Source.base_ne (i l) : s.base e i l ≠ 0 :=
  (map_ne_zero e.symm).mpr (s.w_ne i l)

lemma Source.center_ne (j i l) : s.center e j i l ≠ 0 := by
  rw [s.center_eq]
  exact (map_ne_zero e.symm).mpr (s.power_ne j i l)

open MvPolynomial in
lemma Source.center_locus (j : ℕ) (P : MvPolynomial (Coord n) ℤ) : ∀ᶠ i in s.c.U,
    aeval (s.center e j i) P = 0 ↔ aeval (exponentialCoordinates (scale j z)) P = 0 := by
  filter_upwards [s.locus_power j P] with i hi
  let φ := e.symm.toAlgHom.restrictScalars ℤ
  rw [← hi, ← map_eq_zero φ, ← AlgHom.comp_apply, comp_aeval, s.center_eq]
  rfl

lemma Source.base_varies : ∃ l, ∀ i, Transcendental ℚ (s.base e i (.inl l)) := by
  obtain ⟨l, hl⟩ := s.varies
  refine ⟨l, fun i h => hl i ?_⟩
  simpa [Source.base] using h.algHom e.toAlgHom

lemma Source.center_varies (j : ℕ) : ∃ l, ∀ i, Transcendental ℚ (s.center e j i (.inl l)) := by
  obtain ⟨l, hl⟩ := s.base_varies e
  exact ⟨l, fun i => (hl i).pow (pow_pos (Fact.out : p.Prime).pos _)⟩

/-- Compatible data for Kummer shifts along an approximation family. -/
structure RootShiftData (tc : ℂ) (L : ℕ) where
  J : Finset (Fin n)
  m : ℕ → ℕ
  r : ℕ → J → ℂ_[p]
  ζ : ℕ → ℂ
  u : ℕ → ℕ
  u_pos (i) : 0 < u i
  m_large (i) : s.c.k i ^ s.c.a ≤ (L : ℝ) ^ m i
  m_le (i) : (L : ℝ) ^ m i ≤ (L : ℝ) * s.c.k i ^ s.c.a
  ζ_prim (i) : IsPrimitiveRoot (ζ i) (L ^ m i)
  r_pow (i l) : r i l ^ (L ^ m i) = s.family.w i (.inl l)
  r_near (i l) : ‖r i l - 1‖ < 1
  B : ℕ → ℕ
  small : s.c.Sub (fun i => (B i : ℝ))
  chart : ∀ᶠ i in s.c.U, Chart (s.base e i) (s.base e i ∘ Sum.inl) tc L (u i) (B i) J

variable {tc : ℂ} {L : ℕ}

lemma Source.sub_cost (q L C D : ℕ) :
    s.c.Sub (fun i => (cost q n L C D (s.family.H i) : ℝ)) := by
  unfold cost
  push_cast
  apply GrowthScale.Rate.pow_sub
  apply GrowthScale.Rate.mul_const
  apply GrowthScale.Rate.pow_sub
  apply GrowthScale.Rate.pow_sub
  exact ((s.c.sub_const _).add s.size).add ((s.size.pow_sub q).mul_const _)

lemma exists_rootShiftData (sep : Orbit.Separation)
    (ht : IsAlgebraic ℚ tc) (hL : L.Prime) (hLp : L ≠ p) :
    Nonempty (RootShiftData s e tc L) := by
  obtain ⟨l, hl⟩ := s.base_varies e
  obtain ⟨C, D, h⟩ := exists_chart sep _
    (s.family.indep.map e.symm.toAlgHom.injective.injOn)
    ht (Sum.inl : Fin n → Coord n) hL
  choose u J hJ using fun i => h (s.family.H i) (s.base e i)
    ((s.family.sheet i).sizedRoot e.symm) (fun _ => s.base_ne e _ _) ⟨l, hl i⟩
  obtain ⟨J', hJ'⟩ : ∃ J', ∀ᶠ i in s.c.U, J i = J' := by
    simp_rw [← Ultrafilter.frequently_iff_eventually]
    exact frequently_exists.mp (Eventually.frequently (Eventually.of_forall fun _ => ⟨_, rfl⟩))
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL.one_lt
  choose m hm using fun i => exists_nat_pow_near
    (Real.one_le_rpow (s.c.one_lt_k i).le s.c.a_pos.le) hLr
  choose r hr using fun i l => s.root_near hL hLp (m i + 1) i l
  choose ζ hζ using fun i =>
    have : NeZero (L ^ (m i + 1)) := ⟨pow_ne_zero _ hL.ne_zero⟩
    HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (L ^ (m i + 1))
  exact ⟨{
    J := J'
    m i := m i + 1
    r i l := r i l
    ζ := ζ
    u := u
    u_pos i := (hJ i).pos
    m_large i := (hm i).2.le
    m_le i := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (hm i).1 (by positivity)
    ζ_prim := hζ
    r_pow i _ := (hr i _).1
    r_near i _ := (hr i _).2
    B i := cost (Fintype.card (Coord n)) n L C D (s.family.H i)
    small := s.sub_cost _ _ _ _
    chart := hJ'.mono fun i he => he ▸ hJ i
  }⟩

namespace RootShiftData
variable {s e} (d : RootShiftData s e tc L)

lemma card_pos : 0 < d.J.card :=
  let ⟨_, hi⟩ := d.chart.exists
  Finset.card_pos.mpr hi.nonempty

lemma u_small : s.c.Sub (fun i => (d.u i : ℝ)) :=
  d.small.of_le (d.chart.mono fun _ h => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr h.le⟩)

/-- Bounded pivot relations for polynomial contact. -/
lemma rows (j : ℕ) : ∀ᶠ i in s.c.U,
    ∀ l ∉ d.J, ∃ r : Fin n → ℤ, (∀ q, ‖r q‖ ≤ d.B i) ∧ r l ≠ 0 ∧
      (∀ q ∉ d.J, q ≠ l → r q = 0) ∧
      ∏ q, s.center e j i (.inl q) ^ r q = 1 ∧
      ∑ q, r q * (s.center e j i (.inr q) - 1) = 0 := by
  filter_upwards [d.chart, s.additive _ d.small] with i h ha l hl
  obtain ⟨r, hr, hl', hd, hprod⟩ := h.row l hl
  have hb (q) : ‖r q‖ ≤ d.B i := by
    rw [Int.norm_eq_abs]
    simpa using (Nat.cast_le (α := ℝ)).mpr (hr q)
  refine ⟨r, hb, hl', hd, ?_, ?_⟩
  · have comm (x : ℂ) (t : ℤ) : (x ^ (p ^ j)) ^ t = (x ^ t) ^ (p ^ j) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp only [Source.center, power_inl, comm, Finset.prod_pow]
    simp only [Function.comp_apply] at hprod
    rw [hprod, one_pow]
  · have hprod' : ∏ q, s.family.w i (.inl q) ^ r q = 1 := by
      simpa [Source.base] using congrArg e hprod
    apply e.injective
    rw [s.center_eq]
    simp only [Function.comp_apply, map_sum, map_mul, map_intCast, map_sub,
      AlgEquiv.apply_symm_apply, power_inr, map_one, add_sub_cancel_left, map_zero]
    simp_rw [mul_left_comm _ ((p ^ j : ℕ) : ℂ_[p])]
    rw [← Finset.mul_sum, ha r hb hprod', mul_zero]

/-- A prescribed root shift at the p-adic embedding of the approximation point. -/
lemma shift : ∀ᶠ i in s.c.U, ∀ α : d.J → ℕ,
    ∃ g : Gal(ℂ_[p]/ℚ),
      (∀ l, g (s.family.w i l) = s.family.w i l) ∧ g (e tc) = e tc ∧
      g (e (d.ζ i)) = e (d.ζ i) ∧
      ∀ l, g (d.r i l) = d.r i l * e (d.ζ i) ^ (d.u i * α l) := by
  filter_upwards [d.chart] with i hi α
  obtain ⟨σ, hw, ht, hζ, hr⟩ := hi.shift _ (d.ζ_prim i).pow_eq_one
    (e.symm ∘ d.r i)
    (fun l => by rw [Function.comp_apply, ← map_pow, d.r_pow]; rfl)
    α
  refine ⟨(e.symm.trans σ).trans e, fun l => ?_, ?_, ?_, fun l => ?_⟩
  · change e (σ (s.base e i l)) = _
    rw [hw, Source.base, Function.comp_apply, e.apply_symm_apply]
  · simp [ht]
  · simp [hζ]
  · change e (σ ((e.symm ∘ d.r i) l)) = _
    rw [hr, map_mul, map_pow, Function.comp_apply, e.apply_symm_apply]

/-- Conditions on embeddings before powering. -/
def zone (i : ℕ) (α : d.J → ℕ) : Set (ProductFormula.PadicAlgEquiv p) :=
  {σ | σ tc = e tc ∧
    (∀ l, dist (σ (s.base e i l)) (exponentialCoordinates z l) ≤ Real.exp (-s.c.k i)) ∧
    ∀ l, ‖σ (e.symm (d.r i l)) / σ (d.ζ i) ^ (d.u i * α l) - 1‖ < 1}

/-- Mass required from the split product-formula law. -/
structure Receipt (μ : ℕ → ProductFormula.Law p) : Prop where
  height (l) : s.c.Sub (fun i => (μ i).h (s.base e i l))
  mass : ∀ᶠ i in s.c.U, ∀ α, s.c.k i ^ (1000 * s.c.a - 1) ≤ (μ i).mass (d.zone i α)

private lemma linear_height (ν : Places.Law) (N : ℕ) (x : ℂ) :
    ν.h (1 + N * (x - 1)) ≤ N * (Real.log 2 + (Real.log 2 + ν.h x)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, add_mul, one_mul]
    refine (ν.h_add ..).trans ?_
    rw [add_left_comm]
    apply add_le_add ih
    apply add_le_add le_rfl
    simpa [sub_eq_add_neg] using ν.h_add x (-1)

variable {d} {μ : ℕ → ProductFormula.Law p}

private lemma Receipt.center_height (ρ : d.Receipt μ) (j : ℕ) (l) :
    s.c.Sub (fun i => (μ i).h (s.center e j i l)) := by
  cases l with
  | inl l =>
    refine ((ρ.height (.inl l)).const_mul ((p ^ j : ℕ) : ℝ)).congr ?_
    exact Eventually.of_forall fun i => ((μ i).toLaw.h_pow ..).symm
  | inr l =>
    have h := s.c.sub_const (Real.log 2)
    refine ((h.add (h.add (ρ.height (.inr l)))).const_mul ((p ^ j : ℕ) : ℝ)).of_le ?_
    exact Eventually.of_forall fun i => ⟨(μ i).toLaw.h_nonneg _, linear_height ..⟩

/-- Construct the approximation data after powering the selected roots,
folding the fixed power into the stride as well. -/
theorem Receipt.packet (ρ : d.Receipt μ) (j : ℕ) :
    ∃ P : Packet s.c (scale j z) (e tc) tc L,
      P.h = d.J.card ∧ P.b = s.center e j ∧ P.μ = μ := by
  let f := d.J.equivFin.symm
  let N := p ^ j
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨{
    h := d.J.card
    sel := fun l => f l
    b := s.center e j
    μ := μ
    u := fun i => N * d.u i
    m := d.m
    ζ := d.ζ
    r := fun i l => e.symm (d.r i (f l)) ^ N
    h_pos := d.card_pos
    sel_inj := Subtype.val_injective.comp f.injective
    b_ne := s.center_ne e j
    b_height := ρ.center_height j
    u_pos := fun i => mul_pos hN (d.u_pos i)
    u_small := ?_
    m_large := d.m_large
    m_le := d.m_le
    ζ_prim := d.ζ_prim
    r_pow := ?_
    hits := ?_
  }, rfl, rfl, rfl⟩
  · simp only [Nat.cast_mul]
    exact d.u_small.const_mul _
  · intro i l
    rw [pow_right_comm, ← map_pow, d.r_pow]
    exact (power_inl N (s.base e i) (f l)).symm
  · filter_upwards [ρ.mass] with i hi α
    refine (hi (α ∘ f.symm)).trans ((μ i).mass_mono ?_)
    rintro σ ⟨ht, hb, hr⟩
    refine ⟨ht, fun l => ?_, fun l => ?_⟩
    · change dist ((σ ∘ power _ _) l) _ ≤ _
      rw [power_map]
      exact close_power s.hz j (Real.exp_pos _).le (s.tiny i) hb l
    · specialize hr (f l)
      rw [Function.comp_apply, f.symm_apply_apply] at hr
      change ‖σ (_ ^ N) / σ (d.ζ i) ^ (N * d.u i * α l) - 1‖ < 1
      rw [map_pow, mul_assoc, mul_comm N, pow_mul, ← div_pow]
      exact PadicComplex.LogTheory.close_pow le_rfl hr N

end RootShiftData
end OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer.ConcentratedShifts
section

/-!
# Concentration of Kummer shifts

Short multiplicative relations yield the additive relations required for
polynomial contact. The split product-formula law gives mass to the embeddings
that realize each requested Kummer shift.

The approximation scale and its separation bounds are chosen for the unpowered
tuple. These bounds leave room to choose the exponent that shrinks the additive
coordinates for the later arc construction.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

open Filter

def Packets : Prop :=
  ∀ {p n : ℕ} [Fact p.Prime] (z : Fin n → ℂ_[p]),
    (∀ j : ℕ, Counterexample p n (fun i => (p : ℂ_[p]) ^ j * z i)) →
    ∀ ε : ℝ, 0 < ε → ∃ s : IntegralScale, s.a < ε ∧
      ∃ e : ProductFormula.PadicAlgEquiv p,
        ∀ (j L : ℕ), L.Prime → L ≠ p →
        ∀ tc, IsAlgebraic ℚ tc →
        ∀ good, ProductFormula.Adjustable good →
          ∃ P : Packet s.clock (fun i => (p : ℂ_[p]) ^ j * z i) (e tc) tc L,
            (∀ i, good (P.μ i)) ∧ Nonempty (BoundedJacobianSystem s.clock P.h P.b)

private theorem eventually_choose {I A : Type} {l : Filter I} [l.NeBot]
    {good : A → Prop} {R : I → A → Prop} (h : ∀ᶠ i in l, ∃ a, good a ∧ R i a) :
    ∃ a : I → A, (∀ i, good (a i)) ∧ ∀ᶠ i in l, R i (a i) := by
  obtain ⟨_, a, ha, _⟩ := h.exists
  choose f hf hf' using show ∀ i, ∃ a, good a ∧ ((∃ b, good b ∧ R i b) → R i a) by
    intro i
    by_cases h : ∃ b, good b ∧ R i b
    · obtain ⟨b, hb, hb'⟩ := h
      exact ⟨b, hb, fun _ => hb'⟩
    · exact ⟨a, ha, fun h' => (h h').elim⟩
  exact ⟨f, hf, h.mono hf'⟩

namespace RootShiftData

variable {p n : ℕ} [Fact p.Prime] {z : Fin n → ℂ_[p]} {s : Source z}
variable {e : ProductFormula.PadicAlgEquiv p} {tc : ℂ} {L : ℕ} (d : RootShiftData s e tc L)

lemma level_bound : ∀ᶠ i in s.c.U,
    ((L ^ d.m i : ℕ) : ℝ) ≤ s.c.k i ^
      (s.family.ξ / (4 * (Fintype.card (Coord n) + Fintype.card d.J + 2 : ℝ))) := by
  have hexp : s.c.a <
      s.family.ξ / (4 * (Fintype.card (Coord n) + Fintype.card d.J + 2 : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ s.a_pos.le) s.margin
    have h : (d.J.card : ℝ) ≤ n := by exact_mod_cast d.J.card_le_univ.trans (Fintype.card_fin n).le
    simp only [Coord, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Nat.cast_add]
    linarith
  filter_upwards [((s.c.kpow_rate _).const_mul L).le hexp] with i hi
  rw [Nat.cast_pow]
  exact (d.m_le i).trans hi

lemma save_factor : 1000 * s.c.a ≤ s.family.ξ / 2 := by
  change 1000 * s.a ≤ _
  linarith [s.margin, s.a_pos, mul_nonneg s.a_pos.le (Nat.cast_nonneg (α := ℝ) n)]

private def budget (s : Source z) (i : ℕ) : ℝ :=
  1 + (s.m + 1 + (s.family.R + 1)) * s.family.H i

lemma receipts [ProductFormula.PacketConcentration] (hL : L.Prime) (hLp : L ≠ p) (ht : IsAlgebraic ℚ tc)
    {good : ProductFormula.Law p → Prop} (hg : ProductFormula.Adjustable good) :
    ∃ μ, (∀ i, good (μ i)) ∧ d.Receipt μ := by
  have choose_law : ∀ᶠ i in s.c.U, ∃ ν, good ν ∧ (∀ l, ν.h (s.base e i l) ≤ budget s i) ∧
      ∀ α, s.c.k i ^ (1000 * s.c.a - 1) ≤ ν.mass (d.zone i α) := by
    have service := ProductFormula.PacketConcentration.has hg (fun j => (s.hz.norm_point j).le) s.family e ht d.J
    filter_upwards [service.filter_mono s.u_le, d.level_bound, d.shift] with i hs hlevel hshift
    have hcop := (Nat.coprime_primes hL Fact.out).mpr hLp
    have hζ : e (d.ζ i) ^ (L ^ d.m i) = 1 := by
      rw [← map_pow, (d.ζ_prim i).pow_eq_one, map_one]
    obtain ⟨ν, hν, htν, hit⟩ := hs (fun l => .inl l) _ (hcop.pow_left _) hlevel
      _ (d.r_pow i) (d.r_near i) _ hζ
    refine ⟨ν, hν, htν, fun α => ?_⟩
    obtain ⟨g, hw, ht', hfix, hr⟩ := hshift α
    specialize hit (fun l => d.u i * α l) ⟨g, ht', hw, by rwa [hfix]⟩
    refine (s.c.kpow_mono i (sub_le_sub save_factor le_rfl)).trans (hit.trans (ν.mass_mono ?_))
    rintro σ ⟨htσ, hb, hrσ⟩
    rw [e.symm_apply_apply] at hrσ
    refine ⟨htσ, fun l => (hb l).trans ?_, hrσ⟩
    rw [Real.exp_le_exp, neg_le_neg_iff]
    refine (Real.rpow_one _).ge.trans (s.c.kpow_mono i ?_)
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) s.family.hξ.1.le)
  obtain ⟨μ, hg', hμ⟩ := eventually_choose choose_law
  refine ⟨μ, hg', ?_, hμ.mono fun _ h => h.2⟩
  intro l
  have hsub : s.c.Sub (budget s) := (s.c.sub_const _).add (s.size.const_mul _)
  exact hsub.of_le (hμ.mono fun i h => ⟨(μ i).toLaw.h_nonneg _, h.1 l⟩)

lemma stamp (contact : PolynomialContact) (j : ℕ) :
    Nonempty (BoundedJacobianSystem s.c d.J.card (s.center e j)) := by
  obtain ⟨l, hl⟩ := s.center_varies e j
  have h := d.rows j
  -- Choose the individual rows where the row guarantee holds.
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ↥(d.Jᶜ) → Fin n → ℤ, ∀ᶠ i in s.c.U, ∀ q,
      (∀ k, ‖r i q k‖ ≤ d.B i) ∧ r i q q ≠ 0 ∧
      (∀ k ∉ d.J, k ≠ q.val → r i q k = 0) ∧
      ∏ k, s.center e j i (.inl k) ^ r i q k = 1 ∧
      ∑ k, (r i q k : ℂ) * (s.center e j i (.inr k) - 1) = 0 := by
    obtain ⟨t, ht, hrows⟩ := h.exists_mem
    choose! f hf using fun i (hi : i ∈ t) (q : ↥(d.Jᶜ)) =>
      hrows i hi _ (Finset.mem_compl.mp q.property)
    exact ⟨f, mem_of_superset ht (fun i hi => hf i hi)⟩
  apply contact _ _ (s.hard j) _ (.of_forall (s.center_ne e j)) (s.center_locus e j)
    ⟨l, .of_forall hl⟩ _ r
  exact {
    small q k := d.small.of_bound (hr.mono fun _ h => (h q).1 k)
    pivot := hr.mono fun _ h q => (h q).2.1
    diagonal := hr.mono fun _ h q k ne => (h q).2.2.1 k
      (Finset.mem_compl.mp k.property) (Subtype.val_injective.ne ne.symm)
    y := hr.mono fun _ h q => (h q).2.2.2.1
    z := hr.mono fun _ h q => (h q).2.2.2.2
  }

end RootShiftData

theorem Packets.of_contact_and_concentration [Approximation.HasApproximationFamilies]
    [ProductFormula.PacketConcentration]
    (sep : OAI.NumberTheory.Transcendence.Schanuel.Orbit.Separation) (contact : PolynomialContact) (worlds : ComplexPadicIsomorphism) : Packets := by
  intro p n hp z hard ε hε
  obtain ⟨s, hs⟩ := exists_source hard ε hε
  obtain ⟨e⟩ := worlds p
  refine ⟨s.drum, hs, e, ?_⟩
  intro j L hL hLp tc ht good hg
  obtain ⟨d⟩ := exists_rootShiftData s e sep ht hL hLp
  obtain ⟨μ, hμ, hr⟩ := d.receipts hL hLp ht hg
  obtain ⟨P, hcard, hb, hP⟩ := hr.packet j
  refine ⟨P, ?_, ?_⟩
  · rw [hP]
    exact hμ
  · rw [hcard, hb]
    exact d.stamp contact j

end OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

end
end
