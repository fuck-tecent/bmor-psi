import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYKernelReduction
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYMaximalOrderBox
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealDivisors

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardLattice

open Finset
open scoped Matrix.Norms.Elementwise

def coordinateHeight {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i => (v i).natAbs

private theorem norm_int_eq_natAbs (z : ℤ) : ‖z‖ = (z.natAbs : ℝ) := by
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem supnorm_eq_height {n : ℕ} (v : Fin n → ℤ) : ‖v‖ = (coordinateHeight v : ℝ) := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro i
    rw [norm_int_eq_natAbs]
    exact_mod_cast Finset.le_sup (s := Finset.univ) (f := fun i => (v i).natAbs) (Finset.mem_univ i)
  · have hb : coordinateHeight v ≤ ⌊‖v‖⌋₊ := by
      apply Finset.sup_le
      intro i _
      apply (Nat.le_floor_iff (norm_nonneg _)).mpr
      rw [← norm_int_eq_natAbs]
      exact norm_le_pi_norm v i
    exact (show (coordinateHeight v : ℝ) ≤ (⌊‖v‖⌋₊ : ℝ) by exact_mod_cast hb).trans
      (Nat.floor_le (norm_nonneg _))

private theorem shortest_of_witness {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    {v : Fin n → ℤ} (hv : v ≠ 0) (hL : v ∈ L) :
    ∃ e : Fin n → ℤ, e ≠ 0 ∧ e ∈ L ∧ ‖e‖ ≤ ‖v‖ ∧
      ∀ w : Fin n → ℤ, w ≠ 0 → w ∈ L → ‖e‖ ≤ ‖w‖ := by
  classical
  let P (h : ℕ) := ∃ w : Fin n → ℤ, w ≠ 0 ∧ w ∈ L ∧ coordinateHeight w = h
  have hP : ∃ h, P h := ⟨_, v, hv, hL, rfl⟩
  obtain ⟨e, he, heL, heh⟩ := Nat.find_spec hP
  have hmin (w : Fin n → ℤ) (hw : w ≠ 0) (hwL : w ∈ L) : ‖e‖ ≤ ‖w‖ := by
    rw [supnorm_eq_height, supnorm_eq_height, heh]
    exact_mod_cast Nat.find_min' hP (show P (coordinateHeight w) from ⟨w, hw, hwL, rfl⟩)
  exact ⟨e, he, heL, hmin v hv hL, hmin⟩

theorem shortest_vector_bound {n k θ : ℕ} (hk : 0 < k) (hkn : k < n)
    {d : Fin n → ℤ} (hd : d ≠ 0) {D : ℝ} (hsize : ∀ i, |(d i : ℝ)| ≤ D) :
    let L := (tailMap hkn.le (mulMatrix (θ : ℤ) d)).ker
    ∃ e : Fin n → ℤ, e ≠ 0 ∧ e ∈ L ∧
      (∀ w : Fin n → ℤ, w ≠ 0 → w ∈ L → ‖e‖ ≤ ‖w‖) ∧
      ‖e‖ ≤ ((n : ℝ) * max 1 |(θ : ℝ)| * D) ^ ((k : ℝ) / ((n : ℝ) - k)) := by
  classical
  intro L
  let U := tailRows hkn.le (θ : ℤ) d
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  have hi' : d i ≠ 0 := hi
  have hD : 1 ≤ D := (show (1 : ℝ) ≤ |(d i : ℝ)| by exact_mod_cast Int.one_le_abs hi').trans (hsize i)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  let M := max 1 |(θ : ℝ)|
  have hM : 1 ≤ M := le_max_left _ _
  have hMD : 1 ≤ M * D := one_le_mul_of_one_le_of_one_le hM hD
  have hc (t : ℕ) : ‖coefficients d t‖ ≤ D := by
    unfold coefficients
    split_ifs
    · exact hsize _
    · simpa only [norm_zero] using hD0
  have hU : ‖U‖ ≤ M * D := by
    apply (Matrix.norm_le_iff (zero_le_one.trans hMD)).mpr
    intro i j
    change ‖if j.val ≤ (tailIndex hkn.le i).val then _ else _‖ ≤ _
    split_ifs
    · exact (hc _).trans (le_mul_of_one_le_left hD0 hM)
    · rw [norm_mul]
      exact mul_le_mul (by exact le_max_right (1 : ℝ) |(θ : ℝ)|) (hc _)
        (norm_nonneg _) (zero_le_one.trans hM)
  obtain ⟨v,hv,hker,hvsize⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le U
    (by simpa only [Fintype.card_fin] using hkn) (by simpa only [Fintype.card_fin] using hk)
  have hvL : v ∈ L := by
    change v ∈ (tailMap hkn.le (mulMatrix (θ : ℤ) d)).ker
    rw [← tailRows_linear]
    exact hker
  obtain ⟨e, he, heL, hminV, hmin⟩ := shortest_of_witness L hv hvL
  refine ⟨e, he, heL, hmin, hminV.trans ?_⟩
  simp only [Fintype.card_fin] at hvsize
  apply hvsize.trans
  rw [mul_assoc]
  apply Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (max_le hMD hU) (Nat.cast_nonneg n))
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hkn.le))

theorem shortest_vector_constant {n k θ : ℕ} (hk : 0 < k) (hkn : k < n)
    {d : Fin n → ℤ} (hd : d ≠ 0) {D : ℝ} (hsize : ∀ i, |(d i : ℝ)| ≤ D) :
    let L := (tailMap hkn.le (mulMatrix (θ : ℤ) d)).ker
    ∃ e : Fin n → ℤ, e ≠ 0 ∧ e ∈ L ∧
      (∀ w : Fin n → ℤ, w ≠ 0 → w ∈ L → ‖e‖ ≤ ‖w‖) ∧
      ‖e‖ ≤ ((n : ℝ) * max 1 |(θ : ℝ)|) ^ n * D ^ ((k : ℝ) / ((n : ℝ) - k)) := by
  intro L
  obtain ⟨e, he, hL, hmin, hb⟩ := shortest_vector_bound (θ := θ) hk hkn hd hsize
  refine ⟨e, he, hL, hmin, hb.trans ?_⟩
  have hD : 0 ≤ D := (abs_nonneg _).trans (hsize ⟨0, by omega⟩)
  have hgap : (1 : ℝ) ≤ (n : ℝ) - k := by
    have h : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hbase : (1 : ℝ) ≤ n * max 1 |(θ : ℝ)| := one_le_mul_of_one_le_of_one_le hn (le_max_left _ _)
  have hpow : (k : ℝ) / ((n : ℝ) - k) ≤ n := by
    apply (div_le_iff₀ (by linarith)).mpr
    exact (show (k : ℝ) ≤ n by exact_mod_cast hkn.le).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hgap)
  rw [Real.mul_rpow (zero_le_one.trans hbase) hD]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD _)
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hbase hpow

end MaynardLattice

namespace MaynardUnitMultiplicity

open NumberField Finset

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def boundedFieldIntegers (B : ℝ) : Finset K := (Embeddings.finite_of_norm_le K ℂ B).toFinset

theorem mem_boundedFieldIntegers {a : K} {B : ℝ} : a ∈ boundedFieldIntegers K B ↔
    IsIntegral ℤ a ∧ ∀ σ : K →+* ℂ, ‖σ a‖ ≤ B := Set.Finite.mem_toFinset _

def shell (x : 𝓞 K) (σ : K →+* ℂ) : ℤ := ⌊Real.log ‖σ (x : K)‖⌋

private theorem norm_ge_one (x : 𝓞 K) (hx : x ≠ 0) : 1 ≤ ‖Algebra.norm ℚ (x : K)‖ := by
  rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Algebra.coe_norm_int, Rat.cast_intCast,
    ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

private theorem shell_bounds (x : 𝓞 K) (hx : x ≠ 0) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ B) (σ : K →+* ℂ) :
    -(Module.finrank ℚ K * ⌈Real.log B⌉₊ : ℕ) ≤ shell K x σ ∧
      shell K x σ ≤ (⌈Real.log B⌉₊ : ℕ) := by
  let n := Module.finrank ℚ K
  let T := ⌈Real.log B⌉₊
  have hhouse : house (x : K) ≤ B := (canonicalEmbedding.norm_le_iff _ _).mpr hb
  have hxK : (x : K) ≠ 0 := (Subalgebra.coe_eq_zero _).not.mpr hx
  have hxσ : 0 < ‖σ (x : K)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hxK)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hn : 1 ≤ ‖σ (x : K)‖ * B ^ n := by
    calc
      (1 : ℝ) ≤ ‖Algebra.norm ℚ (x : K)‖ := norm_ge_one K x hx
      _ ≤ ‖σ (x : K)‖ * house (x : K) ^ (n-1) := norm_norm_le_norm_mul_house_pow _ _
      _ ≤ ‖σ (x : K)‖ * B ^ (n-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) hhouse _) hxσ.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.sub_le n 1)) hxσ.le
  have hl := Real.log_nonneg hn
  rw [Real.log_mul hxσ.ne' (pow_ne_zero _ hBpos.ne'), Real.log_pow] at hl
  have hT : Real.log B ≤ (T : ℝ) := Nat.le_ceil _
  have hlo : -((n : ℝ) * (T : ℝ)) ≤ Real.log ‖σ (x : K)‖ := by
    linarith [mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hhi : Real.log ‖σ (x : K)‖ ≤ (T : ℝ) := (Real.log_le_log hxσ (hb σ)).trans hT
  constructor
  · apply Int.le_floor.mpr
    simpa only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hlo
  · have := (Int.floor_le (Real.log ‖σ (x : K)‖)).trans hhi
    exact_mod_cast this

private theorem fiber_card (S : Finset (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hpr : ∀ x ∈ S, Ideal.span {x} = I) (v : (K →+* ℂ) → ℤ) :
    ((S.filter (fun x => shell K x = v)).card) ≤ (boundedFieldIntegers K (Real.exp 1)).card := by
  classical
  let A := S.filter (fun x => shell K x = v)
  by_cases hA : A.Nonempty
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨hxS, hxv⟩ := mem_filter.mp hx
    have hne (y : 𝓞 K) (hy : y ∈ S) : (y : K) ≠ 0 := by
      apply (Subalgebra.coe_eq_zero _).not.mpr
      intro hzy
      exact hI ((hpr y hy).symm.trans (Ideal.span_singleton_eq_bot.mpr hzy))
    have hxK := hne x hxS
    apply card_le_card_of_injOn (fun y : 𝓞 K => (y : K) / (x : K))
    · intro y hy
      obtain ⟨hyS, hyv⟩ := mem_filter.mp hy
      have hyK := hne y hyS
      obtain ⟨u, hu⟩ := MaynardGenerator.principal_eq_iff_unit.mp ((hpr x hxS).trans (hpr y hyS).symm)
      apply (mem_boundedFieldIntegers K).mpr
      constructor
      · have hq : (y : K) / (x : K) = ((u : 𝓞 K) : K) := by
          rw [hu]; simp [hxK]
        change IsIntegral ℤ ((y : K) / (x : K))
        rw [hq]
        exact (u : 𝓞 K).property
      · intro σ
        have hσx : 0 < ‖σ (x : K)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hxK)
        have hσy : 0 < ‖σ (y : K)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hyK)
        have hfl : ⌊Real.log ‖σ (y : K)‖⌋ = ⌊Real.log ‖σ (x : K)‖⌋ := congrFun (hyv.trans hxv.symm) σ
        have hlog : Real.log ‖σ (y : K)‖ < Real.log ‖σ (x : K)‖ + 1 := by
          have hh := Int.lt_floor_add_one (Real.log ‖σ (y : K)‖)
          rw [hfl] at hh
          linarith [Int.floor_le (Real.log ‖σ (x : K)‖)]
        have he := (Real.exp_lt_exp.mpr hlog).le
        change ‖σ ((y : K) / (x : K))‖ ≤ Real.exp 1
        rw [map_div₀, norm_div]
        apply (div_le_iff₀ hσx).mpr
        simpa only [Real.exp_add, Real.exp_log hσx, Real.exp_log hσy, mul_comm (Real.exp 1)] using he
    · intro y _ z _ heq
      apply RingOfIntegers.coe_injective
      exact (div_left_inj₀ hxK).mp heq
  · change A.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
    exact Nat.zero_le _

theorem finite_generator_bound (S : Finset (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    {B : ℝ} (hB : 1 ≤ B) (hpr : ∀ x ∈ S, Ideal.span {x} = I)
    (hb : ∀ x ∈ S, ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ B) :
    S.card ≤ (boundedFieldIntegers K (Real.exp 1)).card *
      (Module.finrank ℚ K * ⌈Real.log B⌉₊ + ⌈Real.log B⌉₊ + 1) ^ (Module.finrank ℚ K) := by
  classical
  let n := Module.finrank ℚ K
  let T := ⌈Real.log B⌉₊
  let D := Finset.Icc (-((n*T : ℕ) : ℤ)) (T : ℤ)
  let boxes := Fintype.piFinset (fun _ : K →+* ℂ => D)
  have hD : D.card = n*T+T+1 := by
    dsimp only [D]
    rw [Int.card_Icc]
    omega
  have hmaps (x : 𝓞 K) (hx : x ∈ S) : shell K x ∈ boxes := by
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_Icc.mpr
    have hx₀ : x ≠ 0 := fun h => hI ((hpr x hx).symm.trans (Ideal.span_singleton_eq_bot.mpr h))
    exact shell_bounds K x hx₀ hB (hb x hx) σ
  calc
    S.card ≤ (boundedFieldIntegers K (Real.exp 1)).card * boxes.card :=
      Finset.card_le_mul_card_image_of_maps_to hmaps _ (fun v _ => fiber_card K S I hI hpr v)
    _ = _ := by simp only [boxes, Fintype.card_piFinset, hD, Finset.prod_const, card_univ, Embeddings.card]; rfl

def generators (I : Ideal (𝓞 K)) (B : ℝ) : Finset (𝓞 K) := by
  classical
  let s := (Embeddings.finite_of_norm_le K ℂ B).preimage (f := fun a : 𝓞 K => (a : K))
    Subtype.val_injective.injOn
  exact s.toFinset.filter (fun x => Ideal.span {x} = I)

theorem mem_generators {I : Ideal (𝓞 K)} {B : ℝ} {x : 𝓞 K} : x ∈ generators K I B ↔
    Ideal.span {x} = I ∧ ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ B := by
  classical
  simp only [generators, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨x.property, h.2⟩, h.1⟩⟩

theorem generator_multiplicity : ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (𝓞 K)) (B : ℝ),
    I ≠ ⊥ → 1 ≤ B → ((generators K I B).card : ℝ) ≤ C * (1 + Real.log B) ^ (Module.finrank ℚ K) := by
  let n := Module.finrank ℚ K
  let A := (boundedFieldIntegers K (Real.exp 1)).card
  refine ⟨(A + 1 : ℝ) * ((n : ℝ) + 2)^n, by positivity, ?_⟩
  intro I B hI hB
  have hcard := finite_generator_bound K (generators K I B) I hI hB
    (fun _ hx => ((mem_generators K).mp hx).1) (fun _ hx => ((mem_generators K).mp hx).2)
  let T := ⌈Real.log B⌉₊
  have hh : (0 : ℝ) ≤ Real.log B := Real.log_nonneg hB
  have hT : (T : ℝ) ≤ Real.log B + 1 := (Nat.ceil_lt_add_one hh).le
  have hlen : ((n*T+T+1 : ℕ) : ℝ) ≤ ((n : ℝ)+2)*(1+Real.log B) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  calc
    _ ≤ (A : ℝ) * ((n*T+T+1 : ℕ) : ℝ)^n := by exact_mod_cast hcard
    _ ≤ ((A : ℝ)+1) * (((n : ℝ)+2)*(1+Real.log B))^n :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen n) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end
end MaynardUnitMultiplicity

namespace MaynardAverageAlgebra
open NumberField Finset Polynomial MaynardMaximal MaynardLattice MaynardPureNorm MaynardGenerator

variable {K : Type*} [Field K] [NumberField K] {n θ : ℕ}

noncomputable def embedVector (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (d : Fin n → ℤ) : 𝓞 K :=
  orderToIntegers hn E ((basis hn (θ : ℤ)).equivFun.symm d)

private theorem basis_vector_eq_element (hn : 0 < n) (d : Fin n → ℤ) :
    (basis hn (θ : ℤ)).equivFun.symm d = element n (θ : ℤ) (coefficients d) := by
  rw [Module.Basis.equivFun_symm_apply]
  simp only [element, basis_apply, coefficients, Fin.is_lt, ↓reduceDIte]

theorem embedVector_injective (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    Function.Injective (embedVector hn E) :=
  (orderToIntegers_injective hn E).comp (basis hn (θ : ℤ)).equivFun.symm.injective

theorem embedVector_zero (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    embedVector hn E 0 = 0 := by simp [embedVector]

theorem embedVector_ne_zero (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {d : Fin n → ℤ} (hd : d ≠ 0) : embedVector hn E d ≠ 0 := by
  rw [← embedVector_zero hn E]
  exact fun h => hd (embedVector_injective hn E h)

theorem embedVector_mulMatrix (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (d e : Fin n → ℤ) :
    embedVector hn E ((mulMatrix (θ : ℤ) d).mulVec e) = (embedVector hn E d) * (embedVector hn E e) := by
  let b := basis hn (θ : ℤ)
  let D := b.equivFun.symm d
  let V := b.equivFun.symm e
  have hv : (b.repr V : Fin n → ℤ) = e := b.equivFun.apply_symm_apply _
  have hm : Algebra.leftMulMatrix b D = mulMatrix (θ : ℤ) d := by
    dsimp only [b, D]
    rw [basis_vector_eq_element]
    exact leftMulMatrix_eq hn _ _
  have heq := Algebra.leftMulMatrix_mulVec_repr b D V
  rw [hm,hv] at heq
  unfold embedVector
  rw [← map_mul]
  apply congrArg (orderToIntegers hn E)
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  exact heq

theorem embedding_bound (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (d : Fin n → ℤ)
    (D : ℝ) (hd : ∀ i, |(d i : ℝ)| ≤ D) (σ : K →+* ℂ) :
    ‖σ ((embedVector hn E d : 𝓞 K) : K)‖ ≤ ((n : ℝ) * max 1 (θ : ℝ)) * D := by
  let φ : PureOrder n θ →+* ℂ := σ.comp ((algebraMap (𝓞 K) K).comp (orderToIntegers hn E))
  let z := φ (AdjoinRoot.root (purePolynomial n (θ : ℤ)))
  have hz : z^n = (θ : ℂ) := by
    dsimp only [z]
    rw [← map_pow, root_pow]
    simp
  have ha : ‖z‖^n = (θ : ℝ) := by simpa only [norm_pow, Complex.norm_natCast] using congrArg norm hz
  have hzle (i : Fin n) : ‖z‖ ^ (i : ℕ) ≤ max 1 (θ : ℝ) := by
    rcases le_total ‖z‖ 1 with h | h
    · exact (pow_le_one₀ (norm_nonneg z) h).trans (le_max_left _ _)
    · exact ((pow_le_pow_right₀ h i.isLt.le).trans_eq ha).trans (le_max_right _ _)
  have hsum : σ ((embedVector hn E d : 𝓞 K) : K) = ∑ i : Fin n, (d i : ℂ) * z ^ (i : ℕ) := by
    change φ ((basis hn (θ : ℤ)).equivFun.symm d) = _
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [basis_apply, Algebra.smul_def, map_mul, map_pow]
    simp [z]
  rw [hsum]
  calc
    _ ≤ ∑ i : Fin n, ‖(d i : ℂ) * z ^ (i : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, D * max 1 (θ : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      exact mul_le_mul (hd i) (hzle i) (pow_nonneg (norm_nonneg _) _) ((abs_nonneg _).trans (hd i))
    _ = _ := by simp; ring

theorem principal_norm_bound (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (d : Fin n → ℤ)
    (D : ℝ) (hd : ∀ i, |(d i : ℝ)| ≤ D) :
    (Ideal.absNorm (Ideal.span {embedVector hn E d} : Ideal (𝓞 K)) : ℝ) ≤
      (n.factorial : ℝ) * (max 1 (θ : ℝ) * D) ^ n := by
  let B : ℤ := ⌊D⌋
  have hd0 : 0 ≤ D := (abs_nonneg _).trans (hd ⟨0,hn⟩)
  have hB : 0 ≤ B := Int.floor_nonneg.mpr hd0
  have hcoeff (i : ℕ) (hi : i < n) : |coefficients d i - 0| ≤ B := by
    simp only [coefficients, hi, ↓reduceDIte, sub_zero]
    apply Int.le_floor.mpr
    simpa only [Int.cast_abs] using hd ⟨i,hi⟩
  have hr := coefficient_difference_norm_le hn (θ : ℤ) (fun _ => 0) (coefficients d) B hB hcoeff
  have hzero : element n (θ : ℤ) (fun _ => 0) = 0 := by simp [element]
  rw [hzero,sub_zero] at hr
  have hr' : |((Algebra.norm ℤ (element n (θ : ℤ) (coefficients d)) : ℤ) : ℝ)| ≤
      (n.factorial : ℝ) * (max 1 (θ : ℝ) * (B : ℝ))^n := by
    have hθ : (0 : ℤ) ≤ θ := by positivity
    rw [abs_of_nonneg hθ] at hr
    exact_mod_cast hr
  have hnrm := integer_norm hn E ((basis hn (θ : ℤ)).equivFun.symm d)
  rw [Ideal.absNorm_span_singleton, embedVector, hnrm, basis_vector_eq_element]
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact hr'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by exact_mod_cast hB))
    (mul_le_mul_of_nonneg_left (Int.floor_le D) (zero_le_one.trans (le_max_left _ _))) _) (Nat.cast_nonneg _))

end MaynardAverageAlgebra

namespace MaynardShortAverage

open Finset MaynardLattice

def positiveBox (n D : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Icc (1 : ℤ) (D : ℤ))

def shortWitness {n k : ℕ} (hkn : k ≤ n) (θ Z : ℕ) (d e : Fin n → ℤ) : Prop :=
  e ≠ 0 ∧ e ∈ (tailMap hkn (mulMatrix (θ : ℤ) d)).ker ∧ ‖e‖ ≤ (Z : ℝ)

noncomputable def badSet {n k : ℕ} (hkn : k ≤ n) (θ D Z : ℕ) : Finset (Fin n → ℤ) := by
  classical
  exact (positiveBox n D).filter (fun d => ∃ e, shortWitness hkn θ Z d e)

noncomputable def chosenVector {n k : ℕ} (hkn : k ≤ n) (θ Z : ℕ) (d : Fin n → ℤ) : Fin n → ℤ := by
  classical
  exact if h : ∃ e, shortWitness hkn θ Z d e then h.choose else 0

noncomputable def productPoint {n k : ℕ} (hkn : k ≤ n) (θ Z : ℕ) (d : Fin n → ℤ) : Fin n → ℤ :=
  (mulMatrix (θ : ℤ) d).mulVec (chosenVector hkn θ Z d)

theorem chosenVector_spec {n k θ D Z : ℕ} {hkn : k ≤ n} {d : Fin n → ℤ}
    (hd : d ∈ badSet hkn θ D Z) : shortWitness hkn θ Z d (chosenVector hkn θ Z d) := by
  classical
  have H := (@Finset.mem_filter _ _ _ _ _).mp hd |>.2
  change ∃ e, shortWitness hkn θ Z d e at H
  simp only [chosenVector, H, ↓reduceDIte]
  exact H.choose_spec

private theorem entry_bound {n θ D : ℕ} {d : Fin n → ℤ} (hd : d ∈ positiveBox n D)
    (i j : Fin n) :
    |mulMatrix (θ : ℤ) d i j| ≤ ((max 1 θ * D : ℕ) : ℤ) := by
  have hd' (a : Fin n) := Fintype.mem_piFinset.mp hd a
  have hc (t : ℕ) : |coefficients d t| ≤ (D : ℤ) := by
    unfold coefficients
    split_ifs with ht
    · obtain ⟨h1,h2⟩ := mem_Icc.mp (hd' ⟨t,ht⟩)
      simpa only [abs_of_nonneg (show 0 ≤ d ⟨t,ht⟩ by omega)] using h2
    · simp
  have h1 : (1 : ℤ) ≤ (max 1 θ : ℕ) := by exact_mod_cast le_max_left 1 θ
  have ht : (θ : ℤ) ≤ (max 1 θ : ℕ) := by exact_mod_cast le_max_right 1 θ
  simp only [mulMatrix, Matrix.of_apply, Nat.cast_mul]
  split_ifs
  · exact (hc _).trans (le_mul_of_one_le_left (Nat.cast_nonneg D) h1)
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg θ)]
    exact mul_le_mul ht (hc _) (abs_nonneg _) (Nat.cast_nonneg _)

theorem productPoint_bound {n k θ D Z : ℕ} {hkn : k ≤ n} {d : Fin n → ℤ}
    (hd : d ∈ badSet hkn θ D Z) (i : Fin n) :
    |productPoint hkn θ Z d i| ≤ ((n * max 1 θ * D * Z : ℕ) : ℤ) := by
  classical
  let e := chosenVector hkn θ Z d
  have H := chosenVector_spec hd
  have hH : coordinateHeight e ≤ Z := by
    have hnorm : ‖e‖ ≤ (Z:ℝ) := H.2.2
    rw [supnorm_eq_height] at hnorm
    exact_mod_cast hnorm
  have he (j : Fin n) : |e j| ≤ (Z : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (s := univ) (f := fun t => (e t).natAbs) (mem_univ j)).trans hH
  have hp : d ∈ positiveBox n D := ((@Finset.mem_filter _ _ _ _ _).mp hd).1
  change |∑ j : Fin n, mulMatrix (θ:ℤ) d i j * e j| ≤ _
  calc
    _ ≤ ∑ j : Fin n, |mulMatrix (θ:ℤ) d i j * e j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _j : Fin n, (max 1 θ * D : ℕ) * (Z : ℤ) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (entry_bound hp _ _) (he _) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

theorem productPoint_ne_zero {n k θ D Z : ℕ} (hn : 0 < n) {hkn : k ≤ n}
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {d : Fin n → ℤ}
    (hd : d ∈ badSet hkn θ D Z) : productPoint hkn θ Z d ≠ 0 := by
  classical
  let i : Fin n := ⟨0,hn⟩
  have hp : d ∈ positiveBox n D := ((@Finset.mem_filter _ _ _ _ _).mp hd).1
  have h1 : (1 : ℤ) ≤ d i := (mem_Icc.mp (Fintype.mem_piFinset.mp hp i)).1
  have hd0 : d ≠ 0 := by intro h; simp [h] at h1
  have he := chosenVector_spec hd
  intro hzero
  exact he.1 (Matrix.eq_zero_of_mulVec_eq_zero (integer_matrix_nonsingular hn hθ hd0).1 hzero)

theorem productPoint_tail_zero {n k θ D Z : ℕ} {hkn : k ≤ n} {d : Fin n → ℤ}
    (hd : d ∈ badSet hkn θ D Z) (j : Fin k) : productPoint hkn θ Z d (tailIndex hkn j) = 0 :=
  (mem_kernel_iff hkn _ _).mp (chosenVector_spec hd).2.1 j

noncomputable def targetSet {n k : ℕ} (hkn : k ≤ n) (B : ℕ) : Finset (Fin n → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => Icc (-(B:ℤ)) (B:ℤ))).filter
    (fun x => x ≠ 0 ∧ ∀ j : Fin k, x (tailIndex hkn j) = 0)

theorem productPoint_mem_target {n k θ D Z : ℕ} (hn : 0 < n) {hkn : k ≤ n}
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {d : Fin n → ℤ}
    (hd : d ∈ badSet hkn θ D Z) : productPoint hkn θ Z d ∈ targetSet hkn (n*max 1 θ*D*Z) := by
  classical
  apply (@Finset.mem_filter _ _ _ _ _).mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr ?_), productPoint_ne_zero hn hθ hd,
    productPoint_tail_zero hd⟩
  exact abs_le.mp (productPoint_bound hd i)

theorem targetSet_card_le {n k : ℕ} (hkn : k ≤ n) (B : ℕ) :
    (targetSet hkn B).card ≤ (2*B+1)^(n-k) := by
  classical
  let head (x : Fin n → ℤ) (i : Fin (n-k)) := x ⟨i.val, i.isLt.trans_le (Nat.sub_le n k)⟩
  let V := Fintype.piFinset (fun _ : Fin (n-k) => Icc (-(B:ℤ)) (B:ℤ))
  have hb : (targetSet hkn B).card ≤ V.card := by
    apply card_le_card_of_injOn head
    · intro x hx
      have hb := ((@Finset.mem_filter _ _ _ _ _).mp hx).1
      exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hb _
    · intro x hx y hy hxy
      have hxt := ((@Finset.mem_filter _ _ _ _ _).mp hx).2.2
      have hyt := ((@Finset.mem_filter _ _ _ _ _).mp hy).2.2
      funext i
      by_cases hi : i.val < n-k
      · exact congrFun hxy ⟨i.val,hi⟩
      · let j : Fin k := ⟨i.val-(n-k), by omega⟩
        have he : tailIndex hkn j = i := by apply Fin.ext; dsimp [j,tailIndex]; omega
        rw [← he, hxt j, hyt j]
  have hI : (Icc (-(B:ℤ)) (B:ℤ)).card = 2*B+1 := by rw [Int.card_Icc]; omega
  simpa [V, Fintype.card_piFinset, hI] using hb

theorem badSet_card_sum_fibers {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (D Z : ℕ) :
    (badSet hkn θ D Z).card =
      ∑ x ∈ targetSet hkn (n*max 1 θ*D*Z),
        ((badSet hkn θ D Z).filter (fun d => productPoint hkn θ Z d = x)).card := by
  classical
  exact card_eq_sum_card_fiberwise fun _ hd => productPoint_mem_target hn hθ hd

end MaynardShortAverage

namespace MaynardShortAverage

open NumberField Finset

private theorem log_generator_power {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (r : ℕ) :
    (1 + Real.log B) ^ r ≤ (1 + 1 / t) ^ r * B ^ (t * r) := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hlog : 1 + Real.log B ≤ (1 + 1 / t) * B ^ t := by
    calc _ ≤ B ^ t + B ^ t / t := add_le_add (Real.one_le_rpow hB ht.le) (Real.log_le_rpow_div hb ht)
         _ = _ := by ring
  calc
    _ ≤ ((1 + 1 / t) * B ^ t) ^ r :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hB]) hlog r
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hb]

theorem uniform_factor_fiber {ι K : Type*} [Field K] [NumberField K] (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (B : ℝ) (S : Finset ι) (g : ι → 𝓞 K),
      x ≠ 0 → 1 ≤ B → Set.InjOn g S → (∀ u ∈ S, g u ∣ x) →
      (∀ u ∈ S, ∀ σ : K →+* ℂ, ‖σ (g u : K)‖ ≤ B) →
      (S.card : ℝ) ≤ C * ((Ideal.span {x}).absNorm : ℝ) ^ δ * B ^ η := by
  classical
  obtain ⟨CI, hCI, hDiv⟩ := MaynardIdealDivisors.ideal_divisors_subpower K δ hδ
  obtain ⟨CG, hCG, hGen⟩ := MaynardUnitMultiplicity.generator_multiplicity K
  let r := Module.finrank ℚ K
  let t := η / (r : ℝ)
  have hr : (0 : ℝ) < r := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have ht : 0 < t := div_pos hη hr
  have htη : t * (r : ℝ) = η := div_mul_cancel₀ _ hr.ne'
  refine ⟨CI * CG * (1 + 1 / t) ^ r, by positivity, ?_⟩
  intro x B S g hx hB hinj hdiv hbound
  let I : Ideal (𝓞 K) := Ideal.span {x}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx
  let : Finite {J : Ideal (𝓞 K) // J ∣ I} := MaynardIdealDivisors.ideal_divisors_finite K I hI
  let : Fintype {J : Ideal (𝓞 K) // J ∣ I} := Fintype.ofFinite _
  let T := (Finset.univ : Finset {J : Ideal (𝓞 K) // J ∣ I})
  let G (J : {J : Ideal (𝓞 K) // J ∣ I}) := MaynardUnitMultiplicity.generators K J.val B
  have hcount : S.card ≤ (T.biUnion G).card := by
    apply Finset.card_le_card_of_injOn g _ hinj
    intro u hu
    let J : Ideal (𝓞 K) := Ideal.span {g u}
    have hJI : J ∣ I := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr (hdiv u hu))
    apply mem_biUnion.mpr
    exact ⟨⟨J,hJI⟩, Finset.mem_univ _, (MaynardUnitMultiplicity.mem_generators K).mpr ⟨rfl, hbound u hu⟩⟩
  have hgen (J : {J : Ideal (𝓞 K) // J ∣ I}) :
      ((G J).card : ℝ) ≤ CG * ((1 + 1 / t) ^ r * B ^ η) := by
    have hJ : J.val ≠ ⊥ := by
      intro h
      have hz : (⊥ : Ideal (𝓞 K)) ∣ I := by simpa only [h] using J.property
      exact hI (zero_dvd_iff.mp hz)
    have hp := log_generator_power hB ht r
    rw [htη] at hp
    exact (hGen J.val B hJ hB).trans (mul_le_mul_of_nonneg_left hp hCG.le)
  have hT : (T.card : ℝ) ≤ CI * (I.absNorm : ℝ) ^ δ := by
    simpa only [T, Finset.card_univ, ← Nat.card_eq_fintype_card] using hDiv I hI
  calc
    _ ≤ ∑ J ∈ T, ((G J).card : ℝ) := by exact_mod_cast hcount.trans Finset.card_biUnion_le
    _ ≤ ∑ _J ∈ T, CG * ((1 + 1 / t) ^ r * B ^ η) := sum_le_sum fun J _ => hgen J
    _ = (T.card : ℝ) * (CG * ((1 + 1 / t) ^ r * B ^ η)) := by simp
    _ ≤ (CI * (I.absNorm : ℝ) ^ δ) * (CG * ((1 + 1 / t) ^ r * B ^ η)) :=
      mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by dsimp only [I]; ring

open MaynardAverageAlgebra MaynardMaximal MaynardPureNorm

theorem short_vector_average_in_model {K : Type*} [Field K] [NumberField K] {n k θ : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ)
    (E : RationalOrder n θ ≃ₐ[ℚ] K) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D Z : ℕ, 0 < D → 0 < Z →
      ((badSet hkn θ D Z).card : ℝ) ≤ C * ((D : ℝ) * Z) ^ ((n-k : ℕ) + ε) := by
  classical
  let M := max 1 θ
  let A := n * M
  let L := (n.factorial : ℝ) * ((M : ℝ) * A) ^ n
  let δ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdeg : (n : ℝ) * δ + δ = ε := by
    calc _ = δ * ((n : ℝ) + 1) := by ring
         _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C₀,hC₀,hfiber⟩ := uniform_factor_fiber (ι := Fin n → ℤ) (K := K) δ δ hδ hδ
  have hM : 1 ≤ M := le_max_left _ _
  have hA : 1 ≤ A := Nat.mul_pos hn hM
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL : 0 < L := by dsimp [L]; positivity
  let C₁ := C₀ * L ^ δ * (A : ℝ) ^ δ
  let Q := (2 * (A : ℝ) + 1) ^ (n-k)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q*C₁, mul_pos hQ hC₁, ?_⟩
  intro D Z hD hZ
  let W := (D : ℝ) * Z
  let T := targetSet hkn (A*D*Z)
  let F := badSet hkn θ D Z
  let f := productPoint hkn θ Z
  let g := embedVector hn E
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD) (by exact_mod_cast hZ)
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hB : (1 : ℝ) ≤ (A : ℝ) * W := one_le_mul_of_one_le_of_one_le hAr hW
  have hMrEq : (M : ℝ) = max 1 (θ : ℝ) := by simp [M]
  have hArEq : (A : ℝ) = (n : ℝ) * max 1 (θ : ℝ) := by simp [A, hMrEq]
  have htcard : (T.card : ℝ) ≤ Q * W ^ (n-k) := by
    have h := targetSet_card_le hkn (A*D*Z)
    calc
      _ ≤ (2 * ((A : ℝ) * W) + 1) ^ (n-k) := by dsimp [T,W]; exact_mod_cast (by simpa only [mul_assoc] using h)
      _ ≤ ((2 * (A : ℝ) + 1)*W) ^ (n-k) := pow_le_pow_left₀ (by positivity) (by nlinarith only [hW]) _
      _ = _ := mul_pow ..
  have hcontrib (x : Fin n → ℤ) (hx : x ∈ T) :
      (((F.filter (fun u => f u = x)).card : ℕ) : ℝ) ≤ C₁ * W ^ ε := by
    let S := F.filter fun u => f u = x
    have hbox := ((@Finset.mem_filter _ _ _ _ _).mp hx).1
    have hx0 := ((@Finset.mem_filter _ _ _ _ _).mp hx).2.1
    have hxsize (i : Fin n) : |(x i : ℝ)| ≤ (A : ℝ) * W := by
      have hxi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox i)
      have h₁ : |x i| ≤ ((A*D*Z : ℕ) : ℤ) := abs_le.mpr hxi
      dsimp [W]
      exact_mod_cast (by simpa only [mul_assoc] using h₁)
    have hN : ((Ideal.span {g x}).absNorm : ℝ) ≤ L * W ^ n := by
      calc
        _ ≤ (n.factorial : ℝ) * (max 1 (θ : ℝ) * ((A : ℝ) * W))^n :=
          principal_norm_bound hn E x _ hxsize
        _ = _ := by rw [← hMrEq, ← mul_assoc, mul_pow]; dsimp [L]; ring
    have hdiv (u : Fin n → ℤ) (hu : u ∈ S) : g u ∣ g x := by
      have h := (Finset.mem_filter.mp hu).2
      refine ⟨g (chosenVector hkn θ Z u), ?_⟩
      rw [← h]
      exact embedVector_mulMatrix hn E u _
    have hσ (u : Fin n → ℤ) (hu : u ∈ S) (σ : K →+* ℂ) : ‖σ (g u : K)‖ ≤ (A : ℝ) * W := by
      have huF := (Finset.mem_filter.mp hu).1
      have hubox := (Finset.mem_filter.mp huF).1
      have hsize (j : Fin n) : |(u j : ℝ)| ≤ D := by
        obtain ⟨hpos, hub⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hubox j)
        have hentry : |u j| ≤ (D : ℤ) := by rwa [abs_of_nonneg (by omega)]
        exact_mod_cast hentry
      calc _ ≤ (n : ℝ) * max 1 (θ : ℝ) * D := embedding_bound hn E u D hsize σ
           _ ≤ _ := by
             rw [← hArEq]
             apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
             exact le_mul_of_one_le_right (Nat.cast_nonneg D) (by exact_mod_cast hZ : (1 : ℝ) ≤ Z)
    have hfinite := hfiber (g x) ((A : ℝ)*W) S g (embedVector_ne_zero hn E hx0) hB
      (embedVector_injective hn E).injOn hdiv hσ
    calc
      _ ≤ C₀ * ((Ideal.span {g x}).absNorm : ℝ)^δ * ((A : ℝ)*W)^δ := hfinite
      _ ≤ C₀ * (L * W^n)^δ * ((A : ℝ)*W)^δ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hN hδ.le) hC₀.le
      _ = C₁ * W^ε := by
        rw [Real.mul_rpow hL.le (pow_nonneg hWpos.le _), Real.mul_rpow (Nat.cast_nonneg _) hWpos.le,
          ← Real.rpow_natCast_mul hWpos.le, ← hdeg, Real.rpow_add hWpos]
        dsimp only [C₁]
        ring
  calc
    _ = ∑ x ∈ T, (((F.filter (fun u => f u = x)).card : ℕ) : ℝ) := by
      exact_mod_cast badSet_card_sum_fibers hn hkn hθ D Z
    _ ≤ ∑ _x ∈ T, C₁ * W^ε := Finset.sum_le_sum hcontrib
    _ = (T.card : ℝ) * (C₁ * W^ε) := by simp
    _ ≤ (Q * W^(n-k)) * (C₁ * W^ε) := mul_le_mul_of_nonneg_right htcard (by positivity)
    _ = _ := by
      change _ = Q * C₁ * W ^ ((n-k : ℕ) + ε)
      rw [Real.rpow_add hWpos, Real.rpow_natCast]
      ring

theorem short_vector_average {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D Z : ℕ, 0 < D → 0 < Z →
      ((badSet hkn θ D Z).card : ℝ) ≤ C * ((D : ℝ) * Z) ^ ((n-k : ℕ) + ε) := by
  let := radicalField hn hθ
  let := radical_number_field hn hθ
  apply short_vector_average_in_model (K := RadicalAlgebra n θ) hn hkn hθ _ ε hε
  exact (RingEquiv.refl _).toRatAlgEquiv

theorem mem_badSet_iff_shortest {n k θ D Z : ℕ} {hkn : k ≤ n} {d : Fin n → ℤ} :
    d ∈ badSet hkn θ D Z ↔ d ∈ positiveBox n D ∧
      ∃ e : Fin n → ℤ, shortWitness hkn θ Z d e ∧ ∀ w : Fin n → ℤ, w ≠ 0 →
        w ∈ (MaynardLattice.tailMap hkn (MaynardLattice.mulMatrix (θ : ℤ) d)).ker → ‖e‖ ≤ ‖w‖ := by
  classical
  constructor
  · intro hd
    obtain ⟨hbox, v, hv⟩ := (@Finset.mem_filter _ _ _ _ _).mp hd
    let L := (MaynardLattice.tailMap hkn (MaynardLattice.mulMatrix (θ : ℤ) d)).ker
    let P (a : ℕ) := ∃ w : Fin n → ℤ, w ≠ 0 ∧ w ∈ L ∧ MaynardLattice.coordinateHeight w = a
    have hp : ∃ a, P a := ⟨_, v, hv.1, hv.2.1, rfl⟩
    obtain ⟨e,he,heL,hmin⟩ := Nat.find_spec hp
    have hleast (w : Fin n → ℤ) (hw : w ≠ 0) (hwL : w ∈ L) : ‖e‖ ≤ ‖w‖ := by
      rw [MaynardLattice.supnorm_eq_height, MaynardLattice.supnorm_eq_height, hmin]
      exact_mod_cast Nat.find_min' hp (show P (MaynardLattice.coordinateHeight w) from ⟨w, hw, hwL, rfl⟩)
    exact ⟨hbox, e, ⟨he, heL, (hleast v hv.1 hv.2.1).trans hv.2.2⟩, hleast⟩
  · rintro ⟨hbox, e, he, _⟩
    exact mem_filter.mpr ⟨hbox, e, he⟩

theorem short_vector_average_all {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D Z : ℕ,
      ((badSet hkn θ D Z).card : ℝ) ≤ C * ((D : ℝ) * Z) ^ ((n-k : ℕ) + ε) := by
  classical
  obtain ⟨C, hC, h⟩ := short_vector_average hn hkn hθ ε hε
  refine ⟨C, hC, ?_⟩
  intro D Z
  by_cases hpos : 0 < D ∧ 0 < Z
  · exact h D Z hpos.1 hpos.2
  have hempty : badSet hkn θ D Z = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hbox, e, he, _⟩ := mem_badSet_iff_shortest.mp hd
    obtain ⟨h1, h2⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hbox ⟨0,hn⟩)
    have hZ : Z = 0 := by omega
    have hz : ‖e‖ ≤ 0 := by simpa only [hZ, Nat.cast_zero] using he.2.2
    exact he.1 (norm_le_zero_iff.mp hz)
  rw [hempty, card_empty, Nat.cast_zero]
  exact mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)

theorem short_vector_average_real {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D Z : ℝ, 0 ≤ D → 0 ≤ Z →
      ((badSet hkn θ ⌊D⌋₊ ⌊Z⌋₊).card : ℝ) ≤ C * (D * Z) ^ ((n-k : ℕ) + ε) := by
  obtain ⟨C, hC, h⟩ := short_vector_average_all hn hkn hθ ε hε
  refine ⟨C, hC, ?_⟩
  intro D Z hD hZ
  apply (h ⌊D⌋₊ ⌊Z⌋₊).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow (by positivity) (mul_le_mul (Nat.floor_le hD) (Nat.floor_le hZ) (Nat.cast_nonneg _) hD)
  exact add_nonneg (Nat.cast_nonneg _) hε.le

end MaynardShortAverage
