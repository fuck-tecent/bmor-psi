import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightFramework

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M87300 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.v786994
open NumberField Module AbcStatement Filter MvPolynomial

def NumMap : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def w189488 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : w946322 U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def w172363 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : w946322 U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.CharZeroH x

def w577268 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : w946322 U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : PtA K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def w295670 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : w946322 U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.CharZeroH y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def w147478 : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def w306177 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → w850248.w101243 κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def w197327 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (infPlace : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), infPlace.FG ∧ (⊤ : IntermediateField infPlace K₀).FG ∧ IsTranscendenceBasis infPlace T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ infPlace, j x ∈ κ

def w283361 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (infPlace : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infPlace T₀ → (∀ x ∈ infPlace, j x ∈ κ) → w850248.w101243 infPlace D₀ T₀ →
    w850248.w101243 κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def w416564 : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = w440787 (some (e w)) x

open Classical in
def w504534 : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', w449595 j u a b' = ∑ᶠ w, (Real.log (w440787 w (j (b w))) -
    w.elim 0 fun q => if ∃ k, w440787 w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def w007424 : Prop := NumMap → w188345
def w968005 : Prop := NumMap → w189488 → w172363
def w911888 : Prop := w189488 → w577268
def w462022 : Prop := w189488 → w295670
def w186184 : Prop := w850248.w469660 → w306177 ∧ w283361
def w625638 : Prop := w866641 → w172363 → w147478 → w306177 → w605869
def w345037 : Prop := w416564 → w504534
def w926339 : Prop :=
  w189488 → w577268 → w295670 → w197327 → w283361 → w504534 → w949818

theorem w092482 (dual : w866641) (ext : w850248.w469660) (height : NumMap) (value : w189488)
    (generated : w147478) (constants : w197327) (idealNeZero : w416564) (w210473 : w007424)
    (castNonnegDivNonneg : w968005) (points : w911888) (relation : w462022) (w072832 : w186184)
    (w793227 : w625638) (sum : w345037) (gate : w926339) :
    w188345 ∧ w605869 ∧ w949818 :=
  ⟨w210473 height, w793227 dual (castNonnegDivNonneg height value) generated (w072832 ext).1,
    gate value (points value) (relation value) constants (w072832 ext).2 (sum idealNeZero)⟩

end Arithmetic.V.RationalAbc.v786994
end
end

/- P.M43152 -/
section
namespace Arithmetic.V.w159965

open NumberField IsDedekindDomain MvPolynomial AbcStatement

noncomputable def w307728 : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem w842011 (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    w307728 x ∈ I.map w307728 ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective w307728 w307728.surjective).1 h
    exact w307728.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem w307728

theorem w427080 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map w307728) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map w307728) w307728 rfl).toEquiv

theorem w427792 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map w307728 := by
  rw [w427080]
  exact Int.ideal_span_absNorm_eq_self _

theorem w742987 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, w427792, ← w842011, map_intCast, Int.cast_id]

theorem w844101 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have hJA : (v.asIdeal.map w307728).IsPrime := Ideal.map_isPrime_of_equiv w307728
  rw [← w427792] at hJA
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 hJA)

theorem w363298 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n := by
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← w742987, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem w177942 : Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map w307728 = w.asIdeal.map w307728 := by
    rw [← w427792, ← w427792, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← w842011, h', w842011]

variable {k : ℕ}

theorem w282708 (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ))
    (hvAux : ∀ j : Fin 1, ∃ b : Fin (k + 2), v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (w373006 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)) :
    Ideal.absNorm v.asIdeal ∈ (∏ j, a j).natAbs.primeFactors := by
  have hprodA : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hdvd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ ∏ j, a j := by
    by_contra hnd
    have honeA : ∀ i, v.valuation ℚ (a i : ℚ) = 1 := by
      intro i
      by_contra hi
      exact hnd (((w363298 v (a i)).1 hi).trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
    obtain ⟨b, hb⟩ := hvAux 0
    simp only [w373006, map_prod, aeval_X, map_div₀, honeA, div_one, Finset.prod_const_one, one_pow] at hb
    exact lt_irrefl _ hb
  rw [Nat.mem_primeFactors]
  exact ⟨w844101 v, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hprodA⟩

theorem w724826 (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) :
    (w018343 k).w372658 (F := ℚ) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) ≤
      Real.log (naturalRadical (∏ j, a j).natAbs) := by
  unfold Pair.w372658
  rw [Module.finrank_self, Nat.cast_one, div_one]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ∀ j : Fin 1, ∃ b : Fin (k + 2),
    v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (w373006 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)} with hS
  change ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S ⊆
      (((∏ j, a j).natAbs.primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, hvAux, rfl⟩
    exact w282708 a ha v hvAux
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    w177942.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (naturalRadical (∏ j, a j).natAbs : ℝ) := by
        rw [naturalRadical, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end Arithmetic.V.w159965
end

/- P.M02736 -/
section
namespace Arithmetic.V.w159965

open MvPolynomial AbcStatement

variable {k : ℕ}

noncomputable def w921053 (i : Fin (k + 2)) : w747048 k :=
  w348401 k i / ∏ j, w348401 k j

theorem w752264 (b i : Fin (k + 2)) :
    w348401 k i / w348401 k b ∈ (w018343 k).chartA b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem w779374 {b : Fin (k + 2)} {q : PrimeSpectrum ((w018343 k).chartA b)}
    {y : w747048 k} (h : y ∈ (w018343 k).chartA b) : (w018343 k).w317210 b q y :=
  ⟨1, fun h1 => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by
    change (1 : w747048 k) * y ∈ _
    rw [one_mul]; exact h⟩

theorem w347391 (b a l : Fin (k + 2)) :
    (∏ i, w348401 k i / w348401 k b) * (w348401 k a / w348401 k l) ∈
      (w018343 k).chartA b := by
  have hl := w044324 k l
  have hb := w044324 k b
  have h : (∏ i, w348401 k i / w348401 k b) * (w348401 k a / w348401 k l) =
      (w348401 k a / w348401 k b) *
        ∏ i ∈ Finset.univ.erase l, w348401 k i / w348401 k b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w348401 k i / w348401 k b)
      (Finset.mem_univ l)]
    field_simp
  rw [h]
  exact mul_mem (w752264 b a) (Subalgebra.prod_mem _ fun i _ => w752264 b i)

theorem w177993 {b : Fin (k + 2)} {y z : w747048 k} (h : y * z ∈ (w018343 k).chartA b) :
    y ^ 1 * z ∈ (w018343 k).chartA b := by
  rwa [pow_one]

theorem w062076 {b : Fin (k + 2)} {y z w : w747048 k}
    (h : y * (w / z) ∈ (w018343 k).chartA b) : y ^ 1 * (z / w)⁻¹ ∈ (w018343 k).chartA b := by
  rwa [pow_one, inv_div]

theorem w274571 (b : Fin (k + 2)) (q : PrimeSpectrum ((w018343 k).chartA b)) (a l : Fin (k + 2)) :
    (w018343 k).w000290 b q (w348401 k a / w348401 k l) := by
  have hg : ∀ j : Fin (w018343 k).r,
      @Eq (w747048 k) (aeval (fun i => (w018343 k).x i / (w018343 k).x b) ((w018343 k).g j))
        (∏ i, w348401 k i / w348401 k b) := by
    intro j
    change aeval (fun i => w348401 k i / w348401 k b) (w373006 k) = _
    simp [w373006]
  refine ⟨div_ne_zero (w044324 k a) (w044324 k l), fun j => ⟨1, ?_, ?_⟩⟩
  · apply w779374
    rw [hg]
    exact w177993 (w347391 b a l)
  · apply w779374
    rw [hg]
    exact w062076 (w347391 b l a)

noncomputable def w078798 (o : Fin (k + 2)) : w747048 k := (w018343 k).w965591 (w278216 k o)

theorem w208411 (o : Fin (k + 2)) :
    w078798 o = w089386 k o * w348401 k o / ∏ i, w348401 k i :=
  w524214 o

noncomputable def w348651 (i b o : Fin (k + 2)) : w747048 k :=
  if o = b then 0 else if o = Fin.last (k + 1) then -(w348401 k i / w348401 k b)
    else w348401 k i / w348401 k b

theorem w692468 (i b : Fin (k + 2)) :
    w921053 i = ∑ o : Fin (k + 2), w348651 i b o * w078798 o := by
  have hP : ∏ j, w348401 k j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => w044324 k j
  have hb := w044324 k b
  simp only [w208411, w921053, w348651]
  have htermA : ∀ o : Fin (k + 2), (if o = b then (0 : w747048 k) else
      if o = Fin.last (k + 1) then -(w348401 k i / w348401 k b)
        else w348401 k i / w348401 k b) *
        (w089386 k o * w348401 k o / ∏ j, w348401 k j) =
      -(w348401 k i / w348401 k b) * w348401 k o / ∏ j, w348401 k j -
        if o = b then -(w348401 k i / w348401 k b) * w348401 k o /
          ∏ j, w348401 k j else 0 := by
    intro o
    unfold w089386
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun o _ => htermA o, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b), ← Finset.sum_div, ← Finset.mul_sum, w337045]
  field_simp
  ring

theorem w879821 (i b : Fin (k + 2)) :
    w921053 i / w348401 k b ^ 0 =
      ∑ o : Fin (k + 2), w348651 i b o * ∏ _e : Fin 1, w078798 o := by
  rw [pow_zero, div_one, w692468 i b]
  simp

theorem w392859 (i : Fin (k + 2)) :
    (w018343 k).w248041 1 0 (w921053 i) := by
  intro b q
  refine ⟨k + 2, w348651 i b, fun o _ => w278216 k o, ?_, ?_, ?_⟩
  · intro o
    apply w779374
    unfold w348651
    split_ifs
    · exact zero_mem _
    · exact neg_mem (w752264 b i)
    · exact w752264 b i
  · intro o _ j
    exact w274571 b q _ _
  · exact w879821 i b

end Arithmetic.V.w159965
end

/- P.M55100 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL
open w313156 NumberField Height MvPolynomial Module

theorem w717525 {ι M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {w : ι → M}
    {φ : MvPolynomial ι ℤ} {k : M} (f : M →+ N) (h : φ.IsWeightedHomogeneous w k) :
    φ.IsWeightedHomogeneous (f ∘ w) (f k) := by
  intro d hd
  rw [← h hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, map_sum]
  simp only [Function.comp_apply, map_nsmul]

theorem w996703 {ι κ M : Type*} [AddCommMonoid M] (e : ι ≃ κ) {w : ι → M}
    {φ : MvPolynomial ι ℤ} {k : M} (h : φ.IsWeightedHomogeneous w k) :
    (rename e φ).IsWeightedHomogeneous (w ∘ e.symm) k := by
  intro d hd
  have hd' : d = (d.mapDomain e.symm).mapDomain e := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  rw [hd', coeff_rename_mapDomain e e.injective] at hd
  rw [hd', ← h hd, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • (w ∘ e.symm) i) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp

theorem w723486 {ι κ B B' : Type} [DecidableEq B] [DecidableEq B'] {β : ι → B} {β' : κ → B'} {n : ℕ}
    {G : MvPolynomial ι ℤ} (e : ι ≃ κ) (f : (B → ℕ) →+ (B' → ℕ))
    (hf : ∀ l, f (Pi.single (β l) 1) = Pi.single (β' (e l)) 1) (h : w313156.MatDer β n G) :
    w313156.MatDer β' n (rename e G) := by
  unfold w313156.MatDer at h ⊢
  obtain ⟨⟨k, hk⟩, hdegAux, hc⟩ := h
  refine ⟨⟨f k, ?_⟩, (totalDegree_rename_le _ _).trans hdegAux, fun α => ?_⟩
  · have hw : (fun l => Pi.single (β' l) 1 : κ → B' → ℕ) = (f ∘ fun l => Pi.single (β l) 1) ∘ e.symm := by
      funext l
      simp [hf]
    rw [hw]
    exact w996703 e (w717525 f hk)
  · by_cases hα : ∃ u : ι →₀ ℕ, Finsupp.mapDomain e u = α
    · obtain ⟨u, rfl⟩ := hα
      rw [coeff_rename_mapDomain _ e.injective]
      exact hc u
    · rw [coeff_rename_eq_zero _ _ _ fun u hu => (hα ⟨u, hu⟩).elim]
      simp

theorem w920146 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : w313156.MatDer β m G) : w313156.MatDer β n G := by
  unfold w313156.MatDer at h ⊢
  exact ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

theorem w752434 (ι : Type) [Fintype ι] (n : ℕ) :
    {G : MvPolynomial ι ℤ | G.totalDegree ≤ n ∧ ∀ α, (G.coeff α).natAbs ≤ n}.Finite := by
  classical
  let code : MvPolynomial ι ℤ → (ι → Fin (n + 1)) → ℤ :=
    fun G α => G.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))
  refine Set.Finite.of_finite_image (f := code) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(n : ℤ)) n) fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨G, hG, rfl⟩
    refine Set.mem_univ_pi.mpr fun α => Set.mem_Icc.mpr ?_
    have h1 : ((G.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))).natAbs : ℤ) ≤ n := by
      exact_mod_cast hG.2 _
    rw [Int.natCast_natAbs] at h1
    exact abs_le.mp h1
  · intro G hG G' hG' hcode
    ext α
    by_cases hα : ∀ i, α i ≤ n
    · have h1 := congrFun hcode fun i => ⟨α i, Nat.lt_succ_of_le (hα i)⟩
      simpa [code] using h1
    · push_neg at hα
      obtain ⟨i, hi⟩ := hα
      have hz : ∀ H : MvPolynomial ι ℤ, H.totalDegree ≤ n → H.coeff α = 0 := by
        intro H hH
        by_contra hNeA
        have h2 := (monomial_le_degreeOf i (mem_support_iff.mpr hNeA)).trans
          ((degreeOf_le_totalDegree H i).trans hH)
        omega
      rw [hz G hG.1, hz G' hG'.1]

def w535561 (n a c m : ℕ) : Set ((Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ)) :=
  {p | ∀ i, w313156.MatDer p.1 n (p.2 i)}

theorem w641592 (n a c m : ℕ) : (w535561 n a c m).Finite := by
  refine (Set.finite_univ.prod (Set.Finite.pi (t := fun _ => {G : MvPolynomial (Fin a ⊕ Fin c) ℤ |
    G.totalDegree ≤ n ∧ ∀ α, (G.coeff α).natAbs ≤ n}) fun _ =>
      w752434 _ n)).subset ?_
  intro p hp
  have hp' : ∀ i, w313156.MatDer p.1 n (p.2 i) := hp
  refine Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_univ_pi.mpr fun i => ?_⟩
  have hi := hp' i
  unfold w313156.MatDer at hi
  exact ⟨hi.2.1, hi.2.2⟩

def JetSystem.w134502 {n a c m : ℕ} (p : (Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ))
    (hp : p ∈ w535561 n a c m) : JetSystem where
  σ := Fin a
  ν := Fin c
  B := Fin m
  β := p.1
  ρ := p.2
  homogeneous i := by
    have h : w313156.MatDer p.1 n (p.2 i) := (show ∀ i, w313156.MatDer p.1 n (p.2 i) from hp) i
    unfold w313156.MatDer at h
    exact h.1

def w781638 {B B' : Type} (P : Set B) (eB : P ≃ B') : (B → ℕ) →+ (B' → ℕ) where
  toFun g j := g (eB.symm j).1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w776297 {B B' : Type} (P : Set B) (eB : P ≃ B') (g : B → ℕ) (j : B') :
    w781638 P eB g j = g (eB.symm j).1 := rfl

open Classical in
def w388948 {ι B B' : Type} (β : ι → B) (eB : Set.range β ≃ B') : (B' → ℕ) →+ (B → ℕ) where
  toFun g b := if h : b ∈ Set.range β then g (eB ⟨b, h⟩) else 0
  map_zero' := by funext b; simp
  map_add' g g' := by
    funext b
    by_cases h : b ∈ Set.range β
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero]

open Classical in
theorem w278793 {ι B B' : Type} (β : ι → B) (eB : Set.range β ≃ B') (g : B' → ℕ) (b : B) :
    w388948 β eB g b = if h : b ∈ Set.range β then g (eB ⟨b, h⟩) else 0 := rfl

theorem JetSystem.NumRk5.mono {S : JetSystem} {ε : ℝ} {e e' : ℕ} {C C' : ℕ → ℝ} (h : S.NumRk5 ε e C) (he : e ≤ e')
    (hC : ∀ d, C d ≤ C' d) : S.NumRk5 ε e' C' := by
  intro F _ _ x v hx
  rcases h F x v hx with ⟨H, hNeA, hs, hz⟩ | hle
  · exact Or.inl ⟨H, hNeA, w920146 he hs, hz⟩
  · refine Or.inr (hle.trans ?_)
    have hd : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have h1 := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h1
    have h0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h2 := Real.log_nonneg hd
      linarith
    unfold JetSystem.rhs
    have h3 := mul_le_mul_of_nonneg_right (hC (finrank ℚ F)) h0
    linarith

theorem JetSystem.NumRk5.w387896 {S T : JetSystem} (w105730 : S.σ ≃ T.σ) (w475920 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B)
    (hβ : ∀ l, T.β (Equiv.sumCongr w105730 w475920 l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (w475920 i) = rename (Equiv.sumCongr w105730 w475920) (S.ρ i)) {ε : ℝ} (hε : 0 ≤ ε) {e : ℕ}
    {C : ℕ → ℝ} (hT : T.NumRk5 ε e C) : S.NumRk5 ε e C := by
  set E := Equiv.sumCongr w105730 w475920 with hE
  have hNormLeMul : ∀ s, E (.inl s) = .inl (w105730 s) := fun _ => rfl
  have w433009 : ∀ t, E.symm (.inl t) = .inl (w105730.symm t) := fun _ => rfl
  have w992998 : ∀ j, E.symm (.inr j) = .inr (w475920.symm j) := fun _ => rfl
  have hLamBd4 : ∀ i, T.ρ i = rename E (S.ρ (w475920.symm i)) := fun i => by
    rw [← hρ, Equiv.apply_symm_apply]
  have hβ' : ∀ l, T.β l = eB ⟨S.β (E.symm l), Set.mem_range_self _⟩ := fun l => by
    rw [← hβ, Equiv.apply_symm_apply]
  have w784928 : ∀ s, T.β (.inl (w105730 s)) = eB ⟨S.β (.inl s), Set.mem_range_self _⟩ := fun s => by
    rw [← hNormLeMul, hβ]
  have w294159 : ∀ t, T.β (.inl t) = eB ⟨S.β (.inl (w105730.symm t)), Set.mem_range_self _⟩ := fun t => by
    rw [← w784928, Equiv.apply_symm_apply]
  intro F _ _ x v hx
  obtain ⟨h0, hdetAux, hSpanGtWithLp, htan⟩ := hx
  obtain ⟨x', hx'⟩ : ∃ x' : T.σ ⊕ T.ν → F, x' = x ∘ E.symm := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : T.σ → T.σ ⊕ T.ν → F, ∀ s l, v' s l = v (w105730.symm s) (E.symm l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxE : x' ∘ E = x := by
    rw [hx']
    funext l
    simp
  have hpd : ∀ i l, aeval x' (pderiv l (T.ρ i)) = aeval x (pderiv (E.symm l) (S.ρ (w475920.symm i))) := by
    intro i l
    obtain ⟨l, rfl⟩ := E.surjective l
    rw [hLamBd4 i, pderiv_rename E.injective, aeval_rename, hxE, E.symm_apply_apply]
  have hxTAux : T.OrderHypotheses x' v' := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [hLamBd4 i, aeval_rename, hxE]
      exact h0 _
    · have hm : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (T.ρ i))) =
          (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).submatrix w475920.symm w475920.symm := by
        ext i j
        simp [hpd, w992998]
      rw [hm, Matrix.det_submatrix_equiv_self]
      exact hdetAux
    · rw [hv', w433009, hSpanGtWithLp]
      simp
    · calc ∑ l, v' s l * aeval x' (pderiv l (T.ρ i))
          = ∑ l, v (w105730.symm s) (E.symm l) * aeval x (pderiv (E.symm l) (S.ρ (w475920.symm i))) := by
            simp only [hv', hpd]
        _ = ∑ l, v (w105730.symm s) l * aeval x (pderiv l (S.ρ (w475920.symm i))) :=
            Equiv.sum_comp E.symm (fun l => v (w105730.symm s) l * aeval x (pderiv l (S.ρ (w475920.symm i))))
        _ = 0 := htan _ _
  rcases hT F x' v' hxTAux with ⟨H, hNeA, hs, hz⟩ | hle
  · left
    have hL : ∀ t, w388948 S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (w105730.symm t))) 1 := by
      intro t
      funext b
      rw [w278793, w294159]
      by_cases hb : b ∈ Set.range S.β
      · rw [dif_pos hb, Pi.single_apply, Pi.single_apply]
        simp only [eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · rw [dif_neg hb, Pi.single_apply, if_neg]
        rintro rfl
        exact hb ⟨_, rfl⟩
    refine ⟨rename w105730.symm H, fun h => hNeA (rename_injective _ w105730.symm.injective (by rw [h, map_zero])),
      w723486 w105730.symm (w388948 S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ w105730.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', w433009]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl},
        T.β ∘ (E ∘ I.1 ∘ w105730.symm) = T.β ∘ Sum.inl := by
      intro I
      funext t
      have h1 := congrFun I.2 (w105730.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, w294159]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl},
        S.β ∘ (E.symm ∘ I.1 ∘ w105730) = S.β ∘ Sum.inl := by
      intro I
      funext s
      have h1 := congrFun I.2 (w105730 s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I.1 (w105730 s)), w784928] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} ≃
        {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl} :=
      { toFun := fun I => ⟨E ∘ I.1 ∘ w105730.symm, hJ1 I⟩
        invFun := fun I => ⟨E.symm ∘ I.1 ∘ w105730, hJ2 I⟩
        left_inv := fun I => Subtype.ext (funext fun s => by simp)
        right_inv := fun I => Subtype.ext (funext fun t => by simp) }
    have hJA : ∀ I, (J I).1 = E ∘ I.1 ∘ w105730.symm := fun _ => rfl
    have hplAux : T.w349835 v' ∘ J = S.w349835 v := by
      funext I
      simp only [Function.comp_apply]
      unfold JetSystem.w349835
      rw [← Matrix.det_submatrix_equiv_self w105730.symm (Matrix.of fun s t => v s (I.1 t))]
      congr 1
      ext s t
      simp [hJA, hv']
    have hlh : logHeight (S.w349835 v) = logHeight (T.w349835 v') := by
      rw [← hplAux, logHeight_comp_equiv]
    have hSumEqZero : ∀ b (hb : b ∈ Set.range S.β), w485692 T.β x' (eB ⟨b, hb⟩) = w485692 S.β x b := by
      intro b hb
      unfold w313156.w485692
      let K : {l // S.β l = b} ≃ {l // T.β l = eB ⟨b, hb⟩} :=
        E.subtypeEquiv fun l => by rw [hβ, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      rw [← logHeight_comp_equiv K]
      congr 1
      funext l
      simp [K, hx']
    have w703883 : ∑ t, w485692 T.β x' (T.β (.inl t)) = ∑ s, w485692 S.β x (S.β (.inl s)) := by
      rw [← Equiv.sum_comp w105730]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [w784928, hSumEqZero]
    have w182475 : ∑ b, w485692 T.β x' b ≤ ∑ b, w485692 S.β x b := by
      rw [← Equiv.sum_comp eB]
      calc ∑ r : Set.range S.β, w485692 T.β x' (eB r)
          = ∑ r : Set.range S.β, w485692 S.β x r.1 := Finset.sum_congr rfl fun r _ => hSumEqZero r.1 r.2
        _ = ∑ b ∈ Finset.univ.map (Function.Embedding.subtype _), w485692 S.β x b :=
            (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ Set.range S.β))
              (w485692 S.β x)).symm
        _ ≤ ∑ b, w485692 S.β x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => logHeight_nonneg _
    rw [hlh]
    refine hle.trans ?_
    unfold JetSystem.rhs
    rw [w703883]
    have h3 := mul_le_mul_of_nonneg_left w182475 hε
    linarith

theorem w671104 : w049159 := by
  intro h
  have key : ∀ (n a c m : ℕ) (p : (Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ))
      (hp : p ∈ w535561 n a c m), ∃ (e : ℕ) (C : ℕ → ℝ), (JetSystem.w134502 p hp).NumRk5 (1 / ((n : ℝ) + 1)) e C :=
    fun n a c m p hp => h _ _ (by positivity)
  choose E Cb hECImpl using key
  obtain ⟨evalIdentity, w758808⟩ : ∃ evalIdentity : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → E n a c m p hp ≤ evalIdentity n := by
    refine ⟨fun n => ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (w641592 n a c m).toFinset.attach,
        E n a c m q.1 ((w641592 n a c m).mem_toFinset.mp q.2), fun n a c m p hp ha hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (w641592 n a c m).toFinset =>
      E n a c m q.1 ((w641592 n a c m).mem_toFinset.mp q.2)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_attach _ ⟨p, (w641592 n a c m).mem_toFinset.mpr hp⟩)
  obtain ⟨addSubgroupLam, short3⟩ : ∃ addSubgroupLam : ℕ → ℕ → ℕ, ∀ n a c m p hp d, a ≤ n → c ≤ n → m ≤ n →
      Cb n a c m p hp d ≤ (addSubgroupLam n d : ℝ) := by
    refine ⟨fun n d => ⌈∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (w641592 n a c m).toFinset.attach,
        |Cb n a c m q.1 ((w641592 n a c m).mem_toFinset.mp q.2) d|⌉₊,
      fun n a c m p hp d ha hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (w641592 n a c m).toFinset =>
      |Cb n a c m q.1 ((w641592 n a c m).mem_toFinset.mp q.2) d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_attach _ ⟨p, (w641592 n a c m).mem_toFinset.mpr hp⟩)
  refine ⟨evalIdentity, addSubgroupLam, ?_⟩
  intro n σ ν B _ _ _ _ _ _ β ρ hcard finsuppSingle_53 F _ _ x v h0 hdetAux hSpanGtWithLp htan
  let S : JetSystem :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ
      homogeneous := fun i => by
        have hs := finsuppSingle_53 i
        unfold w313156.MatDer at hs
        exact hs.1 }
  obtain ⟨w105730⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨w475920⟩ : Nonempty (ν ≃ Fin (Fintype.card ν)) := ⟨Fintype.equivFin ν⟩
  obtain ⟨eB⟩ : Nonempty (Set.range β ≃ Fin (Fintype.card (Set.range β))) := ⟨Fintype.equivFin _⟩
  have hcards : Fintype.card σ + Fintype.card ν ≤ n := by
    rw [← Fintype.card_sum]
    exact hcard
  have hm : Fintype.card (Set.range β) ≤ n := (Fintype.card_range_le β).trans hcard
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν) → Fin (Fintype.card (Set.range β)),
      ∀ l, β' l = eB ⟨β ((Equiv.sumCongr w105730 w475920).symm l), Set.mem_range_self _⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ', hLamBd4⟩ : ∃ ρ' : Fin (Fintype.card ν) → MvPolynomial (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) ℤ,
      ∀ i, ρ' i = rename (Equiv.sumCongr w105730 w475920) (ρ (w475920.symm i)) := ⟨_, fun _ => rfl⟩
  have hp : (β', ρ') ∈ w535561 n _ _ _ := by
    rw [w535561, Set.mem_setOf_eq]
    intro i
    show w313156.MatDer β' n (ρ' i)
    rw [hLamBd4 i]
    refine w723486 _ (w781638 (Set.range β) eB) (fun l => ?_) (finsuppSingle_53 (w475920.symm i))
    have hb : β' (Equiv.sumCongr w105730 w475920 l) = eB ⟨β l, Set.mem_range_self l⟩ := by
      rw [hβ', Equiv.symm_apply_apply]
    rw [hb]
    funext j
    rw [w776297, Pi.single_apply, Pi.single_apply]
    by_cases hj : j = eB ⟨β l, Set.mem_range_self l⟩
    · subst hj
      simp
    · rw [if_neg hj, if_neg]
      intro h1
      exact hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
  have hS : S.NumRk5 (1 / ((n : ℝ) + 1)) (E n _ _ _ (β', ρ') hp) (Cb n _ _ _ (β', ρ') hp) :=
    JetSystem.NumRk5.w387896 (S := S) (T := JetSystem.w134502 (β', ρ') hp) w105730 w475920 eB
      (fun l => (hβ' (Equiv.sumCongr w105730 w475920 l)).trans
        (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
      (fun i => (hLamBd4 (w475920 i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply w475920 i))))
      (by positivity) (hECImpl n _ _ _ (β', ρ') hp)
  have hS' := hS.mono (w758808 n _ _ _ _ hp (by omega) (by omega) hm)
    (fun d => short3 n _ _ _ _ hp d (by omega) (by omega) hm)
  have hx : S.OrderHypotheses x v := ⟨h0, hdetAux, hSpanGtWithLp, htan⟩
  exact hS' F x v hx

end Arithmetic.V.valAuxL
end
end

/- P.M97096 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL
open w313156 AbcStatement MvPolynomial

namespace w069332

variable {S : JetSystem} {lead : S.B → S.σ}

theorem mvP7 {A B ι : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

abbrev w768528 (M : S.BinGauss lead) : IntermediateField ℚ M.P.K :=
  IntermediateField.adjoin ℚ (Set.range fun s => M.X (.inl s))

theorem w181630 (M : S.BinGauss lead) (D : Derivation (w768528 M) M.P.K M.P.K) : D = 0 := by
  set D' : Derivation ℚ M.P.K M.P.K := D.restrictScalars ℚ with hD'
  have hX : ∀ s, D' (M.X (.inl s)) = 0 := fun s => by
    have h : M.X (.inl s) = algebraMap (w768528 M) M.P.K
        ⟨_, IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩⟩ := rfl
    rw [hD', Derivation.restrictScalars_apply, h, Derivation.map_algebraMap]
  have hc : ∀ k, M.P.evalEqPoly.repr D' k = 0 := fun k => by
    have h := congrArg (fun E : Derivation ℚ M.P.K M.P.K => E (M.X (.inl (M.free k).1)))
      (M.P.evalEqPoly.sum_repr D')
    simp only [hX] at h
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum] at h
    simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, M.dual,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun e => hj (M.free.injective (Subtype.ext e)))
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl] at h
    exact h
  have h0 : D' = 0 := M.P.evalEqPoly.ext_elem fun k => by simp [hc k]
  ext y
  have := congrArg (fun E : Derivation ℚ M.P.K M.P.K => E y) h0
  simpa [hD'] using this

theorem w225656 (M : S.BinGauss lead) : Subsingleton Ω[M.P.K⁄w768528 M] := by
  have key : ∀ ω : Ω[M.P.K⁄w768528 M], ω = 0 := fun ω => by
    refine (Module.forall_dual_apply_eq_zero_iff M.P.K ω).mp fun f => ?_
    have hf : f = 0 := (KaehlerDifferential.linearMapEquivDerivation (w768528 M) M.P.K).map_eq_zero_iff.mp
      (w181630 M _)
    simp [hf]
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem v021012 (M : S.BinGauss lead) : Algebra.IsAlgebraic (w768528 M) M.P.K := by
  classical
  have : Algebra.FormallyUnramified (w768528 M) M.P.K := ⟨w225656 M⟩
  have : Algebra.EssFiniteType (w768528 M) M.P.K := by
    rw [← IntermediateField.fg_top_iff]
    refine ⟨Finset.univ.image M.P.x, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    intro y _
    have hle : IntermediateField.adjoin ℚ (Set.range M.P.x) ≤
        (IntermediateField.adjoin (w768528 M) (Set.range M.P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz =>
        (IntermediateField.mem_restrictScalars _).mpr (IntermediateField.subset_adjoin _ _ hz)
    rw [M.P.w501751] at hle
    exact hle trivial
  have := Algebra.FormallyUnramified.isSeparable (w768528 M) M.P.K
  exact Algebra.IsSeparable.isAlgebraic _ _

theorem evalAdj (M : S.BinGauss lead) (p : MvPolynomial S.σ ℤ) :
    aeval (fun s => M.X (.inl s)) p ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem (Algebra.adjoin ℚ (Set.range M.X)) a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p s hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (Sum.inl s)))

def w243988 (M : S.BinGauss lead) : IntermediateField ℚ M.P.K :=
  Subalgebra.toIntermediateField
    { carrier := {y | ∃ p q : MvPolynomial S.σ ℤ, aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
        aeval (fun s => M.X (.inl s)) p * y = aeval (fun s => M.X (.inl s)) q}
      mul_mem' := by
        rintro a b ⟨p, q, hp, h⟩ ⟨p', q', hp', h'⟩
        refine ⟨p * p', q * q', by simpa using mul_ne_zero hp hp', ?_⟩
        simp only [map_mul, ← h, ← h']
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩, add_mem' := by
        rintro a b ⟨p, q, hp, h⟩ ⟨p', q', hp', h'⟩
        refine ⟨p * p', q * p' + p * q', by simpa using mul_ne_zero hp hp', ?_⟩
        simp only [map_mul, map_add, ← h, ← h']
        ring
      zero_mem' := ⟨1, 0, by simp, by simp⟩
      algebraMap_mem' := fun r => by
        have hd : (r.den : M.P.K) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hr : algebraMap ℚ M.P.K r = (r.num : M.P.K) / (r.den : M.P.K) := by
          rw [eq_ratCast, Rat.cast_def]
        refine ⟨(r.den : MvPolynomial S.σ ℤ), (r.num : MvPolynomial S.σ ℤ), by rw [map_natCast]; exact hd, ?_⟩
        rw [map_natCast, map_intCast, hr]
        field_simp }
    (by
      rintro y ⟨p, q, hp, h⟩
      by_cases hy : y = 0
      · exact ⟨1, 0, by simp, by simp [hy]⟩
      · refine ⟨q, p, ?_, ?_⟩
        · rw [← h]
          exact mul_ne_zero hp hy
        · rw [← h]
          field_simp)

theorem w172863 (M : S.BinGauss lead) : w768528 M ≤ w243988 M :=
  IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨s, rfl⟩
    exact ⟨1, X s, by simp, by simp⟩)

def algebE (M : S.BinGauss lead) : Subalgebra (w768528 M) M.P.K := {
  carrier := {y | ∃ p : MvPolynomial S.σ ℤ, aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
    aeval (fun s => M.X (.inl s)) p * y ∈ Algebra.adjoin ℚ (Set.range M.X)}
  mul_mem' := by
    rintro a b ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p * p', by simpa using mul_ne_zero hp hp', ?_⟩
    rw [map_mul, show aeval (fun s => M.X (.inl s)) p * aeval (fun s => M.X (.inl s)) p' * (a * b) =
      (aeval (fun s => M.X (.inl s)) p * a) * (aeval (fun s => M.X (.inl s)) p' * b) by ring]
    exact mul_mem h h'
  one_mem' := ⟨1, by simp, by simpa using one_mem _⟩, add_mem' := by
    rintro a b ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p * p', by simpa using mul_ne_zero hp hp', ?_⟩
    rw [map_mul, show aeval (fun s => M.X (.inl s)) p * aeval (fun s => M.X (.inl s)) p' * (a + b) =
      aeval (fun s => M.X (.inl s)) p' * (aeval (fun s => M.X (.inl s)) p * a) +
        aeval (fun s => M.X (.inl s)) p * (aeval (fun s => M.X (.inl s)) p' * b) by ring]
    exact add_mem (mul_mem (evalAdj M p') h) (mul_mem (evalAdj M p) h')
  zero_mem' := ⟨1, by simp, by simpa using zero_mem _⟩
  algebraMap_mem' := fun l => by
    obtain ⟨p, q, hp, h⟩ := w172863 M l.2
    exact ⟨p, hp, by rw [IntermediateField.algebraMap_apply, h]; exact evalAdj M q⟩ }

theorem w184438 (M : S.BinGauss lead) (y : M.P.K) : ∃ p : MvPolynomial S.σ ℤ,
    aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
      aeval (fun s => M.X (.inl s)) p * y ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  have := v021012 M
  let F' : IntermediateField (w768528 M) M.P.K := (algebE M).toIntermediateField fun z hz =>
    Subalgebra.inv_mem_of_algebraic (algebE M) (x := ⟨z, hz⟩) (Algebra.IsAlgebraic.isAlgebraic z)
  have hle : IntermediateField.adjoin ℚ (Set.range M.P.x) ≤ F'.restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    rcases M.w734224 b with h | ⟨l, h⟩
    · rw [h]
      exact one_mem _
    · rw [h]
      refine (IntermediateField.mem_restrictScalars _).mpr ?_
      change M.X l ∈ algebE M
      exact ⟨1, by simp, by simpa using Algebra.subset_adjoin (Set.mem_range_self l)⟩
  rw [M.P.w501751] at hle
  exact hle (IntermediateField.mem_top (x := y))

theorem mvPolyDistinct_2 (M : S.BinGauss lead) (G : Finset M.P.K) : ∃ P : MvPolynomial S.σ ℤ,
    aeval (fun s => M.X (.inl s)) P ≠ 0 ∧
      ∀ g ∈ G, aeval (fun s => M.X (.inl s)) P * g ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  classical
  choose q hq w377427 using w184438 M
  refine ⟨∏ g ∈ G, q g, ?_, fun g hg => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => hq g
  · rw [map_prod, ← Finset.mul_prod_erase G _ hg,
      show aeval (fun s => M.X (.inl s)) (q g) *
          (∏ g' ∈ G.erase g, aeval (fun s => M.X (.inl s)) (q g')) * g =
        (∏ g' ∈ G.erase g, aeval (fun s => M.X (.inl s)) (q g')) *
          (aeval (fun s => M.X (.inl s)) (q g) * g) by ring]
    exact mul_mem (prod_mem fun g' _ => evalAdj M (q g')) (w377427 g)

abbrev w008706 (S : JetSystem) (s : S.σ) : S.B → ℕ := Pi.single (S.β (.inl s)) 1

def w040571 (S : JetSystem) : Finset S.B := Finset.univ.image fun s => S.β (.inl s)

def w800140 (S : JetSystem) (lead : S.B → S.σ) (D : ℕ) (α : S.σ →₀ ℕ) : S.σ →₀ ℕ :=
  ∑ b ∈ w040571 S, Finsupp.single (lead b) (D - Finsupp.weight (w008706 S) α b)

def v089293 (S : JetSystem) (lead : S.B → S.σ) (p : MvPolynomial S.σ ℤ) : MvPolynomial S.σ ℤ :=
  ∑ α ∈ p.support, monomial (α + w800140 S lead p.totalDegree α) (p.coeff α)

theorem w505942 (α : S.σ →₀ ℕ) (b : S.B) :
    Finsupp.weight (w008706 S) α b ≤ α.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w008706, Pi.single_apply]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs <;> simp

theorem w839898 (α : S.σ →₀ ℕ) {b : S.B} (hb : b ∉ w040571 S) :
    Finsupp.weight (w008706 S) α b = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w008706, Pi.single_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [if_neg, mul_zero]
  rintro rfl
  exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ s))

theorem w402209 (hl : S.w892719 lead) (D : ℕ) (α : S.σ →₀ ℕ) (b : S.B) :
    Finsupp.weight (w008706 S) (w800140 S lead D α) b =
      if b ∈ w040571 S then D - Finsupp.weight (w008706 S) α b else 0 := by
  rw [w800140, map_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl (g := fun b' => if b = b' then D - Finsupp.weight (w008706 S) α b' else 0)]
  · exact Finset.sum_ite_eq _ _ _
  intro b' hb'
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb'
  rw [Finsupp.weight_single, Pi.smul_apply, w008706, hl s, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w022206 (hl : S.w892719 lead) (p : MvPolynomial S.σ ℤ) :
    (v089293 S lead p).IsWeightedHomogeneous (w008706 S)
      (fun b => if b ∈ w040571 S then p.totalDegree else 0) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun α hα => isWeightedHomogeneous_monomial _ _ _ ?_
  funext b
  rw [map_add, Pi.add_apply, w402209 hl]
  split_ifs with hb
  · exact Nat.add_sub_cancel' ((w505942 α b).trans (le_totalDegree hα))
  · rw [w839898 α hb]

theorem w631035 {A : Type*} [CommRing A] (y : S.σ → A) (hy : ∀ s, y (lead (S.β (.inl s))) = 1)
    (p : MvPolynomial S.σ ℤ) : aeval y (v089293 S lead p) = aeval y p := by
  conv_rhs => rw [p.as_sum]
  rw [v089293, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  suffices h : (w800140 S lead p.totalDegree α).prod (fun i k => y i ^ k) = 1 by rw [h, mul_one]
  refine Finset.prod_eq_one fun i hi => ?_
  dsimp only
  obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hi)
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hib), hy s, one_pow]

theorem mvPId10 (M : S.BinGauss lead) {G : Finset M.P.K} (P : MvPolynomial S.σ ℤ)
    (hP : aeval (fun s => M.X (.inl s)) P ≠ 0)
    (hG : ∀ g ∈ G, aeval (fun s => M.X (.inl s)) P * g ∈ Algebra.adjoin ℚ (Set.range M.X))
    {F : Type} [Field F] [CharZero F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F)
    (hφ : aeval (fun s => φ (M.gen (.inl s))) P ≠ 0) :
    ∃ z : PtA M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧ (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧
      ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l) := by
  set h : (Algebra.adjoin ℚ (Set.range M.X)) := aeval (fun s => M.gen (.inl s)) P with hh
  have hcoe : (h : M.P.K) = aeval (fun s => M.X (.inl s)) P := by
    rw [hh]
    exact mvP7 (Algebra.adjoin ℚ (Set.range M.X)).val.toRingHom _ P
  have w362033 : φ h = aeval (fun s => φ (M.gen (.inl s))) P := mvP7 φ.toRingHom _ P
  have h0 : h ≠ 0 := fun e => hP (by rw [← hcoe, e]; rfl)
  have hK : ∀ y : Submonoid.powers h, IsUnit ((Algebra.adjoin ℚ (Set.range M.X)).val.toRingHom y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine (IsUnit.mk0 _ ?_).pow n
    change (h : M.P.K) ≠ 0
    rw [hcoe]
    exact hP
  have hF : ∀ y : Submonoid.powers h, IsUnit (φ.toRingHom y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine (IsUnit.mk0 _ ?_).pow n
    change φ h ≠ 0
    rw [w362033]
    exact hφ
  set ι : Localization.Away h →+* M.P.K := IsLocalization.lift hK
  set ψ : Localization.Away h →+* F := IsLocalization.lift hF
  have hι : ∀ r : (Algebra.adjoin ℚ (Set.range M.X)), ι (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ r) = (r : M.P.K) :=
    fun r => IsLocalization.lift_eq hK r
  have hψ : ∀ r : (Algebra.adjoin ℚ (Set.range M.X)), ψ (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ r) = φ r :=
    fun r => IsLocalization.lift_eq hF r
  have hM : Submonoid.powers h ≤ nonZeroDivisors (Algebra.adjoin ℚ (Set.range M.X)) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have hinj : Function.Injective ι := by
    rw [IsLocalization.lift_injective_iff]
    intro a b
    rw [(IsLocalization.injective (Localization.Away h) hM).eq_iff]
    exact ⟨fun e => by rw [e], fun e => Subtype.ext e⟩
  let e : Localization.Away h ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b hab => hinj (by simpa using congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  refine ⟨⟨ι.range, ψ.comp e.symm.toRingHom⟩, fun g hg => ?_, fun q => ?_, fun l => ?_⟩
  · refine RingHom.mem_range.mpr ⟨IsLocalization.mk' (Localization.Away h)
      (⟨_, hG g hg⟩ : (Algebra.adjoin ℚ (Set.range M.X)))
      (⟨h, Submonoid.mem_powers h⟩ : Submonoid.powers h), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    change aeval (fun s => M.X (.inl s)) P * g = (h : M.P.K) * g
    rw [hcoe]
  · refine RingHom.mem_range.mpr
      ⟨algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (algebraMap ℚ (Algebra.adjoin ℚ (Set.range M.X)) q), ?_⟩
    rw [hι, Subalgebra.coe_algebraMap, eq_ratCast]
  · have hmem : M.X l ∈ ι.range :=
      RingHom.mem_range.mpr ⟨algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l), hι _⟩
    refine ⟨hmem, ?_⟩
    have hs : e.symm ⟨M.X l, hmem⟩ = algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l) := by
      rw [RingEquiv.symm_apply_eq]
      apply Subtype.ext
      change M.X l = ι (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l))
      rw [hι]
      rfl
    change ψ (e.symm ⟨M.X l, hmem⟩) = φ (M.gen l)
    rw [hs, hψ]

end w069332

open w069332 in
theorem exit : w069332 := by
  intro S lead hl M G
  obtain ⟨P, hP, hG⟩ := mvPolyDistinct_2 M G
  have hX : aeval (fun s => M.X (.inl s)) (v089293 S lead P) = aeval (fun s => M.X (.inl s)) P :=
    w631035 _ (fun s => M.w867146 s) P
  refine ⟨(v089293 S lead P).totalDegree +
      ∑ α ∈ (v089293 S lead P).support, ((v089293 S lead P).coeff α).natAbs,
    v089293 S lead P, fun h0 => hP ?_,
    ⟨⟨_, w022206 hl P⟩, Nat.le_add_right _ _, fun α => ?_⟩, ?_⟩
  · rw [← hX, h0, map_zero]
  · by_cases hα : α ∈ (v089293 S lead P).support
    · exact (Finset.single_le_sum (f := fun α => ((v089293 S lead P).coeff α).natAbs)
        (fun _ _ => Nat.zero_le _) hα).trans (Nat.le_add_left _ _)
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp
  · intro F _ _ φ hφ
    have hy : ∀ s, φ (M.gen (.inl (lead (S.β (.inl s))))) = 1 := fun s => by
      rw [show M.gen (.inl (lead (S.β (.inl s)))) = 1 from Subtype.ext (M.w867146 s), map_one]
    rw [w631035 _ hy] at hφ
    exact mvPId10 M P hP hG φ hφ

end Arithmetic.V.valAuxL
end
end

/- P.M65644 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL

open w313156 NumberField Height MvPolynomial Module

namespace w778159

variable {ι B F : Type} [Fintype B] [Field F]

def w401155 (c : B → F) (k : B → ℕ) : F := ∏ b, c b ^ k b

theorem w258187 (c : B → F) (k m : B → ℕ) : w401155 c (k + m) = w401155 c k * w401155 c m := by
  simp [w401155, pow_add, Finset.prod_mul_distrib]

theorem w197806 (c : B → F) : w401155 c 0 = 1 := by
  simp [w401155]

theorem w747992 (c : B → F) (n : ℕ) (k : B → ℕ) : w401155 c (n • k) = w401155 c k ^ n := by
  simp only [w401155, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mul_comm, pow_mul]

theorem w147284 {α : Type} (c : B → F) (s : Finset α) (f : α → B → ℕ) :
    w401155 c (∑ i ∈ s, f i) = ∏ i ∈ s, w401155 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w197806]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, w258187, ih]

theorem w615068 [DecidableEq B] (c : B → F) (b : B) : w401155 c (Pi.single b 1) = c b := by
  rw [w401155, Fintype.prod_eq_single b (fun b' hb' => by simp [hb'])]
  simp

theorem w428652 [DecidableEq B] (c : B → F) (β : ι → B) (d : ι →₀ ℕ) :
    w401155 c (Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d) = ∏ i ∈ d.support, c (β i) ^ d i := by
  rw [Finsupp.weight_apply, Finsupp.sum, w147284]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [w747992, w615068]

theorem w044781 [DecidableEq B] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) :
    aeval (fun l => c (β l) * x l) p = w401155 c k * aeval x p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hp (mem_support_iff.mp hd), w428652]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

omit [Fintype B] in
theorem w814287 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (l : ι) :
    (pderiv l p).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (k - Pi.single (β l) 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h, add_tsub_cancel_right]

omit [Fintype B] in
theorem w671961 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) {l : ι} (h0 : pderiv l p ≠ 0) :
    (Pi.single (β l) 1 : B → ℕ) ≤ k := by
  obtain ⟨d, hd⟩ := ne_zero_iff.mp h0
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h]
  exact le_add_self

theorem w277663 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) (l : ι) :
    c (β l) * aeval (fun l => c (β l) * x l) (pderiv l p) = w401155 c k * aeval x (pderiv l p) := by
  by_cases h0 : pderiv l p = 0
  · simp [h0]
  rw [w044781 (w814287 hp l), ← mul_assoc, ← w615068 c (β l), ← w258187, add_tsub_cancel_of_le (w671961 hp h0)]

theorem w993378 {c : B → F} (hc : ∀ b, c b ≠ 0) (k : B → ℕ) : w401155 c k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hc b)

end w778159

open w778159

theorem aLePow2 {ι B : Type} [DecidableEq B] {β : ι → B} {e e' : ℕ} (h : e ≤ e') {H : MvPolynomial ι ℤ}
    (hH : MatDer β e H) : MatDer β e' H :=
  ⟨hH.1, hH.2.1.trans h, fun α => (hH.2.2 α).trans h⟩

theorem w354196 {ι B : Type} [DecidableEq B] (β : ι → B) {e : ℕ} (he : 1 ≤ e) (s : ι) : MatDer β e (X s) := by
  refine ⟨⟨_, isWeightedHomogeneous_X ℤ _ s⟩, (totalDegree_X s).trans_le he, fun α => ?_⟩
  classical
  rw [coeff_X]
  split_ifs <;> simp [he]

theorem w779101 : w661221 := by
  intro S ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [JetSystem.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, zero_mul, add_zero]
    exact mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.w892719 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, w354196 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with w215133
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have hderAux : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (w401155 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (w277663 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have w048444 : S.OrderHypotheses (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [w044781 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => w401155 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hderAux]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => w993378 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have htermA : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * w401155 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [hderAux]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => htermA l, ← Finset.mul_sum, h4, mul_zero]
  have w912555 : S.w192684 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, w215133]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F _ _ w048444 w912555 with hE | hle
  ·
    obtain ⟨H, hH0, hHs, w387121⟩ := hE
    refine Or.inl ⟨H, hH0, aLePow2 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨trEqMul, hkH⟩ := hHs.1
    have hs := w044781 (β := S.β ∘ Sum.inl) hkH c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = w401155 c trEqMul * aeval (x ∘ Sum.inl) H := hs
    rw [w387121] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (w993378 hc _)
  · right
    have hP : S.w349835 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.w349835 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [JetSystem.w349835]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, w485692 S.β (fun l => c (S.β l) * x l) b = w485692 S.β x b := fun b => by
      simp only [w485692]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε C (fun l => c (S.β l) * x l) = S.rhs ε C x := by
      simp only [JetSystem.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end Arithmetic.V.valAuxL
end
end

/- P.M74343 -/
section
namespace Arithmetic.V.w159965

open MvPolynomial AbcStatement NumberField Height

variable {k : ℕ}

theorem w465852 {n e : ℕ} {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous e) (r : ℚ)
    (y : Fin n → ℚ) : aeval (r • y) G = r ^ e * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegAux : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hG.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegAux]
  ring

theorem w753715 {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    aeval (fun i => (a i : ℚ)) G = ((eval a G : ℤ) : ℚ) := by
  rw [aeval_def, show algebraMap ℤ ℚ = (Int.castRingHom ℚ).comp (RingHom.id ℤ) from RingHom.ext_int _ _]
  exact (eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm

theorem w836579 (p : MvPolynomial (Fin (k + 2)) ℚ) (hp : aeval (w348401 k) p = 0)
    (c : Fin k → ℚ) : aeval (fun i => aeval c (w221017 k i)) p = 0 := by
  have h2 : algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) (aeval (w221017 k) p) = 0 := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact hp
  have hp' : aeval (w221017 k) p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (w747048 k))).1 h2
  rw [← comp_aeval_apply, hp', map_zero]

theorem w128609 (a : Fin (k + 2) → ℤ) (ha0 : a 0 ≠ 0) (hsum : ∑ i, a i = 0) :
    Arithmetic.V.MatrixLinearIndependentCondition.w276457 (w018343 k) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) := by
  intro e p _ hp
  have w485610 : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : ∀ i, aeval (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0) (w221017 k i) =
      (a i : ℚ) / a 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [w765475, map_one, div_self w485610]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, w989959]
        simp only [map_neg, map_add, map_one, map_sum, aeval_X]
        have hs : ((a 0 : ℤ) : ℚ) + ∑ j : Fin k, (a j.castSucc.succ : ℚ) + a (Fin.last (k + 1)) = 0 := by
          have h := hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last] at h
          have h' := congrArg (fun z : ℤ => (z : ℚ)) h
          push_cast at h'
          linarith
        rw [← Finset.sum_div]
        field_simp
        linear_combination -hs
      | cast j => rw [w510092, aeval_X]
  have h := w836579 p hp (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0)
  rw [funext hy] at h
  exact h

theorem w567212 (i : Fin (k + 2)) :
    w921053 i * ∏ j, w348401 k j = w348401 k i :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => w044324 k j)

theorem w646400 {A : Subalgebra ℚ (w018343 k).K}
    (hx : ∀ b, (w018343 k).x b ∈ A) (hf : ∀ i, w921053 i ∈ A) (φ : A →ₐ[ℚ] ℚ) (i : Fin (k + 2)) :
    φ ⟨w921053 i, hf i⟩ * ∏ j : Fin (k + 2), φ ⟨(w018343 k).x j, hx j⟩ =
      φ ⟨(w018343 k).x i, hx i⟩ := by
  rw [← map_prod, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
  exact w567212 i

theorem w362111 {e : ℕ} {G : MvPolynomial (Fin (k + 2)) ℤ} (hG : G.IsHomogeneous e) (a : Fin (k + 2) → ℤ)
    (ha0 : a 0 ≠ 0) (w292498 : eval a G ≠ 0) : aeval (fun i => (a i : ℚ) / a 0) G ≠ 0 := by
  have w485610 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : (fun i => (a i : ℚ) / a 0) = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [hy, w465852 hG, w753715]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w485610)) (Int.cast_ne_zero.2 w292498)

theorem w310316 :
    aeval (w348401 k) (∑ i, X i : MvPolynomial (Fin (k + 2)) ℤ) = 0 := by
  simp only [map_sum, aeval_X]
  exact w337045 k

theorem oneLeAbcStatement (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem w018324 (w557215 : Arithmetic.V.MatrixLinearIndependentCondition.w794844)
    (hV : w477406) : w586998 := by
  intro n hn ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have w243573 : 0 < 1 + ε := by linarith
  have hε' : 0 < ε / (1 + ε) := div_pos hε w243573
  obtain ⟨U, C, hU⟩ := hV (w018343 k) 1 0 (k + 2) (fun i => w921053 i)
    (fun i => w392859 i) 1 (ε / (1 + ε)) hε'
  obtain ⟨e, G, w941003, w860779, w439470⟩ := w557215 (w018343 k) U.A U.w548865 U.fg
  refine ⟨G, e, Real.exp ((1 + ε) * C), w941003, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply w860779
    have h0 : aeval (w348401 k) G = 0 := by
      rw [hH, map_mul, w310316, zero_mul]
    exact h0
  intro a hsum hgcd ha w292498 i
  have ha0 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set y : Fin (k + 2) → ℚ := fun i => (a i : ℚ) / a 0 with hy
  have hy' : y = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) := funext fun i => by simp [hy, div_eq_inv_mul]
  have hy0 : y 0 = 1 := div_self ha0
  have w865456 : ∀ i, y i ≠ 0 := fun i => div_ne_zero (Int.cast_ne_zero.2 (ha i)) ha0
  have w312585 := w362111 w941003 a (ha 0) w292498
  obtain ⟨φ, hφ⟩ := w439470 ℚ y hy0 (w128609 a (ha 0) hsum) w312585
  have h := hU ℚ (Module.finrank_self ℚ) φ
  have hxφ : (fun i => φ ⟨(w018343 k).x i, U.w548865 i⟩) = y := funext fun i => hφ i
  have hfφ : (fun i => φ ⟨w921053 i, U.w339672 i⟩) = (∏ j, y j)⁻¹ • y := by
    funext i
    have hm := w646400 U.w548865 U.w339672 φ i
    have w153618 : ∏ j : Fin (k + 2), φ ⟨(w018343 k).x j, U.w548865 j⟩ = ∏ j, y j :=
      Finset.prod_congr rfl fun j _ => hφ j
    have hm' : φ ⟨w921053 i, U.w339672 i⟩ * ∏ j, y j = y i := by
      rw [← w153618, ← hφ i]
      exact hm
    have hprodA : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => w865456 j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, eq_div_iff hprodA]
    exact hm'
  rw [hxφ] at h
  change logHeight (fun i => φ ⟨w921053 i, U.w339672 i⟩) / ((1 : ℕ) : ℝ) ≤ _ at h
  rw [hfφ] at h
  have hprodA : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => w865456 j
  have hhf : logHeight ((∏ j, y j)⁻¹ • y) = logHeight y := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero hprodA)]
  have hhy : logHeight y = Real.log ((⨆ j, |a j| : ℤ) : ℝ) := by
    rw [hy', logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero ha0)]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
  rw [hhf, hdisc] at h
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add, add_zero, mul_one] at h
  set M : ℝ := ((⨆ j, |a j| : ℤ) : ℝ) with hM
  set R : ℝ := (naturalRadical (∏ j, a j).natAbs : ℝ) with hR
  have hT : (w018343 k).w372658 (F := ℚ) y ≤ Real.log R := w724826 a ha
  have hR0Aux : 0 < R := by rw [hR]; exact_mod_cast oneLeAbcStatement _
  have hai : |(a i : ℝ)| ≤ M := by
    rw [hM, ← Int.cast_abs]
    exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove i
  have hM1 : 1 ≤ M := by
    have h0 : |(a 0 : ℝ)| ≤ M := by
      rw [hM, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove 0
    have : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (ha 0)
    linarith
  have hL : Real.log M ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by
    rw [hhy, show logHeight (ι := Fin ((w018343 k).M + 1)) y = Real.log M from hhy] at h
    calc Real.log M ≤ (w018343 k).w372658 (F := ℚ) y + ε / (1 + ε) * Real.log M + C := h
      _ ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by linarith
  have hL' : Real.log M ≤ (1 + ε) * Real.log R + (1 + ε) * C := by
    have hmul := mul_le_mul_of_nonneg_left hL w243573.le
    have hee : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
    have hexpAux : (1 + ε) * (Real.log R + ε / (1 + ε) * Real.log M + C) =
        (1 + ε) * Real.log R + ε * Real.log M + (1 + ε) * C := by
      rw [mul_add, mul_add, ← mul_assoc, hee]
    linarith
  calc |(a i : ℝ)| ≤ M := hai
    _ = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((1 + ε) * C + Real.log R * (1 + ε)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((1 + ε) * C) * R ^ (1 + ε) := by rw [Real.exp_add, Real.rpow_def_of_pos hR0Aux]

end Arithmetic.V.w159965

namespace AbcStatement

theorem w227255 : w477406 → w586998 :=
  Arithmetic.V.w159965.w018324 Arithmetic.V.MatrixLinearIndependentCondition.w536984

end AbcStatement
end

/- P.M94072 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.v786994
open NumberField

private lemma w301619 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : 𝓞 ℚ)} := by
  ext x
  rw [Ideal.mem_span_singleton,
    ← Ideal.apply_mem_of_equiv_iff (I := v.asIdeal) (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← Rat.HeightOneSpectrum.span_natGenerator, Ideal.mem_span_singleton,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast]

private lemma v622188 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  rw [w301619, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

private lemma w368048 (w : FinitePlace ℚ) :
    w (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℚ) =
      ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : ℝ)⁻¹ := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal
  have hNeA : ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : 𝓞 ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 hp.ne_zero
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_int,
    IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hNeA (w301619 _),
    WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp [v622188, WithZero.toAdd_unzero_eq_log]

private lemma w274406 (w : FinitePlace ℚ) {q : ℕ} (hq : q.Prime)
    (hNeA : q ≠ Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) : w (q : ℚ) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq, FinitePlace.norm_eq_one_iff_notMem,
    w301619, Ideal.mem_span_singleton]
  intro h
  have h' := map_dvd (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h
  rw [map_natCast, map_natCast, Int.natCast_dvd_natCast] at h'
  exact hNeA ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator _) hq).1 h').symm

private lemma w571331 (w : FinitePlace ℚ) (n : ℕ) :
    w (n : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) n : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    have hq' : q.Prime := hq
    by_cases h : q = Rat.HeightOneSpectrum.natGenerator w.maximalIdeal
    · rw [h, w368048, padicNorm.padicNorm_p_of_prime]
      push_cast
      rfl
    · have := Fact.mk hq'
      rw [w274406 w hq' h, padicNorm.padicNorm_of_prime_of_ne (Ne.symm h)]
      simp
  | mul a b ha hb => simp only [Nat.cast_mul, map_mul, padicNorm.mul, Rat.cast_mul, ha, hb]

private lemma v938846 (w : FinitePlace ℚ) (x : ℚ) :
    w x = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) x : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  have hint (m : ℤ) : w (m : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) m : ℝ) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa only [Int.cast_natCast] using w571331 w n
    · simpa only [Int.cast_neg, Int.cast_natCast, map_neg_eq_map, padicNorm.neg] using w571331 w n
  rw [← Rat.num_div_den x, map_div₀, padicNorm.div, Rat.cast_div, hint, w571331]

theorem w745143 : w416564 :=
  ⟨FinitePlace.equivHeightOneSpectrum.trans Rat.HeightOneSpectrum.primesEquiv,
    fun w => ⟨v622188 w.maximalIdeal, fun x => v938846 w x⟩⟩

end Arithmetic.V.RationalAbc.v786994
end
end

/- P.M23946 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL
open w313156 Height Finset

theorem w078653 : w872462 := by
  intro ι B F _ _ _ _ _ β x m y _ hy hx
  classical
  let S := {b : B // ∃ l, β l = b ∧ x l = 1}
  have one : ∀ a : S, ∃ l : {l // β l = a.1}, x l = 1 := fun a =>
    let ⟨l, hl, h1⟩ := a.2
    ⟨⟨l, hl⟩, h1⟩
  choose o ho using one
  let z : (a : S) → {l // β l = a.1} → F := fun _ l => x l
  have hz : ∀ a, z a ≠ 0 := fun a h => by
    have := congrFun h (o a)
    simp [z, ho] at this
  have key : ∀ j : y.support, ∃ I : (a : S) → {l // β l = a.1}, y j = ∏ a, z a (I a) := by
    rintro ⟨j, hj⟩
    rcases hy j with h | ⟨l, h⟩
    · exact ⟨o, by simp [h, z, ho]⟩
    · have hl : x l ≠ 0 := h ▸ hj
      obtain ⟨l', hb, h1⟩ := hx l hl
      let a₀ : S := ⟨β l, l', hb, h1⟩
      refine ⟨fun a => if h : a = a₀ then ⟨l, by rw [h]⟩ else o a, ?_⟩
      rw [Finset.prod_eq_single a₀]
      · simp [z, h]
      · intro a _ ha
        simp [ha, z, ho]
      · simp
  choose f hf using key
  calc logHeight y = logHeight fun j : y.support => y j := logHeight_eq_logHeight_restrict_support y
    _ = logHeight ((fun I : (a : S) → {l // β l = a.1} => ∏ a, z a (I a)) ∘ f) := by
      congr 1
      ext j
      exact hf j
    _ ≤ logHeight fun I : (a : S) → {l // β l = a.1} => ∏ a, z a (I a) := logHeight_comp_le _ _
    _ = ∑ a, logHeight (z a) := logHeight_fun_prod_eq hz
    _ = ∑ b ∈ univ.filter fun b => ∃ l, β l = b ∧ x l = 1, w485692 β x b :=
      (Finset.sum_subtype _ (fun b => by simp) (fun b => w485692 β x b)).symm
    _ ≤ ∑ b, w485692 β x b :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => logHeight_nonneg _

end Arithmetic.V.valAuxL
end
end

/- P.M49633 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD

namespace w090059

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w585398 {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem w992719 (Φ : TotalTop K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem w147286 {σ : Type} [Fintype σ] (Φ : TotalTop K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : w733208 p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [w733208, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have hprodA : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using w992719 Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (hprodA Finset.univ))

theorem w071838 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (wittVec22 p K z Q).coeff 0 = f (w733208 p K w Q) := by
  change WittVector.constantCoeff (wittVec22 p K z Q) = f.toRingHom (w733208 p K w Q)
  rw [wittVec22, eval₂_comp_left, w733208, eval₂_comp_left]
  congr 1
  · ext c
    simp [coeffEqSupp, WittVector.map_coeff]
  · funext i; simp [hz]

theorem w174741 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (wittVec22 p K z Q) = wittVec22 p K (fun i => WittVector.map φ (z i)) Q := by
  rw [wittVec22, eval₂_comp_left, wittVec22]
  congr 1
  ext c n
  simp [coeffEqSupp, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def w585940 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def w581790 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def w175993 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : w632181 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : TotalTop K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def w303274 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → w632181 R s m) :
    Option (Fin s) → WittVector p (w632181 R s m) :=
  fun o => o.elim (w585940 p (C y) (w581790 n v)) fun i => w585940 p (C (ξ i)) (w581790 n (w175993 m R i))

def w465624 (E : v883623 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def w608930 (E : v883623 p K Φ g y ξ) (n : ℕ) (v : ℕ → w632181 R s m) : w632181 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (w465624 p E (some i) ^ p ^ (n + 1)) * w175993 m R i n +
    (wittVec22 p K (w303274 p m y ξ n v) E.P).coeff (n + 1))

def w666598 (E : v883623 p K Φ g y ξ) : ℕ → ℕ → w632181 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then w608930 p m E n (w666598 E n) else w666598 E n k

def w202215 (E : v883623 p K Φ g y ξ) (k : ℕ) : w632181 R s m := w666598 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem w250781 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (w585940 p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem w121448 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (w585940 p x₀ v).coeff (k + 1) = v k := rfl

theorem w925941 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : w581790 n (w581790 n v) = w581790 n v := by
  funext k; simp only [w581790]; split_ifs <;> rfl

theorem w453204 (E : v883623 p K Φ g y ξ) (n : ℕ) (v : ℕ → w632181 R s m) :
    w608930 p m E n (w581790 n v) = w608930 p m E n v := by
  have e : w303274 p m y ξ n (w581790 n v) = w303274 p m y ξ n v := by
    funext o; simp only [w303274, w925941]
  simp only [w608930, e]

theorem w767391 (E : v883623 p K Φ g y ξ) (n : ℕ) : w666598 p m E n = w581790 n (w202215 p m E) := by
  induction n with
  | zero => funext k; simp [w666598, w581790]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [w666598, w581790, w202215]
    · have e : w666598 p m E (n + 1) k = w666598 p m E n k := by simp [w666598, hk]
      rw [e, ih]; simp only [w581790]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem w234163 (E : v883623 p K Φ g y ξ) (n : ℕ) : w202215 p m E n = w608930 p m E n (w202215 p m E) := by
  have e : w202215 p m E n = w608930 p m E n (w666598 p m E n) := by simp [w202215, w666598]
  rw [e, w767391, w453204]

theorem w935169 [CharP K p] (hTop : w568536 p) (E : v883623 p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (w202215 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : w632181 R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have w744408 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have hOneEq_17 : ∀ c, φ (algebraMap K (w632181 R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, w744408]; exact f.commutes c
  have w249483 : ∀ i n, n < m → φ (w175993 m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [w175993, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have htrAux : ∀ o, depSR.algIndepEqZero k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (w303274 p m y ξ k (w202215 p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [depSR.algIndepEqZero, WittVector.map_coeff, w303274, w250781, hY, w744408]
      · simp only [depSR.algIndepEqZero, WittVector.coeff_mk, WittVector.map_coeff, w303274, Option.elim, w121448, w581790]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [depSR.algIndepEqZero, WittVector.map_coeff, w303274, w250781, hx, w744408]
      · simp only [depSR.algIndepEqZero, WittVector.coeff_mk, WittVector.map_coeff, w303274, Option.elim, w121448, w581790]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, w249483 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (coeffEqSupp p K A) (fun o => o.elim Y x) E.P k
    change (wittVec22 p K _ E.P).coeff (k + 1) = ∑ o, (wittVec22 p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (wittVec22 p K (fun o => depSR.algIndepEqZero k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext htrAux, ← w174741 φ hOneEq_17, WittVector.map_coeff, Fintype.sum_option] at hT
    have hlev : ∀ o, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (w465624 p E o) :=
      fun o => w071838 f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [hlev, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (w465624 p E none) = 1 := by rw [← map_mul, w465624, E.hu, map_one]
    change Y.coeff (k + 1) = φ (w202215 p m E k)
    rw [w234163, w608930, map_mul, map_neg, w744408, map_add, map_sum]
    simp only [map_mul, w744408, map_pow, w249483 _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (w465624 p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : MulSubgroups S}

omit [Fact p.Prime] in
theorem w169463 (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : w403795 p Φ α γ m a) : w403795 p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem w791119 (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + w585940 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [w250781]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), w121448, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem w997854 (hW : w048226 p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : w403795 p Φ α γ m a) (hb : w403795 p Φ α δ m b) : w403795 p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem w843070 (hW : w048226 p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, w403795 p Φ α γ m (a i)) : w403795 p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem w794014 (hW : w048226 p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, w403795 p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem w473871 (hW : w048226 p) (hT : w738273) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, w403795 p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, w403795 p Φ α κ m (a i)) (hh : ∀ i, w403795 p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    w403795 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      w403795 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, hMatrixBound_2, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P hMatrixBound_2 (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section w767491
variable {m g : ℕ} {Φ : TotalTop K R s H} {y : R} {ξ : Fin s → R}

theorem w945301 [CharP (w632181 R s m) p] (hW : w048226 p) (w060663 : w738273)
    (E : v883623 p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : MulSubgroups (w632181 R s m)} (hΨ : Monotone Ψ.F)
    (w800569 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (w563723 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, w202215 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (wittVec22 p K (w303274 p m y ξ j (w202215 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := w303274 p m y ξ j (w202215 p m E) with ratFunc_83
  set a : Option (Fin s) → WittVector p (w632181 R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with w692773
  set h : Option (Fin s) → WittVector p (w632181 R s m) := fun o => w585940 p 0 (fun k => (z o).coeff (k + 1))
    with w730680
  have hz : z = a + h := funext fun o => (w791119 (z o)).symm
  have hz0Aux : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with w357142
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, w403795 p Ψ α' 0 m (coeffEqSupp p K (w632181 R s m) x) := by
    intro α' x k _
    rw [coeffEqSupp, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (w800569 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, w403795 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [w692773, WittVector.teichmuller_coeff_zero, hz0Aux]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using w800569 1 _ this
    · rw [w692773, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, w403795 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [w730680, w121448]
    rcases o with _ | i
    · change w581790 j (w202215 p m E) k ∈ _
      simp only [w581790]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change w581790 j (w175993 m R i) k ∈ _
      simp only [w581790]
      split_ifs with hkj
      · have hX := w563723 (i, ⟨k, by omega⟩)
        rw [show w175993 m R i k = X (i, ⟨k, by omega⟩) by simp [w175993, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ w549586 g E.i₀ i := by
          unfold w549586; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have w190862 : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [w730680, w121448]
    rcases o with _ | i
    · change w581790 j (w202215 p m E) j = 0; simp [w581790]
    · change w581790 j (w175993 m R i) j = 0; simp [w581790]
  have w676923 : E.P.totalDegree ≤ g := E.deg.le
  have hdegAux : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (w585398 o E.P).trans w676923
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      AnalyticAtH Ψ (g : ℤ) m (wittVec22 p K a Q) := by
    intro Q hQ k hk
    have := (w473871 hW w060663 hΨ (α := 0) (coeffEqSupp p K (w632181 R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [wittVec22] using this
  have hball := (hW (w632181 R s m) Ψ α m hΨ).2.1
  have w184068 : (wittVec22 p K a E.P).coeff 0 = 0 := by
    rw [w071838 (IsScalarTower.toAlgHom K R (w632181 R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [w692773, hz0Aux, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : w403795 p Ψ α ((g : ℤ) - α) m (wittVec22 p K a E.P) := (hball _ _ (hI _ w676923)).2 w184068
  set b : Option (Fin s) → WittVector p (w632181 R s m) := fun o => wittVec22 p K a (pderiv o E.P) with hBEqMat
  set tb : Option (Fin s) → WittVector p (w632181 R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with w091315
  set vb : Option (Fin s) → WittVector p (w632181 R s m) := fun o => w585940 p 0 (fun k => (b o).coeff (k + 1))
    with w314789
  have htbAux : ∀ o, w403795 p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [w091315] using hI _ (hdegAux o) 0 (Nat.zero_le _)
    · rw [w091315, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, w403795 p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [w314789, w121448]; exact hI _ (hdegAux o) (k + 1) hk
  have hR := (w473871 hW w060663 hΨ (α := α) (coeffEqSupp p K (w632181 R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P w676923).2
  have hsplit : wittVec22 p K z E.P = wittVec22 p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (coeffEqSupp p K (w632181 R s m)) (a + h) E.P - eval₂ (coeffEqSupp p K (w632181 R s m)) a E.P -
        ∑ o, eval₂ (coeffEqSupp p K (w632181 R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (coeffEqSupp p K (w632181 R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (w791119 (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [wittVec22]
    abel
  rw [hsplit]
  have cofNorm : w403795 p Ψ α (g : ℤ) m (wittVec22 p K a E.P) := w169463 hΨ (by linarith) hPa
  have hT2Impl : w403795 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    w843070 hW hΨ _ fun o _ => w997854 hW hΨ (htbAux o) (hh o)
  have w828013 : w403795 p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    w843070 hW hΨ _ fun o _ => w997854 hW hΨ (hvb o) (hh o)
  have c1 : (wittVec22 p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine w794014 hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => w997854 hW hΨ (htbAux o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [w091315, wittEqCoeff, w190862, mul_zero]; exact zero_mem _
  have c3A : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    w794014 hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => w997854 hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (w997854 hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have ofNatH := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have w216720 := w169463 hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := w794014 hW hΨ (Finset.univ : Finset (Fin 4)) ![wittVec22 p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (coeffEqSupp p K (w632181 R s m)) (a + h) E.P - eval₂ (coeffEqSupp p K (w632181 R s m)) a E.P -
        ∑ o, eval₂ (coeffEqSupp p K (w632181 R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact cofNorm
        · exact w169463 hΨ (by push_cast; linarith) hT2Impl
        · exact w169463 hΨ (by push_cast; linarith) w828013
        · exact w216720)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact c3A
        · exact ofNatH)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem w478965 [CharP (w632181 R s m) p] (hW : w048226 p) (w060663 : w738273)
    (E : v883623 p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : MulSubgroups (w632181 R s m)} (hΨ : Monotone Ψ.F)
    (w800569 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (w563723 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * w202215 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      w202215 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := w945301 hW w060663 E hα hΨ w800569 w563723 hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have hslAux : ∀ o, w465624 p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := w585398 o E.P; have := E.deg; omega) (w147286 Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (hslAux (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have w344452 : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [v883623.M']; linear_combination (-E.u') * this
  have hMulEqOne_2 : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [v883623.M, v883623.M']
    linear_combination (E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with w072005
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (w465624 p E (some i) ^ q) * w175993 m R i j
  set T := (wittVec22 p K (w303274 p m y ξ j (w202215 p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * w202215 p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [w234163, w608930, ← w344452, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := w563723 (i, ⟨j, hj⟩)
    rw [show w175993 m R i j = X (i, ⟨j, hj⟩) by simp [w175993, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * w465624 p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [w465624]; linear_combination -this
      rw [h1]
      have hC := w800569 _ _ (w992719 Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [w549586]
    · have hC := w800569 _ _ (w992719 Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (hslAux (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [w549586, ite_eq_right hi, w072005]; push_cast; ring
  have w000959 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := w800569 _ _ (w992719 Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [w072005]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * w202215 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS w000959
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : w202215 p m E j = C (E.M ^ q) * (C (E.M' ^ q) * w202215 p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMulEqOne_2, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (w800569 _ _ (w992719 Φ hM q)) h1)
  rw [w072005]; push_cast; ring

end w767491

end w090059

open w090059 in
theorem w013944 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : w090059 p K := by
  intro hW w060663 hTop w677089 s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => w202215 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    w935169 hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, w434792, hΨ, w800569, w563723⟩ := w677089 s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (w632181 R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (w632181 R s m) p := charP_of_injective_algebraMap (algebraMap K (w632181 R s m)).injective p
  exact (hΨ _ _).1 (w478965 hW w060663 E hα w434792 w800569 w563723 hg j j.isLt).1

end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M87112 -/
section
noncomputable section
open scoped ENNReal

namespace Arithmetic.submoduleMatrix.elim2.w364115

variable (p : ℕ) [Fact p.Prime]

open Classical in
def w239441 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (w944057 p) b else 0

theorem w668760 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    w234217 p x A = ∑' b, w239441 p x A b := rfl

theorem w336237 {s m : ℕ} (v : Fin s × Fin m) : w944057 p v ≠ 0 := by
  simp [w944057, (Fact.out : p.Prime).ne_zero]

theorem finsuppBd2 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (w336237 p v) b).trans hb

theorem w806169 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * countA {b | Finsupp.weight (w944057 p) b ≤ w ∧ A b} = w234217 p x A * (1 - x)⁻¹ := by
  simp only [countA, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, w668760, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [w239441, if_pos hA, ← w079300]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (w944057 p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [w239441, Set.indicator_apply, hA]

theorem w709657 {d l t m : ℕ} (h : ¬ |(d : ℤ) - l * p ^ m| ≤ t * p ^ m) :
    (l + t) * p ^ m < d ∨ d + t * p ^ m < l * p ^ m := by
  rw [abs_le, not_and_or, not_le, not_le] at h
  have e : ((l : ℤ) + t) * (p : ℤ) ^ m = l * p ^ m + t * p ^ m := add_mul _ _ _
  rcases h with h | h
  · right
    have h' : (d : ℤ) + t * p ^ m < l * p ^ m := by linarith
    exact_mod_cast h'
  · left
    have h' : ((l : ℤ) + t) * p ^ m < d := by linarith
    exact_mod_cast h'

theorem w680293 {s l : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1) (hxTAux : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w ∧ ¬ v448075 p l t w b} ≤
      (∑ i, (w234217 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => (l + t) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) +
          w234217 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            Finsupp.weight (w125640 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l)) +
        2⁻¹ ^ t * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)) * (1 - x)⁻¹ := by
  calc _ = ∑' b, ∑' w, x ^ w *
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w ∧ ¬ v448075 p l t w b}.indicator 1 b := by
        simp only [countA, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ,
          (∑ i, (w239441 p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) b +
            w239441 p x (fun b => Finsupp.weight (w125640 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b) +
          2⁻¹ ^ t * w239441 p x (fun _ => True) b) * (1 - x)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        by_cases w722735 : ∀ i, |(Finsupp.weight (w125640 p i) b : ℤ) - l * p ^ 2 ^ l| ≤ t * p ^ 2 ^ l
        · calc ∑' w, x ^ w * _ ≤
                ∑' w, (if Finsupp.weight (w944057 p) b + t * p ^ 2 ^ l + 1 ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (w944057 p) b ≤ w ∧ ¬ v448075 p l t w b
                · have h3 : Finsupp.weight (w944057 p) b + t * p ^ 2 ^ l + 1 ≤ w := by
                    by_contra h3
                    exact hw.2 (by unfold v448075; exact ⟨w722735, hw.1, by omega⟩)
                  simp [Set.indicator_apply, hw, h3]
                · simp [Set.indicator_apply, hw]
            _ = x ^ (Finsupp.weight (w944057 p) b + t * p ^ 2 ^ l + 1) * (1 - x)⁻¹ := w079300 _ _
            _ ≤ _ := by
                gcongr
                calc x ^ (Finsupp.weight (w944057 p) b + t * p ^ 2 ^ l + 1)
                      ≤ x ^ (Finsupp.weight (w944057 p) b + t * p ^ 2 ^ l) := w890639 hx1 (Nat.le_succ _)
                  _ = 2⁻¹ ^ t * x ^ Finsupp.weight (w944057 p) b := by rw [pow_add, pow_mul', hxTAux, mul_comm]
                  _ ≤ _ := by rw [w239441, if_pos trivial]; exact le_add_self
        · push_neg at w722735
          obtain ⟨i, hi⟩ := w722735
          have hud := w709657 p (not_le.2 hi)
          calc ∑' w, x ^ w * _ ≤ ∑' w, (if Finsupp.weight (w944057 p) b ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (w944057 p) b ≤ w ∧ ¬ v448075 p l t w b
                · simp [Set.indicator_apply, hw, hw.1]
                · simp [Set.indicator_apply, hw]
            _ = x ^ Finsupp.weight (w944057 p) b * (1 - x)⁻¹ := w079300 _ _
            _ ≤ _ := by
                gcongr
                refine le_trans ?_ le_self_add
                refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
                  w239441 p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) b +
                    w239441 p x (fun b => Finsupp.weight (w125640 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b)
                  (fun _ _ => zero_le) (Finset.mem_univ i))
                rcases hud with h | h <;> simp [w239441, h]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
          ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_add, w668760]

theorem w179409 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1)
    (hxTAux : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * w234217 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
        4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * w234217 p (m := 2 ^ l) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)) (t : ℕ) :
    ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w ∧ ¬ v448075 p l t w b} ≤
      ((7 * s : ℕ) : ℝ≥0∞) * (w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) := by
  set Z := w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)
  refine (w680293 p hx1 hxTAux t).trans ?_
  rw [show ((7 * s : ℕ) : ℝ≥0∞) * (Z * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) =
    ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) * (1 - x)⁻¹ by ring]
  refine w588770 ?_ _
  have hq : (2⁻¹ : ℝ≥0∞) ^ t ≤ 2⁻¹ ^ (t / 2) := w890639 (by norm_num) (Nat.div_le_self t 2)
  calc _ ≤ ∑ _i : Fin s, (4 * Z * 2⁻¹ ^ (t / 2) + 2 * Z * 2⁻¹ ^ (t / 2)) + Z * 2⁻¹ ^ (t / 2) := add_le_add (Finset.sum_le_sum fun i _ => add_le_add (w812810 (htail i t).1)
          ((w812810 (htail i t).2).trans (w744380 hq _)))
          (by rw [mul_comm]; exact w744380 hq Z)
    _ = ((6 * s + 1 : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        gcongr
        omega

theorem w951378 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (hxTAux : x ^ p ^ 2 ^ l = 2⁻¹)
    (w272961 : w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * w234217 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
        4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * w234217 p (m := 2 ^ l) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)) {c' : ℕ} (depCond_6 : 14 * s ≤ 2 ^ (2 * c')) :
    2⁻¹ * (w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) ≤
      ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | v448075 p l (4 * c') w b} := by
  set Z' := w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  set S := ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | v448075 p l (4 * c') w b}
  have h1 : Z' ≤ S + ∑' w, x ^ w *
      countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w ∧ ¬ v448075 p l (4 * c') w b} := by
    have hZ' : Z' = ∑' w, x ^ w *
        countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w ∧ True} :=
      (w806169 p x (fun _ => True)).symm
    rw [hZ', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    refine w744380 ?_ _
    simp only [countA]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    by_cases hS : v448075 p l (4 * c') w b <;> by_cases hW : Finsupp.weight (w944057 p) b ≤ w <;> simp [hS, hW]
  have h2 : ∑' w, x ^ w *
      countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w ∧ ¬ v448075 p l (4 * c') w b} ≤ 2⁻¹ * Z' := by
    refine (w179409 p hs hx1 hxTAux htail (4 * c')).trans ?_
    have h3 : ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 :=
      w939882 (by rw [show 4 * c' / 2 = 2 * c' by omega]; omega)
    simp only [Nat.cast_one, one_mul, pow_one] at h3
    calc ((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ (4 * c' / 2) = ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) * Z' := by
          ring
      _ ≤ 2⁻¹ * Z' := w588770 h3 _
  have h4 : 2⁻¹ * Z' + 2⁻¹ * Z' ≤ S + 2⁻¹ * Z' := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact h1.trans (add_le_add le_rfl h2)
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) w272961) h4

theorem w574302 {s : ℕ} (hs : 0 < s) (c' : ℕ) :
    ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) ≤
      ((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
  calc _ ≤ ∑' y, ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (if c' ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with h1 h2
        · refine w939882 ?_
          have h3 := w907934 (a := 4) (by norm_num) hs y
          calc y ^ s * 2 ^ (y / 4) ≤ (4 * s) ^ s * 2 ^ (y / 4) * 2 ^ (y / 4) := Nat.mul_le_mul_right _ h3
            _ = (4 * s) ^ s * 2 ^ (y / 4 + y / 4) := by rw [pow_add]; ring
            _ ≤ (4 * s) ^ s * 2 ^ ((y - 1) / 2 + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
            _ = 2 * (4 * s) ^ s * 2 ^ ((y - 1) / 2) := by rw [pow_succ]; ring
        · exact absurd (by omega) h2
        · simp
        · simp
    _ = ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (8 * 2⁻¹ ^ c') := by
        rw [ENNReal.tsum_mul_left, w531193]
    _ = _ := by push_cast; ring

theorem w961886 (s c' : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ (2 * c') := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ (2 * c') * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine w890639 (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ (2 * c') * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact w560068 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ (2 * c') * 8 ^ s := by gcongr; exact w554269
    _ = _ := mul_comm _ _

theorem w177342 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (hxTAux : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * w234217 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
        4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * w234217 p (m := 2 ^ l) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | v448075 p l y w b ∧ ¬ v448075 p l (y - 1) w b}.ncard *
          (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((112 * s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set Z' := w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  let D : ℕ → ℕ → Set (Fin s × Fin (2 ^ l) →₀ ℕ) := fun t w =>
    {b | Finsupp.weight (w944057 p) b ≤ w ∧ ¬ v448075 p l t w b}
  let α : ℕ → ℝ≥0∞ := fun y => ((if 4 * c' < y then (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s else 0 : ℕ) : ℝ≥0∞)
  have hw : ∀ w, ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | v448075 p l y w b ∧ ¬ v448075 p l (y - 1) w b}.ncard *
        (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤ ∑' y, α y * countA (D (y - 1) w) := by
    intro w
    refine (w023111 _).trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [finsum_eq_if]
    simp only [α]
    split_ifs with hy
    · rw [Nat.cast_mul, mul_comm]
      refine w744380 ((w588255 _).trans (v422658 fun b hb => ?_)) _
      simp only [Set.mem_setOf_eq, D, v448075] at hb ⊢
      exact ⟨hb.1.2.1, hb.2⟩
    · simp
  calc _ ≤ ∑' w, x ^ w * ∑' y, α y * countA (D (y - 1) w) :=
        ENNReal.tsum_le_tsum fun w => w744380 (hw w) _
    _ = ∑' y, α y * ∑' w, x ^ w * countA (D (y - 1) w) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => tsum_congr fun w => ?_
        ring
    _ ≤ ∑' y, α y * (((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ ((y - 1) / 2)) :=
        ENNReal.tsum_le_tsum fun y =>
          w744380 (w179409 p hs hx1 hxTAux htail (y - 1)) _
    _ = (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        simp only [α]
        split_ifs
        · push_cast
          simp only [mul_pow]
          ring
        · simp
    _ ≤ (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          (((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') := w744380 (w574302 hs c') _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

theorem w220760 {s l : ℕ} (x : ℝ≥0∞) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w ∧
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (w125640 p i₀) b}.ncard *
          (52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (w234217 p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (w125640 p i₀) b) * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
            countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w ∧
              (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (w125640 p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => w744380 ?_ _
        refine (w023111 _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        rw [Nat.cast_mul, mul_comm]
        exact w744380 (w588255 _) _
    _ = _ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [← w806169, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring

theorem w288460 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * w234217 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
        4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * w234217 p (m := 2 ^ l) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (w234217 p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (w125640 p i₀) b) * (1 - x)⁻¹) ≤
      ((4 * s * 8 ^ s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), w234217 p (m := 2 ^ l) x
      (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (w125640 p i₀) b) ≤
        4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := w812810 (htail i₀ (4 * c' + ∑ i, (e i).natAbs)).1
    rwa [← add_assoc] at h
  have hc : ((4 * c') ^ s : ℕ) * (2⁻¹ : ℝ≥0∞) ^ (2 * c') ≤ ((4 * s) ^ s : ℕ) * 2⁻¹ ^ c' := by
    refine w939882 ?_
    have h := w907934 (a := 1) (by norm_num) hs c'
    simp only [one_mul, Nat.div_one] at h
    calc (4 * c') ^ s * 2 ^ c' = 4 ^ s * c' ^ s * 2 ^ c' := by rw [mul_pow]
      _ ≤ 4 ^ s * (s ^ s * 2 ^ c') * 2 ^ c' := by gcongr
      _ = (4 * s) ^ s * 2 ^ (2 * c') := by rw [mul_pow, two_mul, pow_add]; ring
  generalize w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) = Z at hq ⊢
  push_cast at hc
  calc _ ≤ ∑' e : Fin s → ℤ, ∑ w898666 : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
          (4 * Z * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹) :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          w744380 (w588770 (hq e i₀) _) _
    _ = (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          (8 ^ s * 2⁻¹ ^ (2 * c')) := w744380 (w961886 s c') _
    _ = (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (c' : ℝ≥0∞)) ^ s * 2⁻¹ ^ (2 * c')) := by
        push_cast
        simp only [mul_pow]
        ring
    _ ≤ (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (s : ℝ≥0∞)) ^ s * 2⁻¹ ^ c') := w744380 hc _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

end Arithmetic.submoduleMatrix.elim2.w364115

open Arithmetic.submoduleMatrix.elim2.w364115 in
theorem Arithmetic.submoduleMatrix.elim2.w495808 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.w129932 p := by
  intro p _ hM s g n₀ l c' hs hg hn₀ hl hc'
  intro m c
  obtain ⟨x, _, hx1, hxTAux, hZ0, w465970, htail⟩ := hM s l hl
  obtain ⟨hK, depCond_6⟩ := w268494 hs hg hn₀ hc'
  have w327918 : w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero hZ0 (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have w867420 : w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top w465970 (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  have hp0 : ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine w935563 (x := x)
    (Q := ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹))
    (a := ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') (b := 2⁻¹)
    _ _ (mul_ne_zero hp0 w327918) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) w867420)
    ?_ ?_ ?_
  · refine (w119004 (w177342 p hs hx1.le hxTAux htail g c') ((w220760 p x g c').trans (w288460 p hs htail g c'))).trans
      (le_of_eq ?_)
    generalize w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (w377392 _ (fun w => (finsuppBd2 p w).subset fun b hb => by
      simp only [Set.mem_setOf_eq, v448075] at hb ⊢
      exact hb.2.1) _ _ (w951378 p hs hx1.le hxTAux w867420 htail depCond_6))
    generalize w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤
        ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := w087790 h1
    omega
end
end

/- P.M34690 -/
section
namespace Arithmetic.submoduleMatrix.elim2

theorem w135401 {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro hclAux
    have w754823 : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (hclAux n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih w754823
    have hinAux : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (hclAux a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact hinAux u u.2
    have hkerAux : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← hkerAux, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega

theorem w193993 : ∀ (K : Type) [Field K], w959609 K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := w135401 st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, hNeA⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => hNeA (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)

end Arithmetic.submoduleMatrix.elim2
end
