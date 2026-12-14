import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ShortVectorAverage
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoxDiscrepancy
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PureDiscriminant

namespace MaynardMinimaSum

open Finset

private theorem geom_bound {t : ℝ} (ht : 2 ≤ t) (J : ℕ) :
    ∑ j ∈ range (J+1), t^j ≤ 2*t^J := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have htj : 0 ≤ t^j := pow_nonneg (by linarith) _
    have h := mul_le_mul_of_nonneg_left ht htj
    rw [pow_succ]
    linarith

theorem sum_minima_pow_le {ι : Type*} (S : Finset ι) (l : ι → ℕ) {m L : ℕ} {δ C : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hpos : ∀ i ∈ S, 1 ≤ l i) (hupper : ∀ i ∈ S, l i ≤ L)
    (hcount : ∀ Z : ℕ, 1 ≤ Z → ((S.filter (fun i => l i ≤ Z)).card : ℝ) ≤ C*(Z:ℝ)^((m:ℝ)+δ)) :
    ∑ i ∈ S, (l i : ℝ)^(1-(m:ℝ)) ≤ (2*C*(2:ℝ)^((m:ℝ)+δ)) * (L:ℝ)^(1+δ) := by
  classical
  let J := Nat.log 2 L
  let t := (2:ℝ)^(1+δ)
  let B (j : ℕ) := S.filter (fun i => Nat.log 2 (l i) = j)
  have ht : 2 ≤ t := by
    calc
      2 = (2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hcastm : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hpow (j : ℕ) : ((2:ℝ)^j)^(1+δ) = t^j := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    dsimp [t]
    rw [mul_comm (j:ℝ), Real.rpow_mul_natCast]
    norm_num
  have hblock (j : ℕ) : ∑ i ∈ B j, (l i : ℝ)^(1-(m:ℝ)) ≤
      (C * (2:ℝ)^((m:ℝ)+δ)) * t^j := by
    have hsub : B j ⊆ S.filter (fun i => l i ≤ 2^(j+1)) := by
      intro i hi
      obtain ⟨hiS, heq⟩ := mem_filter.mp hi
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1<2) (l i)
      rw [heq] at hlt
      exact mem_filter.mpr ⟨hiS,hlt.le⟩
    have hcard : ((B j).card : ℝ) ≤ C*((2:ℝ)^(j+1))^((m:ℝ)+δ) := by
      have h := (show ((B j).card : ℝ) ≤ (S.filter (fun i => l i ≤ 2^(j+1))).card by
        exact_mod_cast Finset.card_le_card hsub).trans (hcount _ (Nat.pow_pos (by decide : 0<2)))
      exact_mod_cast h
    have hval (i : ι) (hi : i ∈ B j) : (l i : ℝ)^(1-(m:ℝ)) ≤ ((2:ℝ)^j)^(1-(m:ℝ)) := by
      obtain ⟨hiS,heq⟩ := mem_filter.mp hi
      have h := Nat.pow_log_le_self 2 (by have := hpos i hiS; omega : l i ≠ 0)
      rw [heq] at h
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h) (by linarith)
    calc
      _ ≤ ∑ _i ∈ B j, ((2:ℝ)^j)^(1-(m:ℝ)) := Finset.sum_le_sum hval
      _ = ((B j).card : ℝ) * ((2:ℝ)^j)^(1-(m:ℝ)) := by simp
      _ ≤ (C*((2:ℝ)^(j+1))^((m:ℝ)+δ)) * ((2:ℝ)^j)^(1-(m:ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (C*(2:ℝ)^((m:ℝ)+δ)) * (((2:ℝ)^j)^((m:ℝ)+δ) * ((2:ℝ)^j)^(1-(m:ℝ))) := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0:ℝ)≤2)]
        ring
      _ = _ := by
        rw [←Real.rpow_add (by positivity : (0:ℝ)<2^j), show (m:ℝ)+δ+(1-(m:ℝ))=1+δ by ring, hpow]
  have hmap (i : ι) (hi : i ∈ S) : Nat.log 2 (l i) ∈ range (J+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hupper i hi)))
  have hJ : t^J ≤ (L:ℝ)^(1+δ) := by
    rw [←hpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : L≠0)) (by linarith)
  have hfac : 0 ≤ C * (2:ℝ)^((m:ℝ)+δ) := by positivity
  calc
    _ = ∑ j ∈ range (J+1), ∑ i ∈ B j, (l i : ℝ)^(1-(m:ℝ)) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ j ∈ range (J+1), (C * (2:ℝ)^((m:ℝ)+δ)) * t^j := Finset.sum_le_sum fun j _ => hblock j
    _ = (C * (2:ℝ)^((m:ℝ)+δ)) * ∑ j ∈ range (J+1), t^j := (Finset.mul_sum ..).symm
    _ ≤ (C * (2:ℝ)^((m:ℝ)+δ)) * (2*(L:ℝ)^(1+δ)) :=
      mul_le_mul_of_nonneg_left ((geom_bound ht J).trans (mul_le_mul_of_nonneg_left hJ (by norm_num))) hfac
    _ = _ := by ring

end MaynardMinimaSum

namespace MaynardCoefficientMinima

open Finset NumberField MaynardMaximal MaynardPureNorm MaynardAverageAlgebra

variable {K : Type*} [Field K] [NumberField K] {n m θ : ℕ}

def padHom (m n : ℕ) : (Fin m → ℤ) →+ (Fin n → ℤ) where
  toFun z i := if h : i.val < m then z ⟨i.val,h⟩ else 0
  map_zero' := by ext i; simp
  map_add' a b := by ext i; by_cases h : i.val < m <;> simp [h]

theorem pad_injective (hm : m ≤ n) : Function.Injective (padHom m n) := by
  intro z w he
  ext i
  have hi := congrFun he ⟨i.val,lt_of_lt_of_le i.isLt hm⟩
  simpa [padHom,i.isLt] using hi

noncomputable def coeffMap (hn : 0<n) (_hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    (Fin m → ℤ) →+ 𝓞 K :=
  (orderToIntegers hn E).toAddMonoidHom.comp
    ((basis hn (θ : ℤ)).equivFun.symm.toLinearMap.toAddMonoidHom.comp (padHom m n))

theorem coeffMap_eq_embedVector (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (z : Fin m → ℤ) :
    coeffMap hn hm E z = embedVector hn E (padHom m n z) := rfl

theorem coeffMap_injective (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    Function.Injective (coeffMap hn hm E) := (embedVector_injective hn E).comp (pad_injective hm)

theorem coeffMap_ne_zero (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {z : Fin m → ℤ} (hz : z ≠ 0) : coeffMap hn hm E z ≠ 0 := by
  intro he
  exact hz (coeffMap_injective hn hm E (he.trans (map_zero _).symm))

theorem coeffMap_norm_bound (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (z : Fin m → ℤ) {Z : ℝ} (hZ : 0 ≤ Z) (hz : ∀ i, |(z i : ℝ)| ≤ Z) :
    (Ideal.absNorm (Ideal.span {coeffMap hn hm E z} : Ideal (𝓞 K)) : ℝ) ≤
      ((n.factorial:ℝ)*(max 1 (θ:ℝ))^n)*Z^n := by
  rw [coeffMap_eq_embedVector, mul_assoc, ← mul_pow]
  apply principal_norm_bound hn E
  intro i
  change |((if h : i.val < m then z ⟨i.val,h⟩ else 0 : ℤ):ℝ)| ≤ Z
  split_ifs
  · exact hz _
  · simpa using hZ

noncomputable def modMap (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : Ideal (𝓞 K)) :=
  (Ideal.Quotient.mk I).toAddMonoidHom.comp (coeffMap hn hm E)

theorem modMap_eq_zero_iff (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : Ideal (𝓞 K)) (z : Fin m → ℤ) : modMap hn hm E I z = 0 ↔ coeffMap hn hm E z ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

noncomputable def omega (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) : 𝓞 K :=
  orderToIntegers hn E (AdjoinRoot.root (purePolynomial n (θ:ℤ)))

theorem coeffMap_sum (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (z : Fin m→ℤ) :
    coeffMap hn hm E z = ∑ i : Fin m, (z i : 𝓞 K) * (omega hn E)^i.val := by
  rw [coeffMap_eq_embedVector]
  unfold embedVector
  rw [Module.Basis.equivFun_symm_apply,map_sum]
  simp only [basis_apply, Algebra.smul_def, map_mul, map_pow]
  let f := fun j : ℕ => if h : j < m then (z ⟨j,h⟩ : 𝓞 K)*(omega hn E)^j else 0
  have h1 : (∑ j : Fin n, f j.val) = ∑ j ∈ Finset.range n, f j := Fin.sum_univ_eq_sum_range f _
  have h2 : (∑ i : Fin m, f i.val) = ∑ i ∈ Finset.range m, f i := Fin.sum_univ_eq_sum_range f _
  have hc : ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range n, f i := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
    intro i _ hi
    simpa only [f, Finset.mem_range] using (show (if h : i < m then (z ⟨i,h⟩ : 𝓞 K)*(omega hn E)^i else 0) = 0 by simp [Finset.mem_range.not.mp hi])
  calc
    _ = ∑ j : Fin n, f j.val := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < m <;> simp [f,padHom,hi,omega]
    _ = ∑ i : Fin m, f i.val := h1.trans (hc.symm.trans h2.symm)
    _ = _ := by simp [f]

end MaynardCoefficientMinima

namespace MaynardCoefficientMinima
open Finset MaynardLattice

variable {m : ℕ} {G : Type*} [AddCommGroup G]

noncomputable def addMinimum (f : (Fin m → ℤ) →+ G) : ℕ :=
  sInf {h : ℕ | ∃ z : Fin m → ℤ, z ≠ 0 ∧ f z = 0 ∧ coordinateHeight z = h}

theorem minimum_le_of_mem (f : (Fin m → ℤ) →+ G) {z : Fin m → ℤ} (hz : z ≠ 0) (hker : f z = 0) :
    addMinimum f ≤ coordinateHeight z :=
  Nat.sInf_le ⟨z,hz,hker,rfl⟩

theorem exists_pigeonhole_vector [Finite G] (f : (Fin m → ℤ) →+ G) (hm : 0 < m) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧ f z = 0 ∧
      coordinateHeight z ≤ ⌊(Nat.card G : ℝ) ^ (1 / (m : ℝ))⌋₊ := by
  classical
  let _ := Fintype.ofFinite G
  let R := (Nat.card G : ℝ) ^ (1 / (m : ℝ))
  let Q := ⌊R⌋₊
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have R0 : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : R^m = (Nat.card G : ℝ) := by
    rw [show R = (Nat.card G : ℝ) ^ (1 / (m : ℝ)) from rfl,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ 1 hm0, Real.rpow_one]
  have hbig : Nat.card G < (Q+1)^m := by
    have hr : R < ((Q+1 : ℕ) : ℝ) := by simpa [Q] using Nat.lt_floor_add_one R
    have hb := pow_lt_pow_left₀ hr R0 hm.ne'
    rw [hR] at hb
    exact_mod_cast hb
  let v (a : Fin m → Fin (Q+1)) : Fin m → ℤ := fun i => (a i).val
  have hcard : Fintype.card G < Fintype.card (Fin m → Fin (Q+1)) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hbig
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a => f (v a)) hcard
  refine ⟨v a - v b, ?_, by rw [map_sub, heq, sub_self], ?_⟩
  · intro hz
    have he := sub_eq_zero.mp hz
    apply hab
    funext i
    apply Fin.ext
    exact_mod_cast (show (((a i).val : ℕ) : ℤ) = (b i).val from congrFun he i)
  · apply Finset.sup_le
    intro i _
    change ((a i : ℤ) - (b i : ℤ)).natAbs ≤ Q
    have ha := (a i).isLt
    have hb := (b i).isLt
    omega

theorem exists_minimum_vector [Finite G] (f : (Fin m → ℤ) →+ G) (hm : 0 < m) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧ f z = 0 ∧ coordinateHeight z = addMinimum f := by
  obtain ⟨z,hz,hf,_⟩ := exists_pigeonhole_vector f hm
  exact Nat.sInf_mem (s := {h : ℕ | ∃ w : Fin m → ℤ, w ≠ 0 ∧ f w = 0 ∧ coordinateHeight w = h})
    ⟨coordinateHeight z,z,hz,hf,rfl⟩

theorem addMinimum_pos [Finite G] (f : (Fin m → ℤ) →+ G) (hm : 0 < m) : 0 < addMinimum f := by
  obtain ⟨z,hz,_,he⟩ := exists_minimum_vector f hm
  by_contra! hn
  have hv : ‖z‖ = 0 := by rw [supnorm_eq_height, he, Nat.eq_zero_of_le_zero hn, Nat.cast_zero]
  exact hz (norm_eq_zero.mp hv)

theorem addMinimum_real_le [Finite G] (f : (Fin m → ℤ) →+ G) (hm : 0 < m) :
    (addMinimum f : ℝ) ≤ (Nat.card G : ℝ)^(1/(m : ℝ)) := by
  obtain ⟨z,hz,hf,hq⟩ := exists_pigeonhole_vector f hm
  exact (Nat.cast_le.mpr ((minimum_le_of_mem f hz hf).trans hq)).trans
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem nonzero_kernel_norm_le [Finite G] (f : (Fin m → ℤ) →+ G) (hm : 0 < m) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧ f z = 0 ∧ ‖z‖ ≤ (Nat.card G : ℝ)^(1/(m : ℝ)) := by
  obtain ⟨z,hz,hf,he⟩ := exists_minimum_vector f hm
  exact ⟨z,hz,hf,(supnorm_eq_height z).trans_le (he.symm ▸ addMinimum_real_le f hm)⟩

end MaynardCoefficientMinima

namespace MaynardCoefficientMinima

open NumberField Finset

noncomputable def shortIdeals {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (g : (Fin m → ℤ) → 𝓞 K) (S : Finset (Ideal (𝓞 K))) (Z : ℕ) : Finset (Ideal (𝓞 K)) := by
  classical
  exact S.filter fun I => ∃ z : Fin m → ℤ, z ≠ 0 ∧ ‖z‖ ≤ (Z : ℝ) ∧ g z ∈ I

noncomputable def normWindow (K : Type*) [Field K] [NumberField K] (D : ℕ) : Finset (Ideal (𝓞 K)) := by
  classical
  exact (Ring.HasFiniteQuotients.finite_absNorm_le (2*D)).toFinset.filter
    (fun I => I ≠ ⊥ ∧ D ≤ I.absNorm)

theorem mem_normWindow (K : Type*) [Field K] [NumberField K] {D : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ normWindow K D ↔ I ≠ ⊥ ∧ D ≤ I.absNorm ∧ I.absNorm ≤ 2*D := by
  classical
  change I ∈ Finset.filter _ _ ↔ _
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  tauto

private theorem smallPrincipalDivisors {K : Type*} [Field K] [NumberField K] {m n : ℕ}
    (hn : 0 < n) (g : (Fin m → ℤ) → 𝓞 K) (hg : ∀ z, z ≠ 0 → g z ≠ 0) {A : ℝ} (hA : 0 < A)
    (hN : ∀ (z : Fin m → ℤ) (Z : ℕ), (∀ i, |(z i : ℝ)| ≤ Z) →
      (Ideal.absNorm (Ideal.span {g z}) : ℝ) ≤ A * (Z : ℝ)^n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal (𝓞 K))) (Z : ℕ), 0 < Z →
      ((shortIdeals g S Z).card : ℝ) ≤ C * (Z : ℝ)^((m : ℝ)+ε) := by
  classical
  let δ := ε / n
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ : 0 < δ := div_pos hε hnr
  have hdeg : (n : ℝ)*δ=ε := mul_div_cancel₀ _ hnr.ne'
  obtain ⟨C, hC, hdiv⟩ := MaynardIdealDivisors.ideal_divisors_subpower K δ hδ
  refine ⟨(3 : ℝ)^m * C * A^δ, by positivity, ?_⟩
  intro S Z hZ
  let full := Fintype.piFinset fun _ : Fin m => Icc (-(Z : ℤ)) (Z : ℤ)
  let box := full.erase 0
  let fiber (z : Fin m → ℤ) := S.filter fun I => g z ∈ I
  have hcover : shortIdeals g S Z ⊆ box.biUnion fiber := by
    intro I hI
    obtain ⟨hi,z,hz,hsize,hmem⟩ := (@Finset.mem_filter _ _ _ _ _).mp hI
    apply mem_biUnion.mpr
    refine ⟨z, mem_erase.mpr ⟨hz, Fintype.mem_piFinset.mpr fun i => ?_⟩, mem_filter.mpr ⟨hi,hmem⟩⟩
    have hcoord : |(z i : ℝ)| ≤ (Z : ℝ) := (norm_le_pi_norm z i).trans hsize
    apply mem_Icc.mpr
    exact abs_le.mp (by exact_mod_cast hcoord : |z i| ≤ (Z : ℤ))
  have hz1 : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hbox : (box.card : ℝ) ≤ (3 : ℝ)^m * (Z : ℝ)^m := by
    have hlen : (Icc (-(Z : ℤ)) (Z : ℤ)).card = 2*Z+1 := by rw [Int.card_Icc]; omega
    have hnat : box.card ≤ (2*Z+1)^m := by
      calc _ ≤ full.card := Finset.card_le_card (Finset.erase_subset _ _)
           _ = _ := by simp [full, Fintype.card_piFinset, hlen]
    calc _ ≤ (2*(Z : ℝ)+1)^m := by exact_mod_cast hnat
         _ ≤ (3*(Z : ℝ))^m := pow_le_pow_left₀ (by positivity) (by linarith) _
         _ = _ := mul_pow ..
  have hfiber (z : Fin m → ℤ) (hz : z ∈ box) :
      ((fiber z).card : ℝ) ≤ C * A^δ * (Z : ℝ)^ε := by
    obtain ⟨hz0,hfull⟩ := mem_erase.mp hz
    let I : Ideal (𝓞 K) := Ideal.span {g z}
    have hi : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (hg z hz0)
    let : Finite {J : Ideal (𝓞 K) // J ∣ I} := MaynardIdealDivisors.ideal_divisors_finite K I hi
    have hnum : (fiber z).card ≤ Nat.card {J : Ideal (𝓞 K) // J ∣ I} := by
      let f (J : fiber z) : {J : Ideal (𝓞 K) // J ∣ I} := ⟨J.val, Ideal.dvd_iff_le.mpr
        (J.val.span_singleton_le_iff_mem.mpr (mem_filter.mp J.property).2)⟩
      have hf : Function.Injective f := by
        intro u v he
        exact Subtype.ext (congrArg (fun a : {J : Ideal (𝓞 K) // J ∣ I} => a.val) he)
      have hcount := Nat.card_le_card_of_injective f hf
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcount
    have hx (i : Fin m) : |(z i : ℝ)| ≤ (Z : ℝ) := by
      have h := mem_Icc.mp (Fintype.mem_piFinset.mp hfull i)
      exact_mod_cast (abs_le.mpr h : |z i| ≤ (Z : ℤ))
    calc
      _ ≤ (Nat.card {J : Ideal (𝓞 K) // J ∣ I} : ℝ) := by exact_mod_cast hnum
      _ ≤ C * (I.absNorm : ℝ)^δ := hdiv I hi
      _ ≤ C * (A * (Z : ℝ)^n)^δ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hN z Z hx) hδ.le) hC.le
      _ = _ := by rw [Real.mul_rpow hA.le (pow_nonneg (Nat.cast_nonneg _) _),
                    ← Real.rpow_natCast_mul (Nat.cast_nonneg Z), hdeg]; ring
  calc
    _ ≤ ∑ z ∈ box, ((fiber z).card : ℝ) := by exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _z ∈ box, C * A^δ * (Z : ℝ)^ε := sum_le_sum hfiber
    _ = (box.card : ℝ) * (C * A^δ * (Z : ℝ)^ε) := by simp
    _ ≤ ((3 : ℝ)^m * (Z : ℝ)^m) * (C * A^δ * (Z : ℝ)^ε) :=
      mul_le_mul_of_nonneg_right hbox (by positivity)
    _ = _ := by rw [Real.rpow_add (by exact_mod_cast hZ : 0 < (Z : ℝ)), Real.rpow_natCast]; ring

private theorem weighted_from_count {ι : Type*} (S : Finset ι) (l : ι → ℕ)
    {m D : ℕ} (hm : 2 ≤ m) (hD : 0 < D) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hp : ∀ I ∈ S, 0 < l I) (hu : ∀ I ∈ S, (l I : ℝ) ≤ (2 * (D : ℝ))^(1 / (m : ℝ)))
    (hcount : ∀ Z : ℕ, 0 < Z → ((S.filter fun I => l I ≤ Z).card : ℝ) ≤
      C * (Z : ℝ) ^ ((m : ℝ) + m * ε)) :
    ∑ I ∈ S, (l I : ℝ) ^ (1-(m : ℝ)) ≤
      (2*C*(2:ℝ)^((m : ℝ) + m*ε) * (2:ℝ)^(1/(m : ℝ)+ε)) * (D:ℝ)^(1/(m : ℝ)+ε) := by
  classical
  let L := ⌊(2*(D : ℝ)) ^ (1 / (m : ℝ))⌋₊
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hX : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hX0 : (0 : ℝ) ≤ 2*(D : ℝ) := zero_le_one.trans hX
  have hpow := Real.one_le_rpow hX (by positivity : 0 ≤ 1 / (m : ℝ))
  have hL : 1 ≤ L := (Nat.le_floor_iff (zero_le_one.trans hpow)).mpr (by simpa only [Nat.cast_one] using hpow)
  have hle (i : ι) (hi : i ∈ S) : l i ≤ L := (Nat.le_floor_iff (zero_le_one.trans hpow)).mpr (hu i hi)
  have hsum := MaynardMinimaSum.sum_minima_pow_le S l hm (mul_pos hm0 hε) hC hL hp hle hcount
  have hB : (L : ℝ) ≤ (2*(D : ℝ)) ^ (1/(m:ℝ)) := Nat.floor_le (zero_le_one.trans hpow)
  apply hsum.trans
  calc
    _ ≤ (2*C*(2:ℝ)^((m : ℝ)+m*ε)) * (((2*(D : ℝ))^(1/(m : ℝ)))^(1+(m : ℝ)*ε)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hB (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul hX0, show 1 / (m : ℝ) * (1 + m * ε) = 1 / (m : ℝ) + ε by field_simp,
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg D)]
      ring

open MaynardMaximal

theorem count_ideals_with_short_coefficients {K : Type*} [Field K] [NumberField K] {m n θ : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal (𝓞 K))) (Z : ℕ), 0 < Z →
      ((shortIdeals (coeffMap hn hm E) S Z).card : ℝ) ≤ C * (Z : ℝ) ^ ((m : ℝ)+ε) := by
  let A := (n.factorial : ℝ)*(max 1 (θ:ℝ))^n
  have hθmax : (0 : ℝ) < max 1 (θ : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  apply smallPrincipalDivisors hn (coeffMap hn hm E) (fun _ hz => coeffMap_ne_zero hn hm E hz)
    (by dsimp [A]; positivity : 0 < A) _ ε hε
  intro z Z hz
  exact coeffMap_norm_bound hn hm E z (Nat.cast_nonneg Z) hz

section Minima

variable {K : Type*} [Field K] [NumberField K] {m n θ : ℕ}

noncomputable def coefficientLattice (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : Ideal (𝓞 K)) : Submodule ℤ (Fin m → ℤ) :=
  (modMap hn hm E I).ker.toIntSubmodule

theorem mem_coefficientLattice (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : Ideal (𝓞 K)) (z : Fin m → ℤ) :
    z ∈ coefficientLattice hn hm E I ↔ (∑ i : Fin m, (z i : 𝓞 K) * (omega hn E)^i.val) ∈ I := by
  rw [← coeffMap_sum]
  exact modMap_eq_zero_iff hn hm E I z

noncomputable def idealMinimum (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : Ideal (𝓞 K)) : ℕ := addMinimum (modMap hn hm E I)

theorem idealMinimum_spec (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hm0 : 0 < m) :
    0 < idealMinimum hn hm E I ∧
    (∃ z : Fin m → ℤ, z ≠ 0 ∧ z ∈ coefficientLattice hn hm E I ∧ ‖z‖ = (idealMinimum hn hm E I : ℝ)) ∧
      ∀ z : Fin m → ℤ, z ≠ 0 → z ∈ coefficientLattice hn hm E I → (idealMinimum hn hm E I : ℝ) ≤ ‖z‖ := by
  let : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  obtain ⟨z,hz,hker,hheight⟩ := exists_minimum_vector (modMap hn hm E I) hm0
  refine ⟨addMinimum_pos _ hm0, ⟨z, hz, hker, ?_⟩, ?_⟩
  · rw [MaynardLattice.supnorm_eq_height, hheight]
    rfl
  · intro w hw hwL
    rw [MaynardLattice.supnorm_eq_height]
    exact_mod_cast minimum_le_of_mem (modMap hn hm E I) hw hwL

theorem idealMinimum_le_norm (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hm0 : 0 < m) :
    (idealMinimum hn hm E I : ℝ) ≤ (I.absNorm : ℝ)^(1/(m : ℝ)) := by
  let : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  rw [Ideal.absNorm_eq_natCard]
  exact addMinimum_real_le (modMap hn hm E I) hm0

theorem filtered_minima_eq (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm0 : 0 < m) (S : Finset (Ideal (𝓞 K))) (hS : ∀ I ∈ S, I ≠ ⊥) (Z : ℕ) :
    S.filter (fun I => idealMinimum hn hm E I ≤ Z) = shortIdeals (coeffMap hn hm E) S Z := by
  classical
  ext I
  change I ∈ Finset.filter _ _ ↔ I ∈ Finset.filter _ _
  rw [mem_filter, mem_filter]
  constructor
  · intro h
    obtain ⟨z,hz,hker,heq⟩ := (idealMinimum_spec hn hm E (hS I h.1) hm0).2.1
    exact ⟨h.1, z,hz,heq.trans_le (by exact_mod_cast h.2), (modMap_eq_zero_iff hn hm E I z).mp hker⟩
  · rintro ⟨hI,z,hz,hsize,hmem⟩
    have hker := (modMap_eq_zero_iff hn hm E I z).mpr hmem
    have h := (idealMinimum_spec hn hm E (hS I hI) hm0).2.2 z hz hker
    exact ⟨hI, by exact_mod_cast h.trans hsize⟩

theorem idealMinimum_count (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm0 : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal (𝓞 K))) (Z : ℕ), (∀ I ∈ S, I ≠ ⊥) → 0 < Z →
      ((S.filter (fun I => idealMinimum hn hm E I ≤ Z)).card : ℝ) ≤ C * (Z : ℝ)^((m : ℝ)+ε) := by
  obtain ⟨C,hC,h⟩ := count_ideals_with_short_coefficients hn hm E ε hε
  refine ⟨C,hC,?_⟩
  intro S Z hS hZ
  rw [filtered_minima_eq hn hm E hm0 S hS Z]
  exact h S Z hZ

theorem idealMinimum_weighted (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D →
      (∑ I ∈ normWindow K D, (idealMinimum hn hm E I : ℝ)^(1-(m : ℝ))) ≤
        C * (D : ℝ)^(1/(m : ℝ)+ε) := by
  have hm0 : 0 < m := by omega
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm0
  obtain ⟨C,hC,h⟩ := idealMinimum_count hn hm E hm0 ((m : ℝ)*ε) (mul_pos hmr hε)
  refine ⟨2*C*(2:ℝ)^((m : ℝ) + m*ε) * (2:ℝ)^(1/(m : ℝ)+ε), by positivity, ?_⟩
  intro D hD
  let S := normWindow K D
  have hS (I : Ideal (𝓞 K)) (hI : I ∈ S) : I ≠ ⊥ := ((mem_normWindow K).mp hI).1
  apply weighted_from_count S (idealMinimum hn hm E) hm2 hD hC.le hε
  · exact fun I hI => (idealMinimum_spec hn hm E (hS I hI) hm0).1
  · intro I hI
    apply (idealMinimum_le_norm hn hm E (hS I hI) hm0).trans
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ((mem_normWindow K).mp hI).2.2)
      (one_div_nonneg.mpr hmr.le)
  · exact fun Z hZ => h S Z hS hZ

end Minima

end MaynardCoefficientMinima

namespace MaynardIdealTypeI

open NumberField Finset IncompleteNormTypeI MaynardCoefficientMinima MaynardFullLocalIdeals
open MaynardMaximal

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def periodScalar (I : Ideal (𝓞 K)) : ZMod I.absNorm →+ (𝓞 K ⧸ I) :=
  ZMod.lift I.absNorm ⟨Int.castAddHom _, by
    change ((I.absNorm : ℤ) : 𝓞 K ⧸ I) = 0
    rw [Int.cast_natCast, ← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem I)⟩

private theorem periodScalar_cast (I : Ideal (𝓞 K)) (x : ℤ) :
    periodScalar I (x : ZMod I.absNorm) = (x : 𝓞 K ⧸ I) := ZMod.lift_coe _ _ x

noncomputable def periodMap (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) :
    (Fin m → ZMod I.absNorm) →+ (𝓞 K ⧸ I) where
  toFun x := ∑ i : Fin m, periodScalar I (x i) * (Ideal.Quotient.mk I ω)^i.val
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]

theorem periodMap_cast (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (x : ZVec m) :
    periodMap m ω I (coeffResidues m I.absNorm x) = idealResidues m ω I x := by
  change (∑ i : Fin m, periodScalar I (x i : ZMod I.absNorm) * (Ideal.Quotient.mk I ω)^i.val) =
    Ideal.Quotient.mk I (∑ i : Fin m, (x i : 𝓞 K)*ω^i.val)
  simp only [periodScalar_cast, map_sum, map_mul, map_intCast, map_pow]

private theorem period_range (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) :
    (periodMap m ω I).range = (idealResidues m ω I).range := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    choose z hz using (fun i : Fin m => ZMod.intCast_surjective (x i))
    have h : coeffResidues m I.absNorm z = x := funext hz
    exact ⟨z, (periodMap_cast m ω I z).symm.trans (congrArg (periodMap m ω I) h)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨coeffResidues m I.absNorm z, periodMap_cast m ω I z⟩

noncomputable def badResidues (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Finset (Fin m → ZMod I.absNorm) := by
  classical
  let : NeZero I.absNorm := ⟨Ideal.absNorm_eq_zero_iff.not.mpr hI⟩
  exact univ.filter fun x => periodMap m ω I x = 0

theorem mem_badResidues_of_cast_iff (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (z : ZVec m) :
    coeffResidues m I.absNorm z ∈ badResidues m ω I hI ↔ evalCoeffs m ω z ∈ I := by
  classical
  let : NeZero I.absNorm := ⟨Ideal.absNorm_eq_zero_iff.not.mpr hI⟩
  change _ ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), periodMap_cast]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem residue_card_mul_index (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (badResidues m ω I hI).card * (idealResidues m ω I).ker.index = I.absNorm^m := by
  classical
  let : NeZero I.absNorm := ⟨Ideal.absNorm_eq_zero_iff.not.mpr hI⟩
  let f := periodMap m ω I
  have he : ((badResidues m ω I hI : Finset _) : Set (Fin m → ZMod I.absNorm)) = (f.ker : Set _) := by
    ext x
    change x ∈ Finset.univ.filter _ ↔ f x = 0
    rw [mem_filter, and_iff_right (mem_univ _)]
  have hc : (badResidues m ω I hI).card = Nat.card f.ker := by
    rw [← Set.ncard_coe_finset, he]
    rfl
  have hi : (idealResidues m ω I).ker.index = f.ker.index := by
    simp only [AddSubgroup.index_ker, f, period_range]
  rw [hc, hi, f.ker.card_mul_index, Nat.card_eq_fintype_card]
  simp [ZMod.card]

noncomputable def rho (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : ℝ :=
  ((badResidues m ω I hI).card : ℝ) / (I.absNorm:ℝ)^(m-1)

theorem rho_div_norm {m : ℕ} (hm : 0 < m) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    rho m ω I hI / (I.absNorm:ℝ) = 1 / ((idealResidues m ω I).ker.index : ℝ) := by
  let n := I.absNorm
  let h := (idealResidues m ω I).ker.index
  let b := (badResidues m ω I hI).card
  have hn : 0 < n := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have he : b*h = n^m := residue_card_mul_index m ω I hI
  have hh : 0 < h := by
    by_contra! hz
    have h0 : h=0 := by omega
    exact (pow_ne_zero m hn.ne') (by simpa only [h0,mul_zero] using he.symm)
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  have hEq : (b:ℝ)*(h:ℝ) = (n:ℝ)^m := by exact_mod_cast he
  change (b:ℝ)/(n:ℝ)^(m-1)/(n:ℝ) = 1/(h:ℝ)
  have hpow : (n:ℝ)^(m-1)*(n:ℝ) = (n:ℝ)^m := by
    rw [←pow_succ, Nat.sub_add_cancel hm]
  rw [div_div, hpow]
  apply (div_eq_div_iff (pow_ne_zero _ hnr.ne') hhr.ne').mpr
  simpa only [one_mul] using hEq

theorem joint_class_representative (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) {Q : ℕ}
    (hcop : Q.Coprime I.absNorm) (a₀ : Fin m → ZMod Q) :
    ∃ x : ZVec m, coeffResidues m Q x = a₀ ∧ evalCoeffs m ω x ∈ I := by
  let φ := ZMod.chineseRemainder hcop
  have hcoord (i : Fin m) : ∃ x : ℤ, (x : ZMod Q) = a₀ i ∧ (x : ZMod I.absNorm) = 0 := by
    obtain ⟨a, ha⟩ := φ.surjective (a₀ i, 0)
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective a
    have hx' : (x : ZMod Q × ZMod I.absNorm) = (a₀ i,0) :=
      (map_intCast φ x).symm.trans ((congrArg φ hx).trans ha)
    exact ⟨x,congrArg Prod.fst hx',congrArg Prod.snd hx'⟩
  choose x hx₁ hx₂ using hcoord
  refine ⟨x,funext hx₁,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change idealResidues m ω I x = 0
  rw [←periodMap_cast]
  have hz : coeffResidues m I.absNorm x = 0 := funext hx₂
  rw [hz,map_zero]

theorem joint_index_absNorm (m : ℕ) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (hI : I≠⊥) (Q : ℕ) (hQ : 0<Q)
    (hcop : Q.Coprime I.absNorm) :
    (jointResidues m Q ω I).ker.index = Q^m * (idealResidues m ω I).ker.index := by
  let : NeZero Q := ⟨hQ.ne'⟩
  let := Ring.HasFiniteQuotients.finiteQuotient hI
  apply joint_index_coprime ω I
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hcop

variable {n m θ : ℕ}

theorem coeffMap_eq_evalCoeffs (hn : 0 < n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    coeffMap hn hm E = evalCoeffs m (rootInteger hn E) := by
  apply AddMonoidHom.ext
  intro z
  exact coeffMap_sum hn hm E z

theorem modMap_eq_idealResidues (hn : 0 < n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : Ideal (𝓞 K)) :
    modMap hn hm E I = idealResidues m (rootInteger hn E) I := by
  unfold modMap idealResidues
  rw [coeffMap_eq_evalCoeffs]

theorem joint_ker_le_modMap_ker (hn : 0 < n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : Ideal (𝓞 K)) (Q : ℕ) :
    (jointResidues m Q (rootInteger hn E) I).ker ≤ (modMap hn hm E I).ker := by
  rw [modMap_eq_idealResidues]
  change ((coeffResidues m Q).prod (idealResidues m (rootInteger hn E) I)).ker ≤ _
  rw [AddMonoidHom.ker_prod]
  exact inf_le_right

end MaynardIdealTypeI
