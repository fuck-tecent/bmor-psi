import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealTypeIDensity
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.EulerAtOnePlus
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoxDiscrepancy
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SquarefreeBox

namespace MaynardCoefficientTypeI

open NumberField Finset MaynardCoefficientMinima MaynardMaximal MaynardIdealMertens
open scoped nonZeroDivisors

noncomputable def coprimeWindow (K : Type*) [Field K] [NumberField K] (D Q : ℕ) :
    Finset (Ideal (𝓞 K)) := (normWindow K D).filter fun I => Nat.Coprime Q I.absNorm

theorem normWindow_card_linear (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D → ((normWindow K D).card : ℝ) ≤ C * D := by
  classical
  obtain ⟨C,hC,h⟩ := MaynardIdealDirichlet.bounded_ideals_count_linear K
  refine ⟨2*C, by positivity, ?_⟩
  intro D hD
  let S := normWindow K D
  let T := boundedIdeals K (2*D)
  let f (J : S) : T := by
    obtain ⟨hJ, _, hJD⟩ := (mem_normWindow K).mp J.property
    refine ⟨⟨J.val, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩, ?_⟩
    exact (mem_boundedIdeals K).mpr hJD
  have hinj : Function.Injective f := by
    intro I J he
    apply Subtype.ext
    exact congrArg (fun x : T => x.val.val) he
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card_of_injective hinj
       _ ≤ C * ((2*D:ℕ):ℝ) := h _ (by omega)
       _ = _ := by push_cast; ring

private theorem base_boundary_bound {m X l : ℕ} (hm : 1 ≤ m) (hl : 0 < l) :
    (1 + (X : ℝ) / (l : ℝ)) ^ (m - 1) ≤
      (2:ℝ)^(m-1) * (1 + (X : ℝ)^(m-1) * (l : ℝ) ^ (1-(m : ℝ))) := by
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  let t := (X : ℝ) / l
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hlr.le
  have hr : t^(m-1) = (X : ℝ)^(m-1) * (l : ℝ)^(1-(m : ℝ)) := by
    change ((X : ℝ) / l) ^ (m-1) = _
    rw [div_pow, div_eq_mul_inv, show 1 - (m : ℝ) = -((m-1 : ℕ) : ℝ) by rw [Nat.cast_sub hm]; push_cast; ring,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
  rw [← hr]
  change (1+t)^(m-1) ≤ _
  by_cases h : t ≤ 1
  · exact (pow_le_pow_left₀ (by linarith) (by linarith : 1+t ≤ 2) _).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg ht _)))
  · calc _ ≤ (2 * t)^(m-1) := pow_le_pow_left₀ (by linarith) (by linarith) _
         _ = (2 : ℝ)^(m-1) * t^(m-1) := mul_pow ..
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem sum_boundary_errors {K : Type*} [Field K] [NumberField K] {n m θ : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hm2 : 2 ≤ m)
    (ε : ℝ) (hε : 0 < ε) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ D X : ℕ, 0 < D → ∀ S ⊆ normWindow K D, ∀ W : Ideal (𝓞 K) → ℝ,
      (∀ I ∈ S, W I ≤ B * (1 + (X : ℝ) / (idealMinimum hn hm E I : ℝ))^(m-1)) →
      (∑ I ∈ S, W I) ≤ C * ((D : ℝ) + (X : ℝ)^(m-1) * (D : ℝ)^(1/(m : ℝ)+ε)) := by
  classical
  obtain ⟨C₀,hC₀,hnum⟩ := normWindow_card_linear K
  obtain ⟨C₁,hC₁,hweight⟩ := idealMinimum_weighted hn hm E hm2 ε hε
  let A := B * (2:ℝ)^(m-1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * (C₀ + C₁), by positivity, ?_⟩
  intro D X hD S hS W hW
  let w := fun I : Ideal (𝓞 K) => (idealMinimum hn hm E I : ℝ)^(1-(m : ℝ))
  have hs : (S.card : ℝ) ≤ C₀ * D :=
    (show (S.card : ℝ) ≤ (normWindow K D).card by exact_mod_cast Finset.card_le_card hS).trans (hnum D hD)
  have hw : ∑ I ∈ S, w I ≤ C₁ * (D : ℝ)^(1/(m : ℝ)+ε) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun I _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      (hweight D hD)
  have hterm (I : Ideal (𝓞 K)) (hI : I ∈ S) : W I ≤ A * (1 + (X:ℝ)^(m-1) * w I) := by
    have h0 := ((mem_normWindow K).mp (hS hI)).1
    have hp := (idealMinimum_spec hn hm E h0 (by omega)).1
    apply (hW I hI).trans
    change _ ≤ (B * _) * _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (base_boundary_bound (by omega : 1 ≤ m) hp) hB.le
  calc
    _ ≤ ∑ I ∈ S, A * (1 + (X : ℝ)^(m-1) * w I) := sum_le_sum hterm
    _ = A * ((S.card : ℝ) + (X:ℝ)^(m-1) * ∑ I ∈ S, w I) := by
      rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ A * (C₀ * D + (X:ℝ)^(m-1) * (C₁ * (D:ℝ)^(1/(m:ℝ)+ε))) :=
      mul_le_mul_of_nonneg_left (add_le_add hs (mul_le_mul_of_nonneg_left hw (by positivity))) hA.le
    _ ≤ A * ((C₀+C₁) * D + (X:ℝ)^(m-1)*((C₀+C₁)*(D:ℝ)^(1/(m:ℝ)+ε))) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg D))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by ring

open IncompleteNormTypeI MaynardBoxDiscrepancy MaynardIdealTypeI MaynardFullLocalIdeals

noncomputable def congruenceBox {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (Q : ℕ) (γ : 𝓞 K) (I : Ideal (𝓞 K)) (b : Fin m → ℤ) (a : Fin m → ZMod Q) (X : ℕ) :
    Finset (Fin m → ℤ) := by
  classical
  exact (coeffBox b X).filter (fun z => coeffResidues m Q z = a ∧ evalCoeffs m γ z ∈ I)

theorem mem_congruenceBox {K : Type*} [Field K] [NumberField K] {m : ℕ} (Q : ℕ)
    (γ : 𝓞 K) (I : Ideal (𝓞 K)) (b : Fin m → ℤ) (a : Fin m → ZMod Q) (X : ℕ) (z : Fin m → ℤ) :
    z ∈ congruenceBox Q γ I b a X ↔ (∀ i, b i ≤ z i ∧ z i < b i + (X : ℤ)) ∧
      (∀ i, (z i : ZMod Q) = a i) ∧ (∑ i : Fin m, (z i : 𝓞 K) * γ ^ i.val) ∈ I := by
  classical
  change z ∈ Finset.filter _ _ ↔ _
  rw [mem_filter, mem_coeffBox, funext_iff]
  rfl

theorem congruenceBox_one_error {K : Type*} [Field K] [NumberField K] {n m θ : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hm0 : 0 < m)
    {Q : ℕ} (hQ : 0 < Q) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hc : Q.Coprime I.absNorm)
    (b : Fin m → ℤ) (a : Fin m → ZMod Q) (X : ℕ) :
    |((congruenceBox Q (rootInteger hn E) I b a X).card : ℝ) -
      (X : ℝ)^m / ((Q : ℝ)^m * ((modMap hn hm E I).ker.index : ℝ))| ≤
      boxConstant m * (1 + (X : ℝ) / (idealMinimum hn hm E I : ℝ))^(m-1) := by
  classical
  let : NeZero Q := ⟨hQ.ne'⟩
  let : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  let γ := rootInteger hn E
  let f := jointResidues m Q γ I
  obtain ⟨x₀, hx₀, hmem₀⟩ := joint_class_representative m γ I hc a
  have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hmem₀
  have heq : congruenceBox Q γ I b a X = latticeFiber f (f x₀) b X := by
    ext z
    constructor
    · intro hz
      obtain ⟨hbox, hres, hmem⟩ := (@Finset.mem_filter _ _ _ _ _).mp hz
      exact mem_latticeFiber.mpr ⟨hbox, Prod.ext (hres.trans hx₀.symm)
        ((Ideal.Quotient.eq_zero_iff_mem.mpr hmem).trans hzero.symm)⟩
    · intro hz
      obtain ⟨hbox, hmap⟩ := mem_latticeFiber.mp hz
      have hr : coeffResidues m Q z = coeffResidues m Q x₀ := congrArg Prod.fst hmap
      have hi : Ideal.Quotient.mk I (evalCoeffs m γ z) = Ideal.Quotient.mk I (evalCoeffs m γ x₀) :=
        congrArg Prod.snd hmap
      exact mem_filter.mpr ⟨hbox, hr.trans hx₀, Ideal.Quotient.eq_zero_iff_mem.mp (hi.trans hzero)⟩
  let l := idealMinimum hn hm E I
  have hl : 0 < l := (idealMinimum_spec hn hm E hI hm0).1
  have hshort : MaynardRadius.ShortLower f.ker l := by
    intro z hz hne
    have hz₀ := joint_ker_le_modMap_ker hn hm E I Q hz
    have hcoord : l ≤ MaynardLattice.coordinateHeight z := minimum_le_of_mem (modMap hn hm E I) hne hz₀
    obtain ⟨i,_,hi⟩ := (Finset.le_sup_iff hl).mp hcoord
    exact ⟨i, by rw [Int.abs_eq_natAbs]; exact_mod_cast hi⟩
  have hindex : f.ker.index = Q^m * (modMap hn hm E I).ker.index := by
    rw [modMap_eq_idealResidues]
    exact joint_index_absNorm m γ I hI Q hQ hc
  have h := hom_fiber_discrepancy (X := X) hm0 hl f hshort b x₀
  rw [← heq, hindex, Nat.cast_mul, Nat.cast_pow] at h
  exact h

theorem coefficient_box_average {K : Type*} [Field K] [NumberField K] {n m θ : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hm2 : 2 ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D X Q : ℕ, 0 < D → 0 < Q →
      ∀ (b : Ideal (𝓞 K) → Fin m → ℤ) (a : Ideal (𝓞 K) → Fin m → ZMod Q),
      (∑ I ∈ coprimeWindow K D Q,
        |((congruenceBox Q (rootInteger hn E) I (b I) (a I) X).card : ℝ) -
          (X : ℝ)^m / ((Q : ℝ)^m * ((modMap hn hm E I).ker.index : ℝ))|) ≤
        C * ((D : ℝ) + (X : ℝ)^(m-1) * (D : ℝ)^(1/(m : ℝ)+ε)) := by
  obtain ⟨C,hC,h⟩ := sum_boundary_errors hn hm E hm2 ε hε (boxConstant_pos m)
  refine ⟨C,hC,?_⟩
  intro D X Q hD hQ b a
  apply h D X hD (coprimeWindow K D Q) (Finset.filter_subset ..)
  intro I hI
  obtain ⟨hw,hcop⟩ := Finset.mem_filter.mp hI
  exact congruenceBox_one_error hn hm E (by omega) hQ ((mem_normWindow K).mp hw).1 hcop (b I) (a I) X

theorem fixed_translated_box_average {K : Type*} [Field K] [NumberField K] {n m θ : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hm2 : 2 ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D X Q : ℕ, 0 < D → 0 < Q →
      ∀ (b : Fin m → ℤ) (a : Fin m → ZMod Q),
      (∑ I ∈ coprimeWindow K D Q,
        |((congruenceBox Q (rootInteger hn E) I b a X).card : ℝ) -
          (X : ℝ)^m / ((Q : ℝ)^m * ((coefficientLattice hn hm E I).toAddSubgroup.index : ℝ))|) ≤
        C * ((D : ℝ) + (X : ℝ)^(m-1) * (D : ℝ)^(1/(m : ℝ)+ε)) := by
  obtain ⟨C,hC,h⟩ := coefficient_box_average hn hm E hm2 ε hε
  exact ⟨C,hC,fun D X Q hD hQ b a => h D X Q hD hQ (fun _ => b) (fun _ => a)⟩

end MaynardCoefficientTypeI

namespace MaynardTypeILevel

theorem dyadic_power_budget {m : ℕ} (hm : 2 ≤ m) {σ x d : ℝ}
    (hs : 0 < σ) (hsm : σ < m) (hx : 1 ≤ x) (hd : 1 ≤ d)
    (hD : d ≤ x ^ ((m : ℝ) - σ)) :
    let β := σ / (8 * (m : ℝ)^2)
    let κ := σ / (8 * (m : ℝ))
    x^κ * (d + x^(m-1) * d^(1/(m : ℝ)+β)) ≤ 2*x^((m : ℝ)-σ/(2*(m : ℝ))) := by
  dsimp only
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m : ℝ) := by linarith
  have hxp : 0 < x := by linarith
  have hdp : 0 < d := by linarith
  let β := σ / (8*(m : ℝ)^2)
  let κ := σ / (8*(m : ℝ))
  let T := (m : ℝ)-σ/(2*(m : ℝ))
  have hb : 0 ≤ β := by dsimp [β]; positivity
  have hmn : (0 : ℝ) ≤ (m : ℝ)-σ := by linarith
  have hσm : σ / (m : ℝ) ≤ σ := div_le_self hs.le (by linarith)
  have h1 : κ+((m : ℝ)-σ) ≤ T := by
    dsimp [κ,T]
    field_simp [hmp.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) hs.le]
  have h2 : κ+(((m : ℝ)-1)+((m : ℝ)-σ)*(1/(m : ℝ)+β)) ≤ T := by
    dsimp [κ,β,T]
    field_simp [hmp.ne']
    nlinarith [mul_nonneg hmp.le hs.le, sq_nonneg σ]
  have hp1 : x^κ*d ≤ x^T := by
    calc
      _ ≤ x^κ*x^((m : ℝ)-σ) := mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hxp.le _)
      _ = _ := (Real.rpow_add hxp _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx h1
  have hdBound : d^(1/(m : ℝ)+β) ≤ x^(((m : ℝ)-σ)*(1/(m : ℝ)+β)) := by
    rw [Real.rpow_mul hxp.le]
    apply Real.rpow_le_rpow hdp.le hD
    positivity
  have hm1 : 1 ≤ m := by omega
  have hp2 : x^κ*(x^(m-1)*d^(1/(m : ℝ)+β)) ≤ x^T := by
    calc
      _ ≤ x^κ*(x^(m-1)*x^(((m : ℝ)-σ)*(1/(m : ℝ)+β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdBound (pow_nonneg hxp.le _)) (Real.rpow_nonneg hxp.le _)
      _ = x^(κ+(((m : ℝ)-1)+((m : ℝ)-σ)*(1/(m : ℝ)+β))) := by
        rw [←Real.rpow_natCast x (m-1), Nat.cast_sub hm1, Nat.cast_one, ←Real.rpow_add hxp, ←Real.rpow_add hxp]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx h2
  change x^κ*(d+x^(m-1)*d^(1/(m : ℝ)+β)) ≤ 2*x^T
  rw [mul_add]
  linarith only [hp1,hp2]

end MaynardTypeILevel

namespace MaynardTypeILevel

theorem dyadic_layers_absorbed (m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y → (Y : ℝ) ≤ (X : ℝ)^m →
      ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ C * (X : ℝ)^κ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + (m : ℝ)/(κ * Real.log 2), by positivity, fun X Y hX hY hYX => ?_⟩
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hy : 0 < (Y : ℝ) := by exact_mod_cast hY
  have h₁ := Real.log_le_log hy hYX
  rw [Real.log_pow] at h₁
  have h₂ := Real.log_le_rpow_div (Nat.cast_nonneg X) hκ
  have hf : 1 ≤ (X : ℝ)^κ := Real.one_le_rpow hx hκ.le
  have hn : (Nat.log 2 Y : ℝ) ≤ Real.log (Y : ℝ) / Real.log 2 := by
    simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb Y 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((m : ℝ) * ((X : ℝ)^κ / κ))/Real.log 2 + (X : ℝ)^κ := by
      exact add_le_add (hn.trans (div_le_div_of_nonneg_right (h₁.trans h₃) hlog.le)) hf
    _ = _ := by ring

end MaynardTypeILevel

namespace MaynardTypeILevel

open NumberField Finset MaynardCoefficientMinima MaynardCoefficientTypeI
open MaynardMaximal MaynardFullLocalIdeals

noncomputable def levelIdeals (K : Type*) [Field K] [NumberField K] (m : ℕ) (σ : ℝ) (X Q : ℕ) :
    Finset (Ideal (𝓞 K)) := by
  classical
  exact (Ring.HasFiniteQuotients.finite_absNorm_le ⌊(X : ℝ)^((m : ℝ)-σ)⌋₊).toFinset.filter
    (fun I => I ≠ ⊥ ∧ Q.Coprime I.absNorm)

theorem mem_levelIdeals (K : Type*) [Field K] [NumberField K] {m : ℕ} {σ : ℝ} {X Q : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ levelIdeals K m σ X Q ↔ I ≠ ⊥ ∧ Q.Coprime I.absNorm ∧ (I.absNorm : ℝ) ≤ (X : ℝ)^((m : ℝ)-σ) := by
  classical
  change I ∈ Finset.filter _ _ ↔ _
  simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  tauto

noncomputable def idealWeight {K : Type*} [Field K] [NumberField K] (B : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  (Nat.card {J : Ideal (𝓞 K) // J ∣ I} : ℝ)^B

theorem divisor_weight_subpower (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (B : ℕ) (κ : ℝ) (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (I.absNorm : ℝ) ≤ (X : ℝ)^m → idealWeight B I ≤ C * (X : ℝ)^κ := by
  let δ := κ / ((m : ℝ) * ((B : ℝ) + 1))
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,h⟩ := MaynardIdealDivisors.ideal_divisors_subpower K δ hδ
  have hscale : (m : ℝ)*(δ*(B : ℝ)) ≤ κ := by
    calc _ ≤ (m : ℝ)*(δ*((B : ℝ)+1)) := mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_left (by linarith) hδ.le) hmr.le
         _ = _ := by dsimp [δ]; field_simp
  refine ⟨C^B, pow_pos hC _, ?_⟩
  intro X hX I hI hN
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ (C * (I.absNorm : ℝ)^δ)^B := pow_le_pow_left₀ (Nat.cast_nonneg _) (h I hI) B
    _ = C^B * (I.absNorm : ℝ)^(δ * B) := by rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    _ ≤ C^B * (((X : ℝ)^m)^(δ * B)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hN (mul_nonneg hδ.le (Nat.cast_nonneg _))) (pow_nonneg hC.le _)
    _ ≤ _ := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hscale) (pow_nonneg hC.le _)

private theorem slice_subset (K : Type*) [Field K] [NumberField K] {m X Q j : ℕ} {σ : ℝ} :
    (levelIdeals K m σ X Q).filter (fun I => Nat.log 2 I.absNorm = j) ⊆ coprimeWindow K (2^j) Q := by
  classical
  intro I hI
  obtain ⟨hlevel,hj⟩ := mem_filter.mp hI
  obtain ⟨h0,hc,_⟩ := (mem_levelIdeals K).mp hlevel
  have hp : I.absNorm ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hlo := Nat.pow_log_le_self 2 hp
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) I.absNorm
  rw [hj] at hlo
  rw [hj, pow_succ'] at hhi
  exact mem_filter.mpr ⟨(mem_normWindow K).mpr ⟨h0,hlo,hhi.le⟩, hc⟩

theorem weighted_level_saving {K : Type*} [Field K] [NumberField K] {m n θ : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hm2 : 2 ≤ m)
    (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 1 ≤ X → 0 < Q →
      ∀ (b : Ideal (𝓞 K) → Fin m → ℤ) (a : Ideal (𝓞 K) → Fin m → ZMod Q),
      (∑ I ∈ levelIdeals K m σ X Q, idealWeight B I *
        |((congruenceBox Q (rootInteger hn E) I (b I) (a I) X).card : ℝ) -
          (X : ℝ)^m / ((Q : ℝ)^m * ((coefficientLattice hn hm E I).toAddSubgroup.index : ℝ))|)
      ≤ C * (X : ℝ)^((m : ℝ) - σ/(8*m)) := by
  classical
  let κ := σ / (8 * (m : ℝ))
  let β := σ / (8 * (m : ℝ)^2)
  let P := (m : ℝ) - σ / (2 * (m : ℝ))
  have hm0 : 0 < m := by omega
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨Cg,hCg,hgeo⟩ := coefficient_box_average hn hm E hm2 β hβ
  obtain ⟨Cw,hCw,hweight⟩ := divisor_weight_subpower K hm0 B κ hκ
  obtain ⟨Cl,hCl,hlayers⟩ := dyadic_layers_absorbed m κ hκ
  let C₀ := Cw*Cg*2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨Cl*C₀, mul_pos hCl hC₀, ?_⟩
  intro X Q hX hQ b a
  let S := levelIdeals K m σ X Q
  let Y := ⌊(X : ℝ)^((m : ℝ)-σ)⌋₊
  let J := Nat.log 2 Y
  let bin := fun j : ℕ => S.filter (fun I => Nat.log 2 I.absNorm = j)
  let err := fun I : Ideal (𝓞 K) =>
    |((congruenceBox Q (rootInteger hn E) I (b I) (a I) X).card : ℝ) -
      (X : ℝ)^m / ((Q : ℝ)^m * ((modMap hn hm E I).ker.index : ℝ))|
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hcut : (1 : ℝ) ≤ (X : ℝ)^((m : ℝ)-σ) := Real.one_le_rpow hx (sub_nonneg.mpr hσm.le)
  have hY : 1 ≤ Y := (Nat.le_floor_iff (zero_le_one.trans hcut)).mpr (by simpa only [Nat.cast_one] using hcut)
  have hYreal : (Y : ℝ) ≤ (X : ℝ)^((m : ℝ)-σ) := Nat.floor_le (zero_le_one.trans hcut)
  have hXlarge : (X : ℝ)^((m : ℝ)-σ) ≤ (X : ℝ)^m := by
    exact (Real.rpow_le_rpow_of_exponent_le hx (sub_le_self _ hσ.le)).trans_eq (Real.rpow_natCast ..)
  have hmap (I : Ideal (𝓞 K)) (hI : I ∈ S) : Nat.log 2 I.absNorm ∈ range (J+1) := by
    have hnorm := ((mem_levelIdeals K).mp hI).2.2
    have hle : I.absNorm ≤ Y := (Nat.le_floor_iff (zero_le_one.trans hcut)).mpr hnorm
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hle))
  have hrow (j : ℕ) (hj : j ∈ range (J+1)) :
      ∑ I ∈ bin j, idealWeight B I * err I ≤ C₀ * (X : ℝ)^P := by
    let d := (2 : ℕ)^j
    have hd : 0 < d := by dsimp [d]; positivity
    have hpow : (d : ℝ) ≤ (X : ℝ)^((m : ℝ)-σ) := by
      have hdY : d ≤ Y := Nat.pow_le_of_le_log (by omega : Y ≠ 0) (Nat.le_of_lt_succ (mem_range.mp hj))
      exact (Nat.cast_le.mpr hdY).trans hYreal
    have hw (I : Ideal (𝓞 K)) (hI : I ∈ bin j) : idealWeight B I ≤ Cw*(X : ℝ)^κ := by
      obtain ⟨hi,_,hbound⟩ := (mem_levelIdeals K).mp (mem_filter.mp hI).1
      exact hweight X hX I hi (hbound.trans hXlarge)
    have hs : bin j ⊆ coprimeWindow K d Q := slice_subset K
    have he : ∑ I ∈ bin j, err I ≤ Cg * ((d : ℝ)+(X : ℝ)^(m-1)*(d : ℝ)^(1/(m : ℝ)+β)) :=
      (sum_le_sum_of_subset_of_nonneg hs (fun I _ _ => abs_nonneg _)).trans (hgeo d X Q hd hQ b a)
    have hnum := dyadic_power_budget hm2 hσ hσm hx (by exact_mod_cast hd : (1 : ℝ) ≤ d) hpow
    calc
      _ ≤ ∑ I ∈ bin j, (Cw * (X : ℝ)^κ) * err I :=
        sum_le_sum fun I hI => mul_le_mul_of_nonneg_right (hw I hI) (abs_nonneg _)
      _ = (Cw * (X : ℝ)^κ) * ∑ I ∈ bin j, err I := (Finset.mul_sum ..).symm
      _ ≤ (Cw * (X : ℝ)^κ) * (Cg * ((d : ℝ)+(X : ℝ)^(m-1)*(d : ℝ)^(1/(m : ℝ)+β))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = (Cw*Cg) * ((X : ℝ)^κ * ((d : ℝ)+(X : ℝ)^(m-1)*(d : ℝ)^(1/(m : ℝ)+β))) := by ring
      _ ≤ (Cw*Cg) * (2*(X : ℝ)^P) := mul_le_mul_of_nonneg_left hnum (mul_nonneg hCw.le hCg.le)
      _ = _ := by dsimp [C₀]; ring
  have hL := hlayers X Y hX hY (hYreal.trans hXlarge)
  have hP : κ + P ≤ (m : ℝ)-κ := by
    have he : σ / (2*(m : ℝ)) = 4*κ := by dsimp [κ]; ring
    dsimp [P]
    linarith
  change ∑ I ∈ S, idealWeight B I * err I ≤ Cl*C₀*(X : ℝ)^((m : ℝ)-κ)
  calc
    _ = ∑ j ∈ range (J+1), ∑ I ∈ bin j, idealWeight B I * err I :=
      (sum_fiberwise_of_maps_to hmap (fun I => idealWeight B I * err I)).symm
    _ ≤ ∑ _j ∈ range (J+1), C₀*(X : ℝ)^P := sum_le_sum hrow
    _ = ((J+1 : ℕ) : ℝ)*(C₀*(X : ℝ)^P) := by simp
    _ ≤ (Cl*(X : ℝ)^κ)*(C₀*(X : ℝ)^P) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = Cl*C₀*(X : ℝ)^(κ+P) := by rw [Real.rpow_add hx0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hP) (by positivity)

end MaynardTypeILevel

namespace MaynardEdgeDivisibility

open Finset NumberField IncompleteNormTypeI MaynardMaximal MaynardFullLocalIdeals
open MaynardCoefficientMinima MaynardCoefficientTypeI MaynardTypeILevel
open MaynardFrozenLocal MaynardSquarefree
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n m θ : ℕ}

noncomputable def pairs (γ : 𝓞 K) (b : Fin m → ℤ) (X : ℕ) (S : Finset (Ideal (𝓞 K))) :
    Finset ((Fin m → ℤ) × Ideal (𝓞 K)) :=
  ((coeffBox b X) ×ˢ S).filter (fun u => evalCoeffs m γ u.1 ∈ u.2)

omit [NumberField K] in
theorem mem_pairs (γ : 𝓞 K) (b : Fin m → ℤ) (X : ℕ) (S : Finset (Ideal (𝓞 K)))
    (z : Fin m → ℤ) (I : Ideal (𝓞 K)) :
    (z,I) ∈ pairs γ b X S ↔ z ∈ coeffBox b X ∧ I ∈ S ∧ evalCoeffs m γ z ∈ I := by
  rw [pairs, mem_filter, mem_product, and_assoc]

theorem mem_pairs_dvd (γ : 𝓞 K) (b : Fin m → ℤ) (X : ℕ) (S : Finset (Ideal (𝓞 K)))
    (z : Fin m → ℤ) (I : Ideal (𝓞 K)) :
    (z,I) ∈ pairs γ b X S ↔ z ∈ coeffBox b X ∧ I ∈ S ∧ I ∣ Ideal.span {evalCoeffs m γ z} := by
  rw [mem_pairs, Ideal.dvd_span_singleton]

noncomputable def value (γ : 𝓞 K) (u : (Fin m → ℤ) × Ideal (𝓞 K)) : ℕ :=
  (Algebra.norm ℤ (evalCoeffs m γ u.1)).natAbs

theorem value_eq_absNorm (γ : 𝓞 K) (u : (Fin m → ℤ) × Ideal (𝓞 K)) :
    value γ u = Ideal.absNorm (Ideal.span {evalCoeffs m γ u.1} : Ideal (𝓞 K)) :=
  (Ideal.absNorm_span_singleton _).symm

noncomputable def mass (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (S : Finset (Ideal (𝓞 K))) : ℝ :=
  ∑ I ∈ S, 1 / ((coefficientLattice hn hm E I).toAddSubgroup.index : ℝ)

theorem mass_nonneg (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (S : Finset (Ideal (𝓞 K))) : 0 ≤ mass hn hm E S :=
  sum_nonneg (fun _ _ => by positivity)

theorem norm_evalCoeffs_eq_form (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (z : Fin m → ℤ) :
    Algebra.norm ℤ (evalCoeffs m (rootInteger hn E) z) = form n (θ:ℤ) z := by
  rw [←MaynardIdealTypeI.coeffMap_eq_evalCoeffs hn hm E, coeffMap_eq_embedVector,
    MaynardAverageAlgebra.embedVector, integer_norm, Module.Basis.equivFun_symm_apply]
  have he : (∑ i : Fin n, padHom m n z i • MaynardPureNorm.basis hn (θ:ℤ) i) =
      MaynardPureNorm.element n (θ:ℤ) (pad z) := by
    simp only [MaynardPureNorm.element, MaynardPureNorm.basis_apply]
    rfl
  rw [he, ←MaynardPureNorm.det_eq_norm hn (θ:ℤ) (pad z)]
  rfl

theorem value_eq_form (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (u : (Fin m → ℤ) × Ideal (𝓞 K)) :
    value (rootInteger hn E) u = (form n (θ:ℤ) u.1).natAbs := by
  rw [value,norm_evalCoeffs_eq_form hn hm E]

theorem dvd_value_iff (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (d : ℕ) [NeZero d] (u : (Fin m → ℤ) × Ideal (𝓞 K)) :
    d ∣ value (rootInteger hn E) u ↔ coeffResidues m d u.1 ∈ zeroResidues n m θ d := by
  have he : ((form n (θ:ℤ) u.1 : ℤ) : ZMod d) = form n (θ:ZMod d) (coeffResidues m d u.1) := by
    change (Int.castRingHom (ZMod d)) (form n (θ:ℤ) u.1) = _
    rw [mapped_form, map_natCast]
    rfl
  rw [value_eq_form hn hm E, ←Int.natCast_dvd, ←ZMod.intCast_zmod_eq_zero_iff_dvd,
    he, zeroResidues, mem_filter, and_iff_right (mem_univ _)]

private theorem fiber_card (γ : 𝓞 K) (b : Fin m → ℤ) (X : ℕ) (S : Finset (Ideal (𝓞 K)))
    (d : ℕ) (a : Fin m → ZMod d) (I : Ideal (𝓞 K)) (hI : I ∈ S) :
    ((pairs γ b X S).filter (fun u => (coeffResidues m d u.1,u.2) = (a,I))).card =
      (congruenceBox d γ I b a X).card := by
  classical
  apply card_bij (fun u _ => u.1)
  · rintro ⟨z,J⟩ hz
    rw [mem_filter, mem_pairs, Prod.mk.injEq] at hz
    obtain ⟨⟨hbox,_,hmem⟩,hr,rfl⟩ := hz
    exact mem_filter.mpr ⟨hbox,hr,hmem⟩
  · intro u hu v hv he
    have h := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    have hs := congrArg Prod.snd h
    exact Prod.ext he hs
  · intro z hz
    obtain ⟨hbox,hres,hmem⟩ := mem_filter.mp hz
    exact ⟨(z,I),mem_filter.mpr ⟨(mem_pairs ..).mpr ⟨hbox,hI,hmem⟩,Prod.ext hres rfl⟩,rfl⟩

theorem divisible_pairs_card (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin m → ℤ) (X : ℕ) (S : Finset (Ideal (𝓞 K))) (d : ℕ) [NeZero d] :
    ((pairs (rootInteger hn E) b X S).filter (fun u => d ∣ value (rootInteger hn E) u)).card =
      ∑ a ∈ zeroResidues n m θ d, ∑ I ∈ S, (congruenceBox d (rootInteger hn E) I b a X).card := by
  classical
  let A := pairs (rootInteger hn E) b X S
  let g := fun u : (Fin m → ℤ) × Ideal (𝓞 K) => (coeffResidues m d u.1,u.2)
  have he : A.filter (fun u => d ∣ value (rootInteger hn E) u) =
      A.filter (fun u => g u ∈ (zeroResidues n m θ d ×ˢ S)) := by
    apply filter_congr
    rintro ⟨z,I⟩ hu
    have hi := ((mem_pairs ..).mp hu).2.1
    rw [dvd_value_iff hn hm E, mem_product, and_iff_left hi]
  rw [he, ←sum_card_fiberwise_eq_card_filter, sum_product]
  exact sum_congr rfl fun a _ => sum_congr rfl fun I hi => fiber_card _ b X S d a I hi

private theorem main_sum (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (X : ℕ) (S : Finset (Ideal (𝓞 K))) (d : ℕ) [NeZero d] :
    (∑ _a ∈ zeroResidues n m θ d, ∑ I ∈ S,
      (X:ℝ)^m / ((d:ℝ)^m * ((coefficientLattice hn hm E I).toAddSubgroup.index:ℝ))) =
        density n m θ d * (X:ℝ)^m * mass hn hm E S := by
  rw [sum_const,nsmul_eq_mul,zeroResidues_card,density,mass,mul_sum,mul_sum]
  apply sum_congr rfl
  intro I _
  ring

theorem level_error (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ X d : ℕ, 1 ≤ X → 0 < d →
      ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))), S ⊆ levelIdeals K m σ X d →
        |(((pairs (rootInteger hn E) b X S).filter (fun u => d ∣ value (rootInteger hn E) u)).card:ℝ) -
          density n m θ d * (X:ℝ)^m * mass hn hm E S| ≤
            (d:ℝ)^m * C * (X:ℝ)^((m:ℝ) - σ/(8*m)) := by
  classical
  obtain ⟨C,hC,hlevel⟩ := weighted_level_saving hn hm E hm2 σ hσ hσm 0
  refine ⟨C,hC,fun X d hX hd b S hS => ?_⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  let R := zeroResidues n m θ d
  let P := (m:ℝ) - σ/(8*m)
  let err (a : Fin m → ZMod d) (I : Ideal (𝓞 K)) :=
    ((congruenceBox d (rootInteger hn E) I b a X).card:ℝ) -
      (X:ℝ)^m / ((d:ℝ)^m * ((coefficientLattice hn hm E I).toAddSubgroup.index:ℝ))
  have hrow (a : Fin m → ZMod d) : |∑ I ∈ S, err a I| ≤ C*(X:ℝ)^P := by
    have he := hlevel X d hX hd (fun _ => b) (fun _ => a)
    simp only [idealWeight, pow_zero, one_mul] at he
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => abs_nonneg _)).trans he
  have hcard : (R.card:ℝ) ≤ (d:ℝ)^m := by
    have h := card_le_univ R
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin] at h
    exact_mod_cast h
  rw [divisible_pairs_card hn hm E b X S d, ←main_sum hn hm E X S d]
  simp only [Nat.cast_sum, ←sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ R, |∑ I ∈ S, err a I| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ R, C*(X:ℝ)^P := sum_le_sum fun a _ => hrow a
    _ = (R.card:ℝ) * (C*(X:ℝ)^P) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc ((d:ℝ)^m)]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

end MaynardEdgeDivisibility

namespace MaynardWeightedResidues

open Finset NumberField IncompleteNormTypeI MaynardMaximal MaynardFullLocalIdeals
open MaynardCoefficientMinima MaynardCoefficientTypeI MaynardTypeILevel
open MaynardFrozenLocal MaynardSquarefree MaynardEdgeDivisibility
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n m θ : ℕ}

noncomputable def individualCount (γ : 𝓞 K) (b : Fin m → ℤ) (X : ℕ)
    (I : Ideal (𝓞 K)) (d : ℕ) : ℕ :=
  ((pairs γ b X {I}).filter (fun u => d ∣ value γ u)).card

omit [NumberField K] in
theorem individualCount_eq (γ : 𝓞 K) (b : Fin m → ℤ) (X : ℕ)
    (I : Ideal (𝓞 K)) (d : ℕ) :
    individualCount γ b X I d = ((coeffBox b X).filter (fun z =>
      evalCoeffs m γ z ∈ I ∧ d ∣ (Algebra.norm ℤ (evalCoeffs m γ z)).natAbs)).card := by
  classical
  apply card_bij (fun u _ => u.1)
  · rintro ⟨z,J⟩ hz
    rw [mem_filter,mem_pairs,mem_singleton] at hz
    obtain ⟨⟨hbox,rfl,hm⟩,hdiv⟩ := hz
    exact mem_filter.mpr ⟨hbox,hm,hdiv⟩
  · rintro ⟨x,J⟩ hx ⟨y,L⟩ hy he
    have hj := (mem_pairs γ b X {I} x J).mp (mem_filter.mp hx).1
    have hl := (mem_pairs γ b X {I} y L).mp (mem_filter.mp hy).1
    exact Prod.ext he ((mem_singleton.mp hj.2.1).trans (mem_singleton.mp hl.2.1).symm)
  · intro z hz
    obtain ⟨hbox,hm,hdiv⟩ := mem_filter.mp hz
    exact ⟨(z,I),mem_filter.mpr ⟨(mem_pairs ..).mpr ⟨hbox,mem_singleton_self I,hm⟩,hdiv⟩,rfl⟩

noncomputable def remainder (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin m → ℤ) (X : ℕ) (I : Ideal (𝓞 K)) (d : ℕ) : ℝ :=
  (individualCount (rootInteger hn E) b X I d : ℝ) -
    density n m θ d * ((X:ℝ)^m / ((coefficientLattice hn hm E I).toAddSubgroup.index:ℝ))

theorem remainder_sum (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin m → ℤ) (X : ℕ) (I : Ideal (𝓞 K)) (d : ℕ) [NeZero d] :
    remainder hn hm E b X I d =
      ∑ a ∈ zeroResidues n m θ d,
        (((congruenceBox d (rootInteger hn E) I b a X).card:ℝ) -
          (X:ℝ)^m / ((d:ℝ)^m * ((coefficientLattice hn hm E I).toAddSubgroup.index:ℝ))) := by
  rw [remainder,individualCount,divisible_pairs_card hn hm E,sum_sub_distrib]
  simp only [sum_singleton,Nat.cast_sum,sum_const,nsmul_eq_mul,zeroResidues_card,density]
  ring

theorem weighted_level_error (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X d : ℕ, 1 ≤ X → 0 < d →
      ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))), S ⊆ levelIdeals K m σ X d →
        (∑ I ∈ S, idealWeight B I * |remainder hn hm E b X I d|) ≤
          (d:ℝ)^m * C * (X:ℝ)^((m:ℝ) - σ/(8*m)) := by
  classical
  obtain ⟨C,hC,hlevel⟩ := weighted_level_saving hn hm E hm2 σ hσ hσm B
  refine ⟨C,hC,fun X d hX hd b S hS => ?_⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  let R := zeroResidues n m θ d
  let P := (m:ℝ) - σ/(8*m)
  let err (a : Fin m → ZMod d) (I : Ideal (𝓞 K)) :=
    ((congruenceBox d (rootInteger hn E) I b a X).card:ℝ) -
      (X:ℝ)^m / ((d:ℝ)^m * ((coefficientLattice hn hm E I).toAddSubgroup.index:ℝ))
  have hw (I : Ideal (𝓞 K)) : 0 ≤ idealWeight B I := by unfold idealWeight; positivity
  have hrow (a : Fin m → ZMod d) :
      ∑ I ∈ S, idealWeight B I * |err a I| ≤ C * (X:ℝ)^P := by
    have he := hlevel X d hX hd (fun _ => b) (fun _ => a)
    exact (sum_le_sum_of_subset_of_nonneg hS
      (fun I _ _ => mul_nonneg (hw I) (abs_nonneg _))).trans he
  have hcard : (R.card:ℝ) ≤ (d:ℝ)^m := by
    have h := card_le_univ R
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ I ∈ S, ∑ a ∈ R, idealWeight B I * |err a I| := by
      apply sum_le_sum
      intro I _
      rw [remainder_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (hw I)
    _ = ∑ a ∈ R, ∑ I ∈ S, idealWeight B I * |err a I| := sum_comm
    _ ≤ ∑ _a ∈ R, C * (X:ℝ)^P := sum_le_sum fun a _ => hrow a
    _ = (R.card:ℝ) * (C * (X:ℝ)^P) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc ((d:ℝ)^m)]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem weighted_moduli_error (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, ρ ≤ σ/(16*(m:ℝ)*(m+1)) →
      ∀ X : ℕ, 1 ≤ X → ∀ (b : Fin m → ℤ) (S : ℕ → Finset (Ideal (𝓞 K))),
      (∀ d ∈ Icc 1 ⌊(X:ℝ)^ρ⌋₊, S d ⊆ levelIdeals K m σ X d) →
        (∑ d ∈ Icc 1 ⌊(X:ℝ)^ρ⌋₊, ∑ I ∈ S d, idealWeight B I * |remainder hn hm E b X I d|) ≤
          C * (X:ℝ)^((m:ℝ) - σ/(16*m)) := by
  obtain ⟨C,hC,hlevel⟩ := weighted_level_error hn hm E hm2 σ hσ hσm B
  refine ⟨C,hC,fun ρ hρ X hX b S hS => ?_⟩
  let T := ⌊(X:ℝ)^ρ⌋₊
  let P := (m:ℝ) - σ/(8*m)
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hT : (T:ℝ) ≤ (X:ℝ)^ρ := Nat.floor_le (by positivity)
  have hbudget : ρ*((m+1:ℕ):ℝ) + P ≤ (m:ℝ) - σ/(16*m) := by
    have hρ' : ρ*((m:ℝ)+1) ≤ σ/(16*m) := by
      rw [div_mul_eq_div_div] at hρ
      exact (le_div_iff₀ (by positivity : (0:ℝ) < m+1)).mp hρ
    have hs : σ/(8*(m:ℝ)) = 2*(σ/(16*m)) := by ring
    unfold P
    push_cast
    linarith only [hρ',hs]
  calc
    _ ≤ ∑ _d ∈ Icc 1 T, (T:ℝ)^m * C * (X:ℝ)^P := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd1,hdT⟩ := mem_Icc.mp hd
      apply (hlevel X d hX hd1 b (S d) (hS d hd)).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdT) _) hC.le) (by positivity)
    _ = C * ((T:ℝ)^(m+1) * (X:ℝ)^P) := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,pow_succ]
      ring
    _ ≤ C * ((((X:ℝ)^ρ)^(m+1)) * (X:ℝ)^P) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hT _) (by positivity)) hC.le
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hbudget) hC.le

theorem level_of_primorial {σ : ℝ} {X d T : ℕ} (hd : d ∈ Icc 1 T) :
    levelIdeals K m σ X (primorial T) ⊆ levelIdeals K m σ X d := by
  intro I hI
  obtain ⟨h0,hcp,hN⟩ := (mem_levelIdeals K).mp hI
  apply (mem_levelIdeals K).mpr
  refine ⟨h0,?_,hN⟩
  by_contra hbad
  obtain ⟨p,hp,hpd,hpI⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hpT := (Nat.le_of_dvd (mem_Icc.mp hd).1 hpd).trans (mem_Icc.mp hd).2
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hp.dvd_primorial_iff.mpr hpT,hpI⟩) hcp

theorem weighted_primorial_error (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, ρ ≤ σ/(16*(m:ℝ)*(m+1)) →
      ∀ X : ℕ, 1 ≤ X → ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
      S ⊆ levelIdeals K m σ X (primorial ⌊(X:ℝ)^ρ⌋₊) →
        (∑ d ∈ Icc 1 ⌊(X:ℝ)^ρ⌋₊, ∑ I ∈ S, idealWeight B I * |remainder hn hm E b X I d|) ≤
          C * (X:ℝ)^((m:ℝ) - σ/(16*m)) := by
  obtain ⟨C,hC,h⟩ := weighted_moduli_error hn hm E hm2 σ hσ hσm B
  exact ⟨C,hC,fun ρ hρ X hX b S hS => h ρ hρ X hX b (fun _ => S)
    (fun _ hd => hS.trans (level_of_primorial hd))⟩

noncomputable def sieveWeight (w : ℕ → ℝ) (T v : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 T, if d ∣ v then w d else 0

omit [NumberField K] in
theorem sieveWeight_sum (γ : 𝓞 K) (b : Fin m → ℤ) (X : ℕ)
    (I : Ideal (𝓞 K)) (w : ℕ → ℝ) (T : ℕ) :
    (∑ z ∈ (coeffBox b X).filter (fun z => evalCoeffs m γ z ∈ I),
      sieveWeight w T (Algebra.norm ℤ (evalCoeffs m γ z)).natAbs) =
    ∑ d ∈ Icc 1 T, w d * (individualCount γ b X I d:ℝ) := by
  unfold sieveWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, individualCount_eq, mul_comm]

theorem weighted_sieve_error_of_support (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, ρ ≤ σ/(16*(m:ℝ)*(m+1)) →
      ∀ X : ℕ, 1 ≤ X → ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
      ∀ w : Ideal (𝓞 K) → ℕ → ℝ, (∀ I ∈ S, ∀ d ∈ Icc 1 ⌊(X:ℝ)^ρ⌋₊, |w I d| ≤ 1) →
      (∀ I ∈ S, ∀ d ∈ Icc 1 ⌊(X:ℝ)^ρ⌋₊, w I d ≠ 0 → I ∈ levelIdeals K m σ X d) →
        let γ := rootInteger hn E
        let T := ⌊(X:ℝ)^ρ⌋₊
        (∑ I ∈ S, idealWeight B I *
          |(∑ z ∈ (coeffBox b X).filter (fun z => evalCoeffs m γ z ∈ I),
            sieveWeight (w I) T (Algebra.norm ℤ (evalCoeffs m γ z)).natAbs) -
          (∑ d ∈ Icc 1 T, w I d * density n m θ d) *
            ((X:ℝ)^m / ((coefficientLattice hn hm E I).toAddSubgroup.index:ℝ))|) ≤
          C * (X:ℝ)^((m:ℝ) - σ/(16*m)) := by
  obtain ⟨C,hC,h⟩ := weighted_moduli_error hn hm E hm2 σ hσ hσm B
  refine ⟨C,hC,fun ρ hρ X hX b S w hw hS => ?_⟩
  dsimp only
  let U (d : ℕ) := S.filter fun I => w I d ≠ 0
  have hU (d : ℕ) (hd : d ∈ Icc 1 ⌊(X:ℝ)^ρ⌋₊) : U d ⊆ levelIdeals K m σ X d :=
    fun I hI => hS I (mem_filter.mp hI).1 d hd (mem_filter.mp hI).2
  have hsum := h ρ hρ X hX b U hU
  simp only [U,sum_filter] at hsum
  rw [sum_comm] at hsum
  apply le_trans _ hsum
  apply sum_le_sum
  intro I hI
  rw [sieveWeight_sum,Finset.sum_mul,←sum_sub_distrib]
  have hp : 0 ≤ idealWeight B I := by unfold idealWeight; positivity
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hp).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  rw [mul_assoc,←mul_sub,abs_mul]
  by_cases he : w I d = 0
  · simp [he]
  rw [ite_eq_left he]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hw I hI d hd)) hp

theorem weighted_sieve_error (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, ρ ≤ σ/(16*(m:ℝ)*(m+1)) →
      ∀ X : ℕ, 1 ≤ X → ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
      S ⊆ levelIdeals K m σ X (primorial ⌊(X:ℝ)^ρ⌋₊) →
      ∀ w : Ideal (𝓞 K) → ℕ → ℝ, (∀ I ∈ S, ∀ d ∈ Icc 1 ⌊(X:ℝ)^ρ⌋₊, |w I d| ≤ 1) →
        let γ := rootInteger hn E
        let T := ⌊(X:ℝ)^ρ⌋₊
        (∑ I ∈ S, idealWeight B I *
          |(∑ z ∈ (coeffBox b X).filter (fun z => evalCoeffs m γ z ∈ I),
            sieveWeight (w I) T (Algebra.norm ℤ (evalCoeffs m γ z)).natAbs) -
          (∑ d ∈ Icc 1 T, w I d * density n m θ d) *
            ((X:ℝ)^m / ((coefficientLattice hn hm E I).toAddSubgroup.index:ℝ))|) ≤
          C * (X:ℝ)^((m:ℝ) - σ/(16*m)) := by
  obtain ⟨C,hC,h⟩ := weighted_sieve_error_of_support hn hm E hm2 σ hσ hσm B
  exact ⟨C,hC,fun ρ hρ X hX b S hS w hw =>
    h ρ hρ X hX b S w hw (fun _ hI _ hd _ => level_of_primorial hd (hS hI))⟩

end MaynardWeightedResidues
