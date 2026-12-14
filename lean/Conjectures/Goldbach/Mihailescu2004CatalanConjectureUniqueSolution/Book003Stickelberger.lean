import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger

-- Catalan.Stickelberger.MinusSpanDefs
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def minusLinearMap : R p K →ₗ[ℤ] R p K :=
  LinearMap.mulRight ℤ (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1)

def minusGeneratorSpan : Submodule ℤ (R p K) :=
  Submodule.span ℤ (Set.range (fun k : Fin ((p - 1) / 2) => θminus p K (k.val + 1)))

lemma pθ_coeff (a : (ZMod p)ˣ) :
    (pθ p K).coeff ((σ p K a)⁻¹) = ((a : ZMod p).val : ℤ) := by
  classical
  have hinj (b c : (ZMod p)ˣ) : (σ p K b)⁻¹ = (σ p K c)⁻¹ ↔ b = c := by
    rw [inv_inj]
    exact (σ_bijective p K).injective.eq_iff
  simp [pθ, Finsupp.single_apply, hinj]

lemma ΘS_one : ΘS p K 1 = 0 := by
  classical
  unfold ΘS
  apply Finset.sum_eq_zero
  intro a _
  simp only [Nat.mul_one, Nat.div_eq_of_lt (ZMod.val_lt (a : ZMod p)),
    Nat.cast_zero, MonoidAlgebra.single_zero]

end Catalan
end
end


-- Catalan.Stickelberger.MinusReflection
section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma minus_theta_reflection (k : ℕ) (hk : 1 ≤ k) (hkp : k < p) :
    minusLinearMap p K (ΘS p K k + ΘS p K (p - k)) =
      minusLinearMap p K (pθ p K) := by
  classical
  let instMinusReflectionNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcoeff (T : R p K) (a : (ZMod p)ˣ) :
      (T * (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1)).coeff
          ((σ p K a)⁻¹) =
        T.coeff ((σ p K a)⁻¹) - T.coeff ((σ p K (-a))⁻¹) := by
    have hi : (σ p K a)⁻¹ * (ι p K)⁻¹ = (σ p K (-a))⁻¹ := by
      rw [ι, ← mul_inv_rev, ← σ_mul, neg_one_mul]
    rw [mul_sub, MonoidAlgebra.coeff_sub,
      Finsupp.sub_apply,
      MonoidAlgebra.coeff_mul_single_apply,
      MonoidAlgebra.coeff_mul_single_apply]
    simp only [inv_one, mul_one]
    rw [hi]
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  obtain ⟨a, ha⟩ := (σ_bijective p K).surjective g⁻¹
  have hag : (σ p K a)⁻¹ = g := by rw [ha, inv_inv]
  rw [← hag]
  simp only [minusLinearMap, LinearMap.mulRight_apply, map_add]
  rw [MonoidAlgebra.coeff_add]
  simp only [Finsupp.add_apply]
  have ha0 : 0 < (a : ZMod p).val :=
    (ZMod.val_pos).2 (Units.ne_zero a)
  have hap : (a : ZMod p).val < p := ZMod.val_lt _
  have hna0 : 0 < ((-a : (ZMod p)ˣ) : ZMod p).val :=
    (ZMod.val_pos).2 (Units.ne_zero (-a : (ZMod p)ˣ))
  have hnap : ((-a : (ZMod p)ˣ) : ZMod p).val < p :=
    ZMod.val_lt _
  have hsum_a :
      (((a : ZMod p).val * k / p : ℕ) : ℤ) +
          (((a : ZMod p).val * (p - k) / p : ℕ) : ℤ) =
        ((a : ZMod p).val : ℤ) - 1 := by
    have h := MinusGenerators.complementary_floor_sum p k
      (a : ZMod p).val (Fact.out : p.Prime) hk hkp ha0 hap
    have h' : (a : ZMod p).val * k / p + (a : ZMod p).val * (p - k) / p =
        (a : ZMod p).val - 1 := by simpa only [Nat.mul_comm] using h
    change (((a : ZMod p).val * k / p + (a : ZMod p).val * (p - k) / p : ℕ) : ℤ) =
      ((a : ZMod p).val : ℤ) - ((1 : ℕ) : ℤ)
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) h'
    simpa only [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ (a : ZMod p).val)] using hcast
  have hsum_na :
      ((((-a : (ZMod p)ˣ) : ZMod p).val * k / p : ℕ) : ℤ) +
          ((((-a : (ZMod p)ˣ) : ZMod p).val * (p - k) / p : ℕ) : ℤ) =
        (((-a : (ZMod p)ˣ) : ZMod p).val : ℤ) - 1 := by
    have h := MinusGenerators.complementary_floor_sum p k
      ((-a : (ZMod p)ˣ) : ZMod p).val (Fact.out : p.Prime) hk hkp hna0 hnap
    have h' : ((-a : (ZMod p)ˣ) : ZMod p).val * k / p +
          ((-a : (ZMod p)ˣ) : ZMod p).val * (p - k) / p =
        ((-a : (ZMod p)ˣ) : ZMod p).val - 1 := by
      simpa only [Nat.mul_comm] using h
    change (((((-a : (ZMod p)ˣ) : ZMod p).val * k / p +
        ((-a : (ZMod p)ˣ) : ZMod p).val * (p - k) / p : ℕ)) : ℤ) =
      (((-a : (ZMod p)ˣ) : ZMod p).val : ℤ) - ((1 : ℕ) : ℤ)
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) h'
    simpa only [Nat.cast_add,
      Nat.cast_sub (by omega : 1 ≤ ((-a : (ZMod p)ˣ) : ZMod p).val)] using hcast
  rw [hcoeff, hcoeff, hcoeff]
  rw [ΘS_coeff, ΘS_coeff, ΘS_coeff, ΘS_coeff, pθ_coeff, pθ_coeff]
  omega

end Catalan
end
end


-- Catalan.Stickelberger.MinusSpanCore
section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma theta_minus_spans_of_reflection (hp2 : p ≠ 2)
    (hreflect : ∀ k : ℕ, 1 ≤ k → k < p →
      minusLinearMap p K (ΘS p K k + ΘS p K (p - k)) =
        minusLinearMap p K (pθ p K)) :
    (stickSpan p K).map (minusLinearMap p K) = minusGeneratorSpan p K := by
  let n : ℕ := (p - 1) / 2
  let f := minusLinearMap p K
  let M := minusGeneratorSpan p K
  let D : ℕ → R p K := fun j => f (ΘS p K j)
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt
    (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2))
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp2
  have hnpos : 1 ≤ n := by dsimp only [n]; omega
  have hpEq : p = 2 * n + 1 := by dsimp only [n]; omega
  have hD0 : D 0 = 0 := by simp only [D, ΘS_zero, map_zero]
  have hD1 : D 1 = 0 := by simp only [D, ΘS_one, map_zero]
  have hrec (j : ℕ) : D (j + 1) = D j + θminus p K j := by
    change f (ΘS p K (j + 1)) = f (ΘS p K j) +
      f (ΘS p K (j + 1) - ΘS p K j)
    rw [map_sub]
    abel
  have hθ (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : θminus p K j ∈ M := by
    change θminus p K j ∈ Submodule.span ℤ
      (Set.range (fun i : Fin n => θminus p K (i.val + 1)))
    apply Submodule.subset_span
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    change θminus p K (j - 1 + 1) = θminus p K j
    rw [Nat.sub_add_cancel hj]
  have hsmall : ∀ j : ℕ, j ≤ n + 1 → D j ∈ M := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hD0]
      exact M.zero_mem
    | succ j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst j
        rw [hD1]
        exact M.zero_mem
      · rw [hrec]
        exact M.add_mem (ih (by omega)) (hθ j (by omega) (by omega))
  have hpθ : f (pθ p K) ∈ M := by
    have hcomp : p - n = n + 1 := by omega
    have he : D n + D (n + 1) = f (pθ p K) := by
      simpa only [D, hcomp, map_add] using hreflect n hnpos (by omega)
    rw [← he]
    exact M.add_mem (hsmall n (by omega)) (hsmall (n + 1) le_rfl)
  have hres (j : ℕ) (hjp : j < p) : D j ∈ M := by
    by_cases hj : j ≤ n + 1
    · exact hsmall j hj
    · have he : D j + D (p - j) = f (pθ p K) := by
        simpa only [D, map_add] using hreflect j (by omega) hjp
      have hsolve : D j = f (pθ p K) - D (p - j) := eq_sub_of_add_eq he
      rw [hsolve]
      exact M.sub_mem hpθ (hsmall (p - j) (by omega))
  have hall (j : ℕ) : D j ∈ M := by
    dsimp only [D]
    rw [ΘS_mod_decomposition, map_add, map_smul]
    exact M.add_mem (M.smul_mem ((j / p : ℕ) : ℤ) hpθ)
      (hres (j % p) (Nat.mod_lt j (Fact.out : p.Prime).pos))
  have hgen (j : ℕ) : ΘS p K j ∈ stickSpan p K :=
    Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    intro A hA
    change f A ∈ M
    rcases hA with ⟨j, rfl⟩ | hA
    · exact hall j
    · have he : A = pθ p K := Set.mem_singleton_iff.mp hA
      rw [he]
      exact hpθ
  · change Submodule.span ℤ (Set.range (fun i : Fin n => θminus p K (i.val + 1))) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.mem_map.mpr
    refine ⟨ΘS p K (i.val + 1 + 1) - ΘS p K (i.val + 1),
      (stickSpan p K).sub_mem (hgen _) (hgen _), ?_⟩
    rfl

end Catalan
end
end


-- Catalan.Stickelberger.MinusSpan
section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

theorem theta_minus_spans :
    (stickSpan p K).map (minusLinearMap p K) = minusGeneratorSpan p K := by
  by_cases hp2 : p ≠ 2
  · exact theta_minus_spans_of_reflection p K hp2 (minus_theta_reflection p K)
  · have hp : p = 2 := by omega
    subst p
    have hunit : (-1 : (ZMod 2)ˣ) = 1 := by
      apply Units.ext
      change (-1 : ZMod 2) = 1
      apply neg_eq_iff_add_eq_zero.mpr
      rw [one_add_one_eq_two]
      exact ZMod.natCast_self 2
    have hi : ι 2 K = 1 := by
      rw [ι, hunit]
      unfold σ
      exact map_one _
    have hmap : minusLinearMap 2 K = 0 := by
      ext T
      simp [minusLinearMap, hi]
    have hspan : minusGeneratorSpan 2 K = ⊥ := by
      unfold minusGeneratorSpan
      have hr : Set.range (fun k : Fin ((2 - 1) / 2) => θminus 2 K (k.val + 1)) = ∅ := by
        ext T
        constructor
        · rintro ⟨k, _⟩
          exact Fin.elim0 k
        · intro h
          exact False.elim h
      rw [hr, Submodule.span_empty]
    simp only [hmap, Submodule.map_zero, hspan]

end Catalan
end
end


-- Catalan.Stickelberger.CharacterDefs
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.MinusIndependence

abbrev ComplexRing (p : ℕ) (K : Type*) [Field K] [NumberField K] :=
  MonoidAlgebra ℂ (G p K)

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def coeffCast : R p K →+* ComplexRing p K :=
  MonoidAlgebra.mapRingHom (G p K) (Int.castRingHom ℂ)

def characterOnG (χ : DirichletCharacter ℂ p) : G p K →* ℂ := by
  have instCharacterNeZero : NeZero p := ⟨hp.out.ne_zero⟩
  exact (Units.coeHom ℂ).comp (χ.toUnitHom.comp
    ((invMonoidHom : (ZMod p)ˣ →* (ZMod p)ˣ).comp
      (IsCyclotomicExtension.Rat.galEquivZMod p K).toMonoidHom))

def characterEval (χ : DirichletCharacter ℂ p) : ComplexRing p K →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (G p K) (characterOnG p K χ)

def complexPTheta : ComplexRing p K := coeffCast p K (pθ p K)

def complexMinus : ComplexRing p K :=
  coeffCast p K (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1)

def minusRange : Submodule ℂ (ComplexRing p K) :=
  LinearMap.range (LinearMap.mulRight ℂ (complexMinus p K))

def halfUnit (i : Fin ((p - 1) / 2)) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime (i.val + 1) ((hp.out.coprime_iff_not_dvd.mpr (by
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := i.isLt; omega))).symm)

def halfVector (i : Fin ((p - 1) / 2)) : ComplexRing p K :=
  MonoidAlgebra.single (σ p K (halfUnit p i))⁻¹ 1 * complexMinus p K

def thetaVector (i : Fin ((p - 1) / 2)) : ComplexRing p K :=
  coeffCast p K (θminus p K (i.val + 1))

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma coeffCast_coeff (T : R p K) (g : G p K) :
    (coeffCast p K T).coeff g = (T.coeff g : ℂ) := rfl

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma coeffCast_single (g : G p K) (a : ℤ) :
    coeffCast p K (MonoidAlgebra.single g a) = MonoidAlgebra.single g (a : ℂ) := by
  exact MonoidAlgebra.mapRingHom_single _ _ _

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma coeffCast_injective : Function.Injective (coeffCast p K) := by
  intro A B h
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  have he := congrArg (fun T : ComplexRing p K => T.coeff g) h
  simp only [coeffCast_coeff] at he
  exact_mod_cast he

end Catalan.MinusIndependence
end
end


-- Catalan.Stickelberger.CharacterRecovery
section
open scoped BigOperators
namespace Catalan

lemma unit_character_recovery (p : ℕ) [Fact p.Prime]
    (c : (ZMod p)ˣ → ℂ) (b : (ZMod p)ˣ) :
    (∑ χ : DirichletCharacter ℂ p, χ ((b : ZMod p)⁻¹) *
      (∑ a : (ZMod p)ˣ, c a * χ (a : ZMod p))) =
      (Nat.totient p : ℂ) * c b := by
  classical
  calc
    _ = ∑ a : (ZMod p)ˣ, c a *
        (∑ χ : DirichletCharacter ℂ p, χ ((b : ZMod p)⁻¹) * χ (a : ZMod p)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = ∑ a : (ZMod p)ˣ, c a *
        (if (b : ZMod p) = (a : ZMod p) then (Nat.totient p : ℂ) else 0) := by
      simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit]
    _ = _ := by simp [Units.val_inj, mul_comm]

lemma unit_character_transform_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective
      (fun c : (ZMod p)ˣ → ℂ => fun χ : DirichletCharacter ℂ p =>
        ∑ a : (ZMod p)ˣ, c a * χ (a : ZMod p)) := by
  intro c d h
  funext b
  have he := congrArg (fun f : DirichletCharacter ℂ p → ℂ =>
    ∑ χ : DirichletCharacter ℂ p, χ ((b : ZMod p)⁻¹) * f χ) h
  change (∑ χ : DirichletCharacter ℂ p, χ ((b : ZMod p)⁻¹) *
      (∑ a : (ZMod p)ˣ, c a * χ (a : ZMod p))) =
    (∑ χ : DirichletCharacter ℂ p, χ ((b : ZMod p)⁻¹) *
      (∑ a : (ZMod p)ˣ, d a * χ (a : ZMod p))) at he
  rw [unit_character_recovery, unit_character_recovery] at he
  have hφ : (Nat.totient p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Fact.out : p.Prime).pos).ne'
  exact mul_left_cancel₀ hφ he

end Catalan
end


-- Catalan.Stickelberger.CharacterEvaluation
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.MinusIndependence
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma characterOnG_sigma_inv (χ : DirichletCharacter ℂ p) (a : (ZMod p)ˣ) :
    characterOnG p K χ ((σ p K a)⁻¹) = χ (a : ZMod p) := by
  let pNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  change χ ((((IsCyclotomicExtension.Rat.galEquivZMod p K)
    ((σ p K a)⁻¹))⁻¹ : (ZMod p)ˣ) : ZMod p) = χ (a : ZMod p)
  rw [map_inv]
  simp only [σ, MulEquiv.apply_symm_apply, inv_inv]

lemma characterEval_coeff (χ : DirichletCharacter ℂ p) (T : ComplexRing p K) :
    characterEval p K χ T =
      ∑ a : (ZMod p)ˣ, T.coeff ((σ p K a)⁻¹) * χ (a : ZMod p) := by
  classical
  let galFintype : Fintype (G p K) := Fintype.ofFinite _
  have hbij : Function.Bijective (fun a : (ZMod p)ˣ => (σ p K a)⁻¹) :=
    (Equiv.inv (G p K)).bijective.comp (σ_bijective p K)
  calc
    characterEval p K χ T = ∑ g : G p K, T.coeff g * characterOnG p K χ g := by
      rw [characterEval, MonoidAlgebra.lift_apply']
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rfl
    _ = ∑ a : (ZMod p)ˣ, T.coeff ((σ p K a)⁻¹) * characterOnG p K χ ((σ p K a)⁻¹) :=
      (hbij.sum_comp _).symm
    _ = _ := by simp only [characterOnG_sigma_inv]

lemma characterEval_PTheta (χ : DirichletCharacter ℂ p) :
    characterEval p K χ (complexPTheta p K) =
      ∑ a : ZMod p, (a.val : ℂ) * χ a := by
  classical
  simp only [characterEval_coeff, complexPTheta, coeffCast_coeff, pθ_coeff, Int.cast_natCast]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : ZMod p)]
  simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add]
  exact Fintype.sum_equiv (unitsEquivNeZero : (ZMod p)ˣ ≃ {a : ZMod p // a ≠ 0})
    _ _ (fun _ => rfl)

lemma characterEval_minus (χ : DirichletCharacter ℂ p) :
    characterEval p K χ (complexMinus p K) = 1 - χ (-1) := by
  let pNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hi : (σ p K (-1 : (ZMod p)ˣ))⁻¹ = ι p K := by
    change ((IsCyclotomicExtension.Rat.galEquivZMod p K).symm (-1))⁻¹ =
      (IsCyclotomicExtension.Rat.galEquivZMod p K).symm (-1)
    rw [← map_inv]
    simp
  have hv : characterOnG p K χ (ι p K) = χ (-1) := by
    rw [← hi]
    exact characterOnG_sigma_inv p K χ (-1)
  rw [complexMinus, map_sub, coeffCast_single, coeffCast_single, map_sub]
  simp only [Int.cast_one, characterEval, MonoidAlgebra.lift_single, one_smul, map_one, hv]

lemma characterEval_joint_injective :
    Function.Injective (fun T : ComplexRing p K => fun χ : DirichletCharacter ℂ p =>
      characterEval p K χ T) := by
  intro T U h
  have hc : (fun a : (ZMod p)ˣ => T.coeff ((σ p K a)⁻¹)) =
      (fun a : (ZMod p)ˣ => U.coeff ((σ p K a)⁻¹)) := by
    apply unit_character_transform_injective p
    funext χ
    dsimp only
    rw [← characterEval_coeff, ← characterEval_coeff]
    exact congrFun h χ
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  obtain ⟨a, ha⟩ := (σ_bijective p K).surjective g⁻¹
  have hg : g = (σ p K a)⁻¹ := by rw [ha]; simp
  rw [hg]
  exact congrFun hc a

lemma complexPTheta_mul_eq_zero (T : ComplexRing p K) (hT : T ∈ minusRange p K)
    (hzero : complexPTheta p K * T = 0) : T = 0 := by
  apply characterEval_joint_injective p K
  funext χ
  dsimp only
  rw [map_zero]
  rcases χ.even_or_odd with hEven | hOdd
  · obtain ⟨A, hA⟩ := hT
    change A * complexMinus p K = T at hA
    rw [← hA, map_mul, characterEval_minus, (show χ (-1) = 1 from hEven), sub_self, mul_zero]
  · have hχ : χ ≠ 1 := by
      intro hc
      have ho : χ (-1) = -1 := hOdd
      have hone : χ (-1) = 1 := by
        rw [hc]
        exact MulChar.one_apply (isUnit_one.neg)
      rw [hone] at ho
      norm_num at ho
    have hP : characterEval p K χ (complexPTheta p K) ≠ 0 := by
      rw [characterEval_PTheta]
      exact odd_character_weighted_sum_ne_zero p χ hχ hOdd
    have hm := congrArg (characterEval p K χ) hzero
    simp only [map_mul, map_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hP

end Catalan.MinusIndependence
end
end


-- Catalan.Stickelberger.CharacterHalfBasis
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.MinusIndependence
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

private lemma halfUnit_val (i : Fin ((p - 1) / 2)) :
    (halfUnit p i : ZMod p).val = i.val + 1 := by
  simp only [halfUnit, ZMod.coe_unitOfCoprime]
  apply ZMod.val_natCast_of_lt
  have := i.isLt
  omega

private lemma halfUnit_injective : Function.Injective (halfUnit p) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg (fun a : (ZMod p)ˣ => (a : ZMod p).val) h
  simpa only [halfUnit_val, Nat.add_left_inj] using hv

private lemma halfUnit_ne_neg (i j : Fin ((p - 1) / 2)) :
    halfUnit p i ≠ -halfUnit p j := by
  have instHalfNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro h
  have hv := congrArg (fun a : (ZMod p)ˣ => (a : ZMod p).val) h
  simp only [Units.val_neg, ZMod.neg_val, Units.ne_zero, if_false, halfUnit_val] at hv
  have hi := i.isLt
  have hj := j.isLt
  omega

lemma halfVector_coeff (i j : Fin ((p - 1) / 2)) :
    (halfVector p K i).coeff ((σ p K (halfUnit p j))⁻¹) = if i = j then 1 else 0 := by
  classical
  have hiota : (ι p K)⁻¹ = ι p K := by
    dsimp [ι, σ]
    rw [← map_inv]
    simp
  have hnegIndex : (σ p K (-halfUnit p i))⁻¹ =
      (σ p K (halfUnit p i))⁻¹ * ι p K := by
    rw [show -halfUnit p i = (-1) * halfUnit p i by simp, σ_mul, mul_inv_rev]
    exact congrArg ((σ p K (halfUnit p i))⁻¹ * ·) hiota
  have hneg : (σ p K (halfUnit p i))⁻¹ * ι p K ≠
      (σ p K (halfUnit p j))⁻¹ := by
    rw [← hnegIndex]
    intro h
    have hu := (σ_bijective p K).injective (inv_inj.mp h)
    exact halfUnit_ne_neg p j i hu.symm
  have heq : (σ p K (halfUnit p i))⁻¹ = (σ p K (halfUnit p j))⁻¹ ↔ i = j := by
    constructor
    · intro h
      exact halfUnit_injective p ((σ_bijective p K).injective (inv_inj.mp h))
    · rintro rfl
      rfl
  simp only [halfVector, complexMinus, map_sub, coeffCast_single, Int.cast_one,
    mul_sub, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, hneg, if_false, sub_zero, heq]

lemma halfVector_linearIndependent :
    LinearIndependent ℂ (halfVector p K) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he := congrArg (fun T : ComplexRing p K =>
    T.coeff ((σ p K (halfUnit p i))⁻¹)) hc
  simpa [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, halfVector_coeff,
    Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul] using he

lemma halfVector_mem_minusRange (i : Fin ((p - 1) / 2)) :
    halfVector p K i ∈ minusRange p K := by
  exact ⟨MonoidAlgebra.single (σ p K (halfUnit p i))⁻¹ 1, rfl⟩

end Catalan.MinusIndependence
end
end


-- Catalan.Stickelberger.CharacterSpanTransfer
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.MinusIndependence
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma coeffCast_mem_theta_span (T : R p K) (hT : T ∈ minusGeneratorSpan p K) :
    coeffCast p K T ∈ Submodule.span ℂ (Set.range (thetaVector p K)) := by
  change T ∈ Submodule.span ℤ
    (Set.range (fun i : Fin ((p - 1) / 2) => θminus p K (i.val + 1))) at hT
  refine Submodule.span_induction (p := fun T _ =>
    coeffCast p K T ∈ Submodule.span ℂ (Set.range (thetaVector p K)))
    ?_ ?_ ?_ ?_ hT
  · intro T hT
    obtain ⟨i, rfl⟩ := hT
    exact Submodule.subset_span (Set.mem_range_self i)
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro T U hT hU hT' hU'
    simpa only [map_add] using (Submodule.add_mem _ hT' hU')
  · intro n T hT hT'
    rw [map_zsmul]
    have hs := Submodule.smul_mem (Submodule.span ℂ (Set.range (thetaVector p K)))
      (n : ℂ) hT'
    simpa only [Int.cast_smul_eq_zsmul] using hs

lemma complexPTheta_mul_halfVector_mem_span (i : Fin ((p - 1) / 2)) :
    complexPTheta p K * halfVector p K i ∈
      Submodule.span ℂ (Set.range (thetaVector p K)) := by
  have hpθ : pθ p K ∈ stickSpan p K :=
    Submodule.subset_span (Or.inr rfl)
  have hsingle := stickSpan_mul_single p K (pθ p K) hpθ
    ((σ p K (halfUnit p i))⁻¹)
  have hminus : minusLinearMap p K
      (pθ p K * MonoidAlgebra.single ((σ p K (halfUnit p i))⁻¹) 1) ∈
      minusGeneratorSpan p K := by
    rw [← theta_minus_spans p K]
    exact Submodule.mem_map.mpr ⟨pθ p K *
      MonoidAlgebra.single ((σ p K (halfUnit p i))⁻¹) 1, hsingle, rfl⟩
  have hcast := coeffCast_mem_theta_span p K
    (minusLinearMap p K (pθ p K *
      MonoidAlgebra.single ((σ p K (halfUnit p i))⁻¹) 1)) hminus
  rw [show complexPTheta p K * halfVector p K i =
      coeffCast p K (minusLinearMap p K
        (pθ p K * MonoidAlgebra.single ((σ p K (halfUnit p i))⁻¹) 1)) by
    simp only [complexPTheta, halfVector, complexMinus, coeffCast_single,
      map_mul, minusLinearMap, LinearMap.mulRight_apply]
    norm_num
    rw [mul_assoc]]
  exact hcast

end Catalan.MinusIndependence
end
end


-- Catalan.Stickelberger.MinusIndependent
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.MinusIndependence
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma thetaVector_linearIndependent : LinearIndependent ℂ (thetaVector p K) := by
  let f : ComplexRing p K →ₗ[ℂ] ComplexRing p K :=
    LinearMap.mulLeft ℂ (complexPTheta p K)
  have hhalf : Submodule.span ℂ (Set.range (halfVector p K)) ≤ minusRange p K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact halfVector_mem_minusRange p K i
  have hf : Set.InjOn f (Submodule.span ℂ (Set.range (halfVector p K))) := by
    intro x hx y hy hxy
    apply sub_eq_zero.mp
    apply complexPTheta_mul_eq_zero p K (x - y)
      ((minusRange p K).sub_mem (hhalf hx) (hhalf hy))
    change complexPTheta p K * x = complexPTheta p K * y at hxy
    rw [mul_sub, hxy, sub_self]
  have hprod : LinearIndependent ℂ (fun i => complexPTheta p K * halfVector p K i) :=
    (halfVector_linearIndependent p K).map_injOn f hf
  have hle :
      Submodule.span ℂ (Set.range (fun i => complexPTheta p K * halfVector p K i)) ≤
        Submodule.span ℂ (Set.range (thetaVector p K)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact complexPTheta_mul_halfVector_mem_span p K i
  have instThetaSpanFinite :
      Module.Finite ℂ (Submodule.span ℂ (Set.range (thetaVector p K))) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range (thetaVector p K))
  apply linearIndependent_iff_card_le_finrank_span.mpr
  calc
    Fintype.card (Fin ((p - 1) / 2)) =
        Module.finrank ℂ (Submodule.span ℂ
          (Set.range (fun i => complexPTheta p K * halfVector p K i))) :=
      (finrank_span_eq_card hprod).symm
    _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (thetaVector p K))) :=
      Submodule.finrank_mono hle

end Catalan.MinusIndependence

namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

theorem θminus_linIndep : Function.Injective (fun c : Fin ((p - 1) / 2) → ℤ => ∑ k, c k • θminus p K (k + 1)) := by
  intro c d h
  have he := congrArg (MinusIndependence.coeffCast p K) h
  have heC :
      Fintype.linearCombination ℂ (MinusIndependence.thetaVector p K) (fun i => (c i : ℂ)) =
        Fintype.linearCombination ℂ (MinusIndependence.thetaVector p K) (fun i => (d i : ℂ)) := by
    simpa only [Fintype.linearCombination_apply, MinusIndependence.thetaVector,
      map_sum, map_zsmul, Int.cast_smul_eq_zsmul] using he
  have hcoeff := (MinusIndependence.thetaVector_linearIndependent p K).fintypeLinearCombination_injective heC
  funext i
  have hi := congrFun hcoeff i
  exact_mod_cast hi

end Catalan
end
end


-- Catalan.Stickelberger.MinusNorm
section
noncomputable section
open scoped BigOperators
open NumberField
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance instMinusNormFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma θminus_coeff_eq_neg_one_or_one (k : ℕ) (hk : 1 ≤ k)
    (hk' : k ≤ (p - 1) / 2) (a : (ZMod p)ˣ) :
    (θminus p K k).coeff ((σ p K a)⁻¹) = -1 ∨
      (θminus p K k).coeff ((σ p K a)⁻¹) = 1 := by
  have ha0 : 0 < (a : ZMod p).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have hap : (a : ZMod p).val < p := ZMod.val_lt _
  have hkp : k < p := by omega
  have hkp1 : k + 1 < p := by omega
  have hsN := MinusGenerators.complementary_floor_sum p (a : ZMod p).val (k + 1)
    hp.out ha0 hap (by omega) hkp1
  have hbN := MinusGenerators.complementary_floor_sum p (a : ZMod p).val k
    hp.out ha0 hap (by omega) hkp
  have hs := congrArg (fun n : ℕ => (n : ℤ)) hsN
  have hb := congrArg (fun n : ℕ => (n : ℤ)) hbN
  simp only [Nat.add_sub_cancel, Nat.cast_add] at hs
  simp only [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one] at hb
  have hneg : ((-a : (ZMod p)ˣ) : ZMod p).val = p - (a : ZMod p).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  simp only [θminus_coeff, hneg]
  rcases MinusGenerators.floor_step_zero_or_one p (a : ZMod p).val k hap with hd | hd
  · left; omega
  · right; omega

lemma θminus_size_eq (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ (p - 1) / 2) :
    size p K (θminus p K k) = (p : ℤ) - 1 := by
  classical
  rw [size_eq_sum]
  calc
    (∑ τ : G p K, |(θminus p K k).coeff τ|) =
        ∑ a : (ZMod p)ˣ, |(θminus p K k).coeff ((σ p K a)⁻¹)| := by
      exact (((Equiv.inv (G p K)).bijective.comp (σ_bijective p K)).sum_comp _).symm
    _ = ∑ _a : (ZMod p)ˣ, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro a _
      rcases θminus_coeff_eq_neg_one_or_one p K k hk hk' a with ha | ha <;>
        rw [ha] <;> norm_num
    _ = (p : ℤ) - 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ZMod.card_units, Nat.cast_sub hp.out.one_le, Nat.cast_one]

theorem θminus_size_le (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ (p - 1) / 2) : size p K (θminus p K k) ≤ p - 1 := by
  exact (θminus_size_eq p K k hk hk').le

end Catalan
end
end


-- Catalan.Counting.ThetaCombination
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def thetaCombination (c : Fin ((p - 1) / 2) → ℤ) : R p K :=
  ∑ i, c i • θminus p K (i.val + 1)

lemma thetaCombination_injective : Function.Injective (thetaCombination p K) :=
  θminus_linIndep p K

lemma thetaCombination_weight (c : Fin ((p - 1) / 2) → ℤ) :
    weight p K (thetaCombination p K c) = 0 := by
  simp only [thetaCombination, weight_sum, weight_zsmul, θminus_weight, mul_zero,
    Finset.sum_const_zero]

lemma thetaCombination_size (c : Fin ((p - 1) / 2) → ℤ) :
    size p K (thetaCombination p K c) ≤ ((p : ℤ) - 1) * ∑ i, |c i| := by
  calc
    size p K (thetaCombination p K c) ≤ ∑ i, size p K (c i • θminus p K (i.val + 1)) :=
      size_sum_le p K Finset.univ _
    _ = ∑ i, |c i| * ((p : ℤ) - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [size_zsmul, θminus_size_eq p K (i.val + 1) (by omega) (by have := i.isLt; omega)]
    _ = ((p : ℤ) - 1) * ∑ i, |c i| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end Catalan
end
end


-- Catalan.Stickelberger.MinusElement
section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma minus_element_ne_zero (hp2 : p ≠ 2) :
    (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1 : R p K) ≠ 0 := by
  have hs1 : σ p K 1 = 1 := by
    unfold σ
    exact map_one _
  have hiota_ne : ι p K ≠ 1 := by
    intro hi
    have hsig : σ p K (-1 : (ZMod p)ˣ) = σ p K 1 := by
      simpa only [ι, hi, hs1]
    have hunit : (-1 : (ZMod p)ˣ) = 1 := (σ_bijective p K).1 hsig
    have hzmod : (-1 : ZMod p) = 1 :=
      congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hunit
    have htwozero : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = (-1 : ZMod p) + 1 := by rw [hzmod]
        _ = 0 := by exact neg_add_cancel (1 : ZMod p)
    have hpdiv : p ∣ (2 : ℕ) := by
      have htwozero' : ((2 : ℤ) : ZMod p) = 0 := by simpa using htwozero
      exact Int.natCast_dvd_natCast.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp htwozero')
    rcases (Nat.dvd_prime Nat.prime_two).mp hpdiv with hpone | hptwo
    · exact (Fact.out : p.Prime).ne_one hpone
    · exact hp2 hptwo
  intro he
  have hc := congrArg (fun T : R p K => T.coeff (1 : G p K)) he
  simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_single] at hc
  change (fun₀ | (1 : G p K) => (1 : ℤ)) (1 : G p K) -
      (fun₀ | ι p K => (1 : ℤ)) (1 : G p K) = 0 at hc
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hiota_ne)] at hc
  norm_num at hc

lemma minus_element_size (hp2 : p ≠ 2) :
    size p K (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) = 2 := by
  let E : R p K := MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1
  have hne : E ≠ 0 := by
    dsimp [E]
    exact minus_element_ne_zero p K hp2
  have hweight : weight p K E = 0 := by
    dsimp [E]
    rw [weight_sub, weight_single, weight_single]
    norm_num
  have hle : size p K E ≤ 2 := by
    have hs := size_sub_le p K (MonoidAlgebra.single 1 1)
      (MonoidAlgebra.single (ι p K) 1)
    rw [size_single, size_single] at hs
    norm_num at hs ⊢
    exact hs
  have hge : 2 ≤ size p K E := by
    by_contra hlt
    have hlt' : (size p K E : ℝ) < 2 := by exact_mod_cast (show size p K E < 2 by omega)
    have hz := aug_size_lt_two p K E hweight hlt'
    exact hne hz
  have hEq : size p K E = 2 := by omega
  exact hEq

end Catalan
end
end


-- Catalan.Stickelberger.MinusSmall
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

private lemma minus_basis_coeff (a : (ZMod p)ˣ) :
    (MonoidAlgebra.single 1 (1 : ℤ) - MonoidAlgebra.single (ι p K) 1).coeff ((σ p K a)⁻¹) =
      (if (a : ZMod p).val = 1 then 1 else 0) -
      (if (a : ZMod p).val = p - 1 then 1 else 0) := by
  classical
  let pNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hσone : σ p K 1 = 1 := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_one
  have hσinv : (σ p K a)⁻¹ = σ p K a⁻¹ :=
    ((IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_inv a).symm
  have hvalOne : a = 1 ↔ (a : ZMod p).val = 1 := by
    constructor
    · rintro rfl
      exact ZMod.val_one'' (Fact.out : p.Prime).ne_one
    · intro h
      exact Units.ext ((ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h)
  have hmOne : (((-1 : (ZMod p)ˣ) : ZMod p)).val = p - 1 := by
    change (-1 : ZMod p).val = p - 1
    have hvalone : (1 : ZMod p).val = 1 := by
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt
    calc
      (-1 : ZMod p).val = p - (1 : ZMod p).val := by
        have h := ZMod.neg_val (1 : ZMod p)
        rw [if_neg (one_ne_zero : (1 : ZMod p) ≠ 0)] at h
        exact h
      _ = p - 1 := by rw [hvalone]
  have hvalNeg : a = -1 ↔ (a : ZMod p).val = p - 1 := by
    constructor
    · rintro rfl
      exact hmOne
    · intro h
      apply Units.ext
      exact ZMod.val_injective p (h.trans hmOne.symm)
  have hone : (1 : G p K) = (σ p K a)⁻¹ ↔ (a : ZMod p).val = 1 := by
    rw [hσinv, ← hσone, (σ_bijective p K).injective.eq_iff]
    simpa only [eq_comm, inv_eq_one] using hvalOne
  have hneg : ι p K = (σ p K a)⁻¹ ↔ (a : ZMod p).val = p - 1 := by
    rw [ι, hσinv, (σ_bijective p K).injective.eq_iff]
    have he : (-1 : (ZMod p)ˣ) = a⁻¹ ↔ a = -1 := by
      constructor
      · intro h
        have hh := congrArg Inv.inv h
        simpa using hh.symm
      · rintro rfl
        simp
    exact he.trans hvalNeg
  simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, hone, hneg]

lemma θminus_small_three (hp3 : p = 3) :
    θminus p K 1 = -(MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) := by
  subst p
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  obtain ⟨a, ha⟩ := (σ_bijective 3 K).surjective g⁻¹
  have hg : g = (σ 3 K a)⁻¹ := by rw [ha]; simp
  rw [hg]
  simp only [θminus_coeff, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, minus_basis_coeff]
  have hpos : 0 < (a : ZMod 3).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have hlt : (a : ZMod 3).val < 3 := ZMod.val_lt _
  have hneg : ((-a : (ZMod 3)ˣ) : ZMod 3).val = 3 - (a : ZMod 3).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  rw [hneg]
  interval_cases hval : (a : ZMod 3).val <;> norm_num

lemma θminus_small_five (hp5 : p = 5) :
    θminus p K 1 + θminus p K 2 =
      (-2 : ℤ) • (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) := by
  subst p
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  obtain ⟨a, ha⟩ := (σ_bijective 5 K).surjective g⁻¹
  have hg : g = (σ 5 K a)⁻¹ := by rw [ha]; simp
  rw [hg]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, θminus_coeff,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, minus_basis_coeff, smul_eq_mul]
  have hpos : 0 < (a : ZMod 5).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have hlt : (a : ZMod 5).val < 5 := ZMod.val_lt _
  have hneg : ((-a : (ZMod 5)ˣ) : ZMod 5).val = 5 - (a : ZMod 5).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  rw [hneg]
  interval_cases hval : (a : ZMod 5).val <;> norm_num

lemma θminus_small_seven (hp7 : p = 7) :
    θminus p K 2 + θminus p K 3 =
      (-2 : ℤ) • (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) := by
  subst p
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  obtain ⟨a, ha⟩ := (σ_bijective 7 K).surjective g⁻¹
  have hg : g = (σ 7 K a)⁻¹ := by rw [ha]; simp
  rw [hg]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, θminus_coeff,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, minus_basis_coeff, smul_eq_mul]
  have hpos : 0 < (a : ZMod 7).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have hlt : (a : ZMod 7).val < 7 := ZMod.val_lt _
  have hneg : ((-a : (ZMod 7)ˣ) : ZMod 7).val = 7 - (a : ZMod 7).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  rw [hneg]
  interval_cases hval : (a : ZMod 7).val <;> norm_num

end Catalan
end
end


-- Catalan.Wieferich.Action
section
noncomputable section
open NumberField
open scoped BigOperators
namespace Catalan.A1e
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma upow_base_div (a b : Kˣ) (T : R p K) :
    upow p K (a / b) T = upow p K a T / upow p K b T := by
  simp only [upow_fintype, map_div, div_zpow, Finset.prod_div_distrib]

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma actUnit_one (a : Kˣ) : actUnit p K 1 a = a := by
  apply Units.ext
  rfl

omit hp in
lemma upow_actUnit_commute (a : Kˣ) (T : R p K) (τ : G p K) :
    upow p K (actUnit p K τ a) T = actUnit p K τ (upow p K a T) := by
  classical
  have instGalComm : IsMulCommutative (G p K) :=
    IsCyclotomicExtension.isMulCommutative {p} ℚ K
  simp only [upow_fintype, map_prod, map_zpow]
  apply Finset.prod_congr rfl
  intro σ _
  rw [← actUnit_mul, ← actUnit_mul, mul_comm' σ τ]

lemma upow_minusPart_eq (a : Kˣ) (T : R p K) :
    upow p K a (minusPart p K T) =
      upow p K a T / actUnit p K (ι p K) (upow p K a T) := by
  rw [minusPart, sub_mul, sub_eq_add_neg, upow_add, upow_neg,
    upow_mul_single, upow_mul_single, actUnit_one, div_eq_mul_inv]

lemma upow_minusPart_base (a : Kˣ) (T : R p K) :
    upow p K a (minusPart p K T) = upow p K (a / actUnit p K (ι p K) a) T := by
  rw [upow_minusPart_eq, upow_base_div, upow_actUnit_commute]

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma upow_pow_eq_one (a : Kˣ) (T : R p K) (n : ℕ) (ha : a ^ n = 1) :
    upow p K a T ^ n = 1 := by
  rw [← upow_pow, ha, upow_base_one]

lemma iota_apply_zeta : ι p K (ζ p K) = (ζ p K)⁻¹ := by
  rw [ι, σ_apply_ζ]
  have hn : (((-1 : (ZMod p)ˣ) : ZMod p)).val = p - 1 := by
    change (-1 : ZMod p).val = p - 1
    have hvalone : (1 : ZMod p).val = 1 := by
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt
    calc
      (-1 : ZMod p).val = p - (1 : ZMod p).val := by
        have h := ZMod.neg_val (1 : ZMod p)
        rw [if_neg (one_ne_zero : (1 : ZMod p) ≠ 0)] at h
        exact h
      _ = p - 1 := by rw [hvalone]
  rw [hn]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, (ζ_spec p K).pow_eq_one]

lemma minus_root_quotient (d : Kˣ) (hd : (d : K) = 1 - ζ p K) :
    ((d / actUnit p K (ι p K) d : Kˣ) : K) = -ζ p K := by
  simp only [Units.val_div_eq_div_val]
  change (d : K) / ι p K (d : K) = _
  rw [hd, map_sub, map_one, iota_apply_zeta]
  have hz0 : ζ p K ≠ 0 := (ζ_spec p K).ne_zero hp.out.ne_zero
  have hden : 1 - (ζ p K)⁻¹ ≠ 0 := by
    intro h
    have hi : (ζ p K)⁻¹ = 1 := (sub_eq_zero.mp h).symm
    exact (ζ_spec p K).ne_one hp.out.one_lt (inv_eq_one.mp hi)
  apply (div_eq_iff hden).mpr
  field_simp
  ring

end Catalan.A1e
end
end


-- Catalan.Wieferich.Conjugation
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField
namespace Catalan.A1e
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma iota_on_embeddings (hp2 : p ≠ 2) (φ : K →+* ℂ) (a : K) :
    φ (ι p K a) = conj (φ a) := by
  have hpgt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
  have hiota : ι p K (ζ p K) = (ζ p K)⁻¹ := by
    rw [ι, σ_apply_ζ]
    have hn : (((-1 : (ZMod p)ˣ) : ZMod p)).val = p - 1 := by
      change (-1 : ZMod p).val = p - 1
      have hvalone : (1 : ZMod p).val = 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt
      calc
        (-1 : ZMod p).val = p - (1 : ZMod p).val := by
          have h := ZMod.neg_val (1 : ZMod p)
          rw [if_neg (one_ne_zero : (1 : ZMod p) ≠ 0)] at h
          exact h
        _ = p - 1 := by rw [hvalone]
    rw [hn]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p),
      (ζ_spec p K).pow_eq_one]
  let f : K →ₐ[ℚ] ℂ := φ.toRatAlgHom.comp (ι p K).toAlgHom
  let g : K →ₐ[ℚ] ℂ :=
    (Complex.conjAe.toRingEquiv.toRingHom.comp φ).toRatAlgHom
  have hfg : f = g := by
    apply (ζ_spec p K).powerBasis ℚ |>.algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    dsimp [f, g]
    rw [hiota]
    rw [map_inv₀]
    have hpow : (φ (ζ p K)) ^ p = 1 := by
      rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hpow
      (Fact.out : p.Prime).ne_zero)]
  have hfg_a := congrArg (fun h : K →ₐ[ℚ] ℂ => h a) hfg
  exact hfg_a

lemma torsion_order_bound (hp2 : p ≠ 2) (t : Kˣ)
    (ht : ∃ n : ℕ, 0 < n ∧ t ^ n = 1) : t ^ (2 * p) = 1 := by
  have hpgt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
  have ht' : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ht
  have htK : IsOfFinOrder (t : K) := Units.isOfFinOrder_val.mpr ht'
  have hord : orderOf (t : K) ≠ 0 := orderOf_ne_zero_iff.mpr htK
  have hdiv : orderOf (t : K) ∣ 2 * p := by
    exact (IsPrimitiveRoot.orderOf (t : K)).dvd_of_isCyclotomicExtension p hord
  apply Units.ext
  exact (orderOf_dvd_iff_pow_eq_one.mp hdiv)

end Catalan.A1e
end
end


-- Catalan.Cassels.LambdaIdeal
section
open NumberField
noncomputable section
namespace Catalan

lemma lambda_integral_coprime_of_prime_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (x : ℤ) (hpx : (p : ℤ) ∣ x - 1)
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] [Fact p.Prime] :
    ∃ l : 𝓞 K, (l : K) = ((x : K) - ζ p K) / (1 - ζ p K) ∧
      IsCoprime (p : 𝓞 K) l := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let η : 𝓞 K := (ζ_spec p K).toInteger
  let π : 𝓞 K := η - 1
  have hπ : Prime π := (ζ_spec p K).zeta_sub_one_prime'
  have hass : Associated (π ^ (p - 1)) (p : 𝓞 K) :=
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p (ζ_spec p K)
  have hπsq : π ^ 2 ∣ (p : 𝓞 K) :=
    (pow_dvd_pow π (by have := hp.two_le; omega)).trans hass.dvd
  have hpx' : (p : 𝓞 K) ∣ (x : 𝓞 K) - 1 := by
    simpa using (map_dvd (Int.castRingHom (𝓞 K)) hpx)
  obtain ⟨t, ht⟩ := hπsq.trans hpx'
  let l : 𝓞 K := 1 - π * t
  have hl : (1 - η) * l = (x : 𝓞 K) - η := by
    dsimp [l, π] at *
    linear_combination -ht
  refine ⟨l, ?_, ?_⟩
  · apply (eq_div_iff (sub_ne_zero.mpr ((ζ_spec p K).ne_one hp.one_lt).symm)).2
    have hc : (1 - ζ p K) * (l : K) = (x : K) - ζ p K := by
      have hc := congrArg (fun a : 𝓞 K => (a : K)) hl
      change (1 - ζ p K) * (l : K) = (x : K) - ζ p K at hc
      exact hc
    simpa [mul_comm] using hc
  · apply IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd p (ζ_spec p K)
    intro hd
    have h1 : π ∣ (1 : 𝓞 K) := by
      convert dvd_add hd (dvd_mul_right π t) using 1
      dsimp [l]
      ring
    exact hπ.not_isUnit (isUnit_of_dvd_one h1)

lemma ideal_pow_of_root_factor {A : Type*} [CommRing A] [IsDedekindDomain A] (p q : ℕ) (η x y l : A)
    (hη : IsPrimitiveRoot η p) (hp : 0 < p)
    (hl : (1 - η) * l = x - η) (hlp : IsCoprime (p : A) l)
    (hπη : 1 - η ∣ (p : A)) (h : x ^ p = y ^ q + 1) :
    ∃ a : Ideal A, Ideal.span {l} = a ^ q := by
  classical
  let B : A := ∑ i ∈ Finset.range p, x ^ i * η ^ (p - 1 - i)
  have hηunit : IsUnit η := hη.isUnit hp.ne'
  have hdiff : x - η ∣ B - (p : A) * η ^ (p - 1) := by
    rw [← geom_sum₂_self η p]
    dsimp [B]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow x η i) _
  have hldiff : l ∣ B - (p : A) * η ^ (p - 1) := by
    apply dvd_trans _ hdiff
    rw [← hl]
    exact dvd_mul_left l (1 - η)
  have hlpη : IsCoprime l ((p : A) * η ^ (p - 1)) :=
    (isCoprime_mul_unit_right_right (hηunit.pow _) _ _).mpr hlp.symm
  obtain ⟨d, hd⟩ := hldiff
  have hlB : IsCoprime l B := by
    have heq : B = (p : A) * η ^ (p - 1) + l * d := by linear_combination hd
    rw [heq]
    exact hlpη.add_mul_left_right d
  have hlπ : IsCoprime l (1 - η) := hlp.symm.of_isCoprime_of_dvd_right hπη
  have hprod : l * ((1 - η) * B) = y ^ q := by
    calc
      l * ((1 - η) * B) = B * (x - η) := by rw [← hl]; ring
      _ = x ^ p - η ^ p := geom_sum₂_mul x η p
      _ = y ^ q := by rw [hη.pow_eq_one, h]; ring
  have hc : IsCoprime (Ideal.span {l}) (Ideal.span {(1 - η) * B}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (hlπ.mul_right hlB)
  have hg : IsUnit (gcd (Ideal.span {l}) (Ideal.span {(1 - η) * B})) := by
    rw [Ideal.isCoprime_iff_gcd.mp hc]
    exact isUnit_one
  apply exists_eq_pow_of_mul_eq_pow hg (c := Ideal.span {y})
  simp only [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, hprod]

theorem lambda_ideal_pow (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] [Fact p.Prime] :
    ∃ (l : 𝓞 K) (𝔞 : Ideal (𝓞 K)),
      (l : K) = ((x : K) - ζ p K) / (1 - ζ p K) ∧ Ideal.span {l} = 𝔞 ^ q := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hxa, hrest⟩ :=
    cassels_factorization p q hp hq hp2 hq2 x y hx hy h
  have hpx : (p : ℤ) ∣ x - 1 := by
    rw [hxa]
    apply dvd_mul_of_dvd_left
    exact dvd_pow_self _ (by have := hq.two_le; omega)
  obtain ⟨l, hl, hlp⟩ := lambda_integral_coprime_of_prime_dvd p hp hp2 x hpx K
  let η : 𝓞 K := (ζ_spec p K).toInteger
  have hη : IsPrimitiveRoot η p := (ζ_spec p K).toInteger_isPrimitiveRoot
  have hrel : (1 - η) * l = (x : 𝓞 K) - η := by
    apply RingOfIntegers.coe_injective
    change (1 - ζ p K) * (l : K) = (x : K) - ζ p K
    rw [hl, mul_div_cancel₀ _ (sub_ne_zero.mpr ((ζ_spec p K).ne_one hp.one_lt).symm)]
  have hπη : 1 - η ∣ (p : 𝓞 K) := by
    simpa only [neg_sub] using ((ζ_spec p K).toInteger_sub_one_dvd_prime').neg_left
  have heq : (x : 𝓞 K) ^ p = (y : 𝓞 K) ^ q + 1 := by
    simpa using congrArg (Int.castRingHom (𝓞 K)) h
  obtain ⟨𝔞, h𝔞⟩ := ideal_pow_of_root_factor p q η (x : 𝓞 K) (y : 𝓞 K) l
    hη hp.pos hrel hlp hπη heq
  exact ⟨l, 𝔞, hl, h𝔞⟩

end Catalan
end
end


-- Catalan.IdealAction.Composition
section
open NumberField
open scoped nonZeroDivisors
noncomputable section
namespace Catalan
variable (K : Type*) [Field K] [NumberField K]

lemma integerAut_mul (s t : K ≃ₐ[ℚ] K) :
    (integerAut K (s * t)).toRingHom =
      (integerAut K s).toRingHom.comp (integerAut K t).toRingHom := by
  ext x
  rfl

lemma fractionalAut_mul (s t : K ≃ₐ[ℚ] K) :
    fractionalAut K (s * t) = (fractionalAut K s).comp (fractionalAut K t) := by
  unfold fractionalAut
  rw [FractionalIdeal.extendedHom'_comp]
  congr 1

lemma idealAct_comp (s t : K ≃ₐ[ℚ] K) (J : FracIdealUnit K) :
    idealAct K (s * t) J = idealAct K s (idealAct K t J) := by
  apply Units.ext
  change fractionalAut K (s * t) (J : FracIdeal K) =
    fractionalAut K s (fractionalAut K t (J : FracIdeal K))
  rw [fractionalAut_mul]
  rfl

variable (p : ℕ)
lemma ipow_mul_single_int (J : FracIdealUnit K) (s : G p K) (m : ℤ) (Θ : R p K) :
    ipow p K J (MonoidAlgebra.single s m * Θ) =
      (idealAct K s (ipow p K J Θ)) ^ m := by
  refine MonoidAlgebra.induction_linear Θ ?_ ?_ ?_
  · simp only [mul_zero, ipow_zero, map_one, one_zpow]
  · intro Θ Ψ hΘ hΨ
    rw [mul_add, ipow_add, hΘ, hΨ, ipow_add, map_mul, mul_zpow]
  · intro t n
    rw [MonoidAlgebra.single_mul_single, ipow_single, ipow_single, map_zpow,
      ← idealAct_comp, mul_comm m n, zpow_mul]

lemma ipow_mul_single (J : FracIdealUnit K) (s : G p K) (Θ : R p K) :
    ipow p K J (MonoidAlgebra.single s 1 * Θ) = idealAct K s (ipow p K J Θ) := by
  simpa only [zpow_one] using ipow_mul_single_int K p J s 1 Θ

lemma ipow_exponent_mul (J : FracIdealUnit K) (A Θ : R p K) :
    ipow p K J (A * Θ) = ipow p K (ipow p K J Θ) A := by
  refine MonoidAlgebra.induction_linear A ?_ ?_ ?_
  · simp only [zero_mul, ipow_zero]
  · intro A B hA hB
    rw [add_mul, ipow_add, hA, hB, ipow_add]
  · intro s m
    rw [ipow_mul_single_int, ipow_single]

lemma ipow_neg (J : FracIdealUnit K) (Θ : R p K) :
    ipow p K J (-Θ) = (ipow p K J Θ)⁻¹ :=
  (ipowAddHom p K J).map_neg Θ

lemma ipow_sub (J : FracIdealUnit K) (A Θ : R p K) :
    ipow p K J (A - Θ) = ipow p K J A / ipow p K J Θ := by
  rw [sub_eq_add_neg, ipow_add, ipow_neg, div_eq_mul_inv]

end Catalan
end
end


-- Catalan.FactorBridge
section
noncomputable section
namespace Catalan
open NumberField
open scoped BigOperators nonZeroDivisors Pointwise

theorem ipow_pθ_eq_prod (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (J : FracIdealUnit K) :
    ipow p K J (pθ p K)
      = ∏ a : (ZMod p)ˣ, (idealAct K (σ p K a)⁻¹ J) ^ (((a : ZMod p).val : ℕ) : ℤ) := by
  simpa only [pθ, ipow_single] using
    (ipow_sum p K (Finset.univ : Finset (ZMod p)ˣ) J
      (fun a => MonoidAlgebra.single (σ p K a)⁻¹
        (((a : ZMod p).val : ℕ) : ℤ)))

theorem idealUnit_eq_prod_pow {K : Type*} [Field K] [NumberField K]
    {iota : Type*} (s : Finset iota) (Q : iota → Ideal (𝓞 K)) (e : iota → ℕ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hIeq : I = ∏ i ∈ s, Q i ^ e i)
    (J : iota → FracIdealUnit K)
    (hJ : ∀ i ∈ s, ((J i : FracIdeal K)) = ((Q i : Ideal (𝓞 K)) : FracIdeal K)) :
    idealUnit K I hI = ∏ i ∈ s, (J i) ^ e i := by
  apply Units.ext
  rw [coe_idealUnit, Units.coe_prod]
  simp only [Units.val_pow_eq_pow_val]
  rw [hIeq]
  change (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) (∏ i ∈ s, Q i ^ e i) =
    ∏ i ∈ s, (J i : FracIdeal K) ^ e i
  rw [map_prod]
  simp only [map_pow]
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun A : FracIdeal K => A ^ e i) (hJ i hi).symm

theorem idealUnit_span_eq_principalIdeal {K : Type*} [Field K] [NumberField K]
    (γ : 𝓞 K) (u : Kˣ) (hu : (u : K) = algebraMap (𝓞 K) K γ)
    (hspan : Ideal.span {γ} ≠ ⊥) :
    idealUnit K (Ideal.span {γ}) hspan = principalIdeal K u := by
  apply Units.ext
  rw [coe_idealUnit, coe_toPrincipalIdeal,
    FractionalIdeal.coeIdeal_span_singleton, hu]

end Catalan
end
end


-- Catalan.Stickelberger.Away
section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField
noncomputable section
namespace Catalan

lemma fractionalIdealUnit_pow_injective (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (fun J : FracIdealUnit K => J ^ n) := by
  intro I J h
  apply Units.ext
  have hc (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      FractionalIdeal.count K v (I : FracIdeal K) =
        FractionalIdeal.count K v (J : FracIdeal K) := by
    have hh := congrArg (fun U : FracIdealUnit K =>
      FractionalIdeal.count K v (U : FracIdeal K)) h
    simp only [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow] at hh
    exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℤ) ≠ 0) hh
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  simp_rw [hc]

lemma principalIdeal_of_pow_eq (K : Type*) [Field K] [NumberField K]
    (J : FracIdealUnit K) (γ : Kˣ) (n : ℕ) (hn : n ≠ 0)
    (h : J ^ n = principalIdeal K (γ ^ n)) :
    J = principalIdeal K γ := by
  apply fractionalIdealUnit_pow_injective K n hn
  simpa only [map_pow] using h

lemma idealUnit_principal_of_isPrincipalIdealRing (K : Type*) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ γ : Kˣ, idealUnit K I hI = principalIdeal K γ := by
  obtain ⟨a, ha⟩ := (Submodule.IsPrincipal.principal (S := I))
  have hIa : I = Ideal.span {a} := ha
  have ha0 : (a : K) ≠ 0 := by
    have : a ≠ 0 := by
      intro h; apply hI; simp [hIa, h]
    exact_mod_cast this
  refine ⟨Units.mk0 (a : K) ha0, ?_⟩
  apply Units.ext
  rw [coe_idealUnit, hIa, coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]
  rfl

lemma isPrincipalIdealRing_cyclotomic_two (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {2} ℚ K] : IsPrincipalIdealRing (𝓞 K) := by
  have hdim : Module.finrank ℚ K = 1 := by
    simpa using IsCyclotomicExtension.Rat.finrank 2 K
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr hdim
  let eZ : ℤ ≃+* 𝓞 K := Rat.ringOfIntegersEquiv.symm.trans
    (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv)
  exact IsPrincipalIdealRing.of_surjective eZ eZ.surjective

lemma prime_generator_away_two (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {2} ℚ K]
    (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥) (k : ℕ) :
    ∃ γ : Kˣ, ipow 2 K (idealUnit K I hI0) (ΘS 2 K k) =
      principalIdeal K γ := by
  let := isPrincipalIdealRing_cyclotomic_two K
  obtain ⟨δ, hδ⟩ := idealUnit_principal_of_isPrincipalIdealRing K I hI0
  refine ⟨(ΘS 2 K k).coeff.prod (fun τ m => (elementAct K τ δ) ^ m), ?_⟩
  rw [hδ, ipow_principalIdeal]

lemma exists_descended_gauss_power
    (K E : Type*) [Field K] [Field E] [Algebra K E]
    [IsGalois K E] [FiniteDimensional K E]
    (g : E) (hg : g ≠ 0) (p : ℕ)
    (c : (E ≃ₐ[K] E) → E)
    (heigen : ∀ τ, τ g = c τ * g) (hc : ∀ τ, c τ ^ p = 1) :
    ∃ Γ : Kˣ, algebraMap K E (Γ : K) = g ^ p := by
  have hfixed (τ : E ≃ₐ[K] E) : τ (g ^ p) = g ^ p := by
    rw [map_pow, heigen τ, mul_pow, hc τ, one_mul]
  obtain ⟨Γ, hΓ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := K) (E := E) (g ^ p)).mpr hfixed
  have hΓ0 : Γ ≠ 0 := by
    intro h
    have : g ^ p = 0 := by rw [← hΓ, h, map_zero]
    exact (pow_ne_zero p hg) this
  exact ⟨Units.mk0 Γ hΓ0, hΓ⟩

lemma exists_descended_gauss_quotient
    (K E : Type*) [Field K] [Field E] [Algebra K E]
    [IsGalois K E] [FiniteDimensional K E]
    (g : E) (hg : g ≠ 0) (s : E ≃+* E) (σ : K ≃+* K)
    (k p : ℕ) (Γ : K)
    (hlift : ∀ x : K, s (algebraMap K E x) = algebraMap K E (σ x))
    (hpower : g ^ p = algebraMap K E Γ)
    (c : (E ≃ₐ[K] E) → E)
    (heigen : ∀ τ, τ g = c τ * g)
    (hc : ∀ τ, s (c τ) = c τ ^ k)
    (hcomm : ∀ τ : E ≃ₐ[K] E, Function.Commute τ s) :
    ∃ δ : Kˣ, algebraMap K E (δ : K) = g ^ k / s g ∧
      (δ : K) ^ p = Γ ^ k / σ Γ := by
  have hfixed (τ : E ≃ₐ[K] E) : τ (g ^ k / s g) = g ^ k / s g := by
    have hc0 : c τ ≠ 0 := by
      intro h
      have hzero : τ g = 0 := by rw [heigen τ, h, zero_mul]
      exact hg (τ.injective (hzero.trans τ.map_zero.symm))
    rw [map_div₀, map_pow, hcomm τ g, heigen τ, map_mul, hc τ, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hc0)
  obtain ⟨δ, hδ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := K) (E := E) (g ^ k / s g)).mpr hfixed
  have hδ0 : δ ≠ 0 := by
    intro h
    have : g ^ k / s g = 0 := by rw [← hδ, h, map_zero]
    exact (div_ne_zero (pow_ne_zero k hg) (by simpa using hg)) this
  refine ⟨Units.mk0 δ hδ0, hδ, ?_⟩
  apply (algebraMap K E).injective
  change algebraMap K E (δ ^ p) = _
  rw [map_pow, hδ, div_pow, ← map_pow, ← pow_mul, Nat.mul_comm k p,
    pow_mul, hpower, hlift, map_div₀, map_pow]

lemma ipow_principal_of_descended_power
    (p : ℕ) (K : Type*) [Field K] [NumberField K]
    (J : FracIdealUnit K) (Θ : R p K) (δ : Kˣ) (hp : p ≠ 0)
    (h : ipow p K J ((p : ℤ) • Θ) = principalIdeal K (δ ^ p)) :
    ipow p K J Θ = principalIdeal K δ := by
  apply principalIdeal_of_pow_eq K _ δ p hp
  simpa only [ipow_zsmul, zpow_natCast] using h

end Catalan
end
end


-- Catalan.Stickelberger.ThetaIdentity
section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField

noncomputable section
namespace Catalan

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K]
  [hcycl : IsCyclotomicExtension {p} ℚ K]

local instance instThetaIdentityFintypeG : Fintype (G p K) := Fintype.ofFinite _

theorem theta_identity (a : (ZMod p)ˣ) :
    ((a : ZMod p).val : ℤ) • pθ p K -
      MonoidAlgebra.single (σ p K a) 1 * pθ p K =
        (p : ℤ) • ΘS p K ((a : ZMod p).val) := by
  have hmul (b : (ZMod p)ˣ) :
      σ p K a * (σ p K (b * a))⁻¹ = (σ p K b)⁻¹ := by
    rw [σ_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hsum :
      MonoidAlgebra.single (σ p K a) 1 * pθ p K =
        ∑ b : (ZMod p)ˣ,
          MonoidAlgebra.single (σ p K b)⁻¹
            ((((b * a : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) := by
    unfold pθ
    rw [Finset.mul_sum]
    calc
      (∑ b : (ZMod p)ˣ,
          MonoidAlgebra.single (σ p K a) 1 *
            MonoidAlgebra.single (σ p K b)⁻¹
              ((((b : ZMod p).val : ℕ) : ℤ))) =
          ∑ b : (ZMod p)ˣ,
            MonoidAlgebra.single (σ p K a * (σ p K b)⁻¹)
              ((((b : ZMod p).val : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [MonoidAlgebra.single_mul_single]
        simp
      _ = ∑ b : (ZMod p)ˣ,
            MonoidAlgebra.single (σ p K b)⁻¹
              ((((b * a : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) := by
        rw [← Equiv.sum_comp (Equiv.mulRight a)]
        apply Finset.sum_congr rfl
        intro b hb
        change MonoidAlgebra.single (σ p K a * (σ p K (b * a))⁻¹)
            ((((b * a : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) = _
        rw [hmul]
  have hval (b : (ZMod p)ˣ) :
      (((b * a : (ZMod p)ˣ) : ZMod p).val) =
        ((b : ZMod p).val * (a : ZMod p).val) % p := by
    rw [Units.val_mul, ZMod.val_mul]
  have hdiv (b : (ZMod p)ˣ) :
      p * (((b : ZMod p).val * (a : ZMod p).val) / p) +
          (((b * a : (ZMod p)ˣ) : ZMod p).val) =
        (b : ZMod p).val * (a : ZMod p).val := by
    rw [hval]
    exact Nat.div_add_mod _ _
  rw [hsum]
  unfold pθ ΘS
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [MonoidAlgebra.smul_single]
  rw [← MonoidAlgebra.single_sub]
  congr 1
  change (a : ZMod p).val * (b : ZMod p).val -
      (((b * a : (ZMod p)ˣ) : ZMod p).val : ℤ) =
    (p : ℤ) * ((((b : ZMod p).val * (a : ZMod p).val) / p : ℕ) : ℤ)
  have hdivZ :
      (p : ℤ) * ((((b : ZMod p).val * (a : ZMod p).val) / p : ℕ) : ℤ) +
          (((b * a : (ZMod p)ˣ) : ZMod p).val : ℤ) =
        (((b : ZMod p).val * (a : ZMod p).val : ℕ) : ℤ) := by
    exact_mod_cast hdiv b
  norm_num only [Nat.cast_mul] at hdivZ
  nlinarith [hdivZ]

end Catalan
end
end


-- Catalan.Stickelberger.GammaAssembly
section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma theta_principal_of_gauss_quotient
    (J : FracIdealUnit K) (a : (ZMod p)ˣ) (Γ δ : Kˣ)
    (hΓ : ipow p K J (pθ p K) = principalIdeal K Γ)
    (hδ : δ ^ p = Γ ^ (a : ZMod p).val / elementAct K (σ p K a) Γ) :
    ipow p K J (ΘS p K (a : ZMod p).val) = principalIdeal K δ := by
  apply principalIdeal_of_pow_eq K _ δ p hp.out.ne_zero
  have hpower : (ipow p K J (ΘS p K (a : ZMod p).val)) ^ p =
      principalIdeal K (Γ ^ (a : ZMod p).val / elementAct K (σ p K a) Γ) := by
    rw [← zpow_natCast, ← ipow_zsmul, ← theta_identity, ipow_sub,
      ipow_zsmul, ipow_mul_single, hΓ, idealAct_principalIdeal]
    simp only [zpow_natCast, map_div, map_pow]
  rw [hδ]
  exact hpower

end Catalan
end
end


-- Catalan.Stickelberger.LocalGauss
section
noncomputable section
open scoped BigOperators
namespace Catalan.Stickelberger

lemma sum_inv_mul_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 0 < n) :
    (∑ x : F, x⁻¹ * x ^ n) = ∑ x : Fˣ, (x : F) ^ (n - 1) := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0]
  simp only [inv_zero, zero_mul, zero_add]
  apply Fintype.sum_equiv unitsEquivNeZero.symm
  intro x
  change x.val⁻¹ * x.val ^ n = x.val ^ (n - 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, pow_succ, ← mul_assoc, mul_comm x.val⁻¹,
    mul_assoc, inv_mul_cancel₀ x.property, mul_one]

theorem sum_inv_mul_trace (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] :
    (∑ x : F, x⁻¹ * algebraMap k F (Algebra.trace k F x)) = -1 := by
  classical
  simp_rw [FiniteField.algebraMap_trace_eq_sum_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hc : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
  simp_rw [hc, sum_inv_mul_pow _ (pow_pos Fintype.card_pos _),
    FiniteField.sum_pow_units]
  have hd : 0 < Module.finrank k F := Module.finrank_pos
  rw [← Nat.succ_pred_eq_of_pos hd, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_self, dvd_zero, ↓reduceIte]
  have hz : ∑ i ∈ Finset.range (Module.finrank k F - 1),
      (if Fintype.card F - 1 ∣ Fintype.card k ^ (i + 1) - 1 then (-1 : F) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    apply Nat.not_dvd_of_pos_of_lt
    · exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) Fintype.one_lt_card)
    · rw [Module.card_eq_pow_finrank (K := k) (V := F)]
      apply Nat.sub_lt_sub_right (Nat.one_le_pow _ _ Fintype.card_pos)
      apply Nat.pow_lt_pow_right Fintype.one_lt_card
      simp only [Finset.mem_range] at hi
      omega
  simp only [Nat.pred_eq_sub_one, hz, zero_add]

lemma pow_eq_one_add_of_sub_one_sq_zero {B : Type*} [CommRing B]
    (z : B) (hz : (z - 1) ^ 2 = 0) (n : ℕ) :
    z ^ n = 1 + n * (z - 1) := by
  have hmul : (z - 1) * z = z - 1 := by
    have h : (z - 1) * z - (z - 1) = 0 := by linear_combination hz
    exact sub_eq_zero.mp h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc
      (1 + (n : B) * (z - 1)) * z = z + n * ((z - 1) * z) := by ring
      _ = 1 + (n + 1) * (z - 1) := by rw [hmul]; ring

def integralTraceGaussSum {p : ℕ} [Fact p.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] [CommRing A]
    (χ : MulChar F A) {ζ : A} (hζ : ζ ^ p = 1) : A :=
  gaussSum χ ((AddChar.zmodChar p hζ).compAddMonoidHom
    (Algebra.trace (ZMod p) F).toAddMonoidHom)

theorem integralTraceGaussSum_first_order {p : ℕ} [Fact p.Prime]
    {F A B : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [CommRing A] [IsDomain A] [CommRing B]
    (χ : MulChar F A) (hχ : χ ≠ 1) {ζ : A} (hζ : ζ ^ p = 1)
    (red : A →+* B) (ι : F →+* B)
    (hred : ∀ x : F, red (χ x) = ι x⁻¹)
    (hsq : (red ζ - 1) ^ 2 = 0) :
    red (integralTraceGaussSum χ hζ) = -(red ζ - 1) := by
  classical
  have hval (x : F) :
      ((Algebra.trace (ZMod p) F x).val : B) =
        ι (algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x)) := by
    have h := ZMod.natCast_zmod_val (Algebra.trace (ZMod p) F x)
    calc
      _ = ι (algebraMap (ZMod p) F ((Algebra.trace (ZMod p) F x).val : ZMod p)) := by rw [map_natCast, map_natCast]
      _ = _ := by rw [h]
  change red (∑ x : F, χ x * ζ ^ (Algebra.trace (ZMod p) F x).val) = _
  simp only [map_sum, map_mul, map_pow,
    pow_eq_one_add_of_sub_one_sq_zero (red ζ) hsq, mul_add, mul_one,
    Finset.sum_add_distrib]
  rw [← map_sum, MulChar.sum_eq_zero_of_ne_one hχ, map_zero, zero_add]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hred, hval, ← map_mul]
  rw [← map_sum, sum_inv_mul_trace, map_neg, map_one, neg_one_mul]

theorem integralTraceGaussSum_add_uniformizer_mem_sq {p : ℕ} [Fact p.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [CommRing A] [IsDomain A]
    (χ : MulChar F A) (hχ : χ ≠ 1) {ζ : A} (hζ : ζ ^ p = 1)
    (I : Ideal A) (ι : F →+* A ⧸ I ^ 2)
    (hred : ∀ x : F, Ideal.Quotient.mk (I ^ 2) (χ x) = ι x⁻¹)
    (hmem : ζ - 1 ∈ I) :
    integralTraceGaussSum χ hζ + (ζ - 1) ∈ I ^ 2 := by
  have hsq : (Ideal.Quotient.mk (I ^ 2) ζ - 1) ^ 2 = 0 := by
    rw [← map_one (Ideal.Quotient.mk (I ^ 2)), ← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hmem 2)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_add, map_sub, map_one,
    integralTraceGaussSum_first_order χ hχ hζ (Ideal.Quotient.mk (I ^ 2)) ι hred hsq,
    neg_add_cancel]

theorem integralTraceGaussSum_emultiplicity_one {p : ℕ} [Fact p.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [CommRing A] [IsDedekindDomain A]
    (χ : MulChar F A) (hχ : χ ≠ 1) {ζ : A} (hζ : ζ ^ p = 1)
    (I : Ideal A) (ι : F →+* A ⧸ I ^ 2)
    (hred : ∀ x : F, Ideal.Quotient.mk (I ^ 2) (χ x) = ι x⁻¹)
    (hmem : ζ - 1 ∈ I) (hnot : ζ - 1 ∉ I ^ 2) :
    emultiplicity I (Ideal.span {integralTraceGaussSum χ hζ}) = 1 := by
  have hc := integralTraceGaussSum_add_uniformizer_mem_sq χ hχ hζ I ι hred hmem
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, emultiplicity_eq_coe]
  constructor
  · rw [pow_one, Ideal.dvd_span_singleton]
    have hc' : integralTraceGaussSum χ hζ + (ζ - 1) ∈ I :=
      Ideal.pow_le_self (by decide : 2 ≠ 0) hc
    simpa only [add_sub_cancel_right] using I.sub_mem hc' hmem
  · rw [show 1 + 1 = 2 by rfl, Ideal.dvd_span_singleton]
    intro hg
    exact hnot (by simpa only [add_sub_cancel_left] using (I ^ 2).sub_mem hc hg)

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.SquareZeroSection
section
noncomputable section
namespace Catalan.Stickelberger

theorem exists_squareZero_residue_section {F B : Type*}
    [Field F] [Fintype F] [CommRing B] (p : ℕ) [CharP F p] [CharP B p]
    (f : B →+* F) (hf : Function.Surjective f)
    (hker : ∀ z : B, f z = 0 → z ^ 2 = 0) :
    ∃ ι : F →+* B,
      (∀ b : B, ι (f b) = b ^ Fintype.card F) ∧ f.comp ι = RingHom.id F := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F p
  let : Fact p.Prime := ⟨hp⟩
  let Φ : B →+* B := iterateFrobenius B p n
  have hΦ (b : B) : Φ b = b ^ Fintype.card F := by
    change b ^ p ^ (n : ℕ) = _
    rw [← hcard]
  have hk : RingHom.ker f ≤ RingHom.ker Φ := by
    intro z hz
    apply RingHom.mem_ker.mpr
    rw [hΦ]
    exact pow_eq_zero_of_le Fintype.one_lt_card (hker z (RingHom.mem_ker.mp hz))
  let ι : F →+* B := f.liftOfSurjective hf ⟨Φ, hk⟩
  have hι (b : B) : ι (f b) = b ^ Fintype.card F := by
    change (f.liftOfSurjective hf) ⟨Φ, hk⟩ (f b) = _
    rw [RingHom.liftOfSurjective_comp_apply, hΦ]
  refine ⟨ι, hι, ?_⟩
  ext x
  obtain ⟨b, rfl⟩ := hf x
  change f (ι (f b)) = f b
  rw [hι, map_pow, FiniteField.pow_card]

lemma residue_section_eq_of_pow_card_eq {F B : Type*}
    [Field F] [Fintype F] [CommRing B]
    (f : B →+* F) (ι : F →+* B)
    (hι : ∀ b : B, ι (f b) = b ^ Fintype.card F)
    {z : B} (hz : z ^ Fintype.card F = z) : ι (f z) = z := by
  rw [hι, hz]

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.SectionBridge
section
noncomputable section
namespace Catalan.Stickelberger

theorem quotient_factor_sq_ker {A : Type*} [CommRing A] (I : Ideal A)
    (z : A ⧸ I ^ 2)
    (hz : Ideal.Quotient.factor (Ideal.pow_le_self two_ne_zero : I ^ 2 ≤ I) z = 0) :
    z ^ 2 = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.factor_mk] at hz
  have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha 2)

theorem exists_residue_section_sq
    {F A : Type*} [Field F] [Fintype F] [CommRing A] (I : Ideal A) (ell : ℕ)
    [CharP F ell] [CharP (A ⧸ I ^ 2) ell]
    (f : A ⧸ I ^ 2 →+* F) (hf : Function.Surjective f)
    (hker : ∀ z : A ⧸ I ^ 2, f z = 0 → z ^ 2 = 0)
    (χ : MulChar F A)
    (hpow : ∀ x : F, (χ x) ^ Fintype.card F = χ x)
    (hredI : ∀ x : F, f (Ideal.Quotient.mk (I ^ 2) (χ x)) = x⁻¹) :
    ∃ ι : F →+* A ⧸ I ^ 2, ∀ x : F, Ideal.Quotient.mk (I ^ 2) (χ x) = ι x⁻¹ := by
  obtain ⟨ι, hι, -⟩ := exists_squareZero_residue_section ell f hf hker
  refine ⟨ι, fun x => ?_⟩
  have hz : (Ideal.Quotient.mk (I ^ 2) (χ x)) ^ Fintype.card F
      = Ideal.Quotient.mk (I ^ 2) (χ x) := by
    rw [← map_pow, hpow x]
  have hfix := residue_section_eq_of_pow_card_eq f ι hι hz
  rw [hredI x] at hfix
  exact hfix.symm

end Catalan.Stickelberger
end
end


-- Catalan.Cyclotomic.Ramification
section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def zetaConjInt (τ : G p K) : 𝓞 K := ⟨τ (ζ p K), integral_conj_zeta p K τ⟩

def ramifiedPrime : Ideal (𝓞 K) := Ideal.span {1 - zetaConjInt p K 1}

lemma zetaConjInt_one : zetaConjInt p K 1 = (ζ_spec p K).toInteger := by
  apply RingOfIntegers.ext
  rfl

lemma ramifiedPrime_eq_span :
    ramifiedPrime p K = Ideal.span {(ζ_spec p K).toInteger - 1} := by
  rw [ramifiedPrime, zetaConjInt_one, ← neg_sub, Ideal.span_singleton_neg]

lemma ramifiedPrime_facts (_hp2 : p ≠ 2) :
    (ramifiedPrime p K).IsPrime ∧ ramifiedPrime p K ≠ ⊥ ∧
    ramifiedPrime p K ^ (p - 1) = Ideal.span {(p : 𝓞 K)} ∧
    Ideal.absNorm (ramifiedPrime p K) = p := by
  rw [ramifiedPrime_eq_span]
  refine ⟨IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' p (ζ_spec p K),
    Ideal.span_singleton_eq_bot.not.mpr (ζ_spec p K).zeta_sub_one_prime'.ne_zero, ?_, ?_⟩
  · rw [Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p (ζ_spec p K))
  · have hroot : IsPrimitiveRoot (ζ p K) (p ^ (0 + 1)) := by simpa using ζ_spec p K
    let : IsCyclotomicExtension {p ^ (0 + 1)} ℚ K := by simpa using
      (inferInstance : IsCyclotomicExtension {p} ℚ K)
    exact IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p 0 hroot

lemma difference_ideal (hp2 : p ≠ 2) (s t : G p K) (hst : s ≠ t) :
    Ideal.span {zetaConjInt p K s - zetaConjInt p K t} = ramifiedPrime p K := by
  classical
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have htroot : IsPrimitiveRoot (t (ζ p K)) p := (ζ_spec p K).map_of_injective t.injective
  have ht0 : t (ζ p K) ≠ 0 := htroot.ne_zero hp.out.ne_zero
  let ξ : K := s (ζ p K) / t (ζ p K)
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [div_pow, ← map_pow, ← map_pow, (ζ_spec p K).pow_eq_one,
      map_one, map_one, div_one]
  have hξne : ξ ≠ 1 := by
    intro he
    apply hst
    apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq {p} ℚ K
    intro n hn _
    have hn' : n = p := Set.mem_singleton_iff.mp hn
    subst n
    exact ⟨ζ p K, ζ_spec p K, (div_eq_one_iff_eq ht0).mp he⟩
  have hξroot : IsPrimitiveRoot ξ p :=
    isPrimitiveRoot_of_mem_nthRootsFinset hp.out
      ((Polynomial.mem_nthRootsFinset hp.out.pos 1).mpr hξpow) hξne
  have hunit : IsUnit (zetaConjInt p K t) := by
    have he : zetaConjInt p K t = htroot.toInteger := by apply RingOfIntegers.ext; rfl
    rw [he]
    exact htroot.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero
  have hdiff : zetaConjInt p K s - zetaConjInt p K t =
      zetaConjInt p K t * (hξroot.toInteger - 1) := by
    apply RingOfIntegers.ext
    change s (ζ p K) - t (ζ p K) = t (ζ p K) * (ξ - 1)
    dsimp [ξ]
    field_simp
  rw [hdiff, Ideal.span_singleton_mul_left_unit hunit, ramifiedPrime_eq_span]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p (ζ_spec p K) hξroot).symm

lemma eq10 (hp2 : p ≠ 2) (x : ℤ) (σ τ : G p K) (hst : σ ≠ τ) :
    ramifiedPrime p K ≤ Ideal.span
      {((x : 𝓞 K) - zetaConjInt p K σ), ((x : 𝓞 K) - zetaConjInt p K τ)} := by
  rw [← difference_ideal p K hp2 σ τ hst]
  apply Ideal.span_le.mpr
  intro a ha
  have ha' : a = zetaConjInt p K σ - zetaConjInt p K τ :=
    Set.mem_singleton_iff.mp ha
  subst a
  let J : Ideal (𝓞 K) := Ideal.span
    {((x : 𝓞 K) - zetaConjInt p K σ), ((x : 𝓞 K) - zetaConjInt p K τ)}
  have hσ : (x : 𝓞 K) - zetaConjInt p K σ ∈ J :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hτ : (x : 𝓞 K) - zetaConjInt p K τ ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hsub : ((x : 𝓞 K) - zetaConjInt p K τ) -
      ((x : 𝓞 K) - zetaConjInt p K σ) =
        zetaConjInt p K σ - zetaConjInt p K τ := by ring
  change zetaConjInt p K σ - zetaConjInt p K τ ∈ J
  rw [← hsub]
  exact J.sub_mem hτ hσ

end Catalan
end
end


-- Catalan.Stickelberger.GaussCharacters
section
noncomputable section
open scoped BigOperators
namespace Catalan

variable {F K E : Type*} [Field F] [Fintype F] [Field K] [Field E]

local instance gaussCharactersCharPrime : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩

def traceAddChar [Algebra (ZMod (ringChar F)) F] {ζ : E}
    (hζ : ζ ^ ringChar F = 1) : AddChar F E :=
  (AddChar.zmodChar (ringChar F) hζ).compAddMonoidHom
    (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

lemma traceAddChar_primitive [Algebra (ZMod (ringChar F)) F] {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    (traceAddChar (F := F) hζ.pow_eq_one).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  apply AddChar.ne_one_iff.mpr
  refine ⟨a, fun hf => ha ?_⟩
  exact (AddChar.zmodChar_primitive_of_primitive_root (ringChar F) hζ).zmod_char_eq_one_iff
    (ringChar F) (Algebra.trace (ZMod (ringChar F)) F a) |>.mp hf

lemma gaussSum_aut_eq_mul {χ : MulChar F E} {ψ : AddChar F E}
    (τ : E ≃+* E) (a : Fˣ)
    (hχ : ∀ x, τ (χ x) = χ x) (hψ : ∀ x, τ (ψ x) = ψ (a * x)) :
    τ (gaussSum χ ψ) = χ⁻¹ a * gaussSum χ ψ := by
  calc
    τ (gaussSum χ ψ) = gaussSum χ (ψ.mulShift a) := by
      simp only [gaussSum, map_sum, map_mul, hχ, hψ, AddChar.mulShift_apply]
    _ = _ := gaussSum_mulShift_eq χ ψ a

lemma traceAddChar_aut [Algebra (ZMod (ringChar F)) F] {ζ : E}
    (hζ : ζ ^ ringChar F = 1) (τ : E ≃+* E) (a : ZMod (ringChar F))
    (hτ : τ ζ = ζ ^ a.val) (x : F) :
    τ (traceAddChar (F := F) hζ x) =
      traceAddChar (F := F) hζ (algebraMap (ZMod (ringChar F)) F a * x) := by
  change τ (ζ ^ (Algebra.trace (ZMod (ringChar F)) F x).val) =
    ζ ^ (Algebra.trace (ZMod (ringChar F)) F
      (algebraMap (ZMod (ringChar F)) F a * x)).val
  rw [map_pow, hτ, ← Algebra.smul_def, map_smul, smul_eq_mul, ZMod.val_mul]
  rw [← pow_mul, pow_eq_pow_mod _ hζ]

lemma gaussSum_trace_ne_zero [Algebra (ZMod (ringChar F)) F] [CharZero E]
    {χ : MulChar F E} (hχ : χ ≠ 1) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    gaussSum χ (traceAddChar (F := F) hζ.pow_eq_one) ≠ 0 := by
  exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    hχ (traceAddChar_primitive hζ)

lemma exists_prime_root_aut_exponent {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) (τ : E ≃+* E) :
    ∃ a : (ZMod (ringChar F))ˣ, τ ζ = ζ ^ (a : ZMod (ringChar F)).val := by
  obtain ⟨n, hn, he⟩ := hζ.eq_pow_of_pow_eq_one
    (show (τ ζ) ^ ringChar F = 1 by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hn0 : (n : ZMod (ringChar F)) ≠ 0 := by
    intro hz
    have hn0 : n = 0 := by
      have := congrArg ZMod.val hz
      simpa only [ZMod.val_natCast_of_lt hn, ZMod.val_zero] using this
    have hzeta : τ ζ = 1 := by simpa [hn0] using he.symm
    exact hζ.ne_one (CharP.char_is_prime F _).one_lt
      (τ.injective (hzeta.trans τ.map_one.symm))
  refine ⟨Units.mk0 _ hn0, ?_⟩
  simpa only [Units.val_mk0, ZMod.val_natCast_of_lt hn] using he.symm

def traceGaussSum [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) {ζ : E} (hζ : ζ ^ ringChar F = 1) : E :=
  gaussSum (χ.ringHomComp (algebraMap K E)) (traceAddChar (F := F) hζ)

lemma traceGaussSum_ne_zero [Algebra K E] [Algebra (ZMod (ringChar F)) F] [CharZero E]
    {χ : MulChar F K} (hχ : χ ≠ 1) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    traceGaussSum χ hζ.pow_eq_one ≠ 0 := by
  apply gaussSum_trace_ne_zero _ hζ
  intro h
  apply hχ
  apply MulChar.injective_ringHomComp (algebraMap K E).injective
  simpa using h

lemma traceGaussSum_aut [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) {ζ : E} (hζ : ζ ^ ringChar F = 1)
    (τ : E ≃ₐ[K] E) (a : (ZMod (ringChar F))ˣ)
    (hτ : τ ζ = ζ ^ (a : ZMod (ringChar F)).val) :
    τ (traceGaussSum χ hζ) =
      algebraMap K E (χ⁻¹ (algebraMap (ZMod (ringChar F)) F a)) *
        traceGaussSum χ hζ := by
  have h := gaussSum_aut_eq_mul (χ := χ.ringHomComp (algebraMap K E))
    (ψ := traceAddChar (F := F) hζ) τ.toRingEquiv
    (Units.map (algebraMap (ZMod (ringChar F)) F).toMonoidHom a)
    (fun x => τ.commutes (χ x))
    (fun x => traceAddChar_aut hζ τ.toRingEquiv a hτ x)
  simpa [MulChar.ringHomComp_inv, traceGaussSum] using h

lemma traceGaussSum_aut_pow [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) (p : ℕ) (hχ : χ ^ p = 1) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) (τ : E ≃ₐ[K] E) :
    τ (traceGaussSum χ hζ.pow_eq_one ^ p) = traceGaussSum χ hζ.pow_eq_one ^ p := by
  obtain ⟨a, ha⟩ := exists_prime_root_aut_exponent (F := F) hζ τ.toRingEquiv
  rw [map_pow, traceGaussSum_aut χ hζ.pow_eq_one τ a ha, mul_pow,
    ← map_pow]
  have hv : χ⁻¹ (algebraMap (ZMod (ringChar F)) F a) ^ p = 1 := by
    let b : Fˣ := Units.map (algebraMap (ZMod (ringChar F)) F).toMonoidHom a
    change χ⁻¹ (b : F) ^ p = 1
    rw [← MulChar.pow_apply_coe, inv_pow, hχ, inv_one, MulChar.one_apply_coe]
  rw [hv, map_one, one_mul]

theorem exists_traceGaussSum_descended_power [Algebra K E]
    [Algebra (ZMod (ringChar F)) F] [CharZero E]
    [IsGalois K E] [FiniteDimensional K E]
    (p : ℕ) (hp : 1 < p) (hcard : p ∣ Fintype.card F - 1)
    {μ : K} (hμ : IsPrimitiveRoot μ p) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    ∃ χ : MulChar F K, orderOf χ = p ∧
      traceGaussSum χ hζ.pow_eq_one ≠ 0 ∧
      ∃ Γ : Kˣ, algebraMap K E (Γ : K) = traceGaussSum χ hζ.pow_eq_one ^ p := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf F hcard hμ
  have hχ1 : χ ≠ 1 := by
    intro h
    have : p = 1 := by simpa [h] using hχ.symm
    omega
  have hg := traceGaussSum_ne_zero hχ1 hζ
  refine ⟨χ, hχ, hg, ?_⟩
  obtain ⟨Γ, hΓ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := K) (E := E) (traceGaussSum χ hζ.pow_eq_one ^ p)).mpr
      (traceGaussSum_aut_pow χ p (hχ ▸ pow_orderOf_eq_one χ) hζ)
  have hΓ0 : Γ ≠ 0 := by
    intro h
    apply pow_ne_zero p hg
    rw [← hΓ, h, map_zero]
  exact ⟨Units.mk0 Γ hΓ0, hΓ⟩

lemma traceGaussSum_ne_zero_any [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    [CharZero E] (χ : MulChar F K) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    traceGaussSum χ hζ.pow_eq_one ≠ 0 := by
  by_cases hχ : χ = 1
  · have hp := traceAddChar_primitive (F := F) hζ
    have hψ : traceAddChar (F := F) hζ.pow_eq_one ≠ 1 := by
      simpa only [AddChar.mulShift_one] using hp one_ne_zero
    simpa only [traceGaussSum, hχ, MulChar.ringHomComp_one,
      gaussSum_one_left hψ, ne_eq, neg_eq_zero] using (one_ne_zero : (1 : E) ≠ 0)
  · exact traceGaussSum_ne_zero hχ hζ

lemma traceGaussSum_powChar_aut [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) {ζ : E} (hζ : ζ ^ ringChar F = 1)
    (τ : E ≃ₐ[K] E) (a : (ZMod (ringChar F))ˣ) (k : ℕ)
    (hτ : τ ζ = ζ ^ (a : ZMod (ringChar F)).val) :
    τ (traceGaussSum (χ ^ k) hζ) =
      (algebraMap K E (χ⁻¹ (algebraMap (ZMod (ringChar F)) F a))) ^ k *
        traceGaussSum (χ ^ k) hζ := by
  rw [traceGaussSum_aut (χ ^ k) hζ τ a hτ, ← inv_pow, ← map_pow]
  congr 2
  let b : Fˣ := Units.map (algebraMap (ZMod (ringChar F)) F).toMonoidHom a
  change (χ⁻¹ ^ k) (b : F) = χ⁻¹ (b : F) ^ k
  exact MulChar.pow_apply_coe _ _ _

theorem exists_traceGaussSum_descended_quotient [Algebra K E]
    [Algebra (ZMod (ringChar F)) F] [CharZero E]
    [IsGalois K E] [FiniteDimensional K E]
    (χ : MulChar F K) {ζ : E} (hζ : IsPrimitiveRoot ζ (ringChar F)) (k : ℕ) :
    ∃ δ : Kˣ, algebraMap K E (δ : K) =
      traceGaussSum χ hζ.pow_eq_one ^ k / traceGaussSum (χ ^ k) hζ.pow_eq_one := by
  have hfixed (τ : E ≃ₐ[K] E) :
      τ (traceGaussSum χ hζ.pow_eq_one ^ k / traceGaussSum (χ ^ k) hζ.pow_eq_one) =
      traceGaussSum χ hζ.pow_eq_one ^ k / traceGaussSum (χ ^ k) hζ.pow_eq_one := by
    obtain ⟨a, ha⟩ := exists_prime_root_aut_exponent (F := F) hζ τ.toRingEquiv
    rw [map_div₀, map_pow, traceGaussSum_aut χ hζ.pow_eq_one τ a ha,
      traceGaussSum_powChar_aut χ hζ.pow_eq_one τ a k ha, mul_pow]
    apply mul_div_mul_left
    apply pow_ne_zero
    exact (((a.isUnit.map (algebraMap (ZMod (ringChar F)) F)).map χ⁻¹).map
      (algebraMap K E)).ne_zero
  obtain ⟨δ, hδ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := K) (E := E) _).mpr hfixed
  have hδ0 : δ ≠ 0 := by
    intro h
    have hn := div_ne_zero (pow_ne_zero k (traceGaussSum_ne_zero_any χ hζ))
      (traceGaussSum_ne_zero_any (χ ^ k) hζ)
    apply hn
    rw [← hδ, h, map_zero]
  exact ⟨Units.mk0 δ hδ0, hδ⟩

lemma mulChar_aut_eq_pow (χ : MulChar F K) {p : ℕ} [NeZero p]
    (hχ : χ ^ p = 1) {μ : K} (hμ : IsPrimitiveRoot μ p)
    (σ : K ≃+* K) (k : ℕ) (hσ : σ μ = μ ^ k) (x : F) :
    σ (χ x) = (χ ^ k) x := by
  by_cases hx : x = 0
  · simp only [hx, MulChar.map_zero, map_zero]
  · obtain ⟨j, _, hj⟩ := MulChar.exists_apply_eq_pow hχ hμ hx
    have hp : (χ ^ k) x = χ x ^ k := by
      simpa using MulChar.pow_apply_coe χ k (Units.mk0 x hx)
    rw [hp, hj, map_pow, hσ, ← pow_mul, ← pow_mul, Nat.mul_comm k j]

lemma traceGaussSum_lift [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) {p : ℕ} [NeZero p] (hχ : χ ^ p = 1)
    {μ : K} (hμ : IsPrimitiveRoot μ p) {ζ : E} (hζ : ζ ^ ringChar F = 1)
    (σ : K ≃+* K) (s : E ≃+* E) (k : ℕ)
    (hσ : σ μ = μ ^ k) (hsζ : s ζ = ζ)
    (hlift : ∀ x : K, s (algebraMap K E x) = algebraMap K E (σ x)) :
    s (traceGaussSum χ hζ) = traceGaussSum (χ ^ k) hζ := by
  have hψ (x : F) : s (traceAddChar (F := F) hζ x) = traceAddChar hζ x := by
    change s (ζ ^ (Algebra.trace (ZMod (ringChar F)) F x).val) =
      ζ ^ (Algebra.trace (ZMod (ringChar F)) F x).val
    rw [map_pow, hsζ]
  simp only [traceGaussSum, gaussSum, map_sum, map_mul, MulChar.ringHomComp_apply,
    hlift, mulChar_aut_eq_pow χ hχ hμ σ k hσ, hψ]

theorem exists_traceGaussSum_quotient_power [Algebra K E]
    [Algebra (ZMod (ringChar F)) F] [CharZero E]
    [IsGalois K E] [FiniteDimensional K E]
    (χ : MulChar F K) {p : ℕ} [NeZero p] (hχ : χ ^ p = 1)
    {μ : K} (hμ : IsPrimitiveRoot μ p) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F))
    (σ : K ≃+* K) (s : E ≃+* E) (k : ℕ)
    (hσ : σ μ = μ ^ k) (hsζ : s ζ = ζ)
    (hlift : ∀ x : K, s (algebraMap K E x) = algebraMap K E (σ x))
    (Γ : K) (hΓ : traceGaussSum χ hζ.pow_eq_one ^ p = algebraMap K E Γ) :
    ∃ δ : Kˣ, algebraMap K E (δ : K) =
      traceGaussSum χ hζ.pow_eq_one ^ k / s (traceGaussSum χ hζ.pow_eq_one) ∧
      (δ : K) ^ p = Γ ^ k / σ Γ := by
  obtain ⟨δ, hδ⟩ := exists_traceGaussSum_descended_quotient χ hζ k
  have hs := traceGaussSum_lift χ hχ hμ hζ.pow_eq_one σ s k hσ hsζ hlift
  rw [← hs] at hδ
  refine ⟨δ, hδ, ?_⟩
  apply (algebraMap K E).injective
  change algebraMap K E ((δ : K) ^ p) = _
  rw [map_pow, hδ, div_pow, ← map_pow, ← pow_mul, Nat.mul_comm k p,
    pow_mul, hΓ, hlift, map_div₀, map_pow]

def cyclotomicTraceGaussSum [CharZero K] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) : CyclotomicField (ringChar F) K :=
  traceGaussSum χ (IsCyclotomicExtension.zeta_pow (ringChar F) K
    (CyclotomicField (ringChar F) K))

theorem exists_cyclotomicTraceGaussSum_descended_power [CharZero K]
    [Algebra (ZMod (ringChar F)) F]
    (p : ℕ) (hp : 1 < p) (hcard : p ∣ Fintype.card F - 1)
    {μ : K} (hμ : IsPrimitiveRoot μ p) :
    ∃ χ : MulChar F K, orderOf χ = p ∧
      cyclotomicTraceGaussSum χ ≠ 0 ∧
      ∃ Γ : Kˣ, algebraMap K (CyclotomicField (ringChar F) K) (Γ : K) =
        cyclotomicTraceGaussSum χ ^ p := by
  let := IsCyclotomicExtension.isGalois {ringChar F} K (CyclotomicField (ringChar F) K)
  let := IsCyclotomicExtension.finite_of_singleton (ringChar F) K
    (CyclotomicField (ringChar F) K)
  exact exists_traceGaussSum_descended_power p hp hcard hμ
    (IsCyclotomicExtension.zeta_spec (ringChar F) K (CyclotomicField (ringChar F) K))

end Catalan
end
end


-- Catalan.Stickelberger.ResidueGauss
section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def residueZeta (I : Ideal (𝓞 K)) : 𝓞 K ⧸ I :=
  Ideal.Quotient.mk I (ζ_spec p K).toInteger

lemma residueZeta_isPrimitiveRoot (I : Ideal (𝓞 K)) [I.IsPrime]
    (haway : (p : 𝓞 K) ∉ I) : IsPrimitiveRoot (residueZeta p K I) p := by
  have hpow : residueZeta p K I ^ p = 1 := by
    rw [residueZeta, ← map_pow, (ζ_spec p K).toInteger_isPrimitiveRoot.pow_eq_one,
      map_one]
  have hne : residueZeta p K I ≠ 1 := by
    intro h
    apply haway
    apply I.mem_of_dvd (ζ_spec p K).toInteger_sub_one_dvd_prime'
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_sub, map_one]
    exact sub_eq_zero.mpr h
  exact isPrimitiveRoot_of_mem_nthRootsFinset hp.out
    ((Polynomial.mem_nthRootsFinset hp.out.pos 1).mpr hpow) hne

lemma prime_dvd_residue_card_sub_one (I : Ideal (𝓞 K))
    (hI : I.IsPrime) (hI0 : I ≠ ⊥) (haway : (p : 𝓞 K) ∉ I) :
    p ∣ Nat.card (𝓞 K ⧸ I) - 1 := by
  let : I.IsPrime := hI
  let : I.IsMaximal := hI.isMaximal hI0
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have hroot := residueZeta_isPrimitiveRoot p K I haway
  simpa only [Fintype.card_eq_nat_card] using hroot.dvd_of_pow_eq_one
    (Fintype.card (𝓞 K ⧸ I) - 1)
    (FiniteField.pow_card_sub_one_eq_one (residueZeta p K I) (hroot.ne_zero hp.out.ne_zero))

def primeResidueGaussSum (I : Ideal (𝓞 K)) [I.IsMaximal]
    (χ : MulChar (𝓞 K ⧸ I) K) : CyclotomicField (ringChar (𝓞 K ⧸ I)) K := by
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod (ringChar (𝓞 K ⧸ I))) (𝓞 K ⧸ I) := ZMod.algebra _ _
  exact cyclotomicTraceGaussSum χ

theorem exists_primeResidueGaussSum_descended_power (I : Ideal (𝓞 K)) [I.IsMaximal]
    (haway : (p : 𝓞 K) ∉ I) :
    ∃ χ : MulChar (𝓞 K ⧸ I) K, orderOf χ = p ∧
      primeResidueGaussSum K I χ ≠ 0 ∧
      ∃ Γ : Kˣ, algebraMap K (CyclotomicField (ringChar (𝓞 K ⧸ I)) K) (Γ : K) =
        primeResidueGaussSum K I χ ^ p := by
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod (ringChar (𝓞 K ⧸ I))) (𝓞 K ⧸ I) := ZMod.algebra _ _
  have hI0 : I ≠ ⊥ := (I.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  have hcard : p ∣ Fintype.card (𝓞 K ⧸ I) - 1 := by
    simpa only [Fintype.card_eq_nat_card] using
      prime_dvd_residue_card_sub_one p K I inferInstance hI0 haway
  exact exists_cyclotomicTraceGaussSum_descended_power p hp.out.one_lt hcard (ζ_spec p K)

end Catalan
end
end


-- Catalan.Stickelberger.NormalizedCharacter
section
noncomputable section
open NumberField
namespace Catalan

lemma restrictRootsOfUnity_bijective_of_primitive
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    {p : ℕ} [NeZero p] (f : R →+* S) {μ : R}
    (hμ : IsPrimitiveRoot μ p) (hfμ : IsPrimitiveRoot (f μ) p) :
    Function.Bijective (restrictRootsOfUnity f p) := by
  constructor
  · intro x y hxy
    obtain ⟨i, hi, hxi⟩ := hμ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' p _).mp x.prop)
    obtain ⟨j, hj, hyj⟩ := hμ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' p _).mp y.prop)
    have he : (f μ) ^ i = (f μ) ^ j := by
      have h := congrArg (fun z : rootsOfUnity p S => ((z : Sˣ) : S)) hxy
      change f (x : Rˣ) = f (y : Rˣ) at h
      simpa only [← map_pow, hxi, hyj] using h
    apply rootsOfUnity.coe_injective
    change (x : Rˣ).val = (y : Rˣ).val
    rw [← hxi, ← hyj, hfμ.pow_inj hi hj he]
  · intro y
    obtain ⟨i, _, hi⟩ := hfμ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' p _).mp y.prop)
    refine ⟨rootsOfUnity.mkOfPowEq (μ ^ i) (by rw [pow_right_comm, hμ.pow_eq_one, one_pow]), ?_⟩
    apply rootsOfUnity.coe_injective
    change f (μ ^ i) = _
    rwa [map_pow]

def residueRootsEquiv (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (I : Ideal (NumberField.RingOfIntegers K)) [I.IsPrime]
    (haway : (p : NumberField.RingOfIntegers K) ∉ I) :
    rootsOfUnity p (NumberField.RingOfIntegers K) ≃*
      rootsOfUnity p (NumberField.RingOfIntegers K ⧸ I) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  exact MulEquiv.ofBijective (restrictRootsOfUnity (Ideal.Quotient.mk I) p)
    (restrictRootsOfUnity_bijective_of_primitive (Ideal.Quotient.mk I)
      (ζ_spec p K).toInteger_isPrimitiveRoot (residueZeta_isPrimitiveRoot p K I haway))

def residuePowerHom (F : Type*) [Field F] [Fintype F] (p : ℕ)
    (hdiv : p ∣ Fintype.card F - 1) : Fˣ →* rootsOfUnity p F where
  toFun x := ⟨x ^ ((Fintype.card F - 1) / p), by
    classical
    rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel hdiv,
      ← Fintype.card_units]
    exact pow_card_eq_one⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp [mul_pow]

theorem exists_normalized_powerResidueChar
    (F : Type*) [Field F] [Fintype F]
    (R : Type*) [CommRing R] [IsDomain R]
    (p : ℕ) [hp : Fact p.Prime] (hdiv : p ∣ Fintype.card F - 1)
    (f : R →+* F) {μ : R} (hμ : IsPrimitiveRoot μ p)
    (hfμ : IsPrimitiveRoot (f μ) p) :
    ∃ χ : MulChar F R, orderOf χ = p ∧
      ∀ x : Fˣ, f (χ x) = (x : F) ^ ((Fintype.card F - 1) / p) := by
  classical
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let e : rootsOfUnity p R ≃* rootsOfUnity p F :=
    MulEquiv.ofBijective (restrictRootsOfUnity f p)
      (restrictRootsOfUnity_bijective_of_primitive f hμ hfμ)
  let h : Fˣ →* Rˣ := (rootsOfUnity p R).subtype.comp
    (e.symm.toMonoidHom.comp (residuePowerHom F p hdiv))
  let χ := MulChar.ofUnitHom h
  have hnorm (x : Fˣ) : f (χ x) = (x : F) ^ ((Fintype.card F - 1) / p) := by
    have hh := e.apply_symm_apply (residuePowerHom F p hdiv x)
    have hh' := congrArg (fun z : rootsOfUnity p F => ((z : Fˣ) : F)) hh
    change f ((e.symm (residuePowerHom F p hdiv x) : Rˣ) : R) = _ at hh'
    change f (MulChar.ofUnitHom h (x : F)) = _
    rw [MulChar.ofUnitHom_coe]
    exact hh'
  have hpow : χ ^ p = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (MulChar.ofUnitHom h (u : F)) ^ p = 1
    rw [MulChar.ofUnitHom_coe]
    exact (mem_rootsOfUnity' p _).mp (e.symm (residuePowerHom F p hdiv u)).prop
  have hne : χ ≠ 1 := by
    intro hc
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    have hg' : orderOf g = Fintype.card F - 1 := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using hg
    have heq : g ^ ((Fintype.card F - 1) / p) = 1 := by
      apply Units.ext
      have hh := hnorm g
      simpa only [hc, MulChar.one_apply_coe, map_one, Units.val_pow_eq_pow_val,
        Units.val_one] using hh.symm
    have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd
      (by have := Fintype.one_lt_card (α := F); omega) hdiv) hp.out.pos)
      (orderOf_dvd_of_pow_eq_one heq)
    rw [hg'] at hle
    exact (not_le_of_gt (Nat.div_lt_self
      (by have := Fintype.one_lt_card (α := F); omega) hp.out.one_lt)) hle
  exact ⟨χ, orderOf_eq_prime hpow hne, hnorm⟩

theorem exists_normalized_primeResidueChar
    (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (I : Ideal (𝓞 K)) [I.IsMaximal]
    (haway : (p : 𝓞 K) ∉ I) :
    ∃ χ : MulChar (𝓞 K ⧸ I) K, orderOf χ = p ∧
      ∀ x : 𝓞 K ⧸ I, ∃ z : 𝓞 K, (z : K) = χ x ∧
        Ideal.Quotient.mk I z = x ^ ((Nat.card (𝓞 K ⧸ I) - 1) / p) := by
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have hI0 : I ≠ ⊥ := (I.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  have hdiv : p ∣ Fintype.card (𝓞 K ⧸ I) - 1 := by
    simpa only [Fintype.card_eq_nat_card] using
      prime_dvd_residue_card_sub_one p K I inferInstance hI0 haway
  obtain ⟨χ₀, hχ₀, hnorm⟩ := exists_normalized_powerResidueChar
    (𝓞 K ⧸ I) (𝓞 K) p hdiv (Ideal.Quotient.mk I)
    (ζ_spec p K).toInteger_isPrimitiveRoot (residueZeta_isPrimitiveRoot p K I haway)
  let χ := χ₀.ringHomComp (algebraMap (𝓞 K) K)
  refine ⟨χ, ?_, ?_⟩
  · exact (orderOf_injective (MulChar.ringHomCompHom (algebraMap (𝓞 K) K))
      (MulChar.injective_ringHomComp RingOfIntegers.coe_injective) χ₀).trans hχ₀
  · intro x
    refine ⟨χ₀ x, rfl, ?_⟩
    by_cases hx : x = 0
    · have hd : 0 < (Nat.card (𝓞 K ⧸ I) - 1) / p := by
        rw [Nat.card_eq_fintype_card]
        exact Nat.div_pos (Nat.le_of_dvd
          (by have := Fintype.one_lt_card (α := 𝓞 K ⧸ I); omega) hdiv) hp.out.pos
      simp only [hx, MulChar.map_zero, map_zero, zero_pow hd.ne']
    · simpa only [Fintype.card_eq_nat_card, Units.val_mk0] using hnorm (Units.mk0 x hx)

theorem exists_inverse_normalized_primeResidueChar
    (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (I : Ideal (𝓞 K)) [I.IsMaximal]
    (haway : (p : 𝓞 K) ∉ I) :
    ∃ χ : MulChar (𝓞 K ⧸ I) K, orderOf χ = p ∧
      ∀ x : (𝓞 K ⧸ I)ˣ, ∃ z : 𝓞 K, (z : K) = χ x ∧
        Ideal.Quotient.mk I z =
          (((x ^ ((Nat.card (𝓞 K ⧸ I) - 1) / p))⁻¹ : (𝓞 K ⧸ I)ˣ) : 𝓞 K ⧸ I) := by
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  obtain ⟨χ, hχ, hnorm⟩ := exists_normalized_primeResidueChar p K I haway
  refine ⟨χ⁻¹, (orderOf_inv χ).trans hχ, ?_⟩
  intro x
  obtain ⟨z, hz, hred⟩ := hnorm (x⁻¹ : (𝓞 K ⧸ I)ˣ)
  refine ⟨z, ?_, ?_⟩
  · rw [MulChar.inv_apply']
    simpa only [Units.val_inv_eq_inv_val] using hz
  · simpa only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow] using hred

end Catalan
end
end


-- Catalan.Stickelberger.Teichmuller
section
noncomputable section

namespace Catalan.Stickelberger

theorem exists_normalized_residueChar
    (F : Type*) [Field F] [Fintype F] (R : Type*) [CommRing R] [IsDomain R]
    (n : ℕ) [NeZero n] (hdiv : n ∣ Fintype.card F - 1)
    (f : R →+* F) {μ : R} (hμ : IsPrimitiveRoot μ n) (hfμ : IsPrimitiveRoot (f μ) n) :
    ∃ χ : MulChar F R, χ ^ n = 1 ∧ (∀ x : Fˣ, (χ x) ^ n = 1) ∧
      (∀ x : Fˣ, f (χ x) = (x : F) ^ ((Fintype.card F - 1) / n)) := by
  classical
  let e : rootsOfUnity n R ≃* rootsOfUnity n F :=
    MulEquiv.ofBijective (restrictRootsOfUnity f n)
      (restrictRootsOfUnity_bijective_of_primitive f hμ hfμ)
  let h : Fˣ →* Rˣ := (rootsOfUnity n R).subtype.comp
    (e.symm.toMonoidHom.comp (residuePowerHom F n hdiv))
  let χ := MulChar.ofUnitHom h
  have hnorm (x : Fˣ) : f (χ x) = (x : F) ^ ((Fintype.card F - 1) / n) := by
    have hh := e.apply_symm_apply (residuePowerHom F n hdiv x)
    have hh' := congrArg (fun z : rootsOfUnity n F => ((z : Fˣ) : F)) hh
    change f ((e.symm (residuePowerHom F n hdiv x) : Rˣ) : R) = _ at hh'
    change f (MulChar.ofUnitHom h (x : F)) = _
    rw [MulChar.ofUnitHom_coe]
    exact hh'
  have hptwise (x : Fˣ) : (χ x) ^ n = 1 := by
    change (MulChar.ofUnitHom h (x : F)) ^ n = 1
    rw [MulChar.ofUnitHom_coe]
    exact (mem_rootsOfUnity' n _).mp (e.symm (residuePowerHom F n hdiv x)).prop
  have hpow : χ ^ n = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact hptwise u
  exact ⟨χ, hpow, hptwise, hnorm⟩

theorem exists_teichmullerChar
    (F : Type*) [Field F] [Fintype F] (R : Type*) [CommRing R] [IsDomain R]
    (f : R →+* F) {μ : R} (hμ : IsPrimitiveRoot μ (Fintype.card F - 1))
    (hfμ : IsPrimitiveRoot (f μ) (Fintype.card F - 1)) :
    ∃ τ : MulChar F R, (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, f (τ x) = x) := by
  classical
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  obtain ⟨τ, -, hptwise, hnorm⟩ :=
    exists_normalized_residueChar F R (Fintype.card F - 1) dvd_rfl f hμ hfμ
  refine ⟨τ, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst hx
      rw [MulChar.map_zero, zero_pow (by omega)]
    · have hu : (τ x) ^ (Fintype.card F - 1) = 1 := by
        simpa only [Units.val_mk0] using hptwise (Units.mk0 x hx)
      have hcard : Fintype.card F = (Fintype.card F - 1) + 1 := by omega
      rw [hcard, pow_succ, hu, one_mul]
  · intro x
    by_cases hx : x = 0
    · subst hx
      rw [MulChar.map_zero, map_zero]
    · have hd : (Fintype.card F - 1) / (Fintype.card F - 1) = 1 :=
        Nat.div_self (by omega)
      simpa only [Units.val_mk0, hd, pow_one] using hnorm (Units.mk0 x hx)

theorem exists_invTeichmullerChar
    (F : Type*) [Field F] [Fintype F] (R : Type*) [CommRing R] [IsDomain R]
    (hF : 2 < Fintype.card F)
    (f : R →+* F) {μ : R} (hμ : IsPrimitiveRoot μ (Fintype.card F - 1))
    (hfμ : IsPrimitiveRoot (f μ) (Fintype.card F - 1)) :
    ∃ τ : MulChar F R, (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, f (τ x) = x⁻¹) ∧ τ ≠ 1 := by
  classical
  obtain ⟨τ, hpow, hnorm⟩ := exists_teichmullerChar F R f hμ hfμ
  have hinvpow : ∀ x : F, (τ⁻¹ x) ^ Fintype.card F = τ⁻¹ x := by
    intro x
    rw [MulChar.inv_apply']
    exact hpow _
  have hinvnorm : ∀ x : F, f (τ⁻¹ x) = x⁻¹ := by
    intro x
    rw [MulChar.inv_apply']
    exact hnorm _
  refine ⟨τ⁻¹, hinvpow, hinvnorm, ?_⟩
  intro hc
  have hcard : 1 < Fintype.card Fˣ := by
    rw [Fintype.card_units]; omega
  have : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨u, hu⟩ := exists_ne (1 : Fˣ)
  have h1 : ((u : F))⁻¹ = 1 := by
    rw [← hinvnorm, hc, MulChar.one_apply_coe, map_one]
  exact hu (Units.ext (by rw [Units.val_one, ← inv_inv (u : F), h1, inv_one]))

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.GaussFamily
section
noncomputable section
open scoped BigOperators
namespace Catalan.Stickelberger

variable {ell : ℕ} [Fact ell.Prime]

def gaussFamily {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] (τ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) (a : ℕ) : A :=
  integralTraceGaussSum (τ ^ a) hζ

@[simp] lemma gaussFamily_one {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] (τ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) :
    gaussFamily τ hζ 1 = integralTraceGaussSum τ hζ := by
  rw [gaussFamily, pow_one]

theorem invTeichmuller_pow_normalization
    {F : Type*} [Field F] [Fintype F] {R : Type*} [CommRing R] [IsDomain R]
    (f : R →+* F) (τ : MulChar F R) (hred : ∀ x : F, f (τ x) = x⁻¹)
    (p : ℕ) (hdvd : p ∣ Fintype.card F - 1) :
    (τ ^ ((Fintype.card F - 1) / p)) ^ p = 1 ∧
      ∀ x : Fˣ, f ((τ ^ ((Fintype.card F - 1) / p)) x)
        = ((x : F) ^ ((Fintype.card F - 1) / p))⁻¹ := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← pow_mul, Nat.div_mul_cancel hdvd, ← Fintype.card_units]
    exact τ.pow_card_eq_one
  · intro x
    rw [MulChar.pow_apply_coe, map_pow, hred, inv_pow]

theorem integralTraceGaussSum_map
    {F A B : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [CommRing B] (g : A →+* B)
    (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) :
    g (integralTraceGaussSum χ hζ) =
      integralTraceGaussSum (χ.ringHomComp g)
        (show (g ζ) ^ ell = 1 by rw [← map_pow, hζ, map_one]) := by
  change g (∑ x : F, χ x * ζ ^ (Algebra.trace (ZMod ell) F x).val) =
    ∑ x : F, (χ.ringHomComp g) x * (g ζ) ^ (Algebra.trace (ZMod ell) F x).val
  simp only [map_sum, map_mul, map_pow, MulChar.ringHomComp_apply]

theorem integralTraceGaussSum_emultiplicity_one_of_teichmuller
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDedekindDomain A] (I : Ideal A)
    [CharP F ell] [CharP (A ⧸ I ^ 2) ell]
    (π : A →+* F) (hπ : Function.Surjective π) (hker : ∀ a : A, π a = 0 ↔ a ∈ I)
    (τ : MulChar F A) (hne : τ ≠ 1)
    (hpow : ∀ x : F, (τ x) ^ Fintype.card F = τ x)
    (hred : ∀ x : F, π (τ x) = x⁻¹)
    {ζ : A} (hζ : ζ ^ ell = 1) (hmem : ζ - 1 ∈ I) (hnot : ζ - 1 ∉ I ^ 2) :
    emultiplicity I (Ideal.span {integralTraceGaussSum τ hζ}) = 1 := by
  have hle : ∀ a ∈ I ^ 2, π a = 0 := fun a ha =>
    (hker a).mpr (Ideal.pow_le_self two_ne_zero ha)
  let f : A ⧸ I ^ 2 →+* F := Ideal.Quotient.lift (I ^ 2) π hle
  have hfmk : ∀ a : A, f (Ideal.Quotient.mk (I ^ 2) a) = π a := fun a =>
    Ideal.Quotient.lift_mk (I ^ 2) π hle
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := hπ y
    exact ⟨Ideal.Quotient.mk (I ^ 2) a, hfmk a⟩
  have hfker : ∀ z : A ⧸ I ^ 2, f z = 0 → z ^ 2 = 0 := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hfmk a] at hz
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ((hker a).mp hz) 2)
  have hredI : ∀ x : F, f (Ideal.Quotient.mk (I ^ 2) (τ x)) = x⁻¹ := fun x => by
    rw [hfmk, hred]
  obtain ⟨ι, hι⟩ := exists_residue_section_sq I ell f hfsurj hfker τ hpow hredI
  exact integralTraceGaussSum_emultiplicity_one τ hne hζ I ι hι hmem hnot

theorem exists_invTeichmuller_gaussFamily_emultiplicity_one
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDedekindDomain A] (I : Ideal A)
    [CharP F ell] [CharP (A ⧸ I ^ 2) ell]
    (π : A →+* F) (hπ : Function.Surjective π) (hker : ∀ a : A, π a = 0 ↔ a ∈ I)
    (hF : 2 < Fintype.card F)
    {μ : A} (hμ : IsPrimitiveRoot μ (Fintype.card F - 1))
    (hfμ : IsPrimitiveRoot (π μ) (Fintype.card F - 1))
    {ζ : A} (hζ : ζ ^ ell = 1) (hmem : ζ - 1 ∈ I) (hnot : ζ - 1 ∉ I ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity I (Ideal.span {gaussFamily τ hζ 1}) = 1 := by
  obtain ⟨τ, hpow, hred, hne⟩ := exists_invTeichmullerChar F A hF π hμ hfμ
  refine ⟨τ, hpow, hred, hne, ?_⟩
  rw [gaussFamily_one]
  exact integralTraceGaussSum_emultiplicity_one_of_teichmuller I π hπ hker τ hne hpow hred
    hζ hmem hnot

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Descent
section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

theorem exists_algebraMap_eq_of_forall_fixed
    (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (x : L) (hx : ∀ σ : L ≃ₐ[K] L, σ x = x) :
    ∃ y : K, algebraMap K L y = x := by
  have hx' : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact hx σ
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hx'
  exact hx'

theorem isIntegral_of_algebraMap_isIntegral
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (y : K) (hx : IsIntegral ℤ (algebraMap K L y)) :
    IsIntegral ℤ y := by
  exact IsIntegral.tower_bot (algebraMap K L).injective hx

theorem exists_ringOfIntegers_of_forall_fixed
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    (x : 𝓞 L) (hx : ∀ σ : L ≃ₐ[K] L, σ (x : L) = (x : L)) :
    ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = x := by
  have hfd : FiniteDimensional K L := inferInstance
  obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_forall_fixed K L (x : L) hx
  have hy_int : IsIntegral ℤ (algebraMap K L y) := by
    rw [hy]
    exact RingOfIntegers.isIntegral_coe x
  have hy' : IsIntegral ℤ y := isIntegral_of_algebraMap_isIntegral K L y hy_int
  refine ⟨⟨y, hy'⟩, ?_⟩
  apply RingOfIntegers.ext
  change algebraMap K L y = (x : L)
  exact hy

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.GaussGalois
section
noncomputable section
namespace Catalan.Stickelberger

section Twist

variable {ell : ℕ} [NeZero ell] {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
  [CommRing A]

omit [Fintype F] in

lemma integralTraceAddChar_pow {ζ : A} (hζ : ζ ^ ell = 1) (j : ℕ) :
    (AddChar.zmodChar ell (show (ζ ^ j) ^ ell = 1 by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow])).compAddMonoidHom
          (Algebra.trace (ZMod ell) F).toAddMonoidHom
      = ((AddChar.zmodChar ell hζ).compAddMonoidHom
          (Algebra.trace (ZMod ell) F).toAddMonoidHom).mulShift ((j : ℕ) : F) := by
  refine AddChar.ext _ _ fun x => ?_
  rw [AddChar.compAddMonoidHom_apply, AddChar.mulShift_apply,
    AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply, AddChar.zmodChar_apply]
  simp only [LinearMap.toAddMonoidHom_coe]

  have hcast : ((j : ℕ) : F) = algebraMap (ZMod ell) F ((j : ℕ) : ZMod ell) := by
    rw [map_natCast]
  have htrace : Algebra.trace (ZMod ell) F (((j : ℕ) : F) * x)
      = ((j : ℕ) : ZMod ell) * Algebra.trace (ZMod ell) F x := by
    rw [hcast, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [htrace]
  set t : ZMod ell := Algebra.trace (ZMod ell) F x with ht

  have h1 : (ζ ^ j) ^ t.val = (ζ ^ t.val) ^ j := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h2 : ((j : ℕ) : ZMod ell) * t = j • t := by rw [nsmul_eq_mul]
  have h3 : ζ ^ ((j • t : ZMod ell)).val = (ζ ^ t.val) ^ j := by
    have := AddChar.map_nsmul_eq_pow (AddChar.zmodChar ell hζ) j t
    rwa [AddChar.zmodChar_apply, AddChar.zmodChar_apply] at this
  rw [h1, h2, h3]

end Twist

section Galois

variable {ell : ℕ} [hp : Fact ell.Prime] {F A : Type*} [Field F] [Fintype F]
  [Algebra (ZMod ell) F] [CharP F ell] [CommRing A]

theorem integralTraceGaussSum_galois_twist
    (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1)
    (σ : A →+* A) (j : ℕ) (hj : ¬ ell ∣ j)
    (hχ : ∀ x : F, σ (χ x) = χ x) (hσζ : σ ζ = ζ ^ j) :
    χ ((j : ℕ) : F) * σ (integralTraceGaussSum χ hζ) = integralTraceGaussSum χ hζ := by
  classical
  have hjF : ((j : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F ell j]
    exact hj

  have hpush : σ (integralTraceGaussSum χ hζ)
      = integralTraceGaussSum χ (show (ζ ^ j) ^ ell = 1 by
          rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow]) := by
    simp only [integralTraceGaussSum, gaussSum, map_sum, map_mul, map_pow,
      AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hχ x, hσζ]
  rw [hpush]

  have hshift : integralTraceGaussSum χ (show (ζ ^ j) ^ ell = 1 by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow])
      = gaussSum χ (((AddChar.zmodChar ell hζ).compAddMonoidHom
          (Algebra.trace (ZMod ell) F).toAddMonoidHom).mulShift ((j : ℕ) : F)) := by
    rw [integralTraceGaussSum, integralTraceAddChar_pow hζ j]
  rw [hshift]
  have := gaussSum_mulShift χ ((AddChar.zmodChar ell hζ).compAddMonoidHom
    (Algebra.trace (ZMod ell) F).toAddMonoidHom) (Units.mk0 ((j : ℕ) : F) hjF)
  simpa only [Units.val_mk0, integralTraceGaussSum] using this

theorem integralTraceGaussSum_pow_fixed
    (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1)
    (σ : A →+* A) (j : ℕ) (hj : ¬ ell ∣ j) (P : ℕ)
    (hχP : ∀ x : F, x ≠ 0 → (χ x) ^ P = 1)
    (hχ : ∀ x : F, σ (χ x) = χ x) (hσζ : σ ζ = ζ ^ j) :
    σ ((integralTraceGaussSum χ hζ) ^ P) = (integralTraceGaussSum χ hζ) ^ P := by
  have hjF : ((j : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F ell j]
    exact hj
  have htwist := integralTraceGaussSum_galois_twist χ hζ σ j hj hχ hσζ
  have hpow : (χ ((j : ℕ) : F)) ^ P * (σ (integralTraceGaussSum χ hζ)) ^ P
      = (integralTraceGaussSum χ hζ) ^ P := by
    rw [← mul_pow, htwist]
  rw [map_pow]
  rwa [hχP _ hjF, one_mul] at hpow

end Galois

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.RootDescent
section
noncomputable section
namespace Catalan.Stickelberger

theorem exists_algebraMap_eq_of_pow_eq_one
    (p : ℕ) [NeZero p] (K L : Type*) [Field K] [Field L] [Algebra K L]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (x : L) (hx : x ^ p = 1) :
    ∃ y : K, algebraMap K L y = x := by
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) p :=
    hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨i, -, hi⟩ := hζL.eq_pow_of_pow_eq_one hx
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

theorem exists_pow_eq_of_isPrimitiveRoot
    {ell : ℕ} (hell : 1 < ell) {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (σ : A →+* A) (hσ : Function.Injective σ) :
    ∃ j : ℕ, ¬ ell ∣ j ∧ σ ζ = ζ ^ j := by
  have : NeZero ell := ⟨by omega⟩
  have hpow : (σ ζ) ^ ell = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨j, hjlt, hj⟩ := hζ.eq_pow_of_pow_eq_one hpow
  refine ⟨j, ?_, hj.symm⟩
  intro hdvd

  have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hjlt
  rw [hj0, pow_zero] at hj
  have h1 : σ ζ = σ 1 := by rw [← hj, map_one]
  exact hζ.ne_one hell (hσ h1)

section Combine

open NumberField

variable (p ell : ℕ) [hp : Fact ell.Prime]
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L]

omit [IsScalarTower ℚ K L] in

theorem gaussSum_pow_fixed_of_algEquiv
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 L)) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ ell) (hell : 1 < ell)
    (hχp : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (hχK : ∀ x : F, ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = χ x)
    (σ : L ≃ₐ[K] L) :
    (galRestrict (𝓞 K) K L (𝓞 L) σ) ((integralTraceGaussSum χ hζ.pow_eq_one) ^ p)
      = (integralTraceGaussSum χ hζ.pow_eq_one) ^ p := by
  set s := galRestrict (𝓞 K) K L (𝓞 L) σ with hs
  have hinj : Function.Injective (s : 𝓞 L → 𝓞 L) := s.injective

  obtain ⟨j, hj, hsz⟩ :=
    exists_pow_eq_of_isPrimitiveRoot hell hζ (s : 𝓞 L →+* 𝓞 L) hinj

  have hfix : ∀ x : F, (s : 𝓞 L →+* 𝓞 L) (χ x) = χ x := by
    intro x
    obtain ⟨y, hy⟩ := hχK x
    rw [← hy]
    exact s.commutes y
  exact integralTraceGaussSum_pow_fixed χ hζ.pow_eq_one (s : 𝓞 L →+* 𝓞 L) j hj p hχp hfix hsz

theorem exists_ringOfIntegers_gaussSum_pow [IsGalois K L]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 L)) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ ell) (hell : 1 < ell)
    (hχp : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (hχK : ∀ x : F, ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = χ x) :
    ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y
      = (integralTraceGaussSum χ hζ.pow_eq_one) ^ p := by
  refine exists_ringOfIntegers_of_forall_fixed K L _ fun σ => ?_
  have hfix := gaussSum_pow_fixed_of_algEquiv p ell K L χ hζ hell hχp hχK σ
  have := congrArg (algebraMap (𝓞 L) L) hfix
  rwa [algebraMap_galRestrict_apply] at this

omit [NumberField K] [NumberField L] [IsScalarTower ℚ K L] in

theorem exists_ringOfIntegers_of_pow_eq_one [NeZero p]
    {ζK : K} (hζK : IsPrimitiveRoot ζK p)
    (x : 𝓞 L) (hx : x ^ p = 1) :
    ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = x := by
  have hxL : (x : L) ^ p = 1 := by
    rw [← map_pow, hx, map_one]
  obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_pow_eq_one p K L hζK (x : L) hxL
  have hy_int : IsIntegral ℤ y :=
    isIntegral_of_algebraMap_isIntegral K L y (by rw [hy]; exact RingOfIntegers.isIntegral_coe x)
  refine ⟨⟨y, hy_int⟩, ?_⟩
  apply RingOfIntegers.ext
  change algebraMap K L y = (x : L)
  exact hy

end Combine

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.TowerArith
section
namespace Catalan.Stickelberger

theorem charP_quotient_of_mem {A : Type*} [CommRing A] (J : Ideal A) (ell : ℕ)
    (hell : ell.Prime) (hJ : J ≠ ⊤) (hmem : (ell : A) ∈ J) :
    CharP (A ⧸ J) ell := by
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  refine (CharP.charP_iff_prime_eq_zero hell).mpr ?_
  rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

theorem charP_quotient_pow_of_mem {A : Type*} [CommRing A] (I : Ideal A) (ell : ℕ)
    (hell : ell.Prime) (k : ℕ) (hk : I ^ k ≠ ⊤) (hmem : (ell : A) ∈ I ^ k) :
    CharP (A ⧸ I ^ k) ell :=
  charP_quotient_of_mem (I ^ k) ell hell hk hmem

theorem absNorm_coprime_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)) [I.IsMaximal]
    (ell n : ℕ) (hell : ell.Prime)
    (hmem : (ell : NumberField.RingOfIntegers K) ∈ I) (hdvd : ¬ ell ∣ n) :
    (Ideal.absNorm I).Coprime n := by
  obtain ⟨p, m, -, hpI, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hne : I ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  have h1 : CharP (NumberField.RingOfIntegers K ⧸ I) ell :=
    charP_quotient_of_mem I ell hell hne hmem
  have h2 : CharP (NumberField.RingOfIntegers K ⧸ I) p :=
    charP_quotient_of_mem I p hp hne hpI
  have hpe : p = ell := CharP.eq _ h2 h1
  rw [hnorm, hpe]
  exact Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd hell).mpr hdvd)

theorem isPrimitiveRoot_quotient_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)) [I.IsMaximal]
    (n ell : ℕ) [NeZero n] (hell : ell.Prime)
    (hmem : (ell : NumberField.RingOfIntegers K) ∈ I) (hdvd : ¬ ell ∣ n)
    {μ : NumberField.RingOfIntegers K} (hμ : IsPrimitiveRoot μ n) :
    IsPrimitiveRoot (Ideal.Quotient.mk I μ) n :=
  hμ.idealQuotient_mk
    (Ideal.absNorm_eq_one_iff.not.mpr (Ideal.IsMaximal.ne_top inferInstance))
    (absNorm_coprime_of_not_dvd I ell n hell hmem hdvd)

end Catalan.Stickelberger
end


-- Catalan.Stickelberger.CharacterBridge
section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

theorem eq_of_map_eq_of_pow_eq_one
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    {p : ℕ} [NeZero p] (π : A →+* B) {μ : A}
    (hμ : IsPrimitiveRoot μ p) (hπμ : IsPrimitiveRoot (π μ) p)
    {x y : A} (hx : x ^ p = 1) (hy : y ^ p = 1) (hxy : π x = π y) : x = y := by
  obtain ⟨i, hi, hxi⟩ := hμ.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, hyj⟩ := hμ.eq_pow_of_pow_eq_one hy
  have he : (π μ) ^ i = (π μ) ^ j := by simpa [← map_pow, hxi, hyj] using hxy
  rw [← hxi, ← hyj, hπμ.pow_inj hi hj he]

theorem exists_baseChar_eq_invTeichmuller_pow
    (p : ℕ) [hp : Fact p.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsCyclotomicExtension {p} ℚ K]
    {F : Type*} [Field F] [Fintype F]
    (π : 𝓞 L →+* F) (hdiv : p ∣ Fintype.card F - 1)
    (hμ : IsPrimitiveRoot (π (algebraMap (𝓞 K) (𝓞 L) (Catalan.ζ_spec p K).toInteger)) p)
    (τ : MulChar F (𝓞 L)) (hred : ∀ x : F, π (τ x) = x⁻¹) :
    ∃ χ : MulChar F (𝓞 K), orderOf χ = p ∧
      χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L)) = τ ^ ((Fintype.card F - 1) / p) := by
  have instLocal1 : NeZero p := ⟨hp.out.ne_zero⟩
  let μ := (Catalan.ζ_spec p K).toInteger
  let μL := algebraMap (𝓞 K) (𝓞 L) μ
  have hμL : IsPrimitiveRoot μL p :=
    (Catalan.ζ_spec p K).toInteger_isPrimitiveRoot.map_of_injective
      (RingOfIntegers.algebraMap.injective K L)
  obtain ⟨ψ, hψ, hn⟩ := Catalan.exists_normalized_powerResidueChar F (𝓞 K) p hdiv
    (π.comp (algebraMap (𝓞 K) (𝓞 L))) (Catalan.ζ_spec p K).toInteger_isPrimitiveRoot hμ
  let χ := ψ⁻¹
  have hχord : orderOf χ = p := by simpa [χ] using hψ
  refine ⟨χ, hχord, ?_⟩
  have hχpow : χ ^ p = 1 := hχord ▸ pow_orderOf_eq_one χ
  have ht := (invTeichmuller_pow_normalization π τ hred p hdiv).1
  apply MulChar.ext
  intro u
  apply eq_of_map_eq_of_pow_eq_one π hμL hμ
  · rw [MulChar.ringHomComp_apply, ← map_pow]
    have hu := DFunLike.congr_fun hχpow (u : F)
    simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe, map_one] using
      congrArg (algebraMap (𝓞 K) (𝓞 L)) hu
  · have hu := DFunLike.congr_fun ht (u : F)
    simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using hu
  · rw [MulChar.ringHomComp_apply]
    change (π.comp (algebraMap (𝓞 K) (𝓞 L))) (ψ⁻¹ (u : F)) = _
    rw [MulChar.inv_apply']
    have hninv := hn u⁻¹
    simp only [Units.val_inv_eq_inv_val, inv_pow] at hninv
    rw [hninv]
    exact (invTeichmuller_pow_normalization π τ hred p hdiv).2 u |>.symm

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Factor
section
noncomputable section

namespace Catalan.Stickelberger

open Ideal

theorem ideal_eq_of_emultiplicity_eq {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I J : Ideal A} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ → emultiplicity P I = emultiplicity P J) :
    I = J := by
  have key : ∀ Q : Ideal A, Prime Q → emultiplicity Q I = emultiplicity Q J := fun Q hQ =>
    h Q (Ideal.isPrime_of_prime hQ) hQ.ne_zero
  have h1 : I ∣ J := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hI).mpr
    fun Q hQ => le_of_eq (key Q hQ)
  have h2 : J ∣ I := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hJ).mpr
    fun Q hQ => le_of_eq (key Q hQ).symm
  exact le_antisymm (Ideal.dvd_iff_le.mp h2) (Ideal.dvd_iff_le.mp h1)

theorem emultiplicity_span_eq_zero_of_notMem
    {A : Type*} [CommRing A] [IsDomain A] {Γ Γ' u : A} {ell f : ℕ}
    (hu : IsUnit u) (hprod : Γ * Γ' = u * (ell : A) ^ f)
    (P : Ideal A) (hP : P.IsPrime) (hell : (ell : A) ∉ P) :
    emultiplicity P (Ideal.span {Γ}) = 0 := by
  rw [emultiplicity_eq_zero]
  intro hdvd
  have hmem : Γ ∈ P := by
    obtain ⟨X, hX⟩ := hdvd
    have hle : Ideal.span {Γ} ≤ P := by
      rw [hX]; exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self Γ)
  have hprodmem : u * (ell : A) ^ f ∈ P := hprod ▸ Ideal.mul_mem_right _ _ hmem
  have hupow : (ell : A) ^ f ∈ P := by
    obtain ⟨v, hv⟩ := hu
    have : (v⁻¹ : Aˣ) * (u * (ell : A) ^ f) ∈ P := Ideal.mul_mem_left _ _ hprodmem
    rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul] at this
  exact hell (hP.mem_of_pow_mem f hupow)

theorem emultiplicity_prod_pow {A : Type*} [CommRing A] [IsDedekindDomain A]
    {iota : Type*} (s : Finset iota) (Q : iota -> Ideal A) (e : iota -> Nat)
    (P : Ideal A) (hP : Prime P) :
    emultiplicity P (∏ i ∈ s, Q i ^ e i)
      = ∑ i ∈ s, (e i : ℕ∞) * emultiplicity P (Q i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using emultiplicity_of_one_right hP.not_isUnit
  | cons a s ha ih =>
      rw [Finset.prod_cons, emultiplicity_mul hP, emultiplicity_pow hP,
        Finset.sum_cons, ih]

theorem emultiplicity_eq_zero_of_ne {A : Type*} [CommRing A] [IsDedekindDomain A]
    {P Q : Ideal A} (hP : P.IsPrime) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hne : P ≠ Q) : emultiplicity P Q = 0 := by
  rw [emultiplicity_eq_zero]
  intro hdvd
  exact hne (((hQ.isMaximal hQ0).eq_of_le hP.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm)

theorem span_eq_prod_pow_of_emultiplicity {A : Type*} [CommRing A] [IsDedekindDomain A]
    {iota : Type*} (s : Finset iota) (Q : iota -> Ideal A) (e : iota -> Nat)
    {Γ : A} (hΓ : Γ ≠ 0)
    (hQ : ∀ i ∈ s, (Q i).IsPrime) (hQ0 : ∀ i ∈ s, Q i ≠ ⊥)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, Q i = Q j -> i = j)
    (hat : ∀ i ∈ s, emultiplicity (Q i) (Ideal.span {Γ}) = (e i : ℕ∞))
    (hout : ∀ P : Ideal A, P.IsPrime -> P ≠ ⊥ -> (∀ i ∈ s, P ≠ Q i) ->
      emultiplicity P (Ideal.span {Γ}) = 0) :
    Ideal.span {Γ} = ∏ i ∈ s, Q i ^ e i := by
  classical
  have hspan : (Ideal.span {Γ} : Ideal A) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hΓ
  have hprod0 : (∏ i ∈ s, Q i ^ e i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ ?_
    simpa only [Ideal.zero_eq_bot] using hQ0 i hi
  refine ideal_eq_of_emultiplicity_eq hspan hprod0 fun P hP hP0 => ?_
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hP
  rw [emultiplicity_prod_pow s Q e P hPprime]
  by_cases hmem : ∃ j ∈ s, P = Q j
  · obtain ⟨j, hj, hPj⟩ := hmem
    have hterm : ∀ i ∈ s, (e i : ℕ∞) * emultiplicity P (Q i)
        = if i = j then (e j : ℕ∞) else 0 := by
      intro i hi
      by_cases hij : i = j
      · have hQij : Q i = P := by rw [hij, hPj]
        have h1 : emultiplicity P (Q i) = 1 := by
          rw [hQij]
          simpa using emultiplicity_pow_self_of_prime hPprime 1
        rw [h1, mul_one, if_pos hij, hij]
      · have hne : P ≠ Q i := fun h => hij (hinj i hi j hj (h.symm.trans hPj))
        rw [emultiplicity_eq_zero_of_ne hP (hQ i hi) (hQ0 i hi) hne, mul_zero,
          if_neg hij]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' s j (fun _ => (e j : ℕ∞)), if_pos hj, hPj]
    exact hat j hj
  · have hout' : ∀ i ∈ s, P ≠ Q i := fun i hi h => hmem ⟨i, hi, h⟩
    have hzero : ∀ i ∈ s, (e i : ℕ∞) * emultiplicity P (Q i) = 0 := fun i hi => by
      rw [emultiplicity_eq_zero_of_ne hP (hQ i hi) (hQ0 i hi) (hout' i hi), mul_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    exact hout P hP hP0 hout'

open scoped Classical in

theorem span_eq_prod_pow_of_emultiplicity_fiber {A : Type*} [CommRing A] [IsDedekindDomain A]
    {iota : Type*} (s : Finset iota) (Q : iota → Ideal A) (e : iota → ℕ)
    {Γ : A} (hΓ : Γ ≠ 0)
    (hQ : ∀ i ∈ s, (Q i).IsPrime) (hQ0 : ∀ i ∈ s, Q i ≠ ⊥)
    (hall : ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ →
      emultiplicity P (Ideal.span {Γ})
        = ∑ i ∈ s.filter (fun i => Q i = P), (e i : ℕ∞)) :
    Ideal.span {Γ} = ∏ i ∈ s, Q i ^ e i := by
  have hspan : (Ideal.span {Γ} : Ideal A) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hΓ
  have hprod0 : (∏ i ∈ s, Q i ^ e i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ ?_
    simpa only [Ideal.zero_eq_bot] using hQ0 i hi
  refine ideal_eq_of_emultiplicity_eq hspan hprod0 fun P hP hP0 => ?_
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hP
  rw [emultiplicity_prod_pow s Q e P hPprime, hall P hP hP0, Finset.sum_filter]
  refine (Finset.sum_congr rfl fun i hi => ?_).symm
  by_cases h : Q i = P
  · have h1 : emultiplicity P (Q i) = 1 := by
      rw [h]
      simpa using emultiplicity_pow_self_of_prime hPprime 1
    rw [if_pos h, h1, mul_one]
  · rw [if_neg h,
      emultiplicity_eq_zero_of_ne hP (hQ i hi) (hQ0 i hi) (Ne.symm h), mul_zero]

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Equivariance
section
noncomputable section
namespace Catalan.Stickelberger

theorem integralTraceGaussSum_ringHom_of_fixed_root
    {ell : ℕ} [Fact ell.Prime] {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1)
    (σ : A →+* A) (hσζ : σ ζ = ζ) :
    σ (integralTraceGaussSum χ hζ) = integralTraceGaussSum (χ.ringHomComp σ) hζ := by
  simp only [integralTraceGaussSum, gaussSum, map_sum, map_mul, map_pow,
    AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply, MulChar.ringHomComp_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [hσζ]

theorem emultiplicity_mulEquiv {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) (a b : M) :
    emultiplicity (e a) (e b) = emultiplicity a b := by
  refine ENat.eq_of_forall_natCast_le_iff fun k => ?_
  rw [← pow_dvd_iff_le_emultiplicity, ← pow_dvd_iff_le_emultiplicity, ← map_pow]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨e.symm c, by simpa using congrArg e.symm hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨e c, by rw [← map_mul, ← hc]⟩

def idealMapMulEquiv {A : Type*} [CommRing A] (e : A ≃+* A) : Ideal A ≃* Ideal A where
  toFun I := Ideal.map (e : A →+* A) I
  invFun I := Ideal.map (e.symm : A →+* A) I
  left_inv I := by
    show Ideal.map (e.symm : A →+* A) (Ideal.map (e : A →+* A) I) = I
    rw [Ideal.map_map]
    simp
  right_inv I := by
    show Ideal.map (e : A →+* A) (Ideal.map (e.symm : A →+* A) I) = I
    rw [Ideal.map_map]
    simp
  map_mul' I J := Ideal.map_mul _ _ _

@[simp] lemma idealMapMulEquiv_apply {A : Type*} [CommRing A] (e : A ≃+* A) (I : Ideal A) :
    idealMapMulEquiv e I = Ideal.map (e : A →+* A) I := rfl

theorem emultiplicity_ideal_map {A : Type*} [CommRing A] (e : A ≃+* A) (Q I : Ideal A) :
    emultiplicity (Ideal.map (e : A →+* A) Q) (Ideal.map (e : A →+* A) I)
      = emultiplicity Q I := by
  simpa only [idealMapMulEquiv_apply] using emultiplicity_mulEquiv (idealMapMulEquiv e) Q I

theorem emultiplicity_ideal_map_span {A : Type*} [CommRing A] (e : A ≃+* A) (Q : Ideal A) (x : A) :
    emultiplicity (Ideal.map (e : A →+* A) Q) (Ideal.span {e x}) = emultiplicity Q (Ideal.span {x}) := by
  rw [← emultiplicity_ideal_map e Q (Ideal.span {x}), Ideal.map_span]
  congr 2
  simp

end Catalan.Stickelberger
end
end


-- Catalan.CaseOne.GeometricSquarefree
section
noncomputable section
namespace Catalan.UnitReduction

lemma geometricSum_squarefree (q n : ℕ) [Fact q.Prime] (hqn : ¬ q ∣ n) :
    Squarefree (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial (ZMod q)) ^ i) := by
  have hsep :
      (Polynomial.X ^ n - Polynomial.C (1 : ZMod q)).Separable := by
    exact Polynomial.separable_X_pow_sub_C' q n (1 : ZMod q) hqn one_ne_zero
  apply (Polynomial.Separable.of_dvd hsep ?_).squarefree
  refine ⟨Polynomial.X - Polynomial.C (1 : ZMod q), ?_⟩
  simpa only [Polynomial.C_1] using
    (geom_sum_mul (Polynomial.X : Polynomial (ZMod q)) n).symm

end Catalan.UnitReduction
end
end

