import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P011
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- Arith.Place.Budget
section
section
noncomputable section

open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)

lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)

@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]

variable {x : ι → K}

lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)

lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩

lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))

lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)

lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]

lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i

lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])

lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm

lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]

lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring

end Place

lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)

namespace FinPlace

variable (w : FinPlace K)

lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩

lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'

lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one (map_zero_le w.abv 1) (map_one w.abv))

end FinPlace

namespace Place

lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (hR _)))

variable (v : Place K) {x : ι → K}

lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)

lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)

lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _

lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)

omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩

lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none

lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))

lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)

end Place

variable {x : ι → K}

namespace Emb

variable {E : Type*} [Field E]

lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

end Emb

lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- Arith.AlgHeight.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dite_eq_left (And.intro hx h)]
  rfl

lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dite_eq_right hx]

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)

end

section

variable [NumberField K] {x : ι → K}

lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm

lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)

lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))

end

variable [CharZero K]

namespace Emb

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

lemma light_logs (hx : (Set.range x).Finite) : light (fun v ↦ v.logs x) := by
  have := numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)

lemma light_logsAff (hx : (Set.range x).Finite) : light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)

lemma mean_logs (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)

lemma mean_logsAff (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)

lemma projectiveHeight_le (hx : (Set.range x).Finite) (hne : x ≠ 0)
    {f : Emb K → ℝ} (hf : light f)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f := by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)

lemma affineHeight_le (hx : (Set.range x).Finite)
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ mean K f := by
  rw [← mean_logsAff hx]
  exact mean_mono (light_logsAff hx) hf fun v ↦ v.logsAff_le (hn v) (h v)

lemma height_le {a : K}
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ v : Emb K, v.abv a ≤ exp (f v)) :
    height a ≤ mean K f :=
  affineHeight_le Set.finite_range_const hf hn (fun v _ ↦ h v)

private lemma nonneg (hx : (Set.range x).Finite) : 0 ≤ projectiveHeight x := by
  rw [← mean_logs hx]
  by_cases h : x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)

end Emb

lemma projectiveHeight_nonneg (x : ι → K) : 0 ≤ projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  · have := jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge

lemma affineHeight_nonneg (x : ι → K) : 0 ≤ affineHeight x := projectiveHeight_nonneg _

lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _

lemma Emb.affineHeight_le' [Algebra.IsAlgebraic ℚ K] {x : ι → K}
    {f : Emb K → ℝ} (hf : Emb.light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ Emb.mean K f := by
  by_cases hx : (Set.range x).Finite
  · exact Emb.affineHeight_le hx hf hn h
  · rw [affineHeight, projectiveHeight_junk]
    · exact Emb.mean_nonneg hf hn
    · rw [Option.range_elim]
      exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

private lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')

lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h

lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()

lemma norm_map_le (f : K →+* ℂ) (a : K) :
    ‖f a‖ ≤ exp ((minpoly ℚ a).natDegree * height a) :=
  Emb.abv_le ⟨none, f⟩ a

lemma exists_nat_denom (hx : (Set.range x).Finite) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (jointDegree x * affineHeight x) ∧
      ∀ i, IsIntegral ℤ ((d : K) * x i) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  obtain ⟨d, hd, hd', hd''⟩ := Place.exists_denominator (jointRep x) (finiteRange_jointRep hx)
  refine ⟨d, hd, hd', fun i ↦ ?_⟩
  have h := (hd'' i).map (algebraMap (jointField x) K).toIntAlgHom
  rw [map_mul, map_natCast] at h
  exact h

lemma exists_nat_denom_single (a : K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp ((minpoly ℚ a).natDegree * height a) ∧
      IsIntegral ℤ ((d : K) * a) := by
  obtain ⟨d, hd, hd', hd''⟩ := exists_nat_denom (Set.finite_range (fun _ : Unit ↦ a))
  rw [jointDegree_const] at hd'
  exact ⟨d, hd, hd', hd'' ()⟩

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- Arith.AlgHeight.Operations
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)

@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)

@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero

section Reindex

variable {x : ι → K} {y : κ → K}

lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j

lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]

lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h

lemma affineHeight_congr (h : Set.range x = Set.range y) :
    affineHeight x = affineHeight y := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Option.range_elim, h]

lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)

lemma affineHeight_comp_surjective (x : ι → K) {f : κ → ι} (hf : Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x := by
  apply affineHeight_congr
  rw [← Function.comp_def, Set.range_comp, hf.range_eq, Set.image_univ]

lemma affineHeight_const [Nonempty ι] (a : K) :
    affineHeight (fun _ : ι ↦ a) = height a := by
  unfold height
  exact affineHeight_congr (by simp)

lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())

lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)

lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _

lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]

lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a

@[simp] lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)

@[simp] lemma affineHeight_one : affineHeight (1 : ι → K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)

end Reindex

section Scaling

variable {x : ι → K}

lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb

lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹

lemma affineHeight_ratios (hx : (Set.range x).Finite) {i : ι} (h : x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x := by
  rw [affineHeight_of_one ⟨i, div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)

end Scaling

section Powers

@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]

lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]

lemma height_eq_zero_of_pow_eq_one {a : K} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    height a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)

end Powers

namespace Emb

structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩

lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩

lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩

lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩

lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost

end Budget

lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩

lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_sumElim_le {y : κ → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y := by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))

lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)

lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))

lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))

lemma affineHeight_sub_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y) := by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)

lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const

lemma height_div_le (a b : K) : height (a / b) ≤ height a + height b := by
  rw [div_eq_mul_inv, ← height_inv b]
  exact height_mul_le a _

lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const

@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const

lemma height_sub_le (a b : K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const

lemma affineHeight_pow_le (hx : (Set.range x).Finite) (n : ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _

lemma affineHeight_prod_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s, x j i) ≤ ∑ j ∈ s, affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i

lemma affineHeight_sum_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s, x j i) ≤ log s.card + ∑ j ∈ s, affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f := fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))

lemma height_prod_le (s : Finset ι) (x : ι → K) :
    height (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)

lemma height_sum_le (s : Finset ι) (x : ι → K) :
    height (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)

lemma affineHeight_sum_le_joint {x : ι → κ → K}
    (hx : (Set.range (Function.uncurry x)).Finite) (s : Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s, x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i, j))

lemma height_sum_le_joint (hx : (Set.range x).Finite) (s : Finset ι) :
    height (∑ i ∈ s, x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)

lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))

lemma affineHeight_sigma_le [Fintype κ] {J : κ → Type*} {x : (Σ j, J j) → K}
    (hx : (Set.range x).Finite) :
    affineHeight x ≤ ∑ j, affineHeight (fun i ↦ x ⟨j, i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_, Finset.mem_univ _, i.2, rfl⟩)

lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)

end Arithmetic

section

variable (v : Emb K)

lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)

lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩

lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)

lemma le_norm_map (f : K →+* ℂ) {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none, f⟩ ha

lemma abs_log_norm_map_le (f : K →+* ℂ) (a : K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none, f⟩ a

end

lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, ite_eq_left rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, ite_eq_right ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne

lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i

end OAI.NumberTheory.Transcendence.Arith
end
end
end
