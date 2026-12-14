import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part005RootGrid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part010Laurent
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part030Selection
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part031Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Extension
section

/-!
# Positive extension of linear functionals

For a family of lower bounds closed under addition and containing the positivity constraints,
feasibility at an order unit suffices for the existence of a linear functional.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

variable {ι : Type*} {π : ι → Place}

private theorem normalized {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : PointedCone ℝ E) (u : E)
    (cofinal : ∀ x, ∃ c : ℝ, c • u + x ∈ K)
    (consistent : ∀ c : ℝ, c • u ∈ K → 0 ≤ c) :
    ∃ M : E →ₗ[ℝ] ℝ, M u = 1 ∧ ∀ x ∈ K, 0 ≤ M x := by
  have hu : u ≠ 0 := by
    intro h
    have h' := consistent (-1) (by rw [h, smul_zero]; exact K.zero_mem)
    exact (neg_neg_of_pos zero_lt_one).not_ge h'
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton u 1 hu
  have hn (x : f.domain) (hx : (x : E) ∈ K) : 0 ≤ f x := by
    obtain ⟨x, h⟩ := x
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    unfold f LinearPMap.mkSpanSingleton
    rw [LinearPMap.mkSpanSingleton'_apply]
    simpa using consistent c hx
  have hd (x) : ∃ y : f.domain, (y : E) + x ∈ K := by
    obtain ⟨c,hc⟩ := cofinal x
    exact ⟨⟨_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩⟩, hc⟩
  obtain ⟨M, hM, hK⟩ := riesz_extension K f hn hd
  exact ⟨M, (hM ⟨u,Submodule.mem_span_singleton_self _⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self ..), hK⟩

/--
Suppose we have additive feasibility tests.

* All nonnegative functions pass.
* Absolute logs are bounded against the arch indicator, modulo tests.
* The negative of the arch indicator does not pass.

Then we get a mean nonnegative on passing Light tests.
-/
theorem extension (π : ι → Place) (ok : (ι → ℝ) → Prop)
    (positive : ∀ {f}, (∀ i, 0 ≤ f i) → ok f)
    (add : ∀ {f g}, ok f → ok g → ok (fun i => f i + g i))
    (bound : ∀ x : ℂ, ∃ c, ok (fun i => c * (π i).a - |(π i).log x|))
    (consistent : ¬ ok (fun i => -(π i).a)) :
    ∃ M : (ι → ℝ) →ₗ[ℝ] ℝ, M (fun i => (π i).a) = 1 ∧
      ∀ {f}, LogBoundedOn π f → ok f → 0 ≤ M f := by
  have mono {f g} (hf : ok f) (hfg : ∀ i, f i ≤ g i) : ok g := by
    simpa only [add_sub_cancel] using
      add hf (positive (fun i => sub_nonneg.mpr (hfg i)))
  have times {f} (hf : ok f) (n : ℕ) : ok (fun i => n * f i) := by
    induction n with
    | zero => exact positive (fun i => by simp)
    | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul] using add ih hf
  let unit i := (π i).a

  have bdd {f} (hf : LogBoundedOn π f) :
      ∃ c, ok (fun i => c * unit i - |f i|) := by
    induction hf with
    | a => exact ⟨1, positive (fun i => by simp [unit, abs_of_nonneg (π i).a_nonneg])⟩
    | log x => exact bound x
    | add _ _ ih jh =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨d,hd⟩ := jh
      refine ⟨c+d, mono (add hc hd) (fun i => ?_)⟩
      rw [add_mul, sub_add_sub_comm]
      exact sub_le_sub_left (abs_add_le ..) _
    | const_mul c _ ih =>
      obtain ⟨n, hn⟩ := exists_nat_ge |c|
      obtain ⟨d, hd⟩ := ih
      refine ⟨n*d, mono (times hd n) (fun i => ?_)⟩
      rw [mul_sub, ← mul_assoc, abs_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hn (abs_nonneg _)) _
    | smaller _ h ih =>
      obtain ⟨c,hc⟩ := ih
      exact ⟨c,mono hc (fun i => sub_le_sub_left (h i) _)⟩

  -- Conify: c ≥ 0 arbitrary, c • f is ok up to a fixed additive deficit.
  let L : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | LogBoundedOn π f}
      zero_mem' := LogBoundedOn.zero
      , add_mem' := LogBoundedOn.add
      smul_mem' := LogBoundedOn.const_mul }
  let K : PointedCone ℝ L :=
    { carrier := {f | ∃ d, ∀ c, 0 ≤ c → ok (fun i => d * unit i + c * f.val i)}
      zero_mem' := ⟨0, fun _ _ => positive (fun i => by simp)⟩
      , add_mem' := by
        rintro f g ⟨d, hd⟩ ⟨e, he⟩
        exact ⟨d+e, fun c hc => mono (add (hd c hc) (he c hc))
          (fun i => by simp only [Submodule.coe_add, Pi.add_apply]; exact (by ring : _ = _).le)⟩
      smul_mem' := by
        rintro a f ⟨d, hd⟩
        exact ⟨d, fun c hc => mono (hd (c*a.val) (mul_nonneg hc a.property))
          (fun i => by rw [mul_assoc]; exact le_rfl)⟩ }

  have mem (f : L) (hf : ok f.val) : f ∈ K := by
    obtain ⟨d,hd⟩ := bdd f.property
    refine ⟨d, fun c hc => mono (add hd (times hf ⌊c⌋₊)) (fun i => ?_)⟩
    have hle := (abs_mul (⌊c⌋₊ - c : ℝ) (f.val i)).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) <| by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hc))]
        linarith only [Nat.lt_floor_add_one c])
    linarith only [(le_abs_self _).trans hle]
  let u : L := ⟨unit, LogBoundedOn.a⟩
  have co (f : L) : ∃ c : ℝ, c • u + f ∈ K := by
    obtain ⟨d,hd⟩ := bdd f.property
    exact ⟨d, mem _ (mono hd (fun i => add_le_add le_rfl (neg_abs_le _)))⟩
  have pc (c : ℝ) (hc : c • u ∈ K) : 0 ≤ c := by
    obtain ⟨d,hd⟩ := hc
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_ge ((1+d)/(-c))
    rw [div_le_iff₀ (neg_pos.mpr h)] at hn

    apply consistent
    refine mono (hd n (Nat.cast_nonneg _)) (fun i => ?_)
    change d * unit i + n * (c * unit i) ≤ -unit i
    rw [← mul_assoc, ← add_mul, ← neg_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (π i).a_nonneg

  obtain ⟨m,hmu,hmp⟩ := normalized K u co pc
  obtain ⟨M,hM⟩ := m.exists_extend
  have he (x) : M x.val = m x := DFunLike.congr_fun hM x
  exact ⟨M, (he u).trans hmu, fun {_} hf h =>
    (hmp _ (mem ⟨_,hf⟩ h)).trans_eq (he _).symm⟩

end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Evaluation
section

/-!
# Evaluation on a transcendence basis

Extend a weighted polynomial estimate to a full transcendence basis. Finite Fourier projection
first bounds a coefficient by an evaluation, then gives a bound at an algebraically independent
tuple.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open PolynomialGap Metric IntermediateField MvPolynomial

section
variable {ι : Type}

structure Window (a : ι → ℂ) (B : Set (ι → ℂ)) (C p : ℝ) where
  cost : 0 ≤ C
  frac : p ∈ Set.Icc 0 1
  I : Type
  b : I → ℂ
  tb : IsTranscendenceBasis ℚ b
  sub : Set.range a ⊆ Set.range b
  test (P : MvPolynomial I ℤ) (hp : P ≠ 0) :
    ∃ σ τ : Arch, (∀ i, ‖σ (b i)‖ ≤ Real.exp C) ∧ (∀ i, ‖τ (b i)‖ ≤ Real.exp C) ∧
      (σ ∘ a) ∈ B ∧
      0 ≤ p * (Place.arch σ).log (aeval b P) + (1-p) * (Place.arch τ).log (aeval b P)
end

namespace Window

variable {ι κ : Type}

-- Enlarge from coefficients to points recovering chosen independent variables.
lemma thicken (P : MvPolynomial ι ℂ) (d : ι →₀ ℕ) (b : ι → ℂ) :
    ∃ x : ι → ℂ, (∀ i, ‖x i‖ ≤ 2) ∧ ‖coeff d P‖ ≤ ‖eval x P‖ ∧
      ∀ i, b i ∈ (ℚ⟮x i⟯).acl := by
  obtain ⟨z,hz,hle⟩ := P.exists_root_norm_ge_coeff d LinearMap.id
  choose n hn using fun i => exists_nat_gt ‖b i‖
  let r i := b i / (n i : ℂ)
  let u i := Polynomial.C (z i) + Polynomial.X * Polynomial.C (r i)
  let q : Polynomial ℂ := aeval u P
  have e t : q.eval t = eval (fun i => z i + t * r i) P := by
    change ((Polynomial.aeval t).comp (aeval u)) P = _
    simp [comp_aeval, u, aeval_eq_eval, mul_comm _ t]
  obtain ⟨t, ht, hh⟩ := q.exists_root_norm_ge_coeff 0 LinearMap.id
  let x i := z i + t * r i
  have pn i : (0:ℝ) < n i := lt_of_le_of_lt (norm_nonneg _) (hn i)
  refine ⟨x, fun i => ?_, hle.trans ?_, fun i => ?_⟩
  · have hr : ‖r i‖ ≤ 1 := by
      simpa [r] using (div_le_one (pn i)).mpr (hn i).le
    exact (norm_add_le ..).trans <| by
      rw [(hz i).norm_eq_one, norm_mul, ht.norm_eq_one, one_mul, ← one_add_one_eq_two]
      exact add_le_add le_rfl hr
  · simpa [Polynomial.coeff_zero_eq_eval_zero, e] using hh
  · let K := (ℚ⟮x i⟯).acl
    have m {w : ℂ} (h : IsOfFinOrder w) : w ∈ K := mem_acl.mpr
      (IsAlgebraic.of_pow h.orderOf_pos (by rw [pow_orderOf_eq_one]; exact isAlgebraic_one))
    have hx : x i ∈ K := le_acl (ℚ⟮x i⟯) (mem_adjoin_simple_self ℚ _)
    have ht0 : t ≠ 0 := norm_pos_iff.mp (by rw [ht.norm_eq_one]; norm_num)
    have en : (n i : ℂ) ≠ 0 := by exact_mod_cast (pn i).ne'
    have eb : (x i - z i) / t * (n i : ℂ) = b i := by
      simp [x, r, ht0, en]
    rw [← eb]
    exact K.mul_mem (K.div_mem (K.sub_mem hx (m (hz i))) (m ht)) (K.natCast_mem _)

lemma point_conjugacy {b : ι → ℂ} (h : IsTranscendenceBasis ℚ b)
    (σ : Arch) (x : ι → ℂ) (hx : ∀ i, σ (b i) ∈ (ℚ⟮x i⟯).acl) :
    ∃ τ : Arch, ∀ i, τ (b i) = x i := by
  have hσ : IsTranscendenceBasis ℚ (σ ∘ b) := by
    apply IsTranscendenceBasis.of_comp σ.symm.toAlgHom σ.symm.injective
    simpa [Function.comp_def]
  refine Fields.exists_equiv_tb h (tb_iff.mpr ⟨hσ.1.replace_singletons (fun i =>
    mem_acl.mp (hx i)), top_unique ?_⟩)
  rw [← (tb_iff.mp hσ).2, acl_le_acl, adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  exact acl_mono (adjoin.mono ℚ _ (Set.range x)
    (Set.singleton_subset_iff.mpr (Set.mem_range_self i))) (hx i)

lemma sum_eval {b : κ → ℂ} {a : ι → ℂ} (P : MvPolynomial (κ ⊕ ι) ℤ)
    (x : κ → ℂ) (s : ι → ℂ) (τ : Arch)
    (hτ : ∀ i, τ (Sum.elim b a i) = Sum.elim x s i) :
    eval x (MvPolynomial.map (aeval s).toRingHom (sumRingEquiv ℤ κ ι P)) =
      τ (aeval (Sum.elim b a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ih jh => rw [map_add, map_add, map_add, ih, jh, map_add, map_add]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih, map_mul, map_mul]
    rw [aeval_X, hτ]
    cases i <;> simp

lemma extend_test [Finite ι] {a : ι → ℂ} (ha : AlgebraicIndependent ℚ a)
    {b : κ → ℂ} (hb : IsTranscendenceBasis ℚ (Sum.elim b a))
    (P : MvPolynomial (κ ⊕ ι) ℤ) (hp : P ≠ 0) {R : ℝ} (hR : 2 ≤ R) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧
      ∀ s : ι → ℂ, AlgebraicIndependent ℚ s → (∀ i, ‖s i‖ ≤ R) →
        ∃ τ : Arch, τ ∘ a = s ∧ (∀ i, ‖τ (Sum.elim b a i)‖ ≤ R) ∧
          Real.log ‖aeval s Q‖ ≤ (Place.arch τ).log (aeval (Sum.elim b a) P) := by
  let P' := sumRingEquiv ℤ κ ι P
  have hP' : P' ≠ 0 := by simpa [P']
  obtain ⟨d,hd⟩ := (support_nonempty.mpr hP')
  have hn := mem_support_iff.mp hd
  refine ⟨_,hn,fun s hs hR' => ?_⟩
  obtain ⟨σ,hσ⟩ := Fields.exists_auto_ai ha hs
  obtain ⟨x,hx,hle,hb'⟩ := thicken (MvPolynomial.map (aeval s).toRingHom P') d (σ ∘ b)
  obtain ⟨τ,hτ⟩ := point_conjugacy hb σ (Sum.elim x s) (fun
    | .inl i => hb' i
    | .inr i => by
      simpa [hσ] using le_acl _ (mem_adjoin_simple_self ℚ (s i)))
  refine ⟨τ, funext fun i => hτ (.inr i), fun i => ?_, ?_⟩
  · rw [hτ]
    cases i with
    | inl i => exact (hx i).trans hR
    | inr i => exact hR' i
  have hs' : AlgebraicIndependent ℤ s := hs.restrictScalars (Int.cast_injective (α := ℚ))
  refine Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero_iff _ hs').mpr hn)) ?_
  exact ((congrArg norm (coeff_map (aeval s).toRingHom P' d)).symm.le.trans hle).trans
    (congrArg norm (sum_eval P x s τ hτ)).le

theorem of_family {t : Type} [Fintype t] {x : t → ℂ} {m : ℕ} {idx : Fin m → t}
    (S : Family x idx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      Nonempty (Window (x ∘ idx) (ball (x ∘ idx) (S.r n)) C ((S.k n : ℝ)^(-(1-S.ξ)))) := by
  obtain ⟨T,hT⟩ := exists_tb_sum S.indep
  have hb : IsTranscendenceBasis ℚ (Sum.elim ((↑) : T → ℂ) (x ∘ idx)) := by
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm ..) ?_).mpr hT
    funext i
    cases i <;> rfl
  let C := max (‖x‖+1) S.R
  have hnear : ‖x‖ + 1 ≤ C := le_max_left ..
  have hfar : S.R ≤ C := le_max_right ..
  have hC : 0 ≤ C := (zero_le_one.trans S.hR).trans hfar
  have hCe := Real.add_one_le_exp C
  have ce : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans hCe
  refine ⟨C, hC, fun n => ?_⟩
  let p := (S.k n : ℝ)^(-(1-S.ξ))
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (S.k_large n).trans' (by decide : 1 ≤ 2))
      (neg_nonpos.mpr (sub_nonneg.mpr S.hξ.2.le))⟩
  refine ⟨⟨hC, hp, _, _, hb,
    Set.range_subset_iff.mpr (fun i => ⟨.inr i,rfl⟩), fun P hP => ?_⟩⟩
  obtain ⟨Q,hQ,h⟩ := extend_test S.indep hb P hP
    (show 2 ≤ Real.exp C by linarith only [hCe,hfar,S.hR])
  obtain ⟨s,hs,asi,u,hu,aui,hQ'⟩ := (S.sheet n).test Q hQ
  have sb : ‖S.w n s‖ ≤ Real.exp C := by
    have le : dist (S.w n s) x ≤ 1 := ((S.sheet n).close s hs).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    linarith only [le, norm_sub_norm_le (S.w n s) x, dist_eq_norm_sub (S.w n s) x,
      hnear,ce]
  obtain ⟨σ,eσ,hσ,lσ⟩ := h s asi (fun i => by
    rw [← (S.sheet n).base s hs]
    exact (norm_le_pi_norm _ (idx i)).trans sb)
  obtain ⟨τ,_,hτ,lτ⟩ := h u aui (fun i =>
    (norm_le_pi_norm _ _).trans ((mem_ball_zero_iff.mp hu).le.trans (hfar.trans ce)))
  exact ⟨σ,τ,hσ,hτ,eσ.symm ▸ hs,
    ((Nat.cast_nonneg _).trans hQ').trans (add_le_add
      (mul_le_mul_of_nonneg_left lσ hp.1)
      (mul_le_mul_of_nonneg_left lτ (sub_nonneg.mpr hp.2)))⟩

end Window
end OAI.NumberTheory.Transcendence.Schanuel.Places

end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Valuations
section

/-! # Detecting the integer polynomial ring by nonarchimedean places

We use Gauss absolute-value extension for the multiplicity absolute
values at primes in a UFD.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open IntermediateField MvPolynomial UniqueFactorizationMonoid

-- Turn the prime multiplicity into an absolute value.
def cost : ℕ∞ → ℝ
  | (n : ℕ) => (2:ℝ)⁻¹ ^ n
  | ⊤ => 0

lemma cost_strict : StrictAnti cost := by
  intro m n h
  cases m with
  | top => exact absurd h (not_lt.mpr le_top)
  | coe m =>
    cases n with
    | top => unfold cost; positivity
    | coe n =>
      simp only [cost]
      exact pow_lt_pow_right_of_lt_one₀
        (by norm_num) (by norm_num) (by exact_mod_cast h)

lemma cost_nonneg (n) : 0 ≤ cost n := cost_strict.antitone le_top
lemma cost_one (n) : cost n ≤ 1 := (cost_strict.antitone (zero_le : 0 ≤ n)).trans_eq (pow_zero _)

lemma cost_add (m n) : cost (m+n) = cost m * cost n := by
  have coe (k : ℕ) : cost k = (2:ℝ)⁻¹ ^ k := rfl
  cases m <;> cases n <;> simp [← Nat.cast_add, coe, show cost ⊤ = 0 from rfl, pow_add]

lemma ratio_range {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (i : R →+* ℂ) (hi : Function.Injective i)
    (z : ℂ) (x y : R) (hy : y ≠ 0) (e : z * i y = i x)
    (test : ∀ v : FinitePlace, (∀ r, v.abv (i r) ≤ 1) → v.abv z ≤ 1) :
    ∃ r, i r = z := by
  suffices y ∣ x by
    obtain ⟨r,rfl⟩ := this
    exact ⟨r, mul_right_cancel₀ ((map_ne_zero_iff _ hi).mpr hy)
      (by rw [e, map_mul, mul_comm])⟩
  refine (dvd_iff_emultiplicity_le hy).mpr fun p hp => ?_
  let f r := cost (emultiplicity p r)
  have ha : IsNonarchimedean f := fun _ _ =>
    (cost_strict.antitone min_le_emultiplicity_add).trans_eq cost_strict.antitone.map_min
  let v : AbsoluteValue R ℝ := {
    toFun := f
    map_mul' := fun _ _ => by unfold f; rw [emultiplicity_mul hp, cost_add]
    nonneg' := fun _ => cost_nonneg _
    eq_zero' := fun r => ⟨fun h => by
      by_contra hr
      exact finiteMultiplicity_iff_emultiplicity_ne_top.mp (.of_prime_left hp hr)
        (cost_strict.injective h), by rintro rfl; unfold f; rw [emultiplicity_zero_right]; rfl⟩
    , add_le' := fun r s => (ha r s).trans <| max_le
      (le_add_of_nonneg_right (cost_nonneg _))
      (le_add_of_nonneg_left (cost_nonneg _)) }
  obtain ⟨w, hw, eq⟩ := Gauss.exists_abs_extension i hi v ha
  have hz : w z ≤ 1 := by
    by_contra! h
    exact h.not_ge (test ⟨w, hw, z, h⟩ (fun r => (eq r).trans_le (cost_one _)))
  by_contra! h
  apply (cost_strict h).not_ge
  change v x ≤ v y
  rw [← eq, ← eq y, ← e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) hz

theorem is_poly {ι : Type} {b : ι → ℂ} (ai : AlgebraicIndependent ℚ b)
    {z : ℂ} (hz : z ∈ adjoin ℚ (Set.range b))
    (test : ∀ v : FinitePlace, (∀ i, v.abv (b i) ≤ 1) → v.abv z ≤ 1) :
    ∃ P : MvPolynomial ι ℤ, aeval b P = z := by
  let R := MvPolynomial ι ℤ
  let i : R →+* ℂ := (aeval b).toRingHom
  have hi : Function.Injective i := ai.restrictScalars (Int.cast_injective (α := ℚ))
  have ix j : i (X j) = b j := aeval_X ..
  let f : FractionRing R →+* ℂ := IsFractionRing.lift hi
  have feq r : f (algebraMap R _ r) = i r := IsFractionRing.lift_algebraMap hi r
  let K : IntermediateField ℚ ℂ := f.fieldRange.toIntermediateField
    (fun q => by rw [eq_ratCast]; exact ⟨_, map_ratCast f q⟩)
  have le : adjoin ℚ (Set.range b) ≤ K :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr (fun j => ⟨_,(feq _).trans (ix j)⟩))
  obtain ⟨z',rfl⟩ := le hz
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective R z'
  have ny : y ≠ 0 := nonZeroDivisors.ne_zero hy
  refine ratio_range i hi _ x y ny ?_ (fun v h => test v (fun j => ix j ▸ h _))
  rw [map_div₀, feq, feq, div_mul_cancel₀ _ ((map_ne_zero_iff i hi).mpr ny)]

end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Invariance
section

/-!
# Translation invariant averaging

Equivariant version of the extension principle for a vertical
abelian action. Just average the solution, using an invariant mean.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

variable {A : Type*} [AddCommMonoid A]

namespace Stationary

def scoreSystem (A : Type*) [AddCommMonoid A] : ThermalPrice.ScoreSystem A A where
  shift := (· + ·)
  base := zero_add
  compose := add_assoc
  score := ⊥
  stable := by
    rintro f (rfl : f = 0) a
    exact rfl
  win := by
    rintro f (rfl : f = 0)
    exact ⟨0, le_rfl⟩

lemma telescope {f : A → ℝ} (c : ℝ) (hf : ∀ a, |f a| ≤ c) (a : A) :
    (scoreSystem A).ScoreApprox (fun b => f (a+b) - f b) := by
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (2*c/ε))
  obtain ⟨hn0,hn⟩ := max_lt_iff.mp hn
  have hn' := (div_lt_iff₀ he).mp hn
  have : NeZero n := ⟨(Nat.cast_pos.mp hn0).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, fun i => i.val • a,
    0, rfl, fun x => ?_⟩
  simp only [scoreSystem, ← add_assoc, ← succ_nsmul', Pi.zero_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => f ((i+1) • a + x) - f (i • a + x)),
    Finset.sum_range_sub (fun i => f (i • a + x)), zero_smul, zero_add]
  linarith only [hn', (abs_le.mp (hf (n • a + x))).1, (abs_le.mp (hf x)).2]

lemma positive {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : (scoreSystem A).ScoreApprox f :=
  fun _ he => ⟨Unit, inferInstance, inferInstance, fun _ => 0, 0, rfl,
    fun _ => Finset.sum_nonneg fun _ _ => add_nonneg (h _) he.le⟩

/-- Invariant mean on bounded functions. -/
theorem invariant (A : Type*) [AddCommMonoid A] :
    ∃ U : (A → ℝ) →ₗ[ℝ] ℝ, U (fun _ => 1) = 1 ∧
      ∀ {f : A → ℝ} (_ : ∃ c, ∀ a, |f a| ≤ c),
      ((∀ a, 0 ≤ f a) → 0 ≤ U f) ∧
      ∀ a, U (fun b => f (a+b)) = U f := by
  let π (_ : A) := Place.arch 1
  have hb {f : A → ℝ} (c : ℝ) (h : ∀ a, |f a| ≤ c) : LogBoundedOn π f :=
    ((ArchLogBounded.const c).comp _).mono_abs h
  obtain ⟨U,hu,hU⟩ := extension π (scoreSystem A).ScoreApprox positive (scoreSystem A).add
    (fun x => ⟨|(Place.arch 1).log x|, positive (fun a => by simp [π])⟩)
    (fun h => by
      obtain ⟨I,_,_,_,g,hg,k⟩ := h (1/2) (by norm_num)
      obtain ⟨x,hx⟩ := (scoreSystem A).win hg
      exact (hx.trans (k x)).not_gt
        (Finset.sum_neg (fun _ _ => by norm_num [π]) Finset.univ_nonempty))
  refine ⟨U, hu, ?_⟩
  rintro f ⟨c,hc⟩
  refine ⟨fun h => hU (hb c hc) (positive h), fun a => ?_⟩
  have le {g : A → ℝ} (hg : ∀ b, |g b| ≤ c) : U g ≤ U (fun b => g (a+b)) := by
    rw [← sub_nonneg, ← mean_sub]
    exact hU ((hb c (fun _ => hg _)).sub (hb c hg)) (telescope c hg a)
  refine (le hc).antisymm' ?_
  simpa only [mean_neg, neg_le_neg_iff] using
    le (g := fun b => -f b) (fun b => by simpa using hc b)

end Stationary

variable {ι : Type*}

/-- Stationary version of `extension`. -/
theorem stationary_extension (π : ι → Place) (ok : (ι → ℝ) → Prop)
    (positive : ∀ {f}, (∀ i, 0 ≤ f i) → ok f)
    (add : ∀ {f g}, ok f → ok g → ok (fun i => f i + g i))
    (bound : ∀ x : ℂ, ∃ c, ok (fun i => c * (π i).a - |(π i).log x|))
    (consistent : ¬ ok (fun i => -(π i).a))
    (shift : A → ι → ι)
    (vertical : ∀ a i, π (shift a i) = π i)
    (compose : ∀ a b i, shift a (shift b i) = shift (a+b) i)
    (stable : ∀ {f}, ok f → ∀ a, ok (fun i => f (shift a i))) :
    ∃ M : (ι → ℝ) →ₗ[ℝ] ℝ, M (fun i => (π i).a) = 1 ∧
      (∀ {f}, LogBoundedOn π f → ok f → 0 ≤ M f) ∧
      ∀ a {f}, LogBoundedOn π f → M (fun i => f (shift a i)) = M f := by
  obtain ⟨m,hm,mp⟩ := extension π ok positive add bound consistent
  obtain ⟨U,u1,hu⟩ := Stationary.invariant A
  let push := LinearMap.pi fun a => m.comp (LinearMap.funLeft ℝ ℝ (shift a))
  have light {f} (hf : LogBoundedOn π f) (a : A) : LogBoundedOn π (fun i => f (shift a i)) := by
    simpa only [vertical] using hf.comp (shift a)
  have bdd {f} (hf : LogBoundedOn π f) : ∃ c, ∀ a, |push f a| ≤ c := by
    obtain ⟨g,hg,-,hh⟩ := hf.exists_global
    refine ⟨m (fun i => g (π i)), fun a => ?_⟩
    change |m (fun i => f (shift a i))| ≤ _
    refine abs_le'.mpr ⟨?_,?_⟩
    · rw [← sub_nonneg, ← mean_sub]
      exact mp ((hg.comp π).sub (light hf a)) (positive fun i => by
        simpa [vertical] using (abs_le'.mp (hh (shift a i))).1)
    · rw [← mean_neg, ← sub_nonneg, ← mean_sub]
      exact mp ((hg.comp π).sub (light hf a).neg) (positive fun i => by
        simpa only [vertical, sub_nonneg] using (abs_le'.mp (hh (shift a i))).2)
  refine ⟨U.comp push, ?_, fun {f} hf h => ?_, fun a {f} hf => ?_⟩
  · change U (fun a => m (fun i => (π (shift a i)).a)) = 1
    simp only [vertical, hm, u1]
  · exact (hu (bdd hf)).1 (fun a => mp (light hf a) (stable h a))
  · change U (fun b => m (fun i => f (shift a (shift b i)))) = _
    simp only [compose]
    exact (hu (bdd hf)).2 a

end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Mean
section

/-!
# Means with prescribed mass

Average over a finite family of automorphisms fixing the base. Field norms and the
nonarchimedean integrality test reduce feasibility to integer polynomial tests.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

def archLift : (Arch → ℝ) →ₗ[ℝ] Place → ℝ where
  toFun f
    | .arch σ => f σ
    | .fin _ => 0
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

def finLift : (FinitePlace → ℝ) →ₗ[ℝ] Place → ℝ where
  toFun f
    | .arch _ => 0
    | .fin v => f v
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

lemma lightLift {f} (h : ArchLogBounded f) : Light (archLift f) :=
  (light_iff _).mpr ⟨h,LogBoundedOn.zero⟩

lemma meanLift (μ : Law) (f) : μ.mean (archLift f) = μ.arch f := by
  change μ.arch f + μ.fin (fun _ => 0) = _
  rw [mean_zero, add_zero]

lemma requestLaw (ok : (Place → ℝ) → Prop)
    (positive : ∀ {f}, (∀ i, 0 ≤ f i) → ok f)
    (add : ∀ {f g}, ok f → ok g → ok (fun i => f i + g i))
    (log : ∀ x : ℂ, ok (fun i => i.log x))
    (bound : ∀ x : ℂ, ∃ c, ok (fun i => c * i.a - |i.log x|))
    (consistent : ¬ ok (fun i => -i.a)) :
    ∃ μ : Law, ∀ {f}, Light f → ok f → 0 ≤ μ.mean f := by
  obtain ⟨M,hM,hp⟩ := extension id ok positive add bound consistent
  let A := M.comp archLift
  let F := M.comp finLift
  have e (f : Place → ℝ) :
      A (fun σ => f (.arch σ)) + F (fun v => f (.fin v)) = M f := by
    rw [show A _ + F _ = _ from (map_add M _ _).symm]
    congr 1
    funext v
    cases v with
    | arch σ => exact add_zero _
    | fin v => exact zero_add _
  refine ⟨⟨A,F, ?_, ?_, ?_, ?_⟩, fun {_} hf h => (hp hf h).trans_eq (e _).symm⟩
  · exact fun {_} hf h => hp (lightLift hf) (positive (fun
      | .arch σ => h σ
      | .fin _ => le_rfl))
  · exact fun {f} hf h => hp ((light_iff (finLift f)).mpr ⟨.zero,hf⟩) (positive (fun
      | .arch _ => le_rfl
      | .fin v => h v))
  · simpa [mean_zero] using (e Place.a).trans hM
  · intro x
    refine (e (fun i => i.log x)).trans (le_antisymm ?_ (hp (.log x) (log x)))
    simpa [mean_neg] using hp (.log x⁻¹) (log x⁻¹)

namespace Place

def twist (g : Arch) : Place → Place
  | .arch σ => .arch (σ * g)
  | .fin v => .fin {
    abv := v.abv.comp (f := g.toAlgHom.toRingHom) g.injective
    nonarch := fun x y => by
      change v.abv (g (x+y)) ≤ _
      rw [map_add]
      exact v.nonarch ..
    nontriv := by
      obtain ⟨z,hz⟩ := v.nontriv
      obtain ⟨x,rfl⟩ := g.surjective z
      exact ⟨x,hz⟩ }

@[simp] lemma twist_abv (v : Place) (g : Arch) (x : ℂ) :
    (v.twist g).abv x = v.abv (g x) := by cases v <;> rfl

@[simp] lemma twist_log (v : Place) (g : Arch) (x : ℂ) :
    (v.twist g).log x = v.log (g x) := by simp [log]

@[simp] lemma twist_a (v : Place) (g : Arch) :
    (v.twist g).a = v.a := by cases v <;> rfl

lemma log_prod (v : Place) {D : Type} [Fintype D] {f : D → ℂ} (hf : ∀ i, f i ≠ 0) :
    v.log (∏ i, f i) = ∑ i, v.log (f i) := by
  simp only [log, map_prod]
  exact Real.log_prod (fun i _ => (v.abv.pos (hf i)).ne')

end Place

namespace Window

open IntermediateField

variable {ι : Type} {a : ι → ℂ} {B : Set (ι → ℂ)} {C p : ℝ}
  (W : Window a B C p)

def Allows (v : Place) (r : ℝ) : Prop :=
  Box W.b C v ∧ (r = 0 ∨ ∃ σ, r = 1 ∧ v = .arch σ ∧ (σ ∘ a) ∈ B)

lemma twist {v r} (h : W.Allows v r) (g : Arch) (hg : ∀ i, g (W.b i) = W.b i) :
    W.Allows (v.twist g) r := by
  refine ⟨fun i => by simpa [hg] using h.1 i, ?_⟩
  rcases h.2 with h|⟨σ,rfl,rfl,hσ⟩
  · exact Or.inl h
  refine Or.inr ⟨σ * g,rfl,rfl, ?_⟩
  have e : (σ * g) ∘ a = σ ∘ a := by
    funext i
    obtain ⟨j,hj⟩ := W.sub (Set.mem_range_self i)
    simp only [Function.comp_apply, AlgEquiv.mul_apply, ← hj, hg]
  rwa [e]

-- Taking a norm to descend an obstruction
lemma conjugates (x : ℂ) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (g : D → Arch),
      (∀ d i, g d (W.b i) = W.b i) ∧
      (∏ d, g d x) ∈ adjoin ℚ (Set.range W.b) := by
  let K := adjoin ℚ (Set.range W.b)
  have : Algebra.IsAlgebraic K ℂ := W.tb.isAlgebraic_field
  let L := K⟮x⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  let D := L →ₐ[K] ℂ
  choose g hg using fun d : D => Fields.exists_extend_adjoin (Set.finite_singleton x) d
  refine ⟨D, inferInstance, ⟨L.val⟩, fun d => (g d).restrictScalars ℚ, fun d i => ?_, ?_⟩
  · exact (g d).commutes ⟨_, subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  · let y : L := ⟨x, mem_adjoin_simple_self K x⟩
    have en : (Algebra.norm K y : ℂ) = ∏ d, g d x :=
      (Algebra.norm_eq_prod_embeddings K ℂ y).trans
        (Finset.prod_congr rfl (fun d _ => (hg d y).symm))
    exact en ▸ (Algebra.norm K y).property

lemma consistent {x : ℂ} (hx : x ≠ 0) {t c : ℝ}
    (h : ∀ v r, W.Allows v r → v.log x + t * (r - p * v.a) ≤ c * v.a) :
    0 ≤ c := by
  obtain ⟨D,_,_,g,hg,mem⟩ := W.conjugates x
  let z := ∏ d, g d x
  have gn (d) : g d x ≠ 0 := (map_ne_zero _).mpr hx
  have nz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun d _ => gn d)
  let N : ℝ := Fintype.card D
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have bound v r (hw : W.Allows v r) :
      v.log z ≤ N * (c * v.a - t * (r - p * v.a)) := by
    rw [v.log_prod gn]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun d _ => ?_)).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])
    exact le_sub_iff_add_le.mpr (by simpa using h _ _ (W.twist hw _ (hg d)))
  have test (v : FinitePlace) (hv : ∀ i, v.abv (W.b i) ≤ 1) : v.abv z ≤ 1 := by
    have hw : W.Allows (.fin v) 0 := ⟨fun i => by simpa using hv i, Or.inl rfl⟩
    simpa using ((Place.fin v).abv_le_exp_iff nz _).mpr (bound _ _ hw)
  obtain ⟨P,hP⟩ := is_poly W.tb.1 mem test
  have pne : P ≠ 0 := by rintro rfl; exact nz (hP.symm.trans (map_zero _))
  obtain ⟨σ,τ,hσ,hτ,near,high⟩ := W.test P pne
  rw [hP] at high
  have hs : W.Allows (.arch σ) 1 :=
    ⟨fun i => by simpa using hσ i, Or.inr ⟨σ,rfl,rfl,near⟩⟩
  have ht : W.Allows (.arch τ) 0 :=
    ⟨fun i => by simpa using hτ i, Or.inl rfl⟩
  refine nonneg_of_mul_nonneg_right ?_ pos
  refine (high.trans (add_le_add
    (mul_le_mul_of_nonneg_left (bound _ _ hs) W.frac.1)
    (mul_le_mul_of_nonneg_left (bound _ _ ht) (sub_nonneg.mpr W.frac.2)))).trans_eq ?_
  simp only [Place.a_arch]
  ring

include W in
theorem spread {J : Type} [Fintype J] [Nonempty J] (g : J → Arch)
    (hg : ∀ j i, g j (a i) = a i) :
    ∃ μ : Law, Supports μ a C ∧
      ∀ T : Set Arch, (∀ σ : Arch, (σ ∘ a) ∈ B → ∃ j, σ * g j ∈ T) →
        p / Fintype.card J ≤ μ.mass T := by
  let N : ℝ := Fintype.card J
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos

  let ok (f : Place → ℝ) :=
    ∃ x : ℂ, x ≠ 0 ∧ ∃ t, ∀ v r, W.Allows v r →
      v.log x + t * (r - p * v.a) ≤ ∑ j, f (v.twist (g j))
  have nonneg {f} (h : ∀ v, Box a C v → 0 ≤ f v) : ok f := by
    refine ⟨1,one_ne_zero,0, fun v r hw => ?_⟩
    rw [Place.log_one, zero_mul, zero_add]
    refine Finset.sum_nonneg fun j _ => h _ (fun i => ?_)
    rw [Place.twist_a, Place.twist_abv, hg]
    obtain ⟨k,hk⟩ := W.sub (Set.mem_range_self i)
    rw [← hk]
    exact hw.1 k
  have add {f f'} : ok f → ok f' → ok (fun v => f v + f' v) := by
    rintro ⟨x,hx,t,h⟩ ⟨y,hy,u,h'⟩
    refine ⟨x*y,mul_ne_zero hx hy,t+u,fun v r hw => ?_⟩
    rw [Place.log_mul _ hx hy, add_mul, add_add_add_comm, Finset.sum_add_distrib]
    exact add_le_add (h _ _ hw) (h' _ _ hw)
  have log (x : ℂ) : ok (fun v => v.log x) := by
    by_cases hx : x = 0
    · exact nonneg (f := fun v => v.log x) (fun _ _ => by simp [hx])
    have n (j) : g j x ≠ 0 := (map_ne_zero _).mpr hx
    refine ⟨∏ j, g j x, Finset.prod_ne_zero_iff.mpr (fun j _ => n j), 0, fun v _ _ => ?_⟩
    simp [v.log_prod n]
  have bound (x : ℂ) : ∃ c, ok (fun v => c * v.a - |v.log x|) := by
    choose c y n h using fun j => Box.order_unit W.tb W.cost (g j x)
    obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
    refine ⟨d,∏ j, y j, Finset.prod_ne_zero_iff.mpr (fun j _ => n j), 0, fun v r hw => ?_⟩
    rw [zero_mul,add_zero,v.log_prod n]
    refine Finset.sum_le_sum fun j _ => (h j v hw.1).trans ?_
    simp only [Place.twist_a, Place.twist_log]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right
      (hd (Set.mem_range_self j)) v.a_nonneg) _
  have con : ¬ ok (fun v => -v.a) := by
    rintro ⟨x,hx,t,h⟩
    refine (neg_neg_of_pos pos).not_ge (W.consistent hx (t := t) ?_)
    intro v r hw
    simpa [N] using h v r hw
  obtain ⟨μ,hμ⟩ := requestLaw ok (fun h => nonneg (fun v _ => h v)) add log bound con
  refine ⟨μ, fun hf h => hμ hf (nonneg h), fun T hT => ?_⟩

  let f := archLift (T.indicator (fun _ => 1))
  have hf : Light f := lightLift ((ArchLogBounded.const _).indicator T)
  have fn (v) : 0 ≤ f v := by
    cases v with
    | arch σ =>
      change 0 ≤ T.indicator (fun _ => 1) σ
      by_cases e : σ ∈ T <;> simp [e]
    | fin => exact le_rfl
  suffices ok (fun v => f v - p/N * v.a) by
    simpa [mean_sub, mean_const_mul, f, meanLift, Law.mass, N] using
      hμ (hf.sub (.const_mul _ .a)) this
  refine ⟨1,one_ne_zero,1,fun v r hw => ?_⟩
  rw [Place.log_one, zero_add, one_mul, Finset.sum_sub_distrib]
  simp only [Place.twist_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ pos.ne', sub_le_sub_iff_right]
  rcases hw.2 with rfl|⟨σ,rfl,rfl,h⟩
  · exact Finset.sum_nonneg (fun _ _ => fn _)
  obtain ⟨j,hj⟩ := hT σ h
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => fn _) (Finset.mem_univ j))
  exact (T.indicator_of_mem hj (fun _ => (1:ℝ))).ge

end Window
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Mass
section

/-!
# Lower bounds for the mass of a packet

Average over conjugates fixing the base to transfer a mass bound for a set of evaluations to the
prescribed packet.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open Orbit PolynomialGap Metric

variable {ι : Type} {m : ℕ}

section Orbit

open Arith.Elim Polynomial

variable {a : Fin m → ℂ} (ha : AlgebraicIndependent ℚ a) {H : ℕ}

include ha

lemma powers {z : ℂ} {k : ℕ} (hk : 0 < k) (hz : SizedRoot a H (z^k)) :
    ∃ s : Finset ℂ, s.card ≤ H * k ∧
      ∀ g : Arch, (∀ i, g (a i) = a i) → g z ∈ s := by
  obtain ⟨P,d,_,n,e⟩ := hz
  let Q := (atTuple a P).comp (X^k)
  have hQ : Q ≠ 0 := by
    intro h
    obtain h|⟨_,h⟩ := comp_eq_zero_iff.mp h
    · exact atTuple_ne ha n h
    exact hk.ne' (by simpa only [natDegree_X_pow, natDegree_C] using congrArg natDegree h)
  refine ⟨Q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans ?_), ?_⟩
  · rw [natDegree_comp, natDegree_X_pow]
    exact Nat.mul_le_mul_right _ ((natDegree_atTuple _ _).trans d)
  intro g hg
  rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot, eval_comp, eval_pow, eval_X,
    eval_atTuple, ← map_pow]
  let h := (g.restrictScalars ℤ).toAlgHom
  have eq : snoc a (g (z^k)) = fun i => h (snoc a (z^k) i) := by
    funext i; cases i
    · rfl
    · exact (hg _).symm
  rw [eq, ← MvPolynomial.comp_aeval, AlgHom.comp_apply,
    show MvPolynomial.aeval (snoc a _) P = 0 from e, map_zero]

lemma representatives [Fintype ι] {z : ι → ℂ} {D : ℕ}
    (hz : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ D ∧ SizedRoot a H (z i ^ k)) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (g : J → Arch),
      Fintype.card J ≤ (H * D)^Fintype.card ι ∧
      (∀ j i, g j (a i) = a i) ∧
      ∀ h : Arch, (∀ i, h (a i) = a i) → ∃ j, ∀ i, g j (z i) = h (z i) := by
  classical
  choose k pos le root using hz
  choose s bound mem using fun i => powers ha (pos i) (root i)
  let G := {g : Arch // ∀ i, g (a i) = a i}
  have : Nonempty G := ⟨1,fun _ => rfl⟩
  let f (g : G) (i) : s i := ⟨_,mem i g g.property⟩
  refine ⟨_, inferInstance, Nonempty.map f this, fun j => (Function.invFun f j).val, ?_,
    fun j => (Function.invFun f j).property, fun h hh => ⟨f ⟨h,hh⟩, fun i => ?_⟩⟩
  · rw [Fintype.card_pi, ← Finset.card_univ]
    refine Finset.prod_le_pow_card _ _ _ (fun i _ => ?_)
    rw [Fintype.card_coe]
    exact (bound i).trans (Nat.mul_le_mul_left H (le i))
  · exact congrArg Subtype.val (congrFun (Function.apply_invFun_apply (f := f)) i)

end Orbit

variable {t : Type} [Fintype t] {x : t → ℂ} {idx : Fin m → t}
  {S : Family x idx} {z y : Option ι → t} {n R : ℕ}
  (st : SheetOrbit S z y n R) (d : ℕ)

lemma center (S : Family x idx) (n : ℕ) : ((x ∘ idx)) ∈ ball ((x ∘ idx)) (S.r n) :=
  mem_ball_self (S.sheet n).radius

def tuple : t ⊕ Option ι → ℂ :=
  Sum.elim (S.w n ((x ∘ idx))) (fun i => Complex.exp (st.L ((x ∘ idx)) i / 2^d))

lemma root (i) : ∃ k : ℕ, 0 < k ∧ k ≤ 2^d ∧ SizedRoot ((x ∘ idx)) (S.H n) (tuple st d i ^ k) := by
  cases i with
  | inl i =>
    exact ⟨1, Nat.one_pos, Nat.one_le_pow _ _ (by decide),
      by rw [pow_one]; exact (S.sheet n).sizedRoot (center S n) i⟩
  | inr i =>
    refine ⟨_, pow_pos (by decide) d, le_rfl, ?_⟩
    simp only [tuple, Sum.elim_inr, ← Complex.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀ _ (pow_ne_zero d (by norm_num : (2:ℂ) ≠ 0)), st.exponential (center S n)]
    exact (S.sheet n).sizedRoot (center S n) _

lemma at_center (i) : S.w n ((x ∘ idx)) (idx i) = ((x ∘ idx)) i :=
  congrFun ((S.sheet n).base _ (center S n)) i

lemma cylinder (u) {σ θ : Arch} (e : ∀ i, σ (tuple st d i) = θ (tuple st d i))
    (hσ : σ ∈ packet st d u) : θ ∈ packet st d u := by
  have ew i : σ (S.w n ((x ∘ idx)) i) = θ (S.w n ((x ∘ idx)) i) := e (.inl i)
  have eq : θ ∘ ((x ∘ idx)) = σ ∘ ((x ∘ idx)) := by
    funext i
    change θ (((x ∘ idx)) i) = σ (((x ∘ idx)) i)
    rw [← at_center (S := S) (n := n), ew]
  refine ⟨eq.symm ▸ hσ.1, fun i => by rw [← ew, eq]; exact hσ.2.1 i, fun i => ?_⟩
  rw [eq, ← hσ.2.2 i]
  have split (k : ℤ) :
      Complex.exp ((st.L ((x ∘ idx)) i + (2 * (Real.pi : ℂ) * Complex.I) * (k:ℂ)) / 2^d) =
        tuple st d (.inr i) * tuple st d (.inr none) ^ k := by
    simp only [tuple, Sum.elim_inr, st.period (center S n), add_div, Complex.exp_add,
      ← Complex.exp_int_mul, div_mul_eq_mul_div, mul_comm (k:ℂ)]
  rw [split, map_mul, map_mul, map_zpow₀, map_zpow₀, e, e]

lemma lift [Fintype ι] (u) (σ : Arch) (hσ : (σ ∘ ((x ∘ idx))) ∈ ball ((x ∘ idx)) (S.r n)) :
    ∃ g : Arch, (∀ i, g (((x ∘ idx)) i) = ((x ∘ idx)) i) ∧ σ * g ∈ packet st d u := by
  obtain ⟨h,hw,he⟩ := st.loop u d
  obtain ⟨f,fw,fe⟩ := st.transport d hσ (S.indep.map' (f := σ.toAlgHom) σ.toAlgHom.injective)
  have w i : (f * h) (S.w n ((x ∘ idx)) i) = S.w n (σ ∘ ((x ∘ idx))) i := by
    rw [AlgEquiv.mul_apply, hw, fw]
  have e : (f * h) ∘ ((x ∘ idx)) = σ ∘ ((x ∘ idx)) := by
    funext i
    change (f * h) (((x ∘ idx)) i) = _
    rw [← at_center (S := S) (n := n), w]
    exact congrFun ((S.sheet n).base _ hσ) i
  refine ⟨σ⁻¹ * (f * h), fun i => ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, show (f * h) (((x ∘ idx)) i) = σ (((x ∘ idx)) i) from congrFun e i]
    simp
  rw [mul_inv_cancel_left]
  exact ⟨e.symm ▸ hσ, fun i => by rw [e,w],
    fun i => by rw [e, AlgEquiv.mul_apply, he, fe]⟩

-- Spread over all conjugates of the tuple. The estimate uses only
-- their number; polynomial in the two indicated parameters.
lemma spread [Fintype ι] {C p : ℝ}
    (W : Window ((x ∘ idx)) (ball ((x ∘ idx)) (S.r n)) C p) {k : ℕ}
    (hk : Fintype.card (t ⊕ Option ι) ≤ k) :
    ∃ μ : Law, Supports μ ((x ∘ idx)) C ∧
      ∀ u, p / (2 * S.H n * (2:ℝ)^d)^k ≤ μ.mass (packet st d u) := by
  obtain ⟨J,_,_,g,b,hg,rep⟩ := representatives S.indep (root st d)
  obtain ⟨μ,hs,mass⟩ := W.spread g hg
  refine ⟨μ, hs, fun u => le_trans ?_ (mass (packet st d u) ?_)⟩
  · refine div_le_div_of_nonneg_left W.frac.1 (Nat.cast_pos.mpr Fintype.card_pos) ?_
    have H := S.hH n
    exact_mod_cast b.trans ((Nat.pow_le_pow_right (by positivity) hk).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)) k))
  · intro σ hσ
    obtain ⟨h,fix,mem⟩ := lift st d u σ hσ
    obtain ⟨j,hj⟩ := rep h fix
    exact ⟨j,cylinder st d u (fun i => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hj]) mem⟩

theorem PacketBound.of_estimates : PacketBound := by
  constructor
  intro good hg ι t _ _ x m idx S z y
  obtain ⟨C,hC,win⟩ := Window.of_family S
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1 + (m + 1 + C)) (by norm_num : (1:ℝ) < 2)
  let k := max (l+1) (Fintype.card (t ⊕ Option ι))
  have lk : l+1 ≤ k := le_max_left ..
  refine ⟨k, by omega, fun n R st d => ?_⟩
  obtain ⟨W⟩ := win n
  obtain ⟨μ,supp,mass⟩ := spread st d W (k := k) (le_max_right ..)
  obtain ⟨ν,hν,eq,pres⟩ := hg μ
  refine ⟨ν,hν,fun i => ?_, fun u => ?_⟩
  · rw [eq]
    refine (Box.height supp hC S.indep ((S.sheet n).sizedRoot (center S n) i)).trans ?_
    have h : 1 ≤ (S.H n : ℝ) := by exact_mod_cast S.hH n
    calc
      _ ≤ (1 + (m + 1 + C)) * S.H n := by rw [add_mul 1, one_mul]; gcongr
      _ ≤ (2:ℝ)^l * S.H n := by gcongr
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        · norm_num
        · omega
        · exact le_self_pow₀ h (by omega)
  · refine (mass u).trans_eq (pres _ _ (Set.finite_range (tuple st d)) ?_).symm
    exact fun _ _ e => cylinder st d u (fun i => e _ (Set.mem_range_self i))

end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.AlgebraicClosure
section

/-!
# Extension to the algebraic closure

Compactness over number fields gives a single tight conic profile on the algebraic numbers. For
each integral tensor an embedding and an admissible price satisfy the lower bound.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

section

structure TightConic (v : Profile) : Prop where
  tight : v.Tight
  conic : PeriodRelations.Score.Conic v

abbrev alpha := qbar.toSubfield
abbrev AdmissiblePrice (P : Thermal 1) (v : Profile) (σ : Arch) :=
  ProfileBound P v σ alpha

/-- Bridge target for nonzero tensor. -/
def due (v : Profile) (L L' : Layout Plane X) (x : X → ℂ) (r : ℝ) :=
  2 * ice v L' x - ice v L x + r

structure Seed (v : Profile) : Prop extends TightConic v where
  prices (σ : Arch) : ∃ P, AdmissiblePrice P v σ
  weak {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X}
    {r : ℝ} (h : Move 1 L L' r) {x : X → ℂ} (hx : x ≠ 0)
    (integral : ∀ i, IsIntegral ℤ (x i)) :
    ∃ σ P, AdmissiblePrice P v σ ∧ due v L L' x r ≤ P.log L (σ ∘ x)

/-- Pointwise convergence on all nonempty finite tensor layouts. -/
def ProfileLimit {I : Type} (l : Filter I) (w : I → Profile) (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ),
    Tendsto (fun i => (w i).ρ L x) l (𝓝 (v.ρ L x))

variable {I : Type} {l : Filter I} {w : I → Profile} {v : Profile}

lemma ice_pos_exp [Finite X] [Nonempty X] (v : Profile) (L : Layout Plane X)
    {x : X → ℂ} (hx : x ≠ 0) : 0 < v.ρ L x :=
  zero_lt_one.trans_le (v.one_le L hx)

lemma ProfileLimit.ice [Finite X] [Nonempty X] (h : ProfileLimit l w v)
    (L : Layout Plane X) (x : X → ℂ) :
    Tendsto (fun i => ThermalPrice.ice (w i) L x) l (𝓝 (ThermalPrice.ice v L x)) := by
  by_cases hx : x = 0
  · simp [hx,ThermalPrice.ice,Profile.zero,tendsto_const_nhds]
  exact (h L x).log (ice_pos_exp v L hx).ne'

lemma ProfileLimit.log [Finite X] [Nonempty X] (h : ProfileLimit l w v)
    (L : Layout Plane X) (x : X → ℂ) :
    Tendsto (fun i => (w i).log L x) l (𝓝 (v.log L x)) :=
  (h.ice L x).div_const _

lemma TightConic.stable (h : TightConic v) : Stable v := by
  intro X _ _ L x z
  by_cases hx : x = 0
  · simp [hx,v.zero]
  rw [← v.rpow_log _ hx, ← v.rpow_log L hx]
  congr 1
  simpa [add_comm] using PeriodRelations.Score.Conic.log_translate h.conic L x id z

lemma TightConic.compact (u : Ultrafilter I) (hw : ∀ i, TightConic (w i)) :
    ∃ v, TightConic v ∧ ProfileLimit u w v := by
  obtain ⟨v,_,h⟩ := Profile.compact u w (fun h => .of_forall fun i => (hw i).tight.good.tp h)
  have hc : ProfileLimit u w v := h
  refine ⟨v, ⟨?_,?_⟩, h⟩
  · intro a b
    exact tendsto_nhds_unique_of_eventuallyEq (hc.log _ _) tendsto_const_nhds
      (.of_forall fun i => (hw i).tight a b)
  · intro S X _ _ L x p q a b ha hb
    exact le_of_tendsto_of_tendsto (hc.log _ _)
      (((hc.log _ _).const_mul _).add ((hc.log _ _).const_mul _))
      (.of_forall fun i => (hw i).conic L x p q ha hb)

end

variable {I : Type} {l : Filter I} {w : I → Profile} {v : Profile}

lemma friendly_limit [l.NeBot] (hw : ProfileLimit l w v)
    {k : I → Subfield ℂ} (cov : ∀ z ∈ alpha, ∀ᶠ i in l, z ∈ k i)
    {g : I → Arch} {σ : Arch} (agr : ∀ z ∈ alpha, ∀ᶠ i in l, g i z = σ z)
    {p : I → Thermal 1} {P} (hp : Tendsto p l (𝓝 P))
    (hf : ∀ᶠ i in l, ProfileBound (p i) (w i) (g i) (k i)) : AdmissiblePrice P v σ := by
  rw [Thermal.tendsto_iff] at hp
  constructor
  · intro X _ _ L x hx
    refine le_of_tendsto_of_tendsto (hp L _) ((hw L x).mul_const _) ?_
    filter_upwards [hf, eventually_all.mpr (fun j => cov _ (hx j)),
      eventually_all.mpr (fun j => agr _ (hx j))] with i h hx' he
    rw [← show g i ∘ x = σ ∘ x from funext he]
    exact h.upper L hx'
  · intro X Y _ _ _ _ LX LY M hM b hop y
    refine le_of_tendsto_of_tendsto (hp LX _) (((hw _ _).mul_const _).mul (hp LY y)) ?_
    filter_upwards [hf,
      eventually_all.mpr (fun j => eventually_all.mpr (fun k => cov _ (hM j k))),
      eventually_all.mpr (fun j => eventually_all.mpr (fun k => agr _ (hM j k)))]
      with i h hM' he
    rw [← show M.map (g i) = M.map σ from Matrix.ext he] at hop ⊢
    exact h.kernel LX LY hM' hop y

lemma agree_lim (u : Ultrafilter I) (g : I → Arch) :
    ∃ σ : Arch, ∀ z ∈ alpha, ∀ᶠ i in u, g i z = σ z := by
  obtain ⟨σ, hσ⟩ := galRes_surjective (u.map (galRes ∘ g)).lim
  have lim : Tendsto (galRes ∘ g) u (𝓝 (galRes σ)) :=
    hσ.symm ▸ show Tendsto (galRes ∘ g) u _ from (u.map (galRes ∘ g)).le_nhds_lim
  refine ⟨σ, fun z hz => ?_⟩
  filter_upwards [tendsto_krull_iff.mp lim ⟨z,hz⟩ (Algebra.IsAlgebraic.isAlgebraic _)]
    with i hi
  simpa using congrArg Subtype.val hi

lemma integral_mem {x : ℂ} (h : IsIntegral ℤ x) : x ∈ alpha :=
  mem_algebraicClosure_iff.mpr h.tower_top.isAlgebraic

structure FieldPrices (v : Profile) (k : Subfield ℂ) : Prop extends TightConic v where
  single (σ : Arch) : ∃ P : Thermal 1, ProfileBound P v σ k
  somePay {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X}
    {r} (h : Move 1 L L' r) {x : X → ℂ} (hx : x ≠ 0)
    (integral : ∀ i, IsIntegral ℤ (x i)) (hk : ∀ i, x i ∈ k) :
    ∃ (σ : Arch) (P : Thermal 1), ProfileBound P v σ k ∧ due v L L' x r ≤ P.log L (σ ∘ x)

lemma seed_limit (u : Ultrafilter I) {k : I → Subfield ℂ}
    (h : ∀ i, FieldPrices (w i) (k i)) (cov : ∀ z ∈ alpha, ∀ᶠ i in u, z ∈ k i) :
    ∃ v, Seed v := by
  obtain ⟨v,hv,hw⟩ := TightConic.compact u (fun i => (h i).toTightConic)
  refine ⟨v,hv,fun σ => ?_, ?_⟩
  · choose p hp using fun i => (h i).single σ
    exact ⟨_, friendly_limit hw cov (g := fun _ => σ) (by simp)
      (p := p) (u.map p).le_nhds_lim (.of_forall hp)⟩
  intro X _ _ L L' r hm x hx ints
  have each i : ∃ (σ : Arch) (P : Thermal 1), ProfileBound P (w i) σ (k i) ∧
      ((∀ j, x j ∈ k i) → due (w i) L L' x r ≤ P.log L (σ ∘ x)) := by
    by_cases hxk : ∀ j, x j ∈ k i
    · obtain ⟨σ,P,hf,hp⟩ := (h i).somePay hm hx ints hxk
      exact ⟨σ,P,hf,fun _ => hp⟩
    · obtain ⟨P,hf⟩ := (h i).single 1
      exact ⟨1,P,hf,fun h => (hxk h).elim⟩
  choose g p hf pay using each
  obtain ⟨σ, agr⟩ := agree_lim u g
  let P := (u.map p).lim
  have hp : Tendsto p u (𝓝 P) := (u.map p).le_nhds_lim
  refine ⟨σ, P, friendly_limit hw cov agr hp (.of_forall hf),
    le_of_tendsto_of_tendsto
      ((((hw.ice L' x).const_mul 2).sub (hw.ice L x)).add_const r)
      (((Thermal.continuous_log 1 L (σ ∘ x)).tendsto _).comp hp) ?_⟩
  filter_upwards [eventually_all.mpr (fun j => agr _ (integral_mem (ints j))),
    eventually_all.mpr (fun j => cov _ (integral_mem (ints j)))] with i hi hi'
  change _ ≤ (p i).log L (σ ∘ x)
  rw [← show g i ∘ x = σ ∘ x from funext hi]
  exact pay i hi'

lemma offers_aux (k : Subfield ℂ) [NumberField k]
    (extend : ∀ f : k →+* ℂ, ∃ σ : Arch, ∀ z : k, σ z = f z)
    (hv : TightConic v) (hb : Bridge k v) : FieldPrices v k := by
  refine ⟨hv,fun σ => ?_, ?_⟩
  · obtain ⟨p,hp,_⟩ := hb zero_lt_one (Move.refl 1 (Layout.atom 0 Unit))
      1 one_ne_zero (fun _ => isIntegral_one)
    exact ⟨_,hp (σ.toAlgHom.toRingHom.comp k.subtype) σ (fun _ => rfl)⟩
  intro X _ _ L L' r hm x hx ints hxk
  let y i : k := ⟨_,hxk i⟩
  have hy : y ≠ 0 := fun h => hx (funext fun i => congrArg Subtype.val (congrFun h i))
  obtain ⟨p,hp,pay⟩ := hb zero_lt_one hm y hy (fun i =>
    (isIntegral_algebraMap_iff (B := ℂ)).mp (ints i))
  let F (f : k →+* ℂ) := (p f).log L (f ∘ y)
  have : Nonempty (k →+* ℂ) := ⟨k.subtype⟩
  obtain ⟨f,hf⟩ := Finite.exists_max F
  obtain ⟨σ,hσ⟩ := extend f
  refine ⟨σ,p f,hp f σ hσ, pay.trans ?_⟩
  rw [show σ ∘ x = f ∘ y from funext fun i => hσ (y i), div_le_iff₀' (by positivity)]
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ F _ (fun g _ => hf g)

lemma I_mem : Complex.I ∈ alpha :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2)
    (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))

open IntermediateField

lemma offers (src : TensorHeight.HeightObstruction) (pay : BridgeBound) (s : Finset alpha) :
    ∃ (k : Subfield ℂ) (v : Profile), FieldPrices v k ∧ (∀ z ∈ s, (z : ℂ) ∈ k) := by
  let T : Set ℂ := insert Complex.I (Subtype.val '' (s : Set alpha))
  have hT : T.Finite := (s.finite_toSet.image _).insert _
  let k := (adjoin ℚ T).toSubfield
  have : Fintype T := hT.fintype
  have alg : ∀ z ∈ T, IsIntegral ℚ z := fun z hz =>
    (mem_algebraicClosure_iff.mp (show z ∈ alpha by
      rcases hz with rfl|⟨x,_,rfl⟩
      · exact I_mem
      · exact x.property)).isIntegral
  have : FiniteDimensional ℚ k := finiteDimensional_adjoin alg
  have : NumberField k := .mk
  have hi : Complex.I ∈ k := subset_adjoin _ _ (Set.mem_insert ..)
  obtain ⟨v,ht,hc,hH⟩ := src k hi
  have hv : TightConic v := ⟨ht,hc⟩
  exact ⟨k,v, offers_aux k (fun f => Fields.exists_extend_adjoin hT f.toRatAlgHom)
    hv (pay k hi v ht hv.stable hH),
    fun z hz => subset_adjoin _ _ (Or.inr ⟨z,hz,rfl⟩)⟩

theorem seed (src : TensorHeight.HeightObstruction) (pay : BridgeBound) : ∃ v, Seed v := by
  choose k w h cov using offers src pay
  refine seed_limit (Ultrafilter.of atTop) h ?_
  intro z hz
  let x : alpha := ⟨z,hz⟩
  exact Ultrafilter.of_le _ ((eventually_finset_mem_atTop x).mono fun s hs => cov s x hs)

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Dilation
section

/-! # Translation and dilation -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
variable {v : Profile} {g t u r : ℝ} {L L' : Layout Plane X}

lemma move_map (h : Move t L L' r) (hg : 0 < g) (hu : u = g*t) (z : Plane) :
    Move u (L.map (z + g • ·)) (L'.map (z + g • ·)) (g*r) := by
  obtain ⟨I,_,d,a,b,A,B,ok,trace,pay⟩ := h
  refine ⟨I, inferInstance, fun i => g • d i,
    fun i => z + g • a i, fun i => z + g • b i, A, B, ?_, ?_, ?_⟩
  · intro i
    exact ⟨smul_ne_zero hg.ne' (ok i).1,
      fun x y h => (ok i).2.1 x y (h _ rfl), fun x y h => (ok i).2.2 x y (h _ rfl)⟩
  · intro s x y he ha hb t ht
    apply trace t x y (he t ht)
    · rintro i rfl
      exact ha i (by simpa [smul_add, add_assoc] using ht)
    · rintro i rfl
      exact hb i (by simpa [smul_sub, add_sub_assoc] using ht)
  · refine (mul_le_mul_of_nonneg_left pay hg.le).trans_eq ?_
    rw [Finset.mul_sum, hu]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    unfold reward
    have hn := norm_pos_iff.mpr (ok i).1
    field_simp

lemma move_shift (h : Move t L L' r) (z : Plane) :
    Move t (L.map (z + ·)) (L'.map (z + ·)) r := by
  simpa using move_map h zero_lt_one (one_mul _).symm z

variable (hv : TightConic v)

def shift (hv : TightConic v) (z : Plane) (s : Sample v t) : Sample v t :=
  ⟨s.σ, _, s.friendly.translate hv.stable z⟩

private theorem sample_eq {a b : Sample v t} (e : a.σ = b.σ)
    (h : ∀ {Z : Type} [Finite Z] [Nonempty Z] (L : Layout Plane Z) (x : Z → ℂ),
      a.P.ρ L x = b.P.ρ L x) : a = b := by
  have eq : @a.P.ρ = @b.P.ρ := by funext Z _ _ L x; exact h L x
  rcases a with ⟨a, ⟨_, r, _, _, _, _, _, _, _, _, _⟩, _⟩
  rcases b with ⟨b, ⟨_, s, _, _, _, _, _, _, _, _, _⟩, _⟩
  change a = b at e
  change @r = @s at eq
  subst b s
  rfl

lemma shift_shift (a b : Plane) (s : Sample v t) :
    shift hv a (shift hv b s) = shift hv (a+b) s := by
  refine sample_eq rfl ?_
  intro Z _ _ L x
  simp only [shift, Thermal.translate_ρ, ← Layout.map_comp, Function.comp_def, ← add_assoc]
  rw [add_comm b a]

variable [Finite X] [Nonempty X]

include hv in
lemma due_shift (z : Plane) (x : X → ℂ) :
    due v (L.map (z + ·)) (L'.map (z + ·)) x r = due v L L' x r := by
  unfold due ice
  rw [hv.stable, hv.stable]

include hv in
lemma cold_resize (hg : 0 < g) (L : Layout Plane X) (x : X → ℂ) :
    v.ρ (L.map (g⁻¹ • ·)) x ^ g = v.ρ L x := by
  by_cases hx : x = 0
  · simp [hx, v.zero, Real.zero_rpow hg.ne']
  have e := PeriodRelations.Score.Conic.log_smul hv.conic L x id (inv_pos.mpr hg).le
  simp only [Layout.map_id, id_eq] at e
  rw [← v.rpow_log _ hx, ← Real.rpow_mul (by positivity), e,
    mul_comm _ g, mul_inv_cancel_left₀ hg.ne', v.rpow_log _ hx]

include hv in
lemma due_resize (hg : 0 < g) {x : X → ℂ} (hx : x ≠ 0) :
    g * due v (L.map (g⁻¹ • ·)) (L'.map (g⁻¹ • ·)) x (g⁻¹*r) =
      due v L L' x r := by
  unfold due ice
  rw [mul_add, mul_inv_cancel_left₀ hg.ne', mul_sub, mul_left_comm g,
    ← Real.log_rpow (ice_pos_exp _ _ hx), ← Real.log_rpow (ice_pos_exp _ _ hx),
    cold_resize hv hg, cold_resize hv hg]

def resize (hv : TightConic v) (hg : 0 < g) (s : Sample v 1) : Sample v g :=
  ⟨s.σ, _, s.friendly.dilate hg (mul_one _).symm (cold_resize hv hg)⟩

variable {μ : Law} (ℬ : JointMean μ v 1)

lemma ride (hg : 0 < g) (z : Plane) (s : Sample v 1) :
    shift hv z (resize hv hg s) = resize hv hg (ℬ.slide (g⁻¹ • z) s) := by
  refine sample_eq (ℬ.slide_σ ..).symm ?_
  intro Z _ _ L x
  simp only [shift, resize, Thermal.translate_ρ, Thermal.dilate_ρ, ℬ.slide_ρ,
    ← Layout.map_comp, Function.comp_def, smul_add]

include hv ℬ in
theorem source : Source v μ := by
  intro g hg
  refine ⟨{
    arch := ℬ.arch.comp (LinearMap.funLeft ℝ ℝ (resize hv hg))
    nonneg := fun {f} hf h => ℬ.nonneg (hf.comp (resize hv hg)) (fun _ => h _)
    project := ℬ.project
    bridge := ?_
    slide := shift hv
    slide_σ := fun _ _ => rfl
    slide_ρ := fun z s _ _ _ L x => s.P.translate_ρ z L x
    stationary := ?_ }⟩
  · intro X _ _ L L' r h x hx
    have h' : Move 1 (L.map (g⁻¹ • ·)) (L'.map (g⁻¹ • ·)) (g⁻¹*r) := by
      simpa using move_map h (inv_pos.mpr hg) (inv_mul_cancel₀ hg.ne').symm 0
    change due v L L' x r ≤ ℬ.arch (fun s => (resize hv hg s).P.log L (s.σ ∘ x)) + _
    rw [← due_resize hv hg hx]
    refine (mul_le_mul_of_nonneg_left (ℬ.bridge h' x hx) hg.le).trans_eq ?_
    simp only [one_mul, mul_add, resize, Thermal.dilate_log, mean_const_mul]
  · intro z f hf
    change ℬ.arch (fun s => f (shift hv z (resize hv hg s))) = _
    simp_rw [ride hv ℬ]
    exact ℬ.stationary _ (hf.comp (resize hv hg))

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Feasibility
section

/-!
# Feasibility of a joint mean

Tensor products combine individual bounds into additive inequalities. An extension theorem then
gives a stationary mean satisfying the bounds simultaneously.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
variable {v : Profile} {μ : Law}

section

/-- Only depends on the values on a finite set. -/
def SmallView (f : Arch → ℝ) : Prop :=
  ∃ t : Set ℂ, t.Finite ∧ ∀ σ τ : Arch, (∀ x ∈ t, σ x = τ x) → f σ = f τ

structure Cyl (f : Arch → ℝ) : Prop where
  light : ArchLogBounded f
  view : SmallView f

def Clear (μ : Law) (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X} {r : ℝ},
    Move 1 L L' r →
    ∀ {x : X → ℂ}, x ≠ 0 →
    ∀ {f}, Cyl f → (∀ s : Sample v 1, s.P.log L (s.σ ∘ x) ≤ f s.σ) →
      due v L L' x r ≤ μ.arch f + μ.fin (fun w => (Place.fin w).lmax x)

lemma SmallView.bin {f g} (hf : SmallView f) (hg : SmallView g) (op : ℝ → ℝ → ℝ) :
    SmallView (fun σ => op (f σ) (g σ)) := by
  obtain ⟨t,ht,e⟩ := hf
  obtain ⟨u,hu,d⟩ := hg
  refine ⟨_, ht.union hu, fun σ τ h => ?_⟩
  dsimp only
  rw [e σ τ (fun _ hx => h _ (.inl hx)), d σ τ (fun _ hx => h _ (.inr hx))]

namespace Cyl

variable {f g : Arch → ℝ}

lemma const (c : ℝ) : Cyl (fun _ => c) :=
  ⟨ArchLogBounded.const c, ∅, Set.finite_empty, fun _ _ _ => rfl⟩

lemma log (x : ℂ) : Cyl (fun σ => (Place.arch σ).log x) := by
  refine ⟨.log x, {x}, Set.finite_singleton _, fun σ τ h => ?_⟩
  simp [Place.log, h x (Set.mem_singleton _)]

lemma add (hf : Cyl f) (hg : Cyl g) : Cyl (fun σ => f σ + g σ) :=
  ⟨hf.light.add hg.light, hf.view.bin hg.view (· + ·)⟩

lemma neg (hf : Cyl f) : Cyl (fun σ => -f σ) :=
  ⟨hf.light.neg, hf.view.bin hf.view (fun x _ => -x)⟩

lemma abs (hf : Cyl f) : Cyl (fun σ => |f σ|) :=
  ⟨hf.light.abs, hf.view.bin hf.view (fun x _ => |x|)⟩

lemma max (hf : Cyl f) (hg : Cyl g) : Cyl (fun σ => max (f σ) (g σ)) :=
  ⟨hf.light.max hg.light, hf.view.bin hg.view Max.max⟩

lemma min (hf : Cyl f) (hg : Cyl g) : Cyl (fun σ => min (f σ) (g σ)) :=
  ⟨hf.light.min hg.light, hf.view.bin hg.view Min.min⟩

end Cyl

end

/-! ## Bridge tickets -/

structure Ticket where
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
  L : Layout Plane X
  L' : Layout Plane X
  r : ℝ
  move : Move 1 L L' r
  x : X → ℂ
  nz : x ≠ 0

instance fieldsch19751p0 : OAI.schProjectionType (@Ticket.finite) := @Ticket.finite
instance fieldsch19751p1 : OAI.schProjectionType (@Ticket.nonempty) := @Ticket.nonempty

namespace Ticket

def price (t : Ticket) (s : Sample v 1) : ℝ :=
  s.P.log t.L (s.σ ∘ t.x)

def hurdle (μ : Law) (v : Profile) (t : Ticket) : ℝ :=
  due v t.L t.L' t.x t.r - μ.fin (fun w => (Place.fin w).lmax t.x)

variable {I : Type} [Fintype I] (t : I → Ticket)

def pi : Ticket where
  X := ∀ i, (t i).X
  L := Layout.pi (fun i => (t i).L)
  L' := Layout.pi (fun i => (t i).L')
  r := ∑ i, (t i).r
  move := Move.pi fun i => (t i).move
  x := tpi (fun i => (t i).x)
  nz := by
    choose j hj using fun i => Function.ne_iff.mp (t i).nz
    exact Function.ne_iff.mpr ⟨j, Finset.prod_ne_zero_iff.mpr fun i _ => hj i⟩

lemma price_pi (s : Sample v 1) :
    (pi t).price s = ∑ i, (t i).price s := by
  dsimp [price, pi]
  rw [show s.σ ∘ tpi (fun i => (t i).x) = tpi (fun i => s.σ ∘ (t i).x) by ext; simp]
  exact s.P.log_prod _ (fun i => conjugated_ne s.σ (t i).nz)

lemma lmax_pi (w : Place) :
    w.lmax (pi t).x ≤ ∑ i, w.lmax (t i).x := by
  refine w.lmax_le (pi t).nz fun j => ?_
  change w.abv (∏ i, (t i).x (j i)) ≤ _
  rw [map_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => w.le_exp_lmax ..)

lemma hurdle_pi (μ : Law) (v : Profile) :
    ∑ i, (t i).hurdle μ v ≤ (pi t).hurdle μ v := by
  unfold hurdle
  rw [Finset.sum_sub_distrib, ← mean_sum]
  refine sub_le_sub (le_of_eq ?_) (μ.fin_mono (.lmax _) (.sum _ fun _ _ => .lmax _)
    (fun _ => lmax_pi t _))
  have e (L : ∀ i, Layout Plane (t i).X) :
      ice v (Layout.pi L) (tpi (fun i => (t i).x)) = ∑ i, ice v (L i) (t i).x := by
    unfold ice
    rw [v.prod, Real.log_prod (fun i _ => (ice_pos_exp _ _ (t i).nz).ne')]
  simp only [pi, due, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end Ticket

/-! ## Feasibility -/

def Ok (μ : Law) (v : Profile) (f : Sample v 1 → ℝ) : Prop :=
  ∃ (t : Ticket) (g : Arch → ℝ), Cyl g ∧ μ.arch g ≤ t.hurdle μ v ∧
    ∀ s : Sample v 1, t.price s ≤ f s + g s.σ

namespace Ok

lemma via {f : Sample v 1 → ℝ} {g} (hg : Cyl g)
    (h : ∀ s, g s.σ - μ.arch g ≤ f s) : Ok μ v f := by
  refine ⟨Ticket.pi (Empty.elim), _, hg.neg.add (.const (μ.arch g)), ?_, ?_⟩
  · rw [mean_add, mean_neg, μ.arch_const, neg_add_cancel]
    simpa using Ticket.hurdle_pi Empty.elim μ v
  · intro s
    simp only [Ticket.price_pi, Finset.univ_eq_empty, Finset.sum_empty]
    linarith only [h s]

lemma positive {f} (h : ∀ s, 0 ≤ f s) : Ok μ v f :=
  via (.const 0) (fun s => by simpa using h s)

lemma bound (x : ℂ) :
    ∃ c, Ok μ v (fun s => c * (Place.arch s.σ).a - |(Place.arch s.σ).log x|) :=
  ⟨μ.arch (fun σ => |(Place.arch σ).log x|),
    via (Cyl.log x).abs.neg (fun s => by rw [mean_neg]; simp)⟩

lemma add {f g} (hf : Ok μ v f) (hg : Ok μ v g) : Ok μ v (fun s => f s + g s) := by
  obtain ⟨t,a,ha,la,pa⟩ := hf
  obtain ⟨u,b,hb,lb,pb⟩ := hg
  refine ⟨Ticket.pi (cond · t u), _, ha.add hb, ?_, fun s => ?_⟩
  · rw [mean_add]
    refine le_trans ?_ (Ticket.hurdle_pi _ μ v)
    rw [Fintype.sum_bool]
    exact add_le_add la lb
  · rw [Ticket.price_pi, Fintype.sum_bool, add_add_add_comm (f s)]
    exact add_le_add (pa s) (pb s)

lemma consistent (hc : Clear μ v) : ¬ Ok μ v (fun _ => -1) := by
  rintro ⟨t,g,hg,le,h⟩
  have k := hc t.move t.nz ((Cyl.const (-1)).add hg) h
  rw [mean_add, μ.arch_const] at k
  unfold Ticket.hurdle at le
  linarith only [k, le]

lemma stable (hv : TightConic v) {f} (hf : Ok μ v f) (z : Plane) :
    Ok μ v (fun s => f (shift hv z s)) := by
  obtain ⟨t,g,hg,le,h⟩ := hf
  refine ⟨{ t with
    L := t.L.map (z + ·)
    L' := t.L'.map (z + ·)
    move := move_shift t.move z }, g, hg, ?_, ?_⟩
  · simp only [Ticket.hurdle, due_shift hv]
    exact le
  · intro s
    simpa only [Ticket.price, shift, Thermal.translate_log] using h (shift hv z s)

lemma ticket (t : Ticket) :
    Ok μ v (fun s => t.price s - t.hurdle μ v) :=
  ⟨t, _, .const (t.hurdle μ v), (μ.arch_const _).le, fun _ => (sub_add_cancel ..).ge⟩

end Ok

/-! ## Heating -/

theorem heat (hv : TightConic v) (hc : ∀ μ, Clear μ v) : HasConicProfile := by
  refine ⟨v, hv.tight, hv.conic, fun μ => ?_⟩
  obtain ⟨M,h1,pos,stat⟩ := stationary_extension (fun s : Sample v 1 => Place.arch s.σ)
    (Ok μ v) Ok.positive Ok.add Ok.bound (Ok.consistent (hc μ))
    (shift hv) (fun _ _ => rfl) (shift_shift hv) (Ok.stable hv)
  change M (fun _ => 1) = 1 at h1
  have const (c : ℝ) : M (fun _ => c) = c := by
    simpa [h1] using mean_const_mul M c (fun _ => 1)
  have nn {f} (hf : SampleLogBounded f) (h : ∀ s, 0 ≤ f s) : 0 ≤ M f :=
    pos hf (Ok.positive h)
  let push := M.comp (LinearMap.funLeft ℝ ℝ Sample.σ)
  have proj {f} (hf : Cyl f) : push f = μ.arch f := by
    have ge {g} (hg : Cyl g) : μ.arch g ≤ push g := by
      change _ ≤ M (fun s => g s.σ)
      rw [← const (μ.arch g), ← sub_nonneg, ← mean_sub]
      exact pos ((hg.light.comp _).sub (SampleLogBounded.const _)) (Ok.via hg (fun _ => le_rfl))
    refine (ge hf).antisymm' ?_
    simpa only [mean_neg, neg_le_neg_iff] using ge hf.neg
  let ν : Law := { μ with
    arch := push
    arch_nonneg := fun {_} hf h => nn (hf.comp _) (fun _ => h _)
    arch_one := h1
    prod := fun x => by rw [proj (.log _)]; exact μ.prod x }
  refine ⟨ν, ?_, ?_, ?_⟩
  · refine source hv {
      arch := M
      nonneg := nn
      project := fun _ => rfl
      bridge := ?_
      slide := shift hv
      slide_σ := fun _ _ => rfl
      slide_ρ := fun z s _ _ _ L x => s.P.translate_ρ z L x
      stationary := stat }
    intro X _ _ L L' r h x hx
    let t : Ticket := ⟨X, L, L', r, h, x, hx⟩
    rw [one_mul, ← sub_le_iff_le_add]
    change t.hurdle μ v ≤ _
    rw [← const (t.hurdle μ v), ← sub_nonneg, ← mean_sub]
    exact pos ((SampleLogBounded.price ..).sub (SampleLogBounded.const _)) (Ok.ticket t)
  · ext x
    exact congrArg₂ (· + ·) (proj ((Cyl.log x).max (.const 0))) rfl
  · intro s t ht he
    refine proj ⟨(ArchLogBounded.const 1).indicator s, t, ht, fun σ τ h => ?_⟩
    have e : σ ∈ s ↔ τ ∈ s := ⟨he σ τ h, he τ σ (fun x hx => (h x hx).symm)⟩
    by_cases hs : σ ∈ s
    · simp [hs, e.mp hs]
    · simp [hs, e.not.mp hs]

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end
