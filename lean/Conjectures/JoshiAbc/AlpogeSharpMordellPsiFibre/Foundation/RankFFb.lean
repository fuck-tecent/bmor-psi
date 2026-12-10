import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFInt
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFUnit
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFc

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFb at 47fa4090b. -/

open nonZeroDivisors Polynomial

namespace PsiFibrePluriRank

noncomputable section

section Step

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

theorem step_aux (M M' N : Submodule k V) (hMM : M ≤ M')
    (hfin : Module.Finite k ↥(M' ⊓ N)) (hq : Module.Finite k (V ⧸ (M ⊔ N))) :
    Module.Finite k (M' ⧸ M.comap M'.subtype) ∧
    (Module.finrank k ↥(M' ⊓ N) : ℤ) - Module.finrank k (V ⧸ (M' ⊔ N)) =
      (Module.finrank k ↥(M ⊓ N) : ℤ) - Module.finrank k (V ⧸ (M ⊔ N)) +
        Module.finrank k (M' ⧸ M.comap M'.subtype) := by
  set π := M.mkQ with hπ
  set A := M'.map π with hA
  set B := N.map π with hB
  have hAB : (M' ⊓ N).map π = A ⊓ B := by
    apply le_antisymm
    · exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
    · rintro y ⟨⟨m, hm, rfl⟩, ⟨n, hn, hmn⟩⟩
      refine ⟨n, ⟨?_, hn⟩, hmn⟩
      have h1 : n - m ∈ M := (Submodule.Quotient.eq M).mp hmn
      have h2 := M'.add_mem hm (hMM h1)
      simpa using h2
  -- f : M' ⊓ N → Q
  set f := π.comp (M' ⊓ N).subtype with hf
  have hfr : LinearMap.range f = A ⊓ B := by
    rw [hf, LinearMap.range_comp, Submodule.range_subtype, hAB]
  have hfk : Module.finrank k (LinearMap.ker f) = Module.finrank k ↥(M ⊓ N) := by
    have hk : LinearMap.ker f = (M ⊓ N).comap (M' ⊓ N).subtype := by
      ext ⟨x, hx⟩
      simp [hf, hπ, Submodule.Quotient.mk_eq_zero]
    rw [hk]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (inf_le_inf_right N hMM))
  have hrn1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hfr, hfk] at hrn1
  -- Q / B
  have eB : ((V ⧸ M) ⧸ B) ≃ₗ[k] V ⧸ (M ⊔ N) := Submodule.quotientQuotientEquivQuotientSup M N
  have : Module.Finite k ((V ⧸ M) ⧸ B) := Module.Finite.equiv eB.symm
  have hb : Module.finrank k ((V ⧸ M) ⧸ B) = Module.finrank k (V ⧸ (M ⊔ N)) :=
    LinearEquiv.finrank_eq eB
  set g := B.mkQ.comp A.subtype with hg
  have hgr : LinearMap.range g = (A ⊔ B).map B.mkQ := by
    rw [hg, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_sup,
      Submodule.mkQ_map_self, sup_bot_eq]
  have hgk : Module.finrank k (LinearMap.ker g) = Module.finrank k ↥(A ⊓ B) := by
    have hk : LinearMap.ker g = B.comap A.subtype := by
      ext x
      simp [hg, Submodule.Quotient.mk_eq_zero]
    rw [hk, ← Submodule.map_comap_subtype]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ A.injective_subtype _))
  have : Module.Finite k ↥(A ⊓ B) := by
    rw [← hAB]; exact Module.Finite.map _ _
  have : Module.Finite k (LinearMap.ker g) := by
    have hk : LinearMap.ker g = B.comap A.subtype := by
      ext x
      simp [hg, Submodule.Quotient.mk_eq_zero]
    rw [hk]
    have e := (Submodule.equivMapOfInjective _ A.injective_subtype (B.comap A.subtype))
    rw [Submodule.map_comap_subtype] at e
    exact Module.Finite.equiv e.symm
  have : Module.Finite k ↥A := by
    have : Module.Finite k (A ⧸ LinearMap.ker g) :=
      Module.Finite.equiv (g.quotKerEquivRange).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker g
  rw [hgk] at hrn2
  have hrn3 := Submodule.finrank_quotient_add_finrank (LinearMap.range g)
  have hsup : A ⊔ B = (M' ⊔ N).map M.mkQ := by rw [hA, hB, ← Submodule.map_sup]
  have hMN : M ⊔ (M' ⊔ N) = M' ⊔ N := sup_eq_right.mpr (le_sup_of_le_left hMM)
  have e3 : (((V ⧸ M) ⧸ B) ⧸ LinearMap.range g) ≃ₗ[k] (V ⧸ (M' ⊔ N)) :=
    (Submodule.quotEquivOfEq _ _ hgr).trans
      ((Submodule.quotientQuotientEquivQuotient B (A ⊔ B) le_sup_right).trans
        ((Submodule.quotEquivOfEq _ _ hsup).trans
          ((Submodule.quotientQuotientEquivQuotientSup M (M' ⊔ N)).trans
            (Submodule.quotEquivOfEq _ _ hMN))))
  have hb' : Module.finrank k (((V ⧸ M) ⧸ B) ⧸ LinearMap.range g) =
      Module.finrank k (V ⧸ (M' ⊔ N)) := LinearEquiv.finrank_eq e3
  -- M' / M ≃ A
  set h := π.comp M'.subtype with hh
  have hhk : LinearMap.ker h = M.comap M'.subtype := by
    ext x; simp [hh, hπ, Submodule.Quotient.mk_eq_zero]
  have hhr : LinearMap.range h = A := by
    rw [hh, LinearMap.range_comp, Submodule.range_subtype]
  have eA : (M' ⧸ M.comap M'.subtype) ≃ₗ[k] A :=
    (Submodule.quotEquivOfEq _ _ hhk.symm).trans
      (h.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hhr))
  refine ⟨Module.Finite.equiv eA.symm, ?_⟩
  rw [LinearEquiv.finrank_eq eA]
  rw [← hb, ← hb']
  omega

end Step

section Gen

variable {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra A K]
  {S : Type} [CommRing S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
  [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S]

/-- admissible weights: nonzero, and units at all but finitely many places over A -/
def Adm (A : Type) [CommRing A] [Algebra A K] (a : ValuationSubring K → K) : Prop :=
  (∀ R, PlA A R → a R ≠ 0) ∧ {R | PlA A R ∧ ¬ (a R ∈ R ∧ (a R)⁻¹ ∈ R)}.Finite

lemma Adm.inv {a : ValuationSubring K → K} (h : Adm A a) : Adm A (fun R => (a R)⁻¹) := by
  refine ⟨fun R hR => inv_ne_zero (h.1 R hR), h.2.subset ?_⟩
  rintro R ⟨hR, hn⟩
  refine ⟨hR, fun h' => hn ⟨h'.2, by simpa using h'.1⟩⟩

variable (S) in
theorem exists_mult {a : ValuationSubring K → K} (ha : Adm A a) :
    ∃ s : S, s ≠ 0 ∧ ∀ R, PlA A R → (a R)⁻¹ * algebraMap S K s ∈ R := by
  classical
  set T := ha.2.toFinset
  have hT : ∀ R ∈ T, PlA A R ∧ ¬ (a R ∈ R ∧ (a R)⁻¹ ∈ R) := fun R h => (Set.Finite.mem_toFinset _).1 h
  have hloc : ∀ R ∈ T, ∃ s : S, s ≠ 0 ∧ (a R)⁻¹ * algebraMap S K s ∈ R := by
    intro R hRT
    have hR := (hT R hRT).1
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (primeOf_ne_bot (S := S) hR)
    obtain ⟨n, hn⟩ := exists_pow_div_mem S hR ((mem_primeOf hR p).1 hp) (ha.1 R hR)
    exact ⟨p ^ n, pow_ne_zero _ hp0, by rw [map_pow]; exact hn⟩
  let f : ValuationSubring K → S := fun R => if h : R ∈ T then (hloc R h).choose else 1
  have hf0 : ∀ R, f R ≠ 0 := by
    intro R
    by_cases h : R ∈ T
    · simp only [f, h, dite_eq_left]; exact (hloc R h).choose_spec.1
    · simp only [f, h, dite_eq_right, not_false_eq_true]; exact one_ne_zero
  refine ⟨∏ R ∈ T, f R, Finset.prod_ne_zero_iff.2 (fun R _ => hf0 R), ?_⟩
  intro R hR
  by_cases hRT : R ∈ T
  · rw [← Finset.mul_prod_erase T f hRT, map_mul, ← mul_assoc]
    refine mul_mem ?_ (S_mem_of_PlA hR _)
    simp only [f, hRT, dite_eq_left]
    exact (hloc R hRT).choose_spec.2
  · have hu : (a R)⁻¹ ∈ R := by
      by_contra hc
      exact hRT ((Set.Finite.mem_toFinset _).2 ⟨hR, fun h => hc h.2⟩)
    exact mul_mem hu (S_mem_of_PlA hR _)

variable (A) in
/-- the predicate of the lattice with weights a over A -/
def InL (a : ValuationSubring K → K) (x : K) : Prop := ∀ R, PlA A R → (a R)⁻¹ * x ∈ R

theorem exists_mul_inL (S : Type) [CommRing S] [Algebra A S] [Algebra S K]
    [IsScalarTower A S K] [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S] {F : Type} [Field F] [Algebra A F] [IsFractionRing A F] [Algebra F K]
    [FiniteDimensional F K] [IsScalarTower A F K] [IsDomain A]
    {a : ValuationSubring K → K} (ha : Adm A a) (z : K) :
    ∃ y : A, y ≠ 0 ∧ InL A a (algebraMap A K y * z) := by
  obtain ⟨s, hs0, hs⟩ := exists_mult S ha
  set g := algebraMap S K s
  have hg0 : g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 hs0
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples A F (L := K) {z * g⁻¹}
  refine ⟨y, hy0, fun R hR => ?_⟩
  have hint := hy (z * g⁻¹) (Finset.mem_singleton_self _)
  have hmem := mem_of_isIntegral_of_le hR.2 _ hint
  rw [Algebra.smul_def] at hmem
  have : (a R)⁻¹ * (algebraMap A K y * z) = ((a R)⁻¹ * g) * (algebraMap A K y * (z * g⁻¹)) := by
    field_simp
  rw [this]
  exact mul_mem (hs R hR) hmem

variable (S) in
theorem exists_span_bound [IsDomain A] [IsNoetherianRing A] [Module.Finite A S]
    {a : ValuationSubring K → K} (ha : Adm A a) :
    ∃ t : Finset K, ∀ x, InL A a x → x ∈ Submodule.span A (t : Set K) := by
  classical
  obtain ⟨s, hs0, hs⟩ := exists_mult S ha.inv
  set g := algebraMap S K s
  have hg0 : g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 hs0
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule A S).FG)
  let φ : S →ₗ[A] K := (LinearMap.mulLeft A g⁻¹).comp (IsScalarTower.toAlgHom A S K).toLinearMap
  refine ⟨t.image φ, fun x hx => ?_⟩
  have hgx : ∀ R, PlA A R → g * x ∈ R := by
    intro R hR
    have h1 := hs R hR
    have h2 := hx R hR
    rw [inv_inv] at h1
    have : g * x = (a R * g) * ((a R)⁻¹ * x) := by
      have := ha.1 R hR; field_simp
    rw [this]; exact mul_mem h1 h2
  obtain ⟨σ, hσ⟩ := mem_S_of_forall_PlA (S := S) (A := A) (g * x) hgx
  have hxσ : x = φ σ := by
    simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', hσ]
    field_simp
  rw [hxσ, Finset.coe_image, ← Submodule.map_span, ht]
  exact Submodule.mem_map_of_mem Submodule.mem_top

end Gen

section Lg

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

/-- generic lattice over A with weights a, as k-subspace -/
def Lg (A : Type) [CommRing A] [Algebra A K]
    (hk : ∀ R, PlA A R → ∀ c : k, algebraMap k K c ∈ R) (a : ValuationSubring K → K) :
    Submodule k K where
  carrier := {x | InL A a x}
  zero_mem' := (fun R _ => by simp); add_mem' := by
    intro x y hx hy R hR
    rw [mul_add]; exact add_mem (hx R hR) (hy R hR)
  smul_mem' := by
    intro c x hx R hR
    rw [Algebra.smul_def, mul_left_comm]
    exact mul_mem (hk R hR c) (hx R hR)

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma mem_Lg {A : Type} [CommRing A] [Algebra A K] {hk : ∀ R, PlA A R → ∀ c : k, algebraMap k K c ∈ R}
    {a : ValuationSubring K → K} {x : K} : x ∈ Lg A hk a ↔ InL A a x := Iff.rfl

lemma hk_poly : ∀ R, PlA k[X] R → ∀ c : k, algebraMap k K c ∈ R :=
  fun R hR => ((plA_poly_iff R).1 hR).1.1

lemma hk_inf [FiniteDimensional (RatFunc k) K] : ∀ R, PlA (Oinf k) R → ∀ c : k, algebraMap k K c ∈ R :=
  fun R hR => ((plA_Oinf_iff R).1 hR).1.1

variable (k K) in
/-- finite-side lattice with weights a -/
def Lfin (a : ValuationSubring K → K) : Submodule k K :=
  ⨅ (R : ValuationSubring K) (hP : IsPlace k K R) (_ : tt k K ∈ R), lineR k K R hP.1 (a R)

variable (k K) in
/-- infinite-side lattice with weights a -/
def Linf (a : ValuationSubring K → K) : Submodule k K :=
  ⨅ (R : ValuationSubring K) (hP : IsPlace k K R) (_ : tt k K ∉ R), lineR k K R hP.1 (a R)

omit [IsScalarTower k (RatFunc k) K] in
lemma Mm_eq (m : ℤ) : Mm k K m = Lfin k K (fun R => wR k K R ^ m) := rfl
omit [IsScalarTower k (RatFunc k) K] in
lemma Nm_eq (m : ℤ) : Nm k K m = Linf k K (fun R => wR k K R ^ m) := rfl

lemma Lfin_eq (a : ValuationSubring K → K) : Lfin k K a = Lg k[X] hk_poly a := by
  ext x
  simp only [Lfin, Submodule.mem_iInf, mem_Lg, InL]
  constructor
  · intro h R hR
    have := (plA_poly_iff R).1 hR
    exact h R this.1 this.2
  · intro h R hP ht
    exact h R ((plA_poly_iff R).2 ⟨hP, ht⟩)

lemma Linf_eq [FiniteDimensional (RatFunc k) K] (a : ValuationSubring K → K) :
    Linf k K a = Lg (Oinf k) hk_inf a := by
  ext x
  simp only [Linf, Submodule.mem_iInf, mem_Lg, InL]
  constructor
  · intro h R hR
    have := (plA_Oinf_iff R).1 hR
    exact h R this.1 this.2
  · intro h R hP ht
    exact h R ((plA_Oinf_iff R).2 ⟨hP, ht⟩)

variable [FiniteDimensional (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]

theorem Lfin_lattice {a : ValuationSubring K → K} (ha : Adm k[X] a) :
    IsPolyLattice (Lfin k K a) := by
  rw [Lfin_eq]
  refine ⟨fun p x hx R hR => ?_, ?_⟩
  · have hp : algebraMap k[X] K p ∈ R := hR.2 p
    have : (algebraMap k[X] (RatFunc k) p) • x = algebraMap k[X] K p * x := by
      rw [algebraMap_smul, Algebra.smul_def]
    rw [this, mul_left_comm]
    exact mul_mem hp (hx R hR)
  · rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨y, hy0, hy⟩ := exists_mul_inL (integralClosure k[X] K) (F := RatFunc k) ha z
    have hyF : algebraMap k[X] (RatFunc k) y ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 hy0
    have hmem : algebraMap k[X] K y * z ∈ Submodule.span (RatFunc k) (Lg k[X] hk_poly a : Set K) :=
      Submodule.subset_span hy
    have : z = (algebraMap k[X] (RatFunc k) y)⁻¹ • (algebraMap k[X] K y * z) := by
      have e : algebraMap k[X] K y * z = (algebraMap k[X] (RatFunc k) y) • z := by
        rw [Algebra.smul_def]; rfl
      rw [e, smul_smul, inv_mul_cancel₀ hyF, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hmem

theorem Linf_lattice {a : ValuationSubring K → K} (ha : Adm (Oinf k) a) :
    IsInfLattice (Linf k K a) := by
  rw [Linf_eq]
  refine ⟨fun c hc x hx R hR => ?_, ?_⟩
  · have hp : algebraMap (Oinf k) K ⟨c, hc⟩ ∈ R := hR.2 _
    have : c • x = algebraMap (Oinf k) K ⟨c, hc⟩ * x := by
      rw [Algebra.smul_def]; rfl
    rw [this, mul_left_comm]
    exact mul_mem hp (hx R hR)
  · rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨y, hy0, hy⟩ := exists_mul_inL (integralClosure (Oinf k) K) (F := RatFunc k) ha z
    have hyF : (y : RatFunc k) ≠ 0 := fun h => hy0 (Subtype.ext h)
    have hmem : algebraMap (Oinf k) K y * z ∈
        Submodule.span (RatFunc k) (Lg (Oinf k) hk_inf a : Set K) := Submodule.subset_span hy
    have : z = (y : RatFunc k)⁻¹ • (algebraMap (Oinf k) K y * z) := by
      have e : algebraMap (Oinf k) K y * z = (y : RatFunc k) • z := by rw [Algebra.smul_def]; rfl
      rw [e, smul_smul, inv_mul_cancel₀ hyF, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hmem

theorem Lfin_Linf_finite {a b : ValuationSubring K → K} (ha : Adm k[X] a) (hb : Adm (Oinf k) b) :
    Module.Finite k ↥(Lfin k K a ⊓ Linf k K b) := by
  have : Module.Finite k[X] (integralClosure k[X] K) :=
    IsIntegralClosure.finite k[X] (RatFunc k) K (integralClosure k[X] K)
  have : Module.Finite (Oinf k) (integralClosure (Oinf k) K) :=
    IsIntegralClosure.finite (Oinf k) (RatFunc k) K (integralClosure (Oinf k) K)
  apply FFc_h0_finite
  · obtain ⟨t, ht⟩ := exists_span_bound (integralClosure k[X] K) ha
    refine ⟨t, fun x hx => ?_⟩
    rw [Lfin_eq] at hx
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 (ht x hx)
    refine ⟨f, ?_⟩
    rw [← hf]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [algebraMap_smul]
  · obtain ⟨t, ht⟩ := exists_span_bound (integralClosure (Oinf k) K) hb
    refine ⟨t, fun x hx => ?_⟩
    rw [Linf_eq] at hx
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 (ht x hx)
    refine ⟨fun v => (f v : RatFunc k), fun v => (f v).2, ?_⟩
    rw [← hf]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Algebra.smul_def, Algebra.smul_def]; rfl

end Lg

section QF

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]
  {A : Type} [CommRing A] [Algebra A K]

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
theorem QF (S : Type) [CommRing S] [Algebra A S] [Algebra S K]
    [IsScalarTower A S K] [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S]
    (hk : ∀ R, PlA A R → ∀ c : k, algebraMap k K c ∈ R)
    (T : Finset (ValuationSubring K)) (hT : ∀ R ∈ T, PlA A R)
    (a b q : ValuationSubring K → K) (ha0 : ∀ R, PlA A R → a R ≠ 0)
    (hb0 : ∀ R, PlA A R → b R ≠ 0)
    (hout : ∀ R, PlA A R → R ∉ T → (a R)⁻¹ ∈ R ∧ a R ∈ R ∧ (b R)⁻¹ ∈ R ∧ b R ∈ R)
    (hq : ∀ R ∈ T, q R = a R / b R) :
    Module.finrank k (Lg A hk a ⧸ (Lg A hk b).comap (Lg A hk a).subtype) =
      Module.finrank k ↥(Submodule.pi Set.univ (fun i : T =>
        (lineR k K i.1 (hk i.1 (hT i.1 i.2)) (q i.1)).map
          (lineR k K i.1 (hk i.1 (hT i.1 i.2)) 1).mkQ)) := by
  classical
  set V : (i : T) → Submodule k K := fun i => lineR k K i.1 (hk i.1 (hT i.1 i.2)) 1 with hV
  have memV : ∀ i z, z ∈ V i ↔ z ∈ i.1 := by
    intro i z; show (1 : K)⁻¹ * z ∈ i.1 ↔ _; rw [inv_one, one_mul]
  let Ψ : Lg A hk a →ₗ[k] ((i : T) → K ⧸ V i) := LinearMap.pi (fun i =>
    (V i).mkQ ∘ₗ (LinearMap.mulLeft k (b i.1)⁻¹) ∘ₗ (Lg A hk a).subtype)
  have hΨ : ∀ (x : Lg A hk a) i, Ψ x i = (V i).mkQ ((b i.1)⁻¹ * x) := fun _ _ => rfl
  have hker : LinearMap.ker Ψ = (Lg A hk b).comap (Lg A hk a).subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_Lg]
    constructor
    · intro h R hR
      by_cases hRT : R ∈ T
      · have := congrFun h ⟨R, hRT⟩
        rw [hΨ, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, memV] at this
        exact this
      · obtain ⟨-, haR, hbi, -⟩ := hout R hR hRT
        have hx := x.2 R hR
        have : (b R)⁻¹ * (x : K) = ((b R)⁻¹ * a R) * ((a R)⁻¹ * x) := by
          have := ha0 R hR; field_simp
        rw [this]; exact mul_mem (mul_mem hbi haR) hx
    · intro h
      funext i
      rw [hΨ, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, memV]
      exact h i.1 (hT i.1 i.2)
  have hrange : LinearMap.range Ψ = Submodule.pi Set.univ (fun i : T =>
      (lineR k K i.1 (hk i.1 (hT i.1 i.2)) (q i.1)).map (V i).mkQ) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩ i -
      rw [hΨ]
      refine Submodule.mem_map_of_mem ?_
      show (q i.1)⁻¹ * ((b i.1)⁻¹ * x) ∈ i.1
      rw [hq i.1 i.2]
      have hx := x.2 i.1 (hT i.1 i.2)
      have hb := hb0 i.1 (hT i.1 i.2)
      have : (a i.1 / b i.1)⁻¹ * ((b i.1)⁻¹ * (x : K)) = (a i.1)⁻¹ * x := by
        field_simp
      rw [this]; exact hx
    · intro v hv
      have hv' : ∀ i : T, ∃ u, u ∈ lineR k K i.1 (hk i.1 (hT i.1 i.2)) (q i.1) ∧ (V i).mkQ u = v i :=
        fun i => hv i (Set.mem_univ _)
      let u : ValuationSubring K → K := fun R => if h : R ∈ T then (hv' ⟨R, h⟩).choose else 0
      have hu : ∀ i : T, u i.1 ∈ lineR k K i.1 (hk i.1 (hT i.1 i.2)) (q i.1) ∧
          (V i).mkQ (u i.1) = v i := by
        intro i
        simp only [u, i.2, dite_eq_left]
        exact (hv' i).choose_spec
      let c : ValuationSubring K → K := fun R => if (a R)⁻¹ * b R ∈ R then b R else a R
      have hc0 : ∀ R ∈ T, c R ≠ 0 := by
        intro R hR
        simp only [c]; split_ifs
        · exact hb0 R (hT R hR)
        · exact ha0 R (hT R hR)
      have hac : ∀ R ∈ T, (a R)⁻¹ * c R ∈ R := by
        intro R hR
        simp only [c]; split_ifs with h
        · exact h
        · rw [inv_mul_cancel₀ (ha0 R (hT R hR))]; exact R.one_mem
      have hbc : ∀ R ∈ T, (b R)⁻¹ * c R ∈ R := by
        intro R hR
        simp only [c]; split_ifs with h
        · rw [inv_mul_cancel₀ (hb0 R (hT R hR))]; exact R.one_mem
        · rcases R.mem_or_inv_mem ((a R)⁻¹ * b R) with h' | h'
          · exact absurd h' h
          · rwa [mul_inv, inv_inv, mul_comm] at h'
      obtain ⟨x, hx1, hx2⟩ := approx S T hT (fun R => b R * u R) c hc0
      have hxa : x ∈ Lg A hk a := by
        intro R hR
        by_cases hRT : R ∈ T
        · have hb := hb0 R hR
          have ha := ha0 R hR
          have hcR := hc0 R hRT
          have h1 := hx1 R hRT
          have h2 := (hu ⟨R, hRT⟩).1
          change (q R)⁻¹ * u R ∈ R at h2
          rw [hq R hRT] at h2
          have : (a R)⁻¹ * x = ((a R)⁻¹ * c R) * ((c R)⁻¹ * (x - b R * u R)) +
              (a R / b R)⁻¹ * u R := by
            field_simp; ring
          rw [this]
          exact add_mem (mul_mem (hac R hRT) h1) h2
        · exact mul_mem (hout R hR hRT).1 (hx2 R hR hRT)
      refine ⟨⟨x, hxa⟩, ?_⟩
      funext i
      rw [hΨ, ← (hu i).2, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, memV]
      have hb := hb0 i.1 (hT i.1 i.2)
      have hcR := hc0 i.1 i.2
      have : (b i.1)⁻¹ * x - u i.1 = ((b i.1)⁻¹ * c i.1) * ((c i.1)⁻¹ * (x - b i.1 * u i.1)) := by
        field_simp
      show (b i.1)⁻¹ * x - u i.1 ∈ i.1
      rw [this]
      exact mul_mem (hbc i.1 i.2) (hx1 i.1 i.2)
  have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (Ψ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
  exact LinearEquiv.finrank_eq e

end QF

section FFMain

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma chi_symm (M N : Submodule k K) : chi k K M N = chi k K N M := by
  unfold chi; rw [inf_comm, sup_comm]

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma chi_stepM {M M' N : Submodule k K} (hMM : M ≤ M') (h0 : Module.Finite k ↥(M' ⊓ N))
    (h1 : Module.Finite k (K ⧸ (M ⊔ N))) :
    chi k K M' N = chi k K M N + Module.finrank k (M' ⧸ M.comap M'.subtype) := by
  have := (step_aux M M' N hMM h0 h1).2
  unfold chi; linarith

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma chi_stepN {M N N' : Submodule k K} (hNN : N ≤ N') (h0 : Module.Finite k ↥(M ⊓ N'))
    (h1 : Module.Finite k (K ⧸ (M ⊔ N))) :
    chi k K M N' = chi k K M N + Module.finrank k (N' ⧸ N.comap N'.subtype) := by
  rw [chi_symm M N', chi_symm M N]
  rw [inf_comm] at h0
  rw [sup_comm] at h1
  exact chi_stepM hNN h0 h1

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma h0_mono' {M M' N N' : Submodule k K} (hMM : M ≤ M') (hNN : N ≤ N')
    (hfin : Module.Finite k ↥(M' ⊓ N')) : Module.Finite k ↥(M ⊓ N) := by
  have hle : M ⊓ N ≤ M' ⊓ N' := inf_le_inf hMM hNN
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective hle)

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma chi_mono {M M' N N' : Submodule k K} (hMM : M ≤ M') (hNN : N ≤ N')
    (hfin : Module.Finite k ↥(M' ⊓ N')) (hq1 : Module.Finite k (K ⧸ (M ⊔ N))) :
    chi k K M N ≤ chi k K M' N' := by
  have hle0 : M ⊓ N ≤ M' ⊓ N' := inf_le_inf hMM hNN
  have hinj := Submodule.inclusion_injective hle0
  have hle1 : M ⊔ N ≤ M' ⊔ N' := sup_le_sup hMM hNN
  have hsurj := Submodule.factor_surjective hle1
  have a1 := LinearMap.finrank_le_finrank_of_injective hinj
  have a2 := LinearMap.finrank_le_finrank_of_surjective hsurj
  unfold chi
  omega

/-! FF-b1 : chi is monotone for lattice pairs (five-term exact sequence) -/
omit [IsScalarTower k (RatFunc k) K] in
theorem FFb_mono [FiniteDimensional (RatFunc k) K] (M M' N N' : Submodule k K)
    (_hM : IsPolyLattice M) (_hN : IsInfLattice N) (hMM : M ≤ M') (hNN : N ≤ N')
    (hfin : Module.Finite k ↥(M' ⊓ N')) (_hM' : IsPolyLattice M') (_hN' : IsInfLattice N')
    (hq1 : Module.Finite k (K ⧸ (M ⊔ N))) :
    chi k K M N ≤ chi k K M' N' :=
  chi_mono hMM hNN hfin hq1

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma chi_map (e : K ≃ₗ[k] K) (M N : Submodule k K) :
    chi k K (M.map (e : K →ₗ[k] K)) (N.map (e : K →ₗ[k] K)) = chi k K M N := by
  unfold chi
  rw [← Submodule.map_inf _ e.injective, LinearEquiv.finrank_map_eq]
  have hq : (M ⊔ N).map (e : K →ₗ[k] K) = M.map (e : K →ₗ[k] K) ⊔ N.map (e : K →ₗ[k] K) :=
    Submodule.map_sup _ _ _
  rw [← LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ e hq)]

lemma unit_zpow {R : ValuationSubring K} {u : K} (h1 : u ∈ R) (h2 : u⁻¹ ∈ R) (m : ℤ) :
    u ^ m ∈ R ∧ (u ^ m)⁻¹ ∈ R := by
  rcases m with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact ⟨pow_mem h1 n, by rw [← inv_pow]; exact pow_mem h2 n⟩
  · rw [zpow_negSucc, inv_inv]
    exact ⟨by rw [← inv_pow]; exact pow_mem h2 _, pow_mem h1 _⟩

lemma wR_ne (hS : FFSetting k K) {R : ValuationSubring K} (hR : IsPlace k K R) : wR k K R ≠ 0 :=
  (FFP_piR hS R hR).2.2.2

lemma wR_inv_mem_fin (hS : FFSetting k K) {R : ValuationSubring K} (hR : IsPlace k K R)
    (ht : tt k K ∈ R) : (wR k K R)⁻¹ ∈ R := by
  obtain ⟨-, hD, hπ, -⟩ := FFP_piR hS R hR
  obtain ⟨r, hr, hrt⟩ := hD _ ht
  have h0 : (r * wR k K R - 1) • KaehlerDifferential.D k K (tt k K) = 0 := by
    rw [sub_smul, one_smul, mul_smul, ← hπ, ← hrt, sub_self]
  have h1 : r * wR k K R = 1 := by
    rcases smul_eq_zero.1 h0 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hS.dt_ne
  rw [← eq_inv_of_mul_eq_one_left h1]; exact hr

lemma place_of_poly {R : ValuationSubring K} (h : PlA k[X] R) : IsPlace k K R :=
  ((plA_poly_iff R).1 h).1

lemma place_of_inf [FiniteDimensional (RatFunc k) K] {R : ValuationSubring K} (h : PlA (Oinf k) R) :
    IsPlace k K R := ((plA_Oinf_iff R).1 h).1

theorem adm_wpow (hS : FFSetting k K) (A : Type) [CommRing A] [Algebra A K]
    (hA : ∀ R, PlA A R → IsPlace k K R) (m : ℤ) : Adm A (fun R => wR k K R ^ m) := by
  refine ⟨fun R hR => zpow_ne_zero _ (wR_ne hS (hA R hR)), (FFP_wR_unit hS).subset ?_⟩
  rintro R ⟨hR, hn⟩
  exact ⟨hA R hR, fun h => hn (unit_zpow h.1 h.2 m)⟩

lemma InL_mul {A : Type} [CommRing A] [Algebra A K] {a : ValuationSubring K → K} {x : K}
    (hx : InL A a x) (y : A) : InL A a (algebraMap A K y * x) := by
  intro R hR
  rw [mul_left_comm]
  exact mul_mem (hR.2 y) (hx R hR)

variable [FiniteDimensional (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]

theorem Linf_inf_lattice {a b : ValuationSubring K → K} (ha : Adm (Oinf k) a)
    (hb : Adm (Oinf k) b) : IsInfLattice (Linf k K a ⊓ Linf k K b) := by
  have La := Linf_lattice (K := K) ha
  have Lb := Linf_lattice (K := K) hb
  refine ⟨fun c hc x hx => ⟨La.1 c hc x hx.1, Lb.1 c hc x hx.2⟩, ?_⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨y1, hy1, h1⟩ := exists_mul_inL (integralClosure (Oinf k) K) (F := RatFunc k) ha z
  obtain ⟨y2, hy2, h2⟩ := exists_mul_inL (integralClosure (Oinf k) K) (F := RatFunc k) hb z
  have hmem : algebraMap (Oinf k) K (y1 * y2) * z ∈ Linf k K a ⊓ Linf k K b := by
    rw [Linf_eq, Linf_eq]
    refine ⟨?_, ?_⟩
    · have := InL_mul h1 y2
      rw [← mul_assoc, ← map_mul, mul_comm y2] at this; exact this
    · have := InL_mul h2 y1
      rw [← mul_assoc, ← map_mul] at this; exact this
  have hyF : ((y1 * y2 : Oinf k) : RatFunc k) ≠ 0 := by
    intro h; exact mul_ne_zero hy1 hy2 (Subtype.ext h)
  have : z = ((y1 * y2 : Oinf k) : RatFunc k)⁻¹ • (algebraMap (Oinf k) K (y1 * y2) * z) := by
    have e : algebraMap (Oinf k) K (y1 * y2) * z = ((y1 * y2 : Oinf k) : RatFunc k) • z := by
      rw [Algebra.smul_def]; rfl
    rw [e, smul_smul, inv_mul_cancel₀ hyF, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

lemma h1_fin {M N : Submodule k K} (hM : IsPolyLattice M) (hN : IsInfLattice N) :
    Module.Finite k (K ⧸ (M ⊔ N)) :=
  (FFc_duality (Algebra.traceForm (RatFunc k) K) (traceForm_nondegenerate _ _) M N hM hN).1

end FFMain

section Final

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

/-! FF-lat : the pairs are lattices and h0 is finite -/
theorem FFlat (hS : FFSetting k K) (m : ℤ) :
    IsPolyLattice (Mm k K m) ∧ IsInfLattice (Nm k K m) ∧ Module.Finite k ↥(Mm k K m ⊓ Nm k K m) := by
  have := hS.fin
  have := hS.charZero
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  have ha := adm_wpow hS k[X] (fun R h => place_of_poly h) m
  have hb := adm_wpow hS (Oinf k) (fun R h => place_of_inf h) m
  exact ⟨Lfin_lattice ha, Linf_lattice hb, Lfin_Linf_finite ha hb⟩

omit [IsScalarTower k (RatFunc k) K] in
lemma Mm_mem_iff {m : ℤ} {x : K} :
    x ∈ Mm k K m ↔ ∀ R, IsPlace k K R → tt k K ∈ R → (wR k K R ^ m)⁻¹ * x ∈ R := by
  simp only [Mm, Submodule.mem_iInf]; rfl

omit [IsScalarTower k (RatFunc k) K] in
lemma Nm_mem_iff {m : ℤ} {x : K} :
    x ∈ Nm k K m ↔ ∀ R, IsPlace k K R → tt k K ∉ R → (wR k K R ^ m)⁻¹ * x ∈ R := by
  simp only [Nm, Submodule.mem_iInf]; rfl

/-! FF-mul : multiplying by f moves the trivial pair into the pair of index a when f lies in it -/
theorem FFmul (hS : FFSetting k K) (a : ℤ) (f : K) (hf : f ∈ Mm k K a ⊓ Nm k K a) (hf0 : f ≠ 0) :
    chi k K (Mm k K 0) (Nm k K 0) ≤ chi k K (Mm k K a) (Nm k K a) := by
  have := hS.fin
  have := hS.charZero
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  let e : K ≃ₗ[k] K :=
    { toFun := fun x => f * x
      invFun := fun x => f⁻¹ * x
      map_add' := fun x y => mul_add f x y
      map_smul' := fun c x => by simp [Algebra.smul_def, mul_left_comm]
      left_inv := fun x => by simp [hf0]
      right_inv := fun x => by simp [hf0] }
  have hM : (Mm k K 0).map (e : K →ₗ[k] K) ≤ Mm k K a := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Mm_mem_iff] at hx
    rw [Mm_mem_iff]
    intro R hP ht
    have h1 := hx R hP ht
    rw [zpow_zero, inv_one, one_mul] at h1
    have h2 := (Mm_mem_iff.1 hf.1) R hP ht
    show (wR k K R ^ a)⁻¹ * (f * x) ∈ R
    rw [← mul_assoc]; exact mul_mem h2 h1
  have hN : (Nm k K 0).map (e : K →ₗ[k] K) ≤ Nm k K a := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Nm_mem_iff] at hx
    rw [Nm_mem_iff]
    intro R hP ht
    have h1 := hx R hP ht
    rw [zpow_zero, inv_one, one_mul] at h1
    have h2 := (Nm_mem_iff.1 hf.2) R hP ht
    show (wR k K R ^ a)⁻¹ * (f * x) ∈ R
    rw [← mul_assoc]; exact mul_mem h2 h1
  obtain ⟨L0M, L0N, -⟩ := FFlat hS 0
  have hq0 := h1_fin L0M L0N
  have hq : Module.Finite k (K ⧸ ((Mm k K 0).map (e : K →ₗ[k] K) ⊔ (Nm k K 0).map (e : K →ₗ[k] K))) :=
    Module.Finite.equiv (Submodule.Quotient.equiv _ _ e (Submodule.map_sup _ _ _))
  rw [← chi_map e]
  exact chi_mono hM hN (FFlat hS a).2.2 hq

lemma Mm_le_succ (hS : FFSetting k K) (m : ℤ) : Mm k K m ≤ Mm k K (m + 1) := by
  intro x hx
  rw [Mm_mem_iff] at hx ⊢
  intro R hP ht
  rw [zpow_add_one₀ (wR_ne hS hP), mul_inv, mul_comm ((wR k K R ^ m)⁻¹), mul_assoc]
  exact mul_mem (wR_inv_mem_fin hS hP ht) (hx R hP ht)

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma comap_subtype_inf_left' (p q : Submodule k K) : (p ⊓ q).comap p.subtype = q.comap p.subtype := by
  ext x; simp

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma comap_subtype_inf_right' (p q : Submodule k K) : (q ⊓ p).comap p.subtype = q.comap p.subtype := by
  ext x; simp

/-- the m-independent increments -/
theorem chi_succ_sub (hS : FFSetting k K) :
    ∃ d : ℤ, ∀ m : ℤ, chi k K (Mm k K (m + 1)) (Nm k K (m + 1)) - chi k K (Mm k K m) (Nm k K m) = d := by
  classical
  have := hS.fin
  have := hS.charZero
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  set B := (FFP_wR_unit hS).toFinset with hB
  have hBmem : ∀ R, R ∈ B ↔ IsPlace k K R ∧ ¬ (wR k K R ∈ R ∧ (wR k K R)⁻¹ ∈ R) := fun R =>
    Set.Finite.mem_toFinset _
  set Tf := B.filter (fun R => tt k K ∈ R) with hTf
  set Ti := B.filter (fun R => tt k K ∉ R) with hTi
  have hTf' : ∀ R ∈ Tf, PlA k[X] R := by
    intro R hR
    rw [Finset.mem_filter, hBmem] at hR
    exact (plA_poly_iff R).2 ⟨hR.1.1, hR.2⟩
  have hTi' : ∀ R ∈ Ti, PlA (Oinf k) R := by
    intro R hR
    rw [Finset.mem_filter, hBmem] at hR
    exact (plA_Oinf_iff R).2 ⟨hR.1.1, hR.2⟩
  have hunitf : ∀ R, PlA k[X] R → R ∉ Tf → wR k K R ∈ R ∧ (wR k K R)⁻¹ ∈ R := by
    intro R hR hRT
    obtain ⟨hP, ht⟩ := (plA_poly_iff R).1 hR
    by_contra h
    exact hRT (Finset.mem_filter.2 ⟨(hBmem R).2 ⟨hP, h⟩, ht⟩)
  have huniti : ∀ R, PlA (Oinf k) R → R ∉ Ti → wR k K R ∈ R ∧ (wR k K R)⁻¹ ∈ R := by
    intro R hR hRT
    obtain ⟨hP, ht⟩ := (plA_Oinf_iff R).1 hR
    by_contra h
    exact hRT (Finset.mem_filter.2 ⟨(hBmem R).2 ⟨hP, h⟩, ht⟩)
  let w : ValuationSubring K → K := fun R => wR k K R
  let winv : ValuationSubring K → K := fun R => (wR k K R)⁻¹
  let DM : ℕ := Module.finrank k ↥(Submodule.pi Set.univ (fun i : Tf =>
        (lineR k K i.1 (hk_poly i.1 (hTf' i.1 i.2)) (w i.1)).map
          (lineR k K i.1 (hk_poly i.1 (hTf' i.1 i.2)) 1).mkQ))
  let DN1 : ℕ := Module.finrank k ↥(Submodule.pi Set.univ (fun i : Ti =>
        (lineR k K i.1 (hk_inf i.1 (hTi' i.1 i.2)) (w i.1)).map
          (lineR k K i.1 (hk_inf i.1 (hTi' i.1 i.2)) 1).mkQ))
  let DN0 : ℕ := Module.finrank k ↥(Submodule.pi Set.univ (fun i : Ti =>
        (lineR k K i.1 (hk_inf i.1 (hTi' i.1 i.2)) (winv i.1)).map
          (lineR k K i.1 (hk_inf i.1 (hTi' i.1 i.2)) 1).mkQ))
  refine ⟨(DM : ℤ) + DN1 - DN0, fun m => ?_⟩
  have hAf := fun n => adm_wpow hS k[X] (fun R h => place_of_poly h) n
  have hAi := fun n => adm_wpow hS (Oinf k) (fun R h => place_of_inf h) n
  have hw0f : ∀ R, PlA k[X] R → wR k K R ≠ 0 := fun R h => wR_ne hS (place_of_poly h)
  have hw0i : ∀ R, PlA (Oinf k) R → wR k K R ≠ 0 := fun R h => wR_ne hS (place_of_inf h)
  -- lattices
  have LM0 : IsPolyLattice (Mm k K m) := Lfin_lattice (hAf m)
  have LM1 : IsPolyLattice (Mm k K (m + 1)) := Lfin_lattice (hAf (m + 1))
  have LNc : IsInfLattice (Nm k K m ⊓ Nm k K (m + 1)) := Linf_inf_lattice (hAi m) (hAi (m + 1))
  have F11 : Module.Finite k ↥(Mm k K (m + 1) ⊓ Nm k K (m + 1)) :=
    Lfin_Linf_finite (hAf (m + 1)) (hAi (m + 1))
  have F00 : Module.Finite k ↥(Mm k K m ⊓ Nm k K m) := Lfin_Linf_finite (hAf m) (hAi m)
  have F1c : Module.Finite k ↥(Mm k K (m + 1) ⊓ (Nm k K m ⊓ Nm k K (m + 1))) :=
    h0_mono' le_rfl inf_le_right F11
  have Q0c := h1_fin LM0 LNc
  have Q1c := h1_fin LM1 LNc
  have s1 := chi_stepN (M := Mm k K (m + 1)) (inf_le_right : Nm k K m ⊓ Nm k K (m + 1) ≤ _) F11 Q1c
  have s2 := chi_stepM (N := Nm k K m ⊓ Nm k K (m + 1)) (Mm_le_succ hS m) F1c Q0c
  have s3 := chi_stepN (M := Mm k K m) (inf_le_left : Nm k K m ⊓ Nm k K (m + 1) ≤ _) F00 Q0c
  rw [comap_subtype_inf_right'] at s1
  rw [comap_subtype_inf_left'] at s3
  -- the three increments
  have eM : Module.finrank k (Mm k K (m + 1) ⧸ (Mm k K m).comap (Mm k K (m + 1)).subtype) = DM := by
    rw [Mm_eq, Mm_eq, Lfin_eq, Lfin_eq]
    refine QF (integralClosure k[X] K) hk_poly Tf hTf' _ _ w (fun R h => zpow_ne_zero _ (hw0f R h))
      (fun R h => zpow_ne_zero _ (hw0f R h)) ?_ ?_
    · intro R hR hRT
      obtain ⟨u1, u2⟩ := hunitf R hR hRT
      exact ⟨(unit_zpow u1 u2 _).2, (unit_zpow u1 u2 _).1, (unit_zpow u1 u2 _).2, (unit_zpow u1 u2 _).1⟩
    · intro R hR
      have := hw0f R (hTf' R hR)
      simp only [w]; rw [zpow_add_one₀ this]; field_simp
  have eN1 : Module.finrank k (Nm k K (m + 1) ⧸ (Nm k K m).comap (Nm k K (m + 1)).subtype) = DN1 := by
    rw [Nm_eq, Nm_eq, Linf_eq, Linf_eq]
    refine QF (integralClosure (Oinf k) K) hk_inf Ti hTi' _ _ w (fun R h => zpow_ne_zero _ (hw0i R h))
      (fun R h => zpow_ne_zero _ (hw0i R h)) ?_ ?_
    · intro R hR hRT
      obtain ⟨u1, u2⟩ := huniti R hR hRT
      exact ⟨(unit_zpow u1 u2 _).2, (unit_zpow u1 u2 _).1, (unit_zpow u1 u2 _).2, (unit_zpow u1 u2 _).1⟩
    · intro R hR
      have := hw0i R (hTi' R hR)
      simp only [w]; rw [zpow_add_one₀ this]; field_simp
  have eN0 : Module.finrank k (Nm k K m ⧸ (Nm k K (m + 1)).comap (Nm k K m).subtype) = DN0 := by
    rw [Nm_eq, Nm_eq, Linf_eq, Linf_eq]
    refine QF (integralClosure (Oinf k) K) hk_inf Ti hTi' _ _ winv (fun R h => zpow_ne_zero _ (hw0i R h))
      (fun R h => zpow_ne_zero _ (hw0i R h)) ?_ ?_
    · intro R hR hRT
      obtain ⟨u1, u2⟩ := huniti R hR hRT
      exact ⟨(unit_zpow u1 u2 _).2, (unit_zpow u1 u2 _).1, (unit_zpow u1 u2 _).2, (unit_zpow u1 u2 _).1⟩
    · intro R hR
      have := hw0i R (hTi' R hR)
      simp only [winv]; rw [zpow_add_one₀ this]; field_simp
  rw [eN1] at s1
  rw [eM] at s2
  rw [eN0] at s3
  linarith

/-! FF-b2 : chi(m) is affine in m -/
theorem FFb_affine (hS : FFSetting k K) (m : ℤ) :
    chi k K (Mm k K (m + 1)) (Nm k K (m + 1)) - chi k K (Mm k K m) (Nm k K m) =
      chi k K (Mm k K 1) (Nm k K 1) - chi k K (Mm k K 0) (Nm k K 0) := by
  obtain ⟨d, hd⟩ := chi_succ_sub hS
  have h0 := hd 0
  rw [zero_add] at h0
  rw [hd m, h0]

end Final

end

end PsiFibrePluriRank
