import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book012LocalField

-- GaloisCohomology.Cyclic.NormKernelVanishing
section
namespace CyclicCohomology

noncomputable section

open CategoryTheory

universe u

theorem isCyclic_of_generator {G : Type} [Group G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) : IsCyclic G := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro _
    exact Subgroup.mem_top x
  · intro _
    exact hg x

abbrev extensionSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (_hLK : L.toSubgroup ≤ K.toSubgroup) :
    Subgroup K.toSubgroup :=
  L.toSubgroup.subgroupOf K.toSubgroup

noncomputable def extensionFixedRepresentation {G : Type} [Group G]
    [TopologicalSpace G] (A : Rep.{0} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    Rep ℤ (K.toSubgroup ⧸ extensionSubgroup K L hLK) := by
  exact Rep.quotientToInvariants
    (Rep.res K.toSubgroup.subtype A)
    (extensionSubgroup K L hLK)

def IsContinuousDiscreteRepresentation {G : Type} [Group G] [TopologicalSpace G]
    (A : Rep.{0} ℤ G) : Prop :=

  letI : TopologicalSpace A.V := ⊥
  Continuous fun p : G × A.V => A.ρ p.1 p.2

def SatisfiesCyclicNormKernelVanishing {G : Type} [Group G] [TopologicalSpace G]
    (A : Rep.{0} ℤ G) : Prop :=
  ∀ (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK))
    (g : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (_hg : ∀ x, x ∈ Subgroup.zpowers g),
      letI := hnormal
      letI := hfinite
      letI := Fintype.ofFinite
        (K.toSubgroup ⧸ extensionSubgroup K L hLK)
      Limits.IsZero
        (tateCohomology (extensionFixedRepresentation A K L hLK hnormal) (-1))

noncomputable def finiteCyclicH1IsoTateHMinusOne {G : Type} [Group G] [Fintype G]
    (A : Rep.{0} ℤ G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    groupCohomology.H1 A ≅ tateCohomology A (-1) := by
  letI : IsCyclic G := isCyclic_of_generator g hg
  letI : CommGroup G := IsCyclic.commGroup (α := G)
  let e :
      groupCohomology.H1 A ≅
        (Rep.FiniteCyclicGroup.subCompNormHom A g).homology := by
    simpa using
      (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 1 (by simp))
  exact e ≪≫ (TateCohomology.isoFiniteCyclicNegOne A g hg).symm

theorem normKernel_le_sigmaMinusOneRange_of_tateHMinusOne_isZero
    {G : Type} [Group G] [Fintype G]
    (A : Rep.{0} ℤ G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hzero : Limits.IsZero (tateCohomology A (-1))) :
    ∀ x : A.V, A.norm.asHom.hom x = 0 →
      ∃ y : A.V, A.ρ g y - y = x := by
  let : IsCyclic G := isCyclic_of_generator g hg
  let : CommGroup G := IsCyclic.commGroup (α := G)
  have hH1 : Limits.IsZero (groupCohomology.H1 A) :=
    Limits.IsZero.of_iso hzero (finiteCyclicH1IsoTateHMinusOne A g hg)
  let : Subsingleton (groupCohomology.H1 A) :=
    ModuleCat.subsingleton_of_isZero hH1
  intro x hx
  let : Module ℤ A.V := A.hV2
  let x' : LinearMap.ker A.norm.asHom.hom.toLinearMap := ⟨x, hx⟩
  have hclass :
      Rep.FiniteCyclicGroup.groupCohomologyπOdd A g hg 1 (by simp) x' = 0 :=
    Subsingleton.elim _ _
  rcases (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
    A g hg 1 (by simp) x').1 hclass with ⟨y, hy⟩
  exact ⟨y, by simpa [Rep.sub_hom] using hy⟩

end
end CyclicCohomology
end


-- GaloisCohomology.Kummer.Abstract.KummerCyclicOperator
section
namespace KummerTheory

open CyclicCohomology

noncomputable section

open CategoryTheory

def representationStabilizer {Q : IntegralRepGroupType} [Group Q]
    (B : Rep ℤ Q) (a : B.V) : Subgroup Q := by
  letI : Module ℤ B.V := B.hV2
  exact
    { carrier := {q | B.ρ q a = a}
      one_mem' := by
        change B.ρ (1 : Q) a = a
        exact congrArg (fun f : Module.End ℤ B.V => f a) (map_one B.ρ)
      mul_mem' := by
        intro q r hq hr
        change B.ρ (q * r) a = a
        rw [map_mul]
        change B.ρ q (B.ρ r a) = a
        rw [hr, hq]
      inv_mem' := by
        intro q hq
        change B.ρ q⁻¹ a = a
        calc
          B.ρ q⁻¹ a = B.ρ q⁻¹ (B.ρ q a) := congrArg (B.ρ q⁻¹) hq.symm
          _ = a := Representation.inv_self_apply B.ρ q a }

theorem cyclic_single_radical_of_tateHMinusOne_isZero
    {Q : IntegralRepGroupType} [Group Q] [Fintype Q]
    (B : Rep ℤ Q) (g : Q) (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (hzero : Limits.IsZero (tateCohomology B (-1)))
    (wp : B ⟶ B) (n : ℕ+) (xi : B.V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ q : Q, B.ρ q xi = xi)
    (hexponent : ∀ q : Q, q ^ (n : ℕ) = 1) :
    ∃ a : B.V,
      (∀ q : Q, B.ρ q (wp.hom a) = wp.hom a) ∧
      representationStabilizer B a = ⊥ := by
  let d := Fintype.card Q
  let eta : B.V := ((n : ℕ) / d) • xi
  have hd_pos : 0 < d := Fintype.card_pos
  have hn_pos : 0 < (n : ℕ) := n.pos
  have hg_order : orderOf g = d :=
    by simpa [d] using orderOf_eq_card_of_forall_mem_zpowers hg
  have hdegree : d ∣ (n : ℕ) := by
    rw [← hg_order]
    exact orderOf_dvd_of_pow_eq_one (hexponent g)
  have hquot_pos : 0 < (n : ℕ) / d :=
    Nat.div_pos (Nat.le_of_dvd hn_pos hdegree) hd_pos
  have hquot_dvd : (n : ℕ) / d ∣ addOrderOf xi := by
    rw [hxi_order]
    exact Nat.div_dvd_of_dvd hdegree
  have heta_order : addOrderOf eta = d := by
    calc
      addOrderOf eta = addOrderOf xi / ((n : ℕ) / d) :=
        addOrderOf_nsmul_of_dvd hquot_pos.ne' hquot_dvd
      _ = (n : ℕ) / ((n : ℕ) / d) := by rw [hxi_order]
      _ = d := Nat.div_div_self hdegree hn_pos.ne'
  have heta_fixed (q : Q) : B.ρ q eta = eta := by
    simp only [eta, map_nsmul, hxi_fixed]
  have heta_kernel : wp.hom eta = 0 := by
    simp only [eta, map_nsmul, hxi_kernel, smul_zero]
  have heta_norm : B.norm.asHom.hom eta = 0 := by
    have hnorm : B.norm.asHom.hom eta = d • eta := by
      simp [Rep.norm, Representation.norm, d, heta_fixed]
    rw [hnorm, ← heta_order]
    exact addOrderOf_nsmul_eq_zero eta
  obtain ⟨a, ha⟩ :=
    normKernel_le_sigmaMinusOneRange_of_tateHMinusOne_isZero
      B g hg hzero eta heta_norm
  have ha' : B.ρ g a = eta + a := by
    exact eq_add_of_sub_eq ha
  have hwp_g_fixed : B.ρ g (wp.hom a) = wp.hom a := by
    apply sub_eq_zero.mp
    calc
      B.ρ g (wp.hom a) - wp.hom a =
          wp.hom (B.ρ g a) - wp.hom a := by rw [Rep.hom_comm_apply]
      _ = wp.hom (B.ρ g a - a) := by rw [map_sub]
      _ = wp.hom eta := by rw [ha]
      _ = 0 := heta_kernel
  have hwp_fixed (q : Q) : B.ρ q (wp.hom a) = wp.hom a := by
    let H := representationStabilizer B (wp.hom a)
    have hg_mem : g ∈ H := hwp_g_fixed
    exact (Subgroup.zpowers_le.mpr hg_mem) (hg q)
  have horbit (i : ℕ) : B.ρ (g ^ i) a = i • eta + a := by
    induction i with
    | zero => simp
    | succ i hi =>
        rw [pow_succ', map_mul]
        change B.ρ g (B.ρ (g ^ i) a) = _
        rw [hi, map_add, map_nsmul, heta_fixed, ha']
        simp only [succ_nsmul]
        abel
  refine ⟨a, hwp_fixed, ?_⟩
  ext q
  constructor
  · intro hq
    have hq_fixed : B.ρ q a = a := hq
    obtain ⟨i, hi, _⟩ := IsCyclic.unique_zpow_zmod hg q
    have hi_smul : i.val • eta = 0 := by
      have := horbit i.val
      rw [← hi, hq_fixed] at this
      have hsub := congrArg (fun x : B.V => x - a) this
      simpa using hsub.symm
    have hd_dvd : d ∣ i.val := by
      rw [← heta_order]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hi_smul
    have hi_lt : i.val < d := i.val_lt
    have hi_zero : i.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hd_dvd hi_lt
    rw [hi, hi_zero, pow_zero]
    exact Subgroup.mem_bot.mpr rfl
  · intro hq
    rw [Subgroup.mem_bot] at hq
    subst q
    exact Subgroup.one_mem _

theorem cyclicOperator_singleRadical_of_normKernelVanishing
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hAxiom : SatisfiesCyclicNormKernelVanishing A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (g : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (wp : extensionFixedRepresentation A K L hLK hnormal ⟶
      extensionFixedRepresentation A K L hLK hnormal)
    (n : ℕ+) (xi : (extensionFixedRepresentation A K L hLK hnormal).V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      (extensionFixedRepresentation A K L hLK hnormal).ρ q xi = xi)
    (hexponent : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      q ^ (n : ℕ) = 1) :
    ∃ a : (extensionFixedRepresentation A K L hLK hnormal).V,
      (∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
        (extensionFixedRepresentation A K L hLK hnormal).ρ q (wp.hom a) = wp.hom a) ∧
      representationStabilizer (extensionFixedRepresentation A K L hLK hnormal) a = ⊥ := by
  let : Fintype (K.toSubgroup ⧸ extensionSubgroup K L hLK) :=
    Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  have hzero : Limits.IsZero
      (tateCohomology (extensionFixedRepresentation A K L hLK hnormal) (-1)) :=
    hAxiom K L hLK hnormal hfinite g hg
  apply cyclic_single_radical_of_tateHMinusOne_isZero
    (extensionFixedRepresentation A K L hLK hnormal) g hg hzero
    wp n xi hxi_order hxi_kernel hxi_fixed hexponent

end
end KummerTheory
end


-- GaloisCohomology.Kummer.Abstract.KummerGlobalOperator
section
namespace KummerTheory

open CyclicCohomology

noncomputable section

open CategoryTheory

noncomputable def extensionFixedEndomorphism
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (wp : A ⟶ A) :
    extensionFixedRepresentation A K L hLK hnormal ⟶
      extensionFixedRepresentation A K L hLK hnormal :=
  (Rep.quotientToInvariantsFunctor (k := ℤ) (extensionSubgroup K L hLK)).map
    ((Rep.resFunctor K.toSubgroup.subtype).map wp)

noncomputable def extensionFixedKernelElement
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (xi : A.V) (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi) :
    (extensionFixedRepresentation A K L hLK hnormal).V :=
  ⟨xi, by
    intro s
    change A.ρ s.1.1 xi = xi
    exact hxi_fixed s.1⟩

@[simp]
theorem extensionFixedKernelElement_val
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (xi : A.V) (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi) :
    (extensionFixedKernelElement A K L hLK xi hxi_fixed).1 = xi := rfl

@[simp]
theorem extensionFixedEndomorphism_apply_val
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (wp : A ⟶ A) (x : (extensionFixedRepresentation A K L hLK hnormal).V) :
    ((extensionFixedEndomorphism A K L hLK wp).hom x).1 = wp.hom x.1 := by
  rfl

theorem extensionFixedKernelElement_addOrderOf
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (xi : A.V) (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi) :
    addOrderOf (extensionFixedKernelElement A K L hLK xi hxi_fixed) = addOrderOf xi := by
  let incl : (extensionFixedRepresentation A K L hLK hnormal).V →+ A.V :=
    { toFun := fun x => x.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  calc
    addOrderOf (extensionFixedKernelElement A K L hLK xi hxi_fixed) =
        addOrderOf (incl (extensionFixedKernelElement A K L hLK xi hxi_fixed)) :=
      (addOrderOf_injective incl (fun _ _ h => Subtype.ext h)
        (extensionFixedKernelElement A K L hLK xi hxi_fixed)).symm
    _ = addOrderOf xi := by rfl

theorem extensionFixedKernelElement_in_kernel
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (wp : A ⟶ A) (xi : A.V)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hxi_kernel : wp.hom xi = 0) :
    (extensionFixedEndomorphism A K L hLK wp).hom
      (extensionFixedKernelElement A K L hLK xi hxi_fixed) = 0 := by
  apply Subtype.ext
  change wp.hom xi = 0
  exact hxi_kernel

theorem extensionFixedKernelElement_fixed
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (xi : A.V) (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    (extensionFixedRepresentation A K L hLK hnormal).ρ q
        (extensionFixedKernelElement A K L hLK xi hxi_fixed) =
      extensionFixedKernelElement A K L hLK xi hxi_fixed := by
  refine QuotientGroup.induction_on q ?_
  intro k
  apply Subtype.ext
  exact hxi_fixed k

theorem cyclicGlobalOperator_singleRadical
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hAxiom : SatisfiesCyclicNormKernelVanishing A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (g : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (wp : A ⟶ A) (n : ℕ+) (xi : A.V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hexponent : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      q ^ (n : ℕ) = 1) :
    ∃ a : (extensionFixedRepresentation A K L hLK hnormal).V,
      (∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
        (extensionFixedRepresentation A K L hLK hnormal).ρ q
            ((extensionFixedEndomorphism A K L hLK wp).hom a) =
          (extensionFixedEndomorphism A K L hLK wp).hom a) ∧
      representationStabilizer (extensionFixedRepresentation A K L hLK hnormal) a = ⊥ := by
  let xiL := extensionFixedKernelElement A K L hLK xi hxi_fixed
  apply cyclicOperator_singleRadical_of_normKernelVanishing
    A hAxiom K L hLK g hg (extensionFixedEndomorphism A K L hLK wp)
    n xiL
  · simpa [xiL, extensionFixedKernelElement_addOrderOf] using hxi_order
  · exact extensionFixedKernelElement_in_kernel
      A K L hLK wp xi hxi_fixed hxi_kernel
  · exact extensionFixedKernelElement_fixed A K L hLK xi hxi_fixed
  · exact hexponent

end
end KummerTheory
end


-- GaloisCohomology.Kummer.Abstract.KummerAbelianCyclicFactors
section
namespace KummerTheory

open CyclicCohomology

noncomputable section

section FiniteAbelianCyclicFactors

theorem finiteCommGroup_exists_jointlyFaithful_cyclic_factors
    (Q : Type*) [CommGroup Q] [Finite Q] :
    ∃ (ι : Type 0) (_ : Fintype ι) (m : ι → ℕ),
      (∀ i, 1 < m i) ∧
      ∃ f : ∀ i, Q →* Multiplicative (ZMod (m i)),
        (∀ i, Function.Surjective (f i)) ∧
        (⨅ i, MonoidHom.ker (f i)) = ⊥ := by
  obtain ⟨ι, hι, m, hm, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  let f : ∀ i, Q →* Multiplicative (ZMod (m i)) := fun i =>
    (Pi.evalMonoidHom (fun j => Multiplicative (ZMod (m j))) i).comp e
  refine ⟨ι, hι, m, hm, f, ?_, ?_⟩
  · intro i
    exact (Function.surjective_eval i).comp e.surjective
  · apply le_antisymm
    · intro x hx
      rw [Subgroup.mem_bot]
      apply e.injective
      ext i
      have hxi : x ∈ MonoidHom.ker (f i) :=
        (Subgroup.mem_iInf.mp hx) i
      simpa [f] using MonoidHom.mem_ker.mp hxi
    · exact bot_le

section Pullback

variable {P C : Type*} [Group P] [Group C]
  (H : Subgroup P) [H.Normal]

def cyclicFactorSubgroup (f : (P ⧸ H) →* C) : Subgroup P :=
  MonoidHom.ker (f.comp (QuotientGroup.mk' H))

instance cyclicFactorSubgroup_normal (f : (P ⧸ H) →* C) :
    (cyclicFactorSubgroup H f).Normal :=
  MonoidHom.normal_ker _

theorem le_cyclicFactorSubgroup (f : (P ⧸ H) →* C) :
    H ≤ cyclicFactorSubgroup H f := by
  intro x hx
  rw [cyclicFactorSubgroup, MonoidHom.mem_ker, MonoidHom.comp_apply]
  have hmk : (x : P ⧸ H) = 1 :=
    (QuotientGroup.eq_one_iff (N := H) x).2 hx
  exact (congrArg f hmk).trans (map_one f)

theorem cyclic_cyclicFactorSubgroup_quotient
    [IsCyclic C] (f : (P ⧸ H) →* C) (hf : Function.Surjective f) :
    IsCyclic (P ⧸ cyclicFactorSubgroup H f) := by
  let F : P →* C := f.comp (QuotientGroup.mk' H)
  have hF : Function.Surjective F :=
    hf.comp (QuotientGroup.mk'_surjective H)
  let e : (P ⧸ MonoidHom.ker F) ≃* C :=
    QuotientGroup.quotientKerEquivOfSurjective F hF
  change IsCyclic (P ⧸ MonoidHom.ker F)
  exact (e.isCyclic).2 inferInstance

theorem finite_cyclicFactorSubgroup_quotient
    [Finite C] (f : (P ⧸ H) →* C) (hf : Function.Surjective f) :
    Finite (P ⧸ cyclicFactorSubgroup H f) := by
  let F : P →* C := f.comp (QuotientGroup.mk' H)
  have hF : Function.Surjective F :=
    hf.comp (QuotientGroup.mk'_surjective H)
  let e : (P ⧸ MonoidHom.ker F) ≃* C :=
    QuotientGroup.quotientKerEquivOfSurjective F hF
  change Finite (P ⧸ MonoidHom.ker F)
  exact Finite.of_equiv C e.symm.toEquiv

variable {ι : Type*} {Cι : ι → Type*} [∀ i, Group (Cι i)]

theorem iInf_cyclicFactorSubgroup_eq
    (f : ∀ i, (P ⧸ H) →* Cι i)
    (hfaithful : (⨅ i, MonoidHom.ker (f i)) = ⊥) :
    (⨅ i, cyclicFactorSubgroup H (f i)) = H := by
  apply le_antisymm
  · intro x hx
    have hq : (x : P ⧸ H) ∈ ⨅ i, MonoidHom.ker (f i) := by
      rw [Subgroup.mem_iInf]
      intro i
      exact (Subgroup.mem_iInf.mp hx) i
    rw [hfaithful, Subgroup.mem_bot] at hq
    exact (QuotientGroup.eq_one_iff x).1 hq
  · exact le_iInf fun i => le_cyclicFactorSubgroup H (f i)

end Pullback

end FiniteAbelianCyclicFactors

section ClosedCyclicSubextensions

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem extensionSubgroup_isClosed
    {G : Type*} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup) :
    IsClosed (extensionSubgroup (G := G) K L hLK : Set K.toSubgroup) := by
  change IsClosed ((fun x : K.toSubgroup => (x : G)) ⁻¹' (L : Set G))
  exact L.isClosed'.preimage continuous_subtype_val

variable [IsTopologicalGroup G]

theorem cyclicFactorSubgroup_isClosed
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    IsClosed
      (cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f :
        Set K.toSubgroup) := by
  let H := extensionSubgroup (G := G) K L hLK
  let : IsClosed (H : Set K.toSubgroup) := extensionSubgroup_isClosed K L hLK
  haveI : Finite (K.toSubgroup ⧸ H) := hfinite
  haveI : T1Space (K.toSubgroup ⧸ H) := QuotientGroup.instT1Space
  change IsClosed
    ((QuotientGroup.mk' H) ⁻¹' (MonoidHom.ker f : Set (K.toSubgroup ⧸ H)))
  exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk

def closedCyclicFactorSubgroup
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    ClosedSubgroup G where
  toSubgroup :=
    (cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f).map
      K.toSubgroup.subtype
  isClosed' := by
    change IsClosed
      ((fun x : K.toSubgroup => (x : G)) ''
        (cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f :
          Set K.toSubgroup))
    exact K.isClosed'.isClosedMap_subtype_val _
      (cyclicFactorSubgroup_isClosed K L hLK f)

theorem closedCyclicFactorSubgroup_le_base
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    (closedCyclicFactorSubgroup K L hLK f).toSubgroup ≤ K.toSubgroup := by
  rintro x ⟨y, hy, rfl⟩
  exact y.property

theorem le_closedCyclicFactorSubgroup
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    L.toSubgroup ≤
      (closedCyclicFactorSubgroup (hfinite := hfinite) K L hLK f).toSubgroup := by
  intro x hx
  let y : K.toSubgroup := ⟨x, hLK hx⟩
  have hyH : y ∈ extensionSubgroup (G := G) K L hLK := by
    exact hx
  have hyS : y ∈ cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f :=
    le_cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f hyH
  exact ⟨y, hyS, rfl⟩

theorem extensionSubgroup_closedCyclicFactorSubgroup_eq
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
        (closedCyclicFactorSubgroup_le_base K L hLK f) =
      cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f := by
  ext x
  simp [extensionSubgroup, closedCyclicFactorSubgroup]
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = x := Subtype.ext hxy
    simpa [hyx] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

instance extensionSubgroup_closedCyclicFactorSubgroup_normal
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    (extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
      (closedCyclicFactorSubgroup_le_base K L hLK f)).Normal := by
  rw [extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK f]
  infer_instance

theorem finite_extensionSubgroup_closedCyclicFactorSubgroup_quotient
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C] [Finite C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C)
    (hf : Function.Surjective f) :
    Finite
      (K.toSubgroup ⧸
        extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
          (closedCyclicFactorSubgroup_le_base K L hLK f)) := by
  rw [extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK f]
  exact finite_cyclicFactorSubgroup_quotient
    (extensionSubgroup (G := G) K L hLK) f hf

theorem cyclic_extensionSubgroup_closedCyclicFactorSubgroup_quotient
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C] [IsCyclic C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C)
    (hf : Function.Surjective f) :
    IsCyclic
      (K.toSubgroup ⧸
        extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
          (closedCyclicFactorSubgroup_le_base K L hLK f)) := by
  let e := QuotientGroup.quotientMulEquivOfEq
    (extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK f)
  exact e.isCyclic.2
    (cyclic_cyclicFactorSubgroup_quotient
      (extensionSubgroup (G := G) K L hLK) f hf)

theorem extensionSubgroup_closedCyclicFactorSubgroup_quotient_pow_eq_one
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C)
    {n : ℕ}
    (hexponent : ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK,
      q ^ n = 1) :
    ∀ q : K.toSubgroup ⧸
        extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
          (closedCyclicFactorSubgroup_le_base K L hLK f),
      q ^ n = 1 := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  change (QuotientGroup.mk'
      (extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
        (closedCyclicFactorSubgroup_le_base K L hLK f))) x ^ n = 1
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff (N :=
    extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
      (closedCyclicFactorSubgroup_le_base K L hLK f)) (x ^ n)).2
  rw [extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK f]
  change f ((QuotientGroup.mk'
    (extensionSubgroup (G := G) K L hLK)) (x ^ n)) = 1
  rw [map_pow, hexponent, map_one]

end ClosedCyclicSubextensions

end
end KummerTheory
end


-- GaloisCohomology.Kummer.Abstract.KummerFixedField
section
namespace KummerTheory

open CyclicCohomology

noncomputable section

def setFixingSubgroup
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K : ClosedSubgroup G) (S : Set A.V) : Subgroup G := by
  letI : Module ℤ A.V := A.hV2
  exact
    { carrier := {σ | σ ∈ K ∧ ∀ a, a ∈ S → A.ρ σ a = a}
      one_mem' := by
        refine ⟨K.one_mem, ?_⟩
        intro a _ha
        exact congrArg (fun f : Module.End ℤ A.V => f a) (map_one A.ρ)
      mul_mem' := by
        intro σ τ hσ hτ
        refine ⟨K.mul_mem hσ.1 hτ.1, ?_⟩
        intro a ha
        rw [map_mul]
        change A.ρ σ (A.ρ τ a) = a
        rw [hτ.2 a ha, hσ.2 a ha]
      inv_mem' := by
        intro σ hσ
        refine ⟨K.inv_mem hσ.1, ?_⟩
        intro a ha
        calc
          A.ρ σ⁻¹ a = A.ρ σ⁻¹ (A.ρ σ a) :=
            congrArg (A.ρ σ⁻¹) (hσ.2 a ha).symm
          _ = a := Representation.inv_self_apply A.ρ σ a }

theorem isClosed_setOf_representation_fixed
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (a : A.V) : IsClosed {σ : G | A.ρ σ a = a} := by
  let : TopologicalSpace A.V := ⊥
  let : DiscreteTopology A.V := discreteTopology_bot A.V
  have horbit : Continuous (fun σ : G => A.ρ σ a) :=
    hcontinuous.comp (continuous_id.prodMk continuous_const)
  have hsingleton : IsClosed ({a} : Set A.V) := isClosed_discrete {a}
  change IsClosed ((fun σ : G => A.ρ σ a) ⁻¹' ({a} : Set A.V))
  exact hsingleton.preimage horbit

theorem setFixingSubgroup_isClosed
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K : ClosedSubgroup G) (S : Set A.V) :
    IsClosed (setFixingSubgroup A K S : Set G) := by
  change IsClosed ((K : Set G) ∩ {σ : G | ∀ a, a ∈ S → A.ρ σ a = a})
  apply K.isClosed'.inter
  have hset : {σ : G | ∀ a, a ∈ S → A.ρ σ a = a} =
      ⋂ a : S, {σ : G | A.ρ σ a.1 = a.1} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun a =>
    isClosed_setOf_representation_fixed A hcontinuous a.1

def closedSetFixingSubgroup
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K : ClosedSubgroup G) (S : Set A.V) : ClosedSubgroup G :=
  ⟨setFixingSubgroup A K S, setFixingSubgroup_isClosed A hcontinuous K S⟩

@[simp]
theorem mem_closedSetFixingSubgroup_iff
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K : ClosedSubgroup G) (S : Set A.V) (σ : G) :
    σ ∈ closedSetFixingSubgroup A hcontinuous K S ↔
      σ ∈ K ∧ ∀ a, a ∈ S → A.ρ σ a = a :=
  Iff.rfl

end
end KummerTheory
end


-- GaloisCohomology.Kummer.Abstract.KummerAbelianAssembly
section
namespace KummerTheory

open CyclicCohomology

noncomputable section

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

@[simp]
theorem mem_extensionSubgroup_iff
    {G : Type*} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    (k : K.toSubgroup) :
    k ∈ extensionSubgroup (G := G) K L hLK ↔ (k : G) ∈ L :=
  Iff.rfl

@[simp]
theorem extensionFixedRepresentation_quotient_mk_apply_val
    (A : Rep ℤ G) (K M : ClosedSubgroup G)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K M hMK).Normal]
    (a : (extensionFixedRepresentation A K M hMK hnormal).V)
    (k : K.toSubgroup) :
    ((extensionFixedRepresentation A K M hMK hnormal).ρ
      ((QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k) a).1 =
      A.ρ k.1 a.1 := rfl

theorem extensionFixedRepresentation_val_fixed_iff_mem
    (A : Rep ℤ G) (K M : ClosedSubgroup G)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K M hMK).Normal]
    (a : (extensionFixedRepresentation A K M hMK hnormal).V)
    (hstabilizer :
      representationStabilizer (extensionFixedRepresentation A K M hMK hnormal) a = ⊥)
    (k : K.toSubgroup) :
    A.ρ k.1 a.1 = a.1 ↔
      k ∈ extensionSubgroup (G := G) K M hMK := by
  constructor
  · intro hk
    have hq :
        (QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k ∈
          representationStabilizer
            (extensionFixedRepresentation A K M hMK hnormal) a := by
      change
        (extensionFixedRepresentation A K M hMK hnormal).ρ
          ((QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k) a = a
      apply Subtype.ext
      exact hk
    have hq_one :
        (QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k = 1 := by
      rw [← Subgroup.mem_bot]
      rwa [← hstabilizer]
    exact (QuotientGroup.eq_one_iff k).1 hq_one
  · intro hk
    exact a.2 ⟨k, hk⟩

theorem extensionFixedEndomorphism_fixed_val
    (A : Rep ℤ G) (K M : ClosedSubgroup G)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K M hMK).Normal]
    (wp : A ⟶ A)
    (a : (extensionFixedRepresentation A K M hMK hnormal).V)
    (hfixed : ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K M hMK,
      (extensionFixedRepresentation A K M hMK hnormal).ρ q
          ((extensionFixedEndomorphism A K M hMK wp).hom a) =
        (extensionFixedEndomorphism A K M hMK wp).hom a)
    (k : K.toSubgroup) :
    A.ρ k.1 (wp.hom a.1) = wp.hom a.1 := by
  have h := hfixed
    ((QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k)
  have hval := congrArg (fun x => x.1) h
  exact hval

theorem closedSetFixingSubgroup_range_extensionFixed_eq
    [IsTopologicalGroup G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    {iota : Type*}
    (M : iota → ClosedSubgroup G)
    (hMK : ∀ i, (M i).toSubgroup ≤ K.toSubgroup)
    (hnormalM : ∀ i, (extensionSubgroup (G := G) K (M i) (hMK i)).Normal)
    (a : ∀ i,
      (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)).V)
    (hstabilizer : ∀ i,
      representationStabilizer
        (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)) (a i) = ⊥)
    (hintersect :
      (⨅ i, extensionSubgroup (G := G) K (M i) (hMK i)) =
        extensionSubgroup (G := G) K L hLK) :
    closedSetFixingSubgroup A hcontinuous K (Set.range fun i => (a i).1) = L := by
  ext sigma
  change sigma ∈
      closedSetFixingSubgroup A hcontinuous K (Set.range fun i => (a i).1) ↔
    sigma ∈ L
  rw [mem_closedSetFixingSubgroup_iff]
  constructor
  · rintro ⟨hsigmaK, hfix⟩
    let k : K.toSubgroup := ⟨sigma, hsigmaK⟩
    have hk_all : k ∈ ⨅ i, extensionSubgroup (G := G) K (M i) (hMK i) := by
      rw [Subgroup.mem_iInf]
      intro i
      apply (extensionFixedRepresentation_val_fixed_iff_mem
        A K (M i) (hMK i) (a i) (hstabilizer i) k).1
      exact hfix (a i).1 ⟨i, rfl⟩
    have hkL : k ∈ extensionSubgroup (G := G) K L hLK := by
      rw [← hintersect]
      exact hk_all
    exact (mem_extensionSubgroup_iff K L hLK k).1 hkL
  · intro hsigmaL
    have hsigmaK : sigma ∈ K := hLK hsigmaL
    refine ⟨hsigmaK, ?_⟩
    rintro _ ⟨i, rfl⟩
    let k : K.toSubgroup := ⟨sigma, hsigmaK⟩
    apply (extensionFixedRepresentation_val_fixed_iff_mem
      A K (M i) (hMK i) (a i) (hstabilizer i) k).2
    have hkL : k ∈ extensionSubgroup (G := G) K L hLK :=
      (mem_extensionSubgroup_iff K L hLK k).2 hsigmaL
    have hk_all : k ∈ ⨅ j, extensionSubgroup (G := G) K (M j) (hMK j) := by
      rw [hintersect]
      exact hkL
    exact (Subgroup.mem_iInf.mp hk_all) i

theorem finiteAbelian_globalOperator_generators
    [IsTopologicalGroup G]
    (A : Rep ℤ G) (hAxiom : SatisfiesCyclicNormKernelVanishing A)
    (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    [IsMulCommutative
      (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    (wp : A ⟶ A) (n : ℕ+) (xi : A.V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hexponent :
      ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK,
        q ^ (n : ℕ) = 1) :
    ∃ S : Set A.V,
      S.Finite ∧
      (∀ a, a ∈ S → ∀ k : K.toSubgroup,
        A.ρ k.1 (wp.hom a) = wp.hom a) ∧
      closedSetFixingSubgroup A hcontinuous K S = L := by
  obtain ⟨iota, hiota, m, _hm, f, hf, hfaithful⟩ :=
    open scoped IsMulCommutative in
    finiteCommGroup_exists_jointlyFaithful_cyclic_factors
      (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)
  let : Fintype iota := hiota
  let M : iota → ClosedSubgroup G := fun i =>
    closedCyclicFactorSubgroup K L hLK (f i)
  have hMK (i : iota) : (M i).toSubgroup ≤ K.toSubgroup := by
    exact closedCyclicFactorSubgroup_le_base K L hLK (f i)
  have hnormalM (i : iota) :
      (extensionSubgroup (G := G) K (M i) (hMK i)).Normal := by
    dsimp only [M]
    infer_instance
  have hfiniteM (i : iota) :
      Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i)) := by
    let : NeZero (m i) := ⟨(Nat.zero_lt_one.trans (_hm i)).ne'⟩
    exact finite_extensionSubgroup_closedCyclicFactorSubgroup_quotient
      K L hLK (f i) (hf i)
  have hcyclicM (i : iota) :
      IsCyclic
        (K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i)) := by
    exact cyclic_extensionSubgroup_closedCyclicFactorSubgroup_quotient
      K L hLK (f i) (hf i)
  have hexponentM (i : iota) :
      ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i),
        q ^ (n : ℕ) = 1 := by
    exact extensionSubgroup_closedCyclicFactorSubgroup_quotient_pow_eq_one
      K L hLK (f i) hexponent
  have hexists (i : iota) :
      ∃ a : (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)).V,
        (∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i),
          (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)).ρ q
              ((extensionFixedEndomorphism A K (M i) (hMK i) wp).hom a) =
            (extensionFixedEndomorphism A K (M i) (hMK i) wp).hom a) ∧
        representationStabilizer
          (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)) a = ⊥ := by
    let : (extensionSubgroup (G := G) K (M i) (hMK i)).Normal := hnormalM i
    let : Finite
        (K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i)) :=
      hfiniteM i
    let : IsCyclic
        (K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i)) :=
      hcyclicM i
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α :=
      K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i))
    exact cyclicGlobalOperator_singleRadical
      A hAxiom K (M i) (hMK i) g hg wp n xi hxi_order hxi_kernel hxi_fixed
        (hexponentM i)
  choose a hwp_fixed hstabilizer using hexists
  let S : Set A.V := Set.range fun i => (a i).1
  have hintersect :
      (⨅ i, extensionSubgroup (G := G) K (M i) (hMK i)) =
        extensionSubgroup (G := G) K L hLK := by
    change
      (⨅ i, extensionSubgroup (G := G) K
        (closedCyclicFactorSubgroup K L hLK (f i))
          (closedCyclicFactorSubgroup_le_base K L hLK (f i))) =
        extensionSubgroup (G := G) K L hLK
    simp_rw [extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK]
    exact iInf_cyclicFactorSubgroup_eq
      (extensionSubgroup (G := G) K L hLK) f hfaithful
  refine ⟨S, Set.finite_range _, ?_, ?_⟩
  · intro b hb k
    obtain ⟨i, rfl⟩ := hb
    exact extensionFixedEndomorphism_fixed_val
      A K (M i) (hMK i) wp (a i) (hwp_fixed i) k
  · exact closedSetFixingSubgroup_range_extensionFixed_eq
      A hcontinuous K L hLK M hMK hnormalM a hstabilizer hintersect

end
end KummerTheory
end


-- GaloisCohomology.Kummer.Abstract.KummerDelta
section
namespace KummerTheory

open CyclicCohomology

noncomputable section

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

def ambientFixedAddSubgroup (A : Rep ℤ G) (H : ClosedSubgroup G) :
    AddSubgroup A.V := by
  exact
    by
      refine
        { carrier :=
            {a | ∀ h : H.toSubgroup, A.ρ h.1 a = a}
          zero_mem' := ?proofZeromem, add_mem' := ?proofAddmem, neg_mem' := ?proofNegmem }
      case proofZeromem =>
        simp
      case proofAddmem =>
        intro a b ha hb h
        rw [map_add, ha h, hb h]
      case proofNegmem =>
        intro a ha h
        rw [map_neg, ha h]

@[simp]
theorem mem_ambientFixedAddSubgroup_iff
    (A : Rep ℤ G) (H : ClosedSubgroup G) (a : A.V) :
    a ∈ ambientFixedAddSubgroup A H ↔
      ∀ h : H.toSubgroup, A.ρ h.1 a = a :=
  Iff.rfl

def kummerDeltaAddSubgroup
    (A : Rep ℤ G) (wp : A ⟶ A) (K L : ClosedSubgroup G) :
    AddSubgroup A.V :=
  (ambientFixedAddSubgroup A L).map
      (AddMonoidHom.ofClass wp.hom) ⊓
    ambientFixedAddSubgroup A K

def kummerRadicalAddSubgroup
    (A : Rep ℤ G) (wp : A ⟶ A) (K L : ClosedSubgroup G) :
    AddSubgroup A.V :=
  (kummerDeltaAddSubgroup A wp K L).comap
    (AddMonoidHom.ofClass wp.hom)

@[simp]
theorem mem_kummerRadicalAddSubgroup_iff
    (A : Rep ℤ G) (wp : A ⟶ A) (K L : ClosedSubgroup G) (a : A.V) :
    a ∈ kummerRadicalAddSubgroup A wp K L ↔
      wp.hom a ∈ kummerDeltaAddSubgroup A wp K L :=
  Iff.rfl

theorem kummerRadical_fixed_of_ker_le_zmultiples
    (A : Rep ℤ G) (wp : A ⟶ A) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (xi : A.V)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hker : AddMonoidHom.ker (AddMonoidHom.ofClass wp.hom) ≤
      AddSubgroup.zmultiples xi)
    {a : A.V} (ha : a ∈ kummerRadicalAddSubgroup A wp K L)
    (l : L.toSubgroup) :
    A.ρ l.1 a = a := by
  have haDelta : wp.hom a ∈ kummerDeltaAddSubgroup A wp K L := ha
  have haImage : wp.hom a ∈
      (ambientFixedAddSubgroup A L).map
        (AddMonoidHom.ofClass wp.hom) :=
    haDelta.1
  obtain ⟨b, hb_fixed, hba⟩ := haImage
  have hba' : wp.hom b = wp.hom a := hba
  have hd_ker : a - b ∈
      AddMonoidHom.ker (AddMonoidHom.ofClass wp.hom) := by
    rw [AddMonoidHom.mem_ker]
    change wp.hom (a - b) = 0
    rw [map_sub, ← hba', sub_self]
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (hker hd_ker)
  have hd_fixed : A.ρ l.1 (a - b) = a - b := by
    rw [← hz, map_zsmul, hxi_fixed ⟨l, hLK l.property⟩]
  have hb : A.ρ l.1 b = b :=
    (mem_ambientFixedAddSubgroup_iff A L b).1 hb_fixed l
  calc
    A.ρ l.1 a = A.ρ l.1 ((a - b) + b) := by rw [sub_add_cancel]
    _ = A.ρ l.1 (a - b) + A.ρ l.1 b := by rw [map_add]
    _ = (a - b) + b := by rw [hd_fixed, hb]
    _ = a := sub_add_cancel a b

theorem finiteAbelian_kummerRadical_fixingSubgroup_eq
    [IsTopologicalGroup G]
    (A : Rep ℤ G) (hAxiom : SatisfiesCyclicNormKernelVanishing A)
    (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    [IsMulCommutative
      (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    (wp : A ⟶ A) (n : ℕ+) (xi : A.V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hker : AddMonoidHom.ker (AddMonoidHom.ofClass wp.hom) ≤
      AddSubgroup.zmultiples xi)
    (hexponent :
      ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK,
        q ^ (n : ℕ) = 1) :
    closedSetFixingSubgroup A hcontinuous K
      (kummerRadicalAddSubgroup A wp K L : Set A.V) = L := by
  obtain ⟨S, _hSfinite, hwp_fixed, hgenerate⟩ :=
    finiteAbelian_globalOperator_generators
      A hAxiom hcontinuous K L hLK wp n xi hxi_order hxi_kernel hxi_fixed
        hexponent
  have hSpreimage : S ⊆ (kummerRadicalAddSubgroup A wp K L : Set A.V) := by
    intro a ha
    change a ∈ kummerRadicalAddSubgroup A wp K L
    apply (mem_kummerRadicalAddSubgroup_iff A wp K L a).2
    constructor
    · refine ⟨a, ?_, rfl⟩
      rw [← hgenerate]
      intro l
      exact (mem_closedSetFixingSubgroup_iff A hcontinuous K S l.1).1
        l.property |>.2 a ha
    · exact hwp_fixed a ha
  ext sigma
  change sigma ∈ closedSetFixingSubgroup A hcontinuous K
      (kummerRadicalAddSubgroup A wp K L : Set A.V) ↔ sigma ∈ L
  constructor
  · intro hsigma
    have hdata :=
      (mem_closedSetFixingSubgroup_iff A hcontinuous K
        (kummerRadicalAddSubgroup A wp K L : Set A.V) sigma).1 hsigma
    have hsigmaS : sigma ∈ closedSetFixingSubgroup A hcontinuous K S :=
      (mem_closedSetFixingSubgroup_iff A hcontinuous K S sigma).2
        ⟨hdata.1, fun a ha => hdata.2 a (hSpreimage ha)⟩
    rwa [hgenerate] at hsigmaS
  · intro hsigmaL
    apply (mem_closedSetFixingSubgroup_iff A hcontinuous K
      (kummerRadicalAddSubgroup A wp K L : Set A.V) sigma).2
    refine ⟨hLK hsigmaL, ?_⟩
    intro a ha
    exact kummerRadical_fixed_of_ker_le_zmultiples
      A wp K L hLK xi hxi_fixed hker ha ⟨sigma, hsigmaL⟩

end
end KummerTheory
end


-- ClassFieldTheory.AbstractClassFieldTheory.Degree.Norm
section
namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open scoped BigOperators

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

def relativeCosetAction
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a : ambientFixedAddSubgroup A L)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) : A.V :=
  Quotient.liftOn' q (fun k : K.toSubgroup => A.ρ k.1 a.1) (by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ extensionSubgroup K L hLK :=
      QuotientGroup.leftRel_apply.mp hxy
    let l : L.toSubgroup := ⟨(x⁻¹ * y).1, hmem⟩
    have hy : y = x * ⟨l.1, hLK l.2⟩ := by
      apply Subtype.ext
      simp [l]
    rw [hy]
    change A.ρ x.1 a.1 = A.ρ (x.1 * l.1) a.1
    rw [map_mul]
    change A.ρ x.1 a.1 = A.ρ x.1 (A.ρ l.1 a.1)
    rw [a.2 l])

@[simp]
theorem relativeCosetAction_mk
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a : ambientFixedAddSubgroup A L) (k : K.toSubgroup) :
    relativeCosetAction A K L hLK a (QuotientGroup.mk k) = A.ρ k.1 a.1 :=
  rfl

def leftMulCosetEquiv {G : Type*} [Group G]
    (H : Subgroup G) (g : G) : (G ⧸ H) ≃ (G ⧸ H) where
  toFun q := g • q
  invFun q := g⁻¹ • q
  left_inv q := by simp
  right_inv q := by simp

@[simp] theorem leftMulCosetEquiv_mk {G : Type*} [Group G]
    (H : Subgroup G) (g x : G) :
    leftMulCosetEquiv H g (QuotientGroup.mk x) = QuotientGroup.mk (g * x) :=
  rfl

def relativeNormValue
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) : A.V := by
  letI := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  exact ∑ q, relativeCosetAction A K L hLK a q

theorem relativeCosetAction_add
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a b : ambientFixedAddSubgroup A L)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    relativeCosetAction A K L hLK (a + b) q =
      relativeCosetAction A K L hLK a q +
        relativeCosetAction A K L hLK b q := by
  refine Quotient.inductionOn' q ?_
  intro k
  simp only [relativeCosetAction_mk]
  exact map_add (A.ρ k.1) a.1 b.1

@[simp]
theorem relativeCosetAction_zero
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    relativeCosetAction A K L hLK 0 q = 0 := by
  refine Quotient.inductionOn' q ?_
  intro k
  simp only [relativeCosetAction_mk]
  exact map_zero (A.ρ k.1)

theorem relativeNormValue_fixed
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) (k : K.toSubgroup) :
    A.ρ k.1 (relativeNormValue A K L hLK a) =
      relativeNormValue A K L hLK a := by
  let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  have hterm : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      A.ρ k.1 (relativeCosetAction A K L hLK a q) =
        relativeCosetAction A K L hLK a
          (leftMulCosetEquiv (extensionSubgroup K L hLK) k q) := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    simp only [relativeCosetAction_mk, leftMulCosetEquiv_mk]
    change A.ρ k.1 (A.ρ x.1 a.1) = A.ρ (k.1 * x.1) a.1
    rw [map_mul]
    rfl
  rw [relativeNormValue]
  simp_rw [map_sum, hterm]
  exact (leftMulCosetEquiv (extensionSubgroup K L hLK) k).sum_comp
    (relativeCosetAction A K L hLK a)

def relativeNorm
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    ambientFixedAddSubgroup A L →+ ambientFixedAddSubgroup A K where
  toFun a := ⟨relativeNormValue A K L hLK a,
    relativeNormValue_fixed A K L hLK a⟩
  map_zero' := by
    apply Subtype.ext
    let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    simp [relativeNormValue]
  map_add' a b := by
    apply Subtype.ext
    let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    simp only [AddSubgroup.coe_add, relativeNormValue]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    exact relativeCosetAction_add A K L hLK a b q

@[simp]
theorem relativeNorm_apply_coe
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) :
    ((relativeNorm A K L hLK a : ambientFixedAddSubgroup A K) : A.V) =
      relativeNormValue A K L hLK a :=
  rfl

end
end ClassFormation
end


-- ValuedFieldTheory.Valuation.LocalRingEquiv
section
namespace ValuationTheory

theorem ringEquiv_map_maximalIdeal
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal S := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change e x ∈ IsLocalRing.maximalIdeal S
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro h
    have h' := h.map e.symm.toRingHom
    exact hx (by simpa using h')
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    apply Ideal.mem_map_of_mem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    intro h
    exact hy (h.map e.toRingHom)

theorem ringEquiv_map_maximalIdeal_pow
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) :
    Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R ^ n) =
      IsLocalRing.maximalIdeal S ^ n := by
  rw [Ideal.map_pow, ringEquiv_map_maximalIdeal]

theorem ringEquiv_mem_maximalIdeal_pow_iff
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : R) :
    e x ∈ IsLocalRing.maximalIdeal S ^ n ↔
      x ∈ IsLocalRing.maximalIdeal R ^ n := by
  rw [← ringEquiv_map_maximalIdeal_pow e n]
  constructor
  · intro hx
    rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1 hx with
      ⟨y, hy, hey⟩
    exact e.injective hey ▸ hy
  · exact Ideal.mem_map_of_mem e.toRingHom

theorem map_maximalIdeal_eq_pow_ramificationIdx
    {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hi : Function.Injective (algebraMap R S)) :
    Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal S ^
        Ideal.ramificationIdx'
          (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) := by
  let q := IsLocalRing.maximalIdeal R
  let Q := IsLocalRing.maximalIdeal S
  have hq0 : q ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  have hmap0 : Ideal.map (algebraMap R S) q ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hi).not.mpr hq0
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n, hn⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hmap0 hpi
  have hmapPow : Ideal.map (algebraMap R S) q = Q ^ n := by
    rw [hn, show Q = IsLocalRing.maximalIdeal S from rfl,
      hpi.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hnot : ¬ Ideal.map (algebraMap R S) q ≤ Q ^ (n + 1) := by
    rw [hmapPow]
    exact not_le_of_gt (Ideal.pow_succ_lt_pow
      (IsDiscreteValuationRing.not_a_field S) n)
  have he : Ideal.ramificationIdx' q Q = n :=
    Ideal.ramificationIdx'_spec (by rw [hmapPow]) hnot
  rw [he]
  exact hmapPow

end ValuationTheory
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.RelativeNormDoubleCoset
section
universe u

namespace ClassFormation

open KummerTheory

noncomputable section

open scoped BigOperators

open CyclicCohomology MulAction

section doubleCosetEquivalences

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem mem_relativeNormDoubleCoset_stabilizer_iff
    (K K' S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (t : K.toSubgroup)
    (k' : extensionSubgroup K K' hK'K) :
    k' ∈ MulAction.stabilizer (extensionSubgroup K K' hK'K)
        (QuotientGroup.mk t :
          K.toSubgroup ⧸ extensionSubgroup K S hSK) ↔
      t.1⁻¹ * k'.1.1 * t.1 ∈ S.toSubgroup := by
  rw [mem_stabilizer_iff]
  change QuotientGroup.mk (k'.1 * t) = QuotientGroup.mk t ↔ _
  rw [QuotientGroup.eq]
  change (k'.1 * t).1⁻¹ * t.1 ∈ S.toSubgroup ↔ _
  constructor
  · intro h
    have hi := S.toSubgroup.inv_mem h
    simpa [mul_assoc] using hi
  · intro h
    have hi := S.toSubgroup.inv_mem h
    simpa [mul_assoc] using hi

noncomputable def relativeNormDoubleCosetEquiv
    (K K' S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup) :
    (K.toSubgroup ⧸ extensionSubgroup K S hSK) ≃
      Σ q : Quotient (orbitRel (extensionSubgroup K K' hK'K)
        (K.toSubgroup ⧸ extensionSubgroup K S hSK)),
        (extensionSubgroup K K' hK'K) ⧸
          MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out :=
  MulAction.selfEquivSigmaOrbitsQuotientStabilizer
    (extensionSubgroup K K' hK'K)
    (K.toSubgroup ⧸ extensionSubgroup K S hSK)

@[simp]
theorem relativeNormDoubleCosetEquiv_symm_apply
    (K K' S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (q : Quotient (orbitRel (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK)))
    (r : (extensionSubgroup K K' hK'K) ⧸
      MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out) :
    (relativeNormDoubleCosetEquiv K K' S hSK hK'K).symm ⟨q, r⟩ =
      r.out • q.out := by
  change (((MulAction.orbitEquivQuotientStabilizer
    (extensionSubgroup K K' hK'K) q.out).symm r :
      MulAction.orbit (extensionSubgroup K K' hK'K) q.out) :
        K.toSubgroup ⧸ extensionSubgroup K S hSK) = _
  refine Quotient.inductionOn' r ?_
  intro s
  calc
    (((MulAction.orbitEquivQuotientStabilizer
        (extensionSubgroup K K' hK'K) q.out).symm
          (QuotientGroup.mk s) :
        MulAction.orbit (extensionSubgroup K K' hK'K) q.out) :
          K.toSubgroup ⧸ extensionSubgroup K S hSK) = s • q.out :=
      MulAction.orbitEquivQuotientStabilizer_symm_apply
        (extensionSubgroup K K' hK'K) q.out s
    _ = (QuotientGroup.mk s).out • q.out := by
      symm
      simpa only [MulAction.ofQuotientStabilizer_mk] using
        congrArg
          (MulAction.ofQuotientStabilizer
            (extensionSubgroup K K' hK'K) q.out)
          (QuotientGroup.out_eq' (QuotientGroup.mk s))

end doubleCosetEquivalences

@[simp]
theorem chosenOrbitClassEquiv_symm_apply
    {M : Type*} {X : Type*} [Group M] [MulAction M X]
    {φ : Quotient (orbitRel M X) → X}
    (hφ : Function.LeftInverse Quotient.mk'' φ)
    (q : Quotient (orbitRel M X))
    (r : M ⧸ stabilizer M (φ q)) :
    (MulAction.selfEquivSigmaOrbitsQuotientStabilizer' M X hφ).symm
        ⟨q, r⟩ = r.out • φ q := by
  change (((MulAction.orbitEquivQuotientStabilizer M (φ q)).symm r :
      orbit M (φ q)) : X) = _
  refine Quotient.inductionOn' r ?_
  intro m
  calc
    (((MulAction.orbitEquivQuotientStabilizer M (φ q)).symm
        (QuotientGroup.mk m) : orbit M (φ q)) : X) = m • φ q :=
      MulAction.orbitEquivQuotientStabilizer_symm_apply M (φ q) m
    _ = (QuotientGroup.mk m).out • φ q := by
      symm
      simpa only [MulAction.ofQuotientStabilizer_mk] using
        congrArg (MulAction.ofQuotientStabilizer M (φ q))
          (QuotientGroup.out_eq' (QuotientGroup.mk m))

section relativeNormFormulas

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

theorem relativeNorm_eq_sum_chosenOrbit_of_fintype
    (A : Rep ℤ G) (K S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (M : Subgroup K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K S hSK)]
    {φ : Quotient (orbitRel M
      (K.toSubgroup ⧸ extensionSubgroup K S hSK)) →
        (K.toSubgroup ⧸ extensionSubgroup K S hSK)}
    (hφ : Function.LeftInverse Quotient.mk'' φ)
    [Fintype (Quotient (orbitRel M
      (K.toSubgroup ⧸ extensionSubgroup K S hSK)))]
    [(q : Quotient (orbitRel M
      (K.toSubgroup ⧸ extensionSubgroup K S hSK))) →
      Fintype (M ⧸ stabilizer M (φ q))]
    (a : ambientFixedAddSubgroup A S) :
    ((relativeNorm A K S hSK a : ambientFixedAddSubgroup A K) : A.V) =
      ∑ q, ∑ r, relativeCosetAction A K S hSK a
        ((MulAction.selfEquivSigmaOrbitsQuotientStabilizer'
          M (K.toSubgroup ⧸ extensionSubgroup K S hSK) hφ).symm ⟨q, r⟩) := by
  let := Fintype.ofFinite
    (K.toSubgroup ⧸ extensionSubgroup K S hSK)
  rw [relativeNorm_apply_coe, relativeNormValue]
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer'
    M (K.toSubgroup ⧸ extensionSubgroup K S hSK) hφ
  calc
    ∑ q, relativeCosetAction A K S hSK a q =
        ∑ p, relativeCosetAction A K S hSK a (e.symm p) :=
      (e.symm.sum_comp (relativeCosetAction A K S hSK a)).symm
    _ = _ := Fintype.sum_sigma _

noncomputable abbrev relativeNormDoubleCosetSigmaFintype
    (K K' S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K S hSK)] :
    Fintype (Σ q : Quotient (orbitRel
      (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK)),
      (extensionSubgroup K K' hK'K) ⧸
        MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out) := by
  letI := Fintype.ofFinite
    (K.toSubgroup ⧸ extensionSubgroup K S hSK)
  exact Fintype.ofEquiv
    (K.toSubgroup ⧸ extensionSubgroup K S hSK)
    (relativeNormDoubleCosetEquiv K K' S hSK hK'K)

noncomputable abbrev relativeNormDoubleCosetOrbitFintype
    (K K' S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K S hSK)] :
    Fintype (Quotient (orbitRel (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK))) := by
  letI := relativeNormDoubleCosetSigmaFintype K K' S hSK hK'K
  exact Fintype.ofInjective
    (fun q => (⟨q, QuotientGroup.mk 1⟩ :
      Σ q : Quotient (orbitRel (extensionSubgroup K K' hK'K)
        (K.toSubgroup ⧸ extensionSubgroup K S hSK)),
        (extensionSubgroup K K' hK'K) ⧸
          MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out)) (by
      intro q q' h
      exact congrArg Sigma.fst h)

noncomputable abbrev relativeNormDoubleCosetStabilizerFintype
    (K K' S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K S hSK)]
    (q : Quotient (orbitRel (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK))) :
    Fintype ((extensionSubgroup K K' hK'K) ⧸
      MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out) := by
  letI := relativeNormDoubleCosetSigmaFintype K K' S hSK hK'K
  exact Fintype.ofInjective
    (fun r => (⟨q, r⟩ :
      Σ q : Quotient (orbitRel (extensionSubgroup K K' hK'K)
        (K.toSubgroup ⧸ extensionSubgroup K S hSK)),
        (extensionSubgroup K K' hK'K) ⧸
          MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out)) (by
      intro r r' h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem relativeNorm_eq_sum_doubleCoset_of_fintype
    (A : Rep ℤ G) (K K' S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K S hSK)]
    [Fintype (Quotient (orbitRel (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK)))]
    [(q : Quotient (orbitRel (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK))) →
      Fintype ((extensionSubgroup K K' hK'K) ⧸
        MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out)]
    (a : ambientFixedAddSubgroup A S) :
    ((relativeNorm A K S hSK a : ambientFixedAddSubgroup A K) : A.V) =
      ∑ q, ∑ r, relativeCosetAction A K S hSK a
        ((relativeNormDoubleCosetEquiv K K' S hSK hK'K).symm ⟨q, r⟩) := by
  let := Fintype.ofFinite
    (K.toSubgroup ⧸ extensionSubgroup K S hSK)
  rw [relativeNorm_apply_coe, relativeNormValue]
  calc
    ∑ q, relativeCosetAction A K S hSK a q =
        ∑ p, relativeCosetAction A K S hSK a
          ((relativeNormDoubleCosetEquiv K K' S hSK hK'K).symm p) :=
      ((relativeNormDoubleCosetEquiv K K' S hSK hK'K).symm.sum_comp
        (relativeCosetAction A K S hSK a)).symm
    _ = ∑ q, ∑ r, relativeCosetAction A K S hSK a
        ((relativeNormDoubleCosetEquiv K K' S hSK hK'K).symm ⟨q, r⟩) :=
      Fintype.sum_sigma _

theorem relativeNorm_eq_sum_doubleCoset
    (A : Rep ℤ G) (K K' S : ClosedSubgroup G)
    (hSK : S.toSubgroup ≤ K.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K S hSK)]
    (a : ambientFixedAddSubgroup A S) :
    let Ω := Quotient (orbitRel (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK))
    letI : Fintype Ω :=
      relativeNormDoubleCosetOrbitFintype K K' S hSK hK'K
    letI (q : Ω) : Fintype ((extensionSubgroup K K' hK'K) ⧸
        MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out) :=
      relativeNormDoubleCosetStabilizerFintype K K' S hSK hK'K q
    ((relativeNorm A K S hSK a : ambientFixedAddSubgroup A K) : A.V) =
      ∑ q, ∑ r, relativeCosetAction A K S hSK a
        ((relativeNormDoubleCosetEquiv K K' S hSK hK'K).symm ⟨q, r⟩) := by
  dsimp only
  let := Fintype.ofFinite
    (K.toSubgroup ⧸ extensionSubgroup K S hSK)
  let : Fintype (Quotient (orbitRel
      (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK))) :=
    relativeNormDoubleCosetOrbitFintype K K' S hSK hK'K
  let (q : Quotient (orbitRel (extensionSubgroup K K' hK'K)
      (K.toSubgroup ⧸ extensionSubgroup K S hSK))) :
      Fintype ((extensionSubgroup K K' hK'K) ⧸
        MulAction.stabilizer (extensionSubgroup K K' hK'K) q.out) :=
    relativeNormDoubleCosetStabilizerFintype K K' S hSK hK'K q
  exact relativeNorm_eq_sum_doubleCoset_of_fintype
    A K K' S hSK hK'K a

end relativeNormFormulas

end
end ClassFormation
end


-- ValuedFieldTheory.Ramification.GaloisValuation.RamificationQuotients
section
noncomputable section

universe u v

namespace RamificationTheory
namespace DiscreteValuationField

structure AntitoneNormalSubgroupFiltration (G : Type u) [Group G] where

  lower : ℕ → Subgroup G

  lower_normal : ∀ n : ℕ, (lower n).Normal

  antitone : ∀ {m n : ℕ}, m ≤ n → lower n ≤ lower m

namespace AntitoneNormalSubgroupFiltration

variable {G : Type u} [Group G] (F : AntitoneNormalSubgroupFiltration G)

instance lower_normal_instance (n : ℕ) : (F.lower n).Normal :=
  F.lower_normal n

def quotient (n : ℕ) : Type u :=
  G ⧸ F.lower n

def subquotient (m n : ℕ) : Type u :=
  F.lower m ⧸ (F.lower n).subgroupOf (F.lower m)

def gradedPiece (n : ℕ) : Type u :=
  F.subquotient n (n + 1)

abbrev inertiaSubgroup : Subgroup G :=
  F.lower 0

theorem lower_zero_eq_inertiaSubgroup :
    F.lower 0 = F.inertiaSubgroup :=
  rfl

abbrev wildInertiaSubgroup : Subgroup G :=
  F.lower 1

def tameQuotient : Type u :=
  F.gradedPiece 0

instance inertiaSubgroup_normal : F.inertiaSubgroup.Normal := by
  change (F.lower 0).Normal
  infer_instance

instance wildInertiaSubgroup_normal : F.wildInertiaSubgroup.Normal := by
  change (F.lower 1).Normal
  infer_instance

theorem wildInertiaSubgroup_le_inertiaSubgroup :
    F.wildInertiaSubgroup ≤ F.inertiaSubgroup :=
  F.antitone (Nat.zero_le 1)

instance wildInertiaSubgroup_subgroupOf_inertiaSubgroup_normal :
    ((F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup).Normal := by
  change ((F.lower 1).subgroupOf (F.lower 0)).Normal
  infer_instance

instance quotientGroup (n : ℕ) : Group (F.quotient n) := by
  change Group (G ⧸ F.lower n)
  infer_instance

instance subquotientGroup (m n : ℕ) : Group (F.subquotient m n) := by
  change Group
    (F.lower m ⧸ (F.lower n).subgroupOf (F.lower m))
  infer_instance

instance gradedPieceGroup (n : ℕ) : Group (F.gradedPiece n) := by
  change Group
    (F.lower n ⧸
      (F.lower (n + 1)).subgroupOf (F.lower n))
  infer_instance

instance tameQuotientGroup : Group F.tameQuotient := by
  change Group
    (F.inertiaSubgroup ⧸
      (F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup)
  infer_instance

def quotientConcreteMulEquiv (n : ℕ) :
    F.quotient n ≃* G ⧸ F.lower n :=
  MulEquiv.refl _

def subquotientConcreteMulEquiv (m n : ℕ) :
    F.subquotient m n ≃*
      F.lower m ⧸ (F.lower n).subgroupOf (F.lower m) :=
  MulEquiv.refl _

def gradedPieceEquivSubquotient (n : ℕ) :
    F.gradedPiece n ≃* F.subquotient n (n + 1) :=
  MulEquiv.refl _

def gradedPieceConcreteMulEquiv (n : ℕ) :
    F.gradedPiece n ≃*
      F.lower n ⧸ (F.lower (n + 1)).subgroupOf (F.lower n) :=
  (F.gradedPieceEquivSubquotient n).trans
    (F.subquotientConcreteMulEquiv n (n + 1))

def tameQuotientEquivGradedPiece :
    F.tameQuotient ≃* F.gradedPiece 0 :=
  MulEquiv.refl _

def tameQuotientConcreteMulEquiv :
    F.tameQuotient ≃*
      F.inertiaSubgroup ⧸
        (F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup :=
  (F.tameQuotientEquivGradedPiece).trans
    (F.gradedPieceConcreteMulEquiv 0)

def quotientMk (n : ℕ) : G →* F.quotient n :=
  (F.quotientConcreteMulEquiv n).symm.toMonoidHom.comp
    (QuotientGroup.mk' (F.lower n))

@[simp]
theorem quotientMk_apply (n : ℕ) (σ : G) :
    F.quotientConcreteMulEquiv n (F.quotientMk n σ) =
      QuotientGroup.mk' (F.lower n) σ :=
  rfl

@[simp]
theorem quotientMk_eq_one_iff (n : ℕ) (σ : G) :
    F.quotientMk n σ = 1 ↔ σ ∈ F.lower n := by
  constructor
  · intro h
    have h' := congrArg (F.quotientConcreteMulEquiv n) h
    rw [F.quotientMk_apply, map_one] at h'
    exact (QuotientGroup.eq_one_iff σ).1 h'
  · intro h
    apply (F.quotientConcreteMulEquiv n).injective
    rw [F.quotientMk_apply, map_one]
    exact (QuotientGroup.eq_one_iff σ).2 h

@[simp]
theorem quotientMk_eq_iff (n : ℕ) (σ τ : G) :
    F.quotientMk n σ = F.quotientMk n τ ↔ σ / τ ∈ F.lower n := by
  constructor
  · intro h
    have h' := congrArg (F.quotientConcreteMulEquiv n) h
    rw [F.quotientMk_apply, F.quotientMk_apply] at h'
    exact QuotientGroup.eq_iff_div_mem.mp h'
  · intro h
    apply (F.quotientConcreteMulEquiv n).injective
    rw [F.quotientMk_apply, F.quotientMk_apply]
    exact QuotientGroup.eq_iff_div_mem.mpr h

protected theorem quotient_inductionOn (n : ℕ)
    {motive : F.quotient n → Prop} (q : F.quotient n)
    (h : ∀ σ : G, motive (F.quotientMk n σ)) :
    motive q := by
  obtain ⟨σ, rfl⟩ :=
    ((F.quotientConcreteMulEquiv n).symm.surjective.comp
      (QuotientGroup.mk'_surjective (F.lower n))) q
  exact h σ

def quotientLift {H : Type v} [Group H] (n : ℕ)
    (f : G →* H) (h : F.lower n ≤ f.ker) :
    F.quotient n →* H :=
  (QuotientGroup.lift (F.lower n) f h).comp
    (F.quotientConcreteMulEquiv n).toMonoidHom

@[simp]
theorem quotientLift_mk {H : Type v} [Group H] (n : ℕ)
    (f : G →* H) (h : F.lower n ≤ f.ker) (σ : G) :
    F.quotientLift n f h (F.quotientMk n σ) = f σ :=
  rfl

def quotientMap {H : Type v} [Group H]
    (E : AntitoneNormalSubgroupFiltration H) (n m : ℕ)
    (f : G →* H)
    (h : ∀ σ : G, σ ∈ F.lower n → f σ ∈ E.lower m) :
    F.quotient n →* E.quotient m :=
  F.quotientLift n ((E.quotientMk m).comp f) (by
    intro σ hσ
    rw [MonoidHom.mem_ker]
    exact (E.quotientMk_eq_one_iff m (f σ)).2 (h σ hσ))

@[simp]
theorem quotientMap_apply_mk {H : Type v} [Group H]
    (E : AntitoneNormalSubgroupFiltration H) (n m : ℕ)
    (f : G →* H)
    (h : ∀ σ : G, σ ∈ F.lower n → f σ ∈ E.lower m) (σ : G) :
    F.quotientMap E n m f h (F.quotientMk n σ) =
      E.quotientMk m (f σ) :=
  rfl

def subquotientMk (m n : ℕ) : F.lower m →* F.subquotient m n :=
  (F.subquotientConcreteMulEquiv m n).symm.toMonoidHom.comp
    (QuotientGroup.mk' ((F.lower n).subgroupOf (F.lower m)))

@[simp]
theorem subquotientMk_apply (m n : ℕ) (σ : F.lower m) :
    F.subquotientConcreteMulEquiv m n (F.subquotientMk m n σ) =
      QuotientGroup.mk' ((F.lower n).subgroupOf (F.lower m)) σ :=
  rfl

@[simp]
theorem subquotientMk_eq_one_iff (m n : ℕ) (σ : F.lower m) :
    F.subquotientMk m n σ = 1 ↔ (σ : G) ∈ F.lower n := by
  constructor
  · intro h
    have h' := congrArg (F.subquotientConcreteMulEquiv m n) h
    rw [F.subquotientMk_apply, map_one] at h'
    simpa [Subgroup.mem_subgroupOf] using
      ((QuotientGroup.eq_one_iff
        (N := (F.lower n).subgroupOf (F.lower m)) σ).1 h')
  · intro h
    apply (F.subquotientConcreteMulEquiv m n).injective
    rw [F.subquotientMk_apply, map_one]
    apply (QuotientGroup.eq_one_iff
      (N := (F.lower n).subgroupOf (F.lower m)) σ).2
    simpa [Subgroup.mem_subgroupOf] using h

@[simp]
theorem subquotientMk_eq_iff (m n : ℕ) (σ τ : F.lower m) :
    F.subquotientMk m n σ = F.subquotientMk m n τ ↔
      ((σ / τ : F.lower m) : G) ∈ F.lower n := by
  constructor
  · intro h
    have h' := congrArg (F.subquotientConcreteMulEquiv m n) h
    rw [F.subquotientMk_apply, F.subquotientMk_apply] at h'
    simpa [Subgroup.mem_subgroupOf] using
      ((QuotientGroup.eq_iff_div_mem
        (N := (F.lower n).subgroupOf (F.lower m))
        (x := σ) (y := τ)).1 h')
  · intro h
    apply (F.subquotientConcreteMulEquiv m n).injective
    rw [F.subquotientMk_apply, F.subquotientMk_apply]
    apply (QuotientGroup.eq_iff_div_mem
      (N := (F.lower n).subgroupOf (F.lower m))
      (x := σ) (y := τ)).2
    simpa [Subgroup.mem_subgroupOf] using h

protected theorem subquotient_inductionOn (m n : ℕ)
    {motive : F.subquotient m n → Prop} (q : F.subquotient m n)
    (h : ∀ σ : F.lower m, motive (F.subquotientMk m n σ)) :
    motive q := by
  obtain ⟨σ, rfl⟩ :=
    ((F.subquotientConcreteMulEquiv m n).symm.surjective.comp
      (QuotientGroup.mk'_surjective
        ((F.lower n).subgroupOf (F.lower m)))) q
  exact h σ

def subquotientLift {H : Type v} [Group H] (m n : ℕ)
    (f : F.lower m →* H)
    (h : (F.lower n).subgroupOf (F.lower m) ≤ f.ker) :
    F.subquotient m n →* H :=
  (QuotientGroup.lift
    ((F.lower n).subgroupOf (F.lower m)) f h).comp
      (F.subquotientConcreteMulEquiv m n).toMonoidHom

@[simp]
theorem subquotientLift_mk {H : Type v} [Group H] (m n : ℕ)
    (f : F.lower m →* H)
    (h : (F.lower n).subgroupOf (F.lower m) ≤ f.ker)
    (σ : F.lower m) :
    F.subquotientLift m n f h (F.subquotientMk m n σ) = f σ :=
  rfl

def subquotientMap {H : Type v} [Group H]
    (E : AntitoneNormalSubgroupFiltration H)
    (m n p q : ℕ) (f : F.lower m →* E.lower p)
    (h : ∀ σ : F.lower m, (σ : G) ∈ F.lower n →
      ((f σ : E.lower p) : H) ∈ E.lower q) :
    F.subquotient m n →* E.subquotient p q :=
  F.subquotientLift m n ((E.subquotientMk p q).comp f) (by
    intro σ hσ
    rw [MonoidHom.mem_ker]
    exact (E.subquotientMk_eq_one_iff p q (f σ)).2 (h σ hσ))

@[simp]
theorem subquotientMap_apply_mk {H : Type v} [Group H]
    (E : AntitoneNormalSubgroupFiltration H)
    (m n p q : ℕ) (f : F.lower m →* E.lower p)
    (h : ∀ σ : F.lower m, (σ : G) ∈ F.lower n →
      ((f σ : E.lower p) : H) ∈ E.lower q)
    (σ : F.lower m) :
    F.subquotientMap E m n p q f h (F.subquotientMk m n σ) =
      E.subquotientMk p q (f σ) :=
  rfl

def gradedPieceMk (n : ℕ) : F.lower n →* F.gradedPiece n :=
  (F.gradedPieceConcreteMulEquiv n).symm.toMonoidHom.comp
    (QuotientGroup.mk'
      ((F.lower (n + 1)).subgroupOf (F.lower n)))

@[simp]
theorem gradedPieceMk_apply (n : ℕ) (σ : F.lower n) :
    F.gradedPieceConcreteMulEquiv n (F.gradedPieceMk n σ) =
      QuotientGroup.mk'
        ((F.lower (n + 1)).subgroupOf (F.lower n)) σ :=
  rfl

@[simp]
theorem gradedPieceMk_eq_one_iff (n : ℕ) (σ : F.lower n) :
    F.gradedPieceMk n σ = 1 ↔ (σ : G) ∈ F.lower (n + 1) := by
  constructor
  · intro h
    have h' := congrArg (F.gradedPieceConcreteMulEquiv n) h
    rw [F.gradedPieceMk_apply, map_one] at h'
    simpa [Subgroup.mem_subgroupOf] using
      ((QuotientGroup.eq_one_iff
        (N := (F.lower (n + 1)).subgroupOf (F.lower n)) σ).1 h')
  · intro h
    apply (F.gradedPieceConcreteMulEquiv n).injective
    rw [F.gradedPieceMk_apply, map_one]
    apply (QuotientGroup.eq_one_iff
      (N := (F.lower (n + 1)).subgroupOf (F.lower n)) σ).2
    simpa [Subgroup.mem_subgroupOf] using h

@[simp]
theorem gradedPieceMk_eq_iff (n : ℕ) (σ τ : F.lower n) :
    F.gradedPieceMk n σ = F.gradedPieceMk n τ ↔
      ((σ / τ : F.lower n) : G) ∈ F.lower (n + 1) := by
  constructor
  · intro h
    have h' := congrArg (F.gradedPieceConcreteMulEquiv n) h
    rw [F.gradedPieceMk_apply, F.gradedPieceMk_apply] at h'
    simpa [Subgroup.mem_subgroupOf] using
      ((QuotientGroup.eq_iff_div_mem
        (N := (F.lower (n + 1)).subgroupOf (F.lower n))
        (x := σ) (y := τ)).1 h')
  · intro h
    apply (F.gradedPieceConcreteMulEquiv n).injective
    rw [F.gradedPieceMk_apply, F.gradedPieceMk_apply]
    apply (QuotientGroup.eq_iff_div_mem
      (N := (F.lower (n + 1)).subgroupOf (F.lower n))
      (x := σ) (y := τ)).2
    simpa [Subgroup.mem_subgroupOf] using h

protected theorem gradedPiece_inductionOn (n : ℕ)
    {motive : F.gradedPiece n → Prop} (q : F.gradedPiece n)
    (h : ∀ σ : F.lower n, motive (F.gradedPieceMk n σ)) :
    motive q := by
  obtain ⟨σ, rfl⟩ :=
    ((F.gradedPieceConcreteMulEquiv n).symm.surjective.comp
      (QuotientGroup.mk'_surjective
        ((F.lower (n + 1)).subgroupOf (F.lower n)))) q
  exact h σ

def gradedPieceLift {H : Type v} [Group H] (n : ℕ)
    (f : F.lower n →* H)
    (h : (F.lower (n + 1)).subgroupOf (F.lower n) ≤ f.ker) :
    F.gradedPiece n →* H :=
  (QuotientGroup.lift
    ((F.lower (n + 1)).subgroupOf (F.lower n)) f h).comp
      (F.gradedPieceConcreteMulEquiv n).toMonoidHom

@[simp]
theorem gradedPieceLift_mk {H : Type v} [Group H] (n : ℕ)
    (f : F.lower n →* H)
    (h : (F.lower (n + 1)).subgroupOf (F.lower n) ≤ f.ker)
    (σ : F.lower n) :
    F.gradedPieceLift n f h (F.gradedPieceMk n σ) = f σ :=
  rfl

def gradedPieceMap {H : Type v} [Group H]
    (E : AntitoneNormalSubgroupFiltration H) (n m : ℕ)
    (f : F.lower n →* E.lower m)
    (h : ∀ σ : F.lower n, (σ : G) ∈ F.lower (n + 1) →
      ((f σ : E.lower m) : H) ∈ E.lower (m + 1)) :
    F.gradedPiece n →* E.gradedPiece m :=
  F.gradedPieceLift n ((E.gradedPieceMk m).comp f) (by
    intro σ hσ
    rw [MonoidHom.mem_ker]
    exact (E.gradedPieceMk_eq_one_iff m (f σ)).2 (h σ hσ))

@[simp]
theorem gradedPieceMap_apply_mk {H : Type v} [Group H]
    (E : AntitoneNormalSubgroupFiltration H) (n m : ℕ)
    (f : F.lower n →* E.lower m)
    (h : ∀ σ : F.lower n, (σ : G) ∈ F.lower (n + 1) →
      ((f σ : E.lower m) : H) ∈ E.lower (m + 1))
    (σ : F.lower n) :
    F.gradedPieceMap E n m f h (F.gradedPieceMk n σ) =
      E.gradedPieceMk m (f σ) :=
  rfl

def tameQuotientMk : F.inertiaSubgroup →* F.tameQuotient :=
  F.tameQuotientConcreteMulEquiv.symm.toMonoidHom.comp
    (QuotientGroup.mk'
      ((F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup))

@[simp]
theorem tameQuotientMk_apply (σ : F.inertiaSubgroup) :
    F.tameQuotientConcreteMulEquiv (F.tameQuotientMk σ) =
      QuotientGroup.mk'
        ((F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup) σ :=
  rfl

@[simp]
theorem tameQuotientMk_eq_one_iff (σ : F.inertiaSubgroup) :
    F.tameQuotientMk σ = 1 ↔ (σ : G) ∈ F.wildInertiaSubgroup := by
  constructor
  · intro h
    have h' := congrArg F.tameQuotientConcreteMulEquiv h
    rw [F.tameQuotientMk_apply, map_one] at h'
    simpa [Subgroup.mem_subgroupOf] using
      ((QuotientGroup.eq_one_iff
        (N := (F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup) σ).1 h')
  · intro h
    apply F.tameQuotientConcreteMulEquiv.injective
    rw [F.tameQuotientMk_apply, map_one]
    apply (QuotientGroup.eq_one_iff
      (N := (F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup) σ).2
    simpa [Subgroup.mem_subgroupOf] using h

@[simp]
theorem tameQuotientMk_eq_iff (σ τ : F.inertiaSubgroup) :
    F.tameQuotientMk σ = F.tameQuotientMk τ ↔
      ((σ / τ : F.inertiaSubgroup) : G) ∈ F.wildInertiaSubgroup := by
  constructor
  · intro h
    have h' := congrArg F.tameQuotientConcreteMulEquiv h
    rw [F.tameQuotientMk_apply, F.tameQuotientMk_apply] at h'
    simpa [Subgroup.mem_subgroupOf] using
      ((QuotientGroup.eq_iff_div_mem
        (N := (F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup)
        (x := σ) (y := τ)).1 h')
  · intro h
    apply F.tameQuotientConcreteMulEquiv.injective
    rw [F.tameQuotientMk_apply, F.tameQuotientMk_apply]
    apply (QuotientGroup.eq_iff_div_mem
      (N := (F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup)
      (x := σ) (y := τ)).2
    simpa [Subgroup.mem_subgroupOf] using h

protected theorem tameQuotient_inductionOn
    {motive : F.tameQuotient → Prop} (q : F.tameQuotient)
    (h : ∀ σ : F.inertiaSubgroup, motive (F.tameQuotientMk σ)) :
    motive q := by
  obtain ⟨σ, rfl⟩ :=
    (F.tameQuotientConcreteMulEquiv.symm.surjective.comp
      (QuotientGroup.mk'_surjective
        ((F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup))) q
  exact h σ

def tameQuotientLift {H : Type v} [Group H]
    (f : F.inertiaSubgroup →* H)
    (h : (F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup ≤ f.ker) :
    F.tameQuotient →* H :=
  (QuotientGroup.lift
    ((F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup) f h).comp
      F.tameQuotientConcreteMulEquiv.toMonoidHom

@[simp]
theorem tameQuotientLift_mk {H : Type v} [Group H]
    (f : F.inertiaSubgroup →* H)
    (h : (F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup ≤ f.ker)
    (σ : F.inertiaSubgroup) :
    F.tameQuotientLift f h (F.tameQuotientMk σ) = f σ :=
  rfl

def tameQuotientMap {H : Type v} [Group H]
    (E : AntitoneNormalSubgroupFiltration H)
    (f : F.inertiaSubgroup →* E.inertiaSubgroup)
    (h : ∀ σ : F.inertiaSubgroup, (σ : G) ∈ F.wildInertiaSubgroup →
      ((f σ : E.inertiaSubgroup) : H) ∈ E.wildInertiaSubgroup) :
    F.tameQuotient →* E.tameQuotient :=
  F.tameQuotientLift (E.tameQuotientMk.comp f) (by
    intro σ hσ
    rw [MonoidHom.mem_ker]
    exact (E.tameQuotientMk_eq_one_iff (f σ)).2 (h σ hσ))

@[simp]
theorem tameQuotientMap_apply_mk {H : Type v} [Group H]
    (E : AntitoneNormalSubgroupFiltration H)
    (f : F.inertiaSubgroup →* E.inertiaSubgroup)
    (h : ∀ σ : F.inertiaSubgroup, (σ : G) ∈ F.wildInertiaSubgroup →
      ((f σ : E.inertiaSubgroup) : H) ∈ E.wildInertiaSubgroup)
    (σ : F.inertiaSubgroup) :
    F.tameQuotientMap E f h (F.tameQuotientMk σ) =
      E.tameQuotientMk (f σ) :=
  rfl

instance quotientFinite [Finite G] (n : ℕ) : Finite (F.quotient n) :=
  Finite.of_surjective (F.quotientMk n) fun q =>
    F.quotient_inductionOn n
      (motive := fun q => ∃ σ, F.quotientMk n σ = q) q
      (fun σ => ⟨σ, rfl⟩)

instance subquotientFinite [Finite G] (m n : ℕ) :
    Finite (F.subquotient m n) :=
  Finite.of_surjective (F.subquotientMk m n) fun q =>
    F.subquotient_inductionOn m n
      (motive := fun q => ∃ σ, F.subquotientMk m n σ = q) q
      (fun σ => ⟨σ, rfl⟩)

instance gradedPieceFinite [Finite G] (n : ℕ) :
    Finite (F.gradedPiece n) :=
  Finite.of_surjective (F.gradedPieceMk n) fun q =>
    F.gradedPiece_inductionOn n
      (motive := fun q => ∃ σ, F.gradedPieceMk n σ = q) q
      (fun σ => ⟨σ, rfl⟩)

instance tameQuotientFinite [Finite G] : Finite F.tameQuotient :=
  Finite.of_surjective F.tameQuotientMk fun q =>
    F.tameQuotient_inductionOn
      (motive := fun q => ∃ σ, F.tameQuotientMk σ = q) q
      (fun σ => ⟨σ, rfl⟩)

end AntitoneNormalSubgroupFiltration

end DiscreteValuationField
end RamificationTheory
end
end


-- GaloisCohomology.Cyclic.TateH0.Invariants
section
namespace CyclicCohomology

noncomputable section

def unitsInvariantSubmodule (K L : Type) [Field K] [Field L] [Algebra K L] :
    Submodule ℤ (Additive Lˣ) :=
  (Rep.ofAlgebraAutOnUnits K L).ρ.invariants

noncomputable def invariantUnitToBaseUnit (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : unitsInvariantSubmodule K L) : Kˣ := by
  classical
  let y : Lˣ := Additive.toMul (x : Additive Lˣ)
  have hfixed : ∀ σ : Gal(L/K), σ (y : L) = (y : L) := by
    intro σ
    have h :=
      congrArg (fun z : Additive Lˣ => ((Additive.toMul z : Lˣ) : L)) (x.property σ)
    have hρ :
        (Rep.ofAlgebraAutOnUnits K L).ρ σ (x : Additive Lˣ) =
          Additive.ofMul
            (Units.mapEquiv σ.toMulEquiv (Additive.toMul (x : Additive Lˣ))) :=
      rfl
    rw [hρ] at h
    simpa [y] using h
  have hmem : (y : L) ∈ Set.range (algebraMap K L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (y : L)).2 hfixed
  let a : K := Classical.choose hmem
  have ha : algebraMap K L a = (y : L) := Classical.choose_spec hmem
  have ha0 : a ≠ 0 := by
    intro hzero
    exact y.ne_zero (by rw [← ha, hzero, map_zero])
  exact ⟨a, a⁻¹, by simp [ha0], by simp [ha0]⟩

private lemma invariantUnitToBaseUnit_spec (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : unitsInvariantSubmodule K L) :
    algebraMap K L (invariantUnitToBaseUnit K L x : K) =
      ((Additive.toMul (x : Additive Lˣ) : Lˣ) : L) := by
  classical
  let y : Lˣ := Additive.toMul (x : Additive Lˣ)
  have hfixed : ∀ σ : Gal(L/K), σ (y : L) = (y : L) := by
    intro σ
    have h :=
      congrArg (fun z : Additive Lˣ => ((Additive.toMul z : Lˣ) : L)) (x.property σ)
    have hρ :
        (Rep.ofAlgebraAutOnUnits K L).ρ σ (x : Additive Lˣ) =
          Additive.ofMul
            (Units.mapEquiv σ.toMulEquiv (Additive.toMul (x : Additive Lˣ))) :=
      rfl
    rw [hρ] at h
    simpa [y] using h
  have hmem : (y : L) ∈ Set.range (algebraMap K L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (y : L)).2 hfixed
  change algebraMap K L (Classical.choose hmem) = (y : L)
  exact Classical.choose_spec hmem

noncomputable def baseUnitToInvariantUnit (K L : Type)
    [Field K] [Field L] [Algebra K L] (x : Kˣ) : unitsInvariantSubmodule K L where
  val := Additive.ofMul (Units.map (algebraMap K L).toMonoidHom x)
  property := by
    intro σ
    change
      Additive.ofMul
          (Units.mapEquiv σ.toMulEquiv (Units.map (algebraMap K L).toMonoidHom x)) =
        Additive.ofMul (Units.map (algebraMap K L).toMonoidHom x)
    apply Additive.ofMul.injective
    ext
    simp

private lemma invariantUnitToBaseUnit_baseUnitToInvariantUnit (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : Kˣ) :
    invariantUnitToBaseUnit K L (baseUnitToInvariantUnit K L x) = x := by
  ext
  apply FaithfulSMul.algebraMap_injective K L
  rw [invariantUnitToBaseUnit_spec]
  rfl

lemma baseUnitToInvariantUnit_invariantUnitToBaseUnit (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : unitsInvariantSubmodule K L) :
    baseUnitToInvariantUnit K L (invariantUnitToBaseUnit K L x) = x := by
  apply Subtype.ext
  apply Additive.ofMul.injective
  ext
  exact invariantUnitToBaseUnit_spec K L x

noncomputable def invariantsUnitsAddEquivBaseUnits (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L] :
    unitsInvariantSubmodule K L ≃+ Additive Kˣ where
  toFun := fun x => Additive.ofMul (invariantUnitToBaseUnit K L x)
  invFun := fun x => baseUnitToInvariantUnit K L (Additive.toMul x)
  left_inv := baseUnitToInvariantUnit_invariantUnitToBaseUnit K L
  right_inv := by
    intro x
    apply Additive.ofMul.injective
    exact invariantUnitToBaseUnit_baseUnitToInvariantUnit K L (Additive.toMul x)
  map_add' := by
    intro x y
    apply Additive.ofMul.injective
    change
      invariantUnitToBaseUnit K L (x + y) =
        invariantUnitToBaseUnit K L x * invariantUnitToBaseUnit K L y
    ext
    apply FaithfulSMul.algebraMap_injective K L
    change
      algebraMap K L (invariantUnitToBaseUnit K L (x + y) : K) =
        algebraMap K L
          ((invariantUnitToBaseUnit K L x : K) *
            (invariantUnitToBaseUnit K L y : K))
    rw [map_mul, invariantUnitToBaseUnit_spec,
      invariantUnitToBaseUnit_spec, invariantUnitToBaseUnit_spec]
    rfl

noncomputable def invariantsUnitsEquivBaseUnits (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L] :
    unitsInvariantSubmodule K L ≃ₗ[ℤ] Additive Kˣ :=
  (invariantsUnitsAddEquivBaseUnits K L).toIntLinearEquiv

lemma invariantsUnitsAddEquivBaseUnits_spec (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : unitsInvariantSubmodule K L) :
    algebraMap K L
        ((Additive.toMul (invariantsUnitsAddEquivBaseUnits K L x) : Kˣ) : K) =
      ((Additive.toMul (x : Additive Lˣ) : Lˣ) : L) := by
  exact invariantUnitToBaseUnit_spec K L x

end
end CyclicCohomology
end


-- GaloisCohomology.Cyclic.Herbrand.PrincipalUnits.QuotientReps
section
namespace CyclicCohomology

open LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel

def IntegerUnitsModPrincipalUnitsAtLevel
    (K : Type u) [Field K] [ValuativeRel K] (n : Nat) : Type u :=
  𝒪[K]ˣ ⧸ principalUnits K n

instance integerUnitsModPrincipalUnitsAtLevelCommGroup
    (K : Type u) [Field K] [ValuativeRel K] (n : Nat) :
    CommGroup (IntegerUnitsModPrincipalUnitsAtLevel K n) := by
  change CommGroup (𝒪[K]ˣ ⧸ principalUnits K n)
  infer_instance

def integerUnitsModPrincipalUnitsAtLevelConcreteEquiv
    (K : Type u) [Field K] [ValuativeRel K] (n : Nat) :
    IntegerUnitsModPrincipalUnitsAtLevel K n ≃*
      (𝒪[K]ˣ ⧸ principalUnits K n) := by
  change (𝒪[K]ˣ ⧸ principalUnits K n) ≃*
    (𝒪[K]ˣ ⧸ principalUnits K n)
  exact MulEquiv.refl _

def integerUnitsModPrincipalUnitsAtLevelMk
    (K : Type u) [Field K] [ValuativeRel K] (n : Nat) :
    𝒪[K]ˣ →* IntegerUnitsModPrincipalUnitsAtLevel K n := by
  change 𝒪[K]ˣ →* (𝒪[K]ˣ ⧸ principalUnits K n)
  exact QuotientGroup.mk' (principalUnits K n)

@[simp]
theorem integerUnitsModPrincipalUnitsAtLevelConcreteEquiv_mk
    (K : Type u) [Field K] [ValuativeRel K] (n : Nat) (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsAtLevelConcreteEquiv K n
        (integerUnitsModPrincipalUnitsAtLevelMk K n x) =
      QuotientGroup.mk x :=
  rfl

theorem integerUnitsModPrincipalUnitsAtLevelMk_surjective
    (K : Type u) [Field K] [ValuativeRel K] (n : Nat) :
    Function.Surjective (integerUnitsModPrincipalUnitsAtLevelMk K n) := by
  change Function.Surjective (QuotientGroup.mk' (principalUnits K n))
  exact QuotientGroup.mk'_surjective (principalUnits K n)

protected theorem IntegerUnitsModPrincipalUnitsAtLevel.inductionOn
    {K : Type u} [Field K] [ValuativeRel K] (n : Nat)
    {motive : IntegerUnitsModPrincipalUnitsAtLevel K n → Prop}
    (q : IntegerUnitsModPrincipalUnitsAtLevel K n)
    (h : ∀ x : 𝒪[K]ˣ,
      motive (integerUnitsModPrincipalUnitsAtLevelMk K n x)) :
    motive q := by
  change motive (show 𝒪[K]ˣ ⧸ principalUnits K n from q)
  refine QuotientGroup.induction_on q ?_
  intro x
  exact h x

def integerUnitsModPrincipalUnitsAtLevelLift
    {K : Type u} {M : Type*} [Field K] [ValuativeRel K] [Group M]
    (n : Nat) (f : 𝒪[K]ˣ →* M) (h : principalUnits K n ≤ f.ker) :
    IntegerUnitsModPrincipalUnitsAtLevel K n →* M := by
  change (𝒪[K]ˣ ⧸ principalUnits K n) →* M
  exact QuotientGroup.lift (principalUnits K n) f h

@[simp]
theorem integerUnitsModPrincipalUnitsAtLevelLift_mk
    {K : Type u} {M : Type*} [Field K] [ValuativeRel K] [Group M]
    (n : Nat) (f : 𝒪[K]ˣ →* M) (h : principalUnits K n ≤ f.ker)
    (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsAtLevelLift n f h
        (integerUnitsModPrincipalUnitsAtLevelMk K n x) = f x :=
  rfl

theorem integerUnitsModPrincipalUnitsAtLevelMk_eq_one_iff
    (K : Type u) [Field K] [ValuativeRel K] (n : Nat) (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsAtLevelMk K n x = 1 ↔
      x ∈ principalUnits K n := by
  change (QuotientGroup.mk x : 𝒪[K]ˣ ⧸ principalUnits K n) = 1 ↔ _
  exact QuotientGroup.eq_one_iff x

@[simp]
theorem integerUnitsModPrincipalUnitsAtLevelMk_eq_iff_div_mem
    (K : Type u) [Field K] [ValuativeRel K] (n : Nat) (x y : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsAtLevelMk K n x =
        integerUnitsModPrincipalUnitsAtLevelMk K n y ↔
      x / y ∈ principalUnits K n := by
  change
    (QuotientGroup.mk x : 𝒪[K]ˣ ⧸ principalUnits K n) =
      QuotientGroup.mk y ↔ _
  exact QuotientGroup.eq_iff_div_mem

end

end CyclicCohomology
end


-- ValuedFieldTheory.Ramification.HilbertRamification.ValuationSubring
section
namespace RamificationTheory

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

abbrev decompositionGroup (A : ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  A.decompositionSubgroup K

abbrev inertiaGroup (A : ValuationSubring L) :
    Subgroup (decompositionGroup K A) :=
  A.inertiaSubgroup K

abbrev residueAction (A : ValuationSubring L) :
    decompositionGroup K A →*
      (IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A) :=
  MulSemiringAction.toRingAut
    (A.decompositionSubgroup K) (IsLocalRing.ResidueField A)

theorem residueAction_ker (A : ValuationSubring L) :
    MonoidHom.ker (residueAction K A) = inertiaGroup K A := by
  rfl

instance inertiaGroup_normal (A : ValuationSubring L) :
    (inertiaGroup K A).Normal := by
  rw [← residueAction_ker (K := K) A]
  infer_instance

def automorphismUnitQuotient
    (A : ValuationSubring L) (σ : decompositionGroup K A) (x : Lˣ) :
    Lˣ :=
  Units.mapEquiv ((σ : L ≃ₐ[K] L).toMulEquiv) x / x

@[simp] theorem automorphismUnitQuotient_one
    (A : ValuationSubring L) (x : Lˣ) :
    automorphismUnitQuotient K A 1 x = 1 := by
  ext
  simp [automorphismUnitQuotient]

theorem automorphismUnitQuotient_mul
    (A : ValuationSubring L) (σ τ : decompositionGroup K A) (x : Lˣ) :
    automorphismUnitQuotient K A (σ * τ) x =
      automorphismUnitQuotient K A σ
        (Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) x) *
      automorphismUnitQuotient K A τ x := by
  ext
  simp [automorphismUnitQuotient, div_eq_mul_inv, mul_assoc]

def ramificationGroup (A : ValuationSubring L) :
    Subgroup (inertiaGroup K A) where
  carrier :=
    {σ | ∀ x : Lˣ,
      automorphismUnitQuotient K A (σ : decompositionGroup K A) x ∈
        A.principalUnitGroup}
  one_mem' := by
    intro x
    have hmap : Units.mapEquiv (AlgEquiv.toMulEquiv (1 : L ≃ₐ[K] L)) x = x := by
      ext
      rfl
    simp [automorphismUnitQuotient, hmap]
  mul_mem' := by
    intro σ τ hσ hτ x
    change
      automorphismUnitQuotient K A ((σ * τ : inertiaGroup K A) : decompositionGroup K A) x ∈
        A.principalUnitGroup
    have hx :
        automorphismUnitQuotient K A (σ : decompositionGroup K A)
            (Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x) *
          automorphismUnitQuotient K A (τ : decompositionGroup K A) x ∈
          A.principalUnitGroup :=
      A.principalUnitGroup.mul_mem
      (hσ (Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x))
      (hτ x)
    simpa [automorphismUnitQuotient_mul] using hx
  inv_mem' := by
    intro σ hσ x
    let y : Lˣ :=
      Units.mapEquiv
        ((((σ : decompositionGroup K A)⁻¹ : decompositionGroup K A) :
          L ≃ₐ[K] L).toMulEquiv) x
    have hy :
        automorphismUnitQuotient K A (σ : decompositionGroup K A) y ∈
          A.principalUnitGroup :=
      hσ y
    have hyinv :
        (automorphismUnitQuotient K A (σ : decompositionGroup K A) y)⁻¹ ∈
          A.principalUnitGroup :=
      A.principalUnitGroup.inv_mem hy
    have hquot :
        automorphismUnitQuotient K A
            ((σ⁻¹ : inertiaGroup K A) : decompositionGroup K A) x =
          (automorphismUnitQuotient K A (σ : decompositionGroup K A) y)⁻¹ := by
      ext
      simp [automorphismUnitQuotient, y, div_eq_mul_inv]
    rw [hquot]
    exact hyinv

@[simp] theorem mem_ramificationGroup_iff
    (A : ValuationSubring L) (σ : inertiaGroup K A) :
    σ ∈ ramificationGroup K A ↔
      ∀ x : Lˣ,
        automorphismUnitQuotient K A (σ : decompositionGroup K A) x ∈
          A.principalUnitGroup :=
  Iff.rfl

abbrev decompositionField (A : ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (decompositionGroup K A)

@[simp] theorem mem_decompositionField_iff
    (A : ValuationSubring L) (x : L) :
    x ∈ decompositionField K A ↔
      ∀ σ ∈ decompositionGroup K A, σ x = x := by
  exact IntermediateField.mem_fixedField_iff
    (H := decompositionGroup K A) x

abbrev inertiaGroupInAut (A : ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.map (decompositionGroup K A).subtype (inertiaGroup K A)

def inertiaGroupToAut (A : ValuationSubring L) :
    inertiaGroup K A →* (L ≃ₐ[K] L) :=
  (decompositionGroup K A).subtype.comp (inertiaGroup K A).subtype

@[simp] theorem inertiaGroupToAut_apply
    (A : ValuationSubring L) (σ : inertiaGroup K A) :
    inertiaGroupToAut (K := K) A σ =
      ((σ : decompositionGroup K A) : L ≃ₐ[K] L) :=
  rfl

abbrev inertiaField (A : ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (inertiaGroupInAut K A)

@[simp] theorem mem_inertiaField_iff
    (A : ValuationSubring L) (x : L) :
    x ∈ inertiaField K A ↔
      ∀ σ : inertiaGroup K A, ((σ : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [inertiaField, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ
    exact h ((σ : decompositionGroup K A) : L ≃ₐ[K] L)
      ⟨(σ : decompositionGroup K A), σ.property, rfl⟩
  · intro h σ hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    exact h ⟨τ, hτ⟩

theorem inertiaGroupInAut_le_decompositionGroup
    (A : ValuationSubring L) :
    inertiaGroupInAut K A ≤ decompositionGroup K A := by
  rintro σ ⟨τ, _hτ, rfl⟩
  exact τ.property

abbrev ramificationGroupInAut (A : ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.map (inertiaGroupToAut (K := K) A) (ramificationGroup K A)

abbrev ramificationField (A : ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (ramificationGroupInAut K A)

@[simp] theorem mem_ramificationField_iff
    (A : ValuationSubring L) (x : L) :
    x ∈ ramificationField K A ↔
      ∀ σ : ramificationGroup K A,
        (((σ : inertiaGroup K A) : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [ramificationField, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ
    exact h (inertiaGroupToAut (K := K) A (σ : inertiaGroup K A))
      ⟨(σ : inertiaGroup K A), σ.property, rfl⟩
  · intro h σ hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    exact h ⟨τ, hτ⟩

theorem ramificationGroupInAut_le_inertiaGroupInAut
    (A : ValuationSubring L) :
    ramificationGroupInAut K A ≤ inertiaGroupInAut K A := by
  rintro σ ⟨τ, _hτ, rfl⟩
  exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩

theorem inertiaField_le_ramificationField
    (A : ValuationSubring L) :
    inertiaField K A ≤ ramificationField K A :=
  IntermediateField.fixedField_le
    (ramificationGroupInAut_le_inertiaGroupInAut (K := K) A)

abbrev ramificationFieldOverInertiaField
    (A : ValuationSubring L) :
    IntermediateField (inertiaField K A) L :=
  IntermediateField.extendScalars
    (inertiaField_le_ramificationField (K := K) A)

@[simp] theorem ramificationFieldOverInertiaField_restrictScalars
    (A : ValuationSubring L) :
    (ramificationFieldOverInertiaField K A).restrictScalars K =
      ramificationField K A :=
  rfl

def ramificationGroupEquivInAut
    (A : ValuationSubring L) :
    ramificationGroup K A ≃* ramificationGroupInAut K A :=
  (ramificationGroup K A).equivMapOfInjective
    (inertiaGroupToAut (K := K) A)
    (by
      intro σ τ h
      apply Subtype.ext
      apply Subtype.ext
      simpa [inertiaGroupToAut] using h)

theorem ramificationField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (ramificationField K A).fixingSubgroup = ramificationGroupInAut K A :=
  IntermediateField.fixingSubgroup_fixedField (ramificationGroupInAut K A)

def ramificationGroupEquivGalRamificationField_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    ramificationGroup K A ≃* (L ≃ₐ[ramificationField K A] L) :=
  (ramificationGroupEquivInAut (K := K) A).trans
    (IntermediateField.subgroupEquivAlgEquiv (ramificationGroupInAut K A))

theorem decompositionField_le_inertiaField
    (A : ValuationSubring L) :
    decompositionField K A ≤ inertiaField K A :=
  IntermediateField.fixedField_le
    (inertiaGroupInAut_le_decompositionGroup (K := K) A)

theorem decompositionField_le_ramificationField
    (A : ValuationSubring L) :
    decompositionField K A ≤ ramificationField K A :=
  (decompositionField_le_inertiaField (K := K) A).trans
    (inertiaField_le_ramificationField (K := K) A)

abbrev ramificationFieldOverDecompositionField
    (A : ValuationSubring L) :
    IntermediateField (decompositionField K A) L :=
  IntermediateField.extendScalars
    (decompositionField_le_ramificationField (K := K) A)

@[simp] theorem ramificationFieldOverDecompositionField_restrictScalars
    (A : ValuationSubring L) :
    (ramificationFieldOverDecompositionField K A).restrictScalars K =
      ramificationField K A :=
  rfl

abbrev inertiaFieldOverDecompositionField
    (A : ValuationSubring L) :
    IntermediateField (decompositionField K A) L :=
  IntermediateField.extendScalars
    (decompositionField_le_inertiaField (K := K) A)

@[simp] theorem mem_inertiaFieldOverDecompositionField_iff
    (A : ValuationSubring L) (x : L) :
    x ∈ inertiaFieldOverDecompositionField K A ↔
      ∀ σ : inertiaGroup K A, ((σ : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [inertiaFieldOverDecompositionField, IntermediateField.mem_extendScalars,
    mem_inertiaField_iff]

@[simp] theorem inertiaFieldOverDecompositionField_restrictScalars
    (A : ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A).restrictScalars K =
      inertiaField K A :=
  rfl

theorem decompositionField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (decompositionField K A).fixingSubgroup = decompositionGroup K A :=
  IntermediateField.fixingSubgroup_fixedField (decompositionGroup K A)

def decompositionGroupEquivGalDecompositionField_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    decompositionGroup K A ≃* (L ≃ₐ[decompositionField K A] L) :=
  IntermediateField.subgroupEquivAlgEquiv (decompositionGroup K A)

instance decompositionField_isGalois
    [FiniteDimensional K L] (A : ValuationSubring L) :
    IsGalois (decompositionField K A) L :=
  IsGalois.of_fixed_field L (decompositionGroup K A)

@[simp] theorem decompositionGroupEquivGalDecompositionField_of_finiteDimensional_apply
    [FiniteDimensional K L] (A : ValuationSubring L)
    (σ : decompositionGroup K A) (x : L) :
    decompositionGroupEquivGalDecompositionField_of_finiteDimensional (K := K) A σ x =
      ((σ : L ≃ₐ[K] L) x) :=
  rfl

abbrev inertiaGroupOverDecompositionField
    [FiniteDimensional K L] (A : ValuationSubring L) :
    Subgroup (L ≃ₐ[decompositionField K A] L) :=
  Subgroup.map
    (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A).toMonoidHom
    (inertiaGroup K A)

@[simp] theorem mem_inertiaGroupOverDecompositionField_iff
    [FiniteDimensional K L] (A : ValuationSubring L)
    (σ : L ≃ₐ[decompositionField K A] L) :
    σ ∈ inertiaGroupOverDecompositionField (K := K) A ↔
      ∃ τ : inertiaGroup K A,
        decompositionGroupEquivGalDecompositionField_of_finiteDimensional
          (K := K) A (τ : decompositionGroup K A) = σ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, hτ⟩, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩

instance inertiaGroupOverDecompositionField_normal
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (inertiaGroupOverDecompositionField (K := K) A).Normal := by
  let e :=
    decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A
  simpa [inertiaGroupOverDecompositionField, e] using
    (Subgroup.Normal.map (inertiaGroup_normal (K := K) A)
      e.toMonoidHom e.surjective)

theorem inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    IntermediateField.fixedField
        (inertiaGroupOverDecompositionField (K := K) A) =
      inertiaFieldOverDecompositionField K A := by
  ext x
  rw [IntermediateField.mem_fixedField_iff,
    mem_inertiaFieldOverDecompositionField_iff]
  constructor
  · intro hx τ
    have hτ :
        decompositionGroupEquivGalDecompositionField_of_finiteDimensional
            (K := K) A (τ : decompositionGroup K A) ∈
          inertiaGroupOverDecompositionField (K := K) A := by
      exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩
    simpa using hx
      (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
        (K := K) A (τ : decompositionGroup K A)) hτ
  · intro hx σ hσ
    rcases
      (mem_inertiaGroupOverDecompositionField_iff (K := K) A σ).mp hσ with
      ⟨τ, rfl⟩
    simpa using hx τ

theorem inertiaFieldOverDecompositionField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A).fixingSubgroup =
      inertiaGroupOverDecompositionField (K := K) A := by
  rw [← inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    (K := K) A]
  exact
    IntermediateField.fixingSubgroup_fixedField
      (inertiaGroupOverDecompositionField (K := K) A)

def
inertiaGroupOverDecompositionFieldEquivGalInertiaFieldOverDecompositionField_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    inertiaGroupOverDecompositionField (K := K) A ≃*
      (L ≃ₐ[inertiaFieldOverDecompositionField K A] L) :=
  (MulEquiv.subgroupCongr
      (inertiaFieldOverDecompositionField_fixingSubgroup_eq_of_finiteDimensional
        (K := K) A).symm).trans
    (IntermediateField.fixingSubgroupEquiv
      (inertiaFieldOverDecompositionField K A))

def decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (L ≃ₐ[decompositionField K A] L) ⧸
        inertiaGroupOverDecompositionField (K := K) A ≃*
      (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) := by
  rw [← inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    (K := K) A]
  exact
    IsGalois.normalAutEquivQuotient
      (inertiaGroupOverDecompositionField (K := K) A)

def decompositionGroupQuotientInertiaEquivGalDecompositionQuotient_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (L ≃ₐ[decompositionField K A] L) ⧸
        inertiaGroupOverDecompositionField (K := K) A :=
  QuotientGroup.congr
    (inertiaGroup K A)
    (inertiaGroupOverDecompositionField (K := K) A)
    (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A)
    rfl

def decompositionGroupQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) :=
  (decompositionGroupQuotientInertiaEquivGalDecompositionQuotient_of_finiteDimensional
    (K := K) A).trans
    (decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
      (K := K) A)

theorem inertiaField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (inertiaField K A).fixingSubgroup = inertiaGroupInAut K A :=
  IntermediateField.fixingSubgroup_fixedField (inertiaGroupInAut K A)

def inertiaGroupInAutEquivGalInertiaField_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    inertiaGroupInAut K A ≃* (L ≃ₐ[inertiaField K A] L) :=
  IntermediateField.subgroupEquivAlgEquiv (inertiaGroupInAut K A)

section IntermediateFieldFunctoriality

variable {M : Type*} [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

def restrictAutomorphismScalars : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L) where
  toFun σ :=
    { σ with
      commutes' := by
        intro a
        simp [IsScalarTower.algebraMap_eq K M L, σ.commutes (algebraMap K M a)] }
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

theorem mem_decompositionGroup_restrictScalars_iff
    (A : ValuationSubring L) (σ : L ≃ₐ[M] L) :
    restrictAutomorphismScalars (K := K) (M := M) σ ∈ decompositionGroup K A ↔
      σ ∈ decompositionGroup M A := by
  rfl

theorem decompositionGroup_range_eq_inf
    (A : ValuationSubring L) :
    Subgroup.map (restrictAutomorphismScalars (K := K) (M := M))
        (decompositionGroup M A) =
      decompositionGroup K A ⊓
        (restrictAutomorphismScalars (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

def decompositionGroupRestrictScalars
    (A : ValuationSubring L) :
    decompositionGroup M A →* decompositionGroup K A where
  toFun σ :=
    ⟨restrictAutomorphismScalars (K := K) (M := M) σ,
      (mem_decompositionGroup_restrictScalars_iff
        (K := K) (M := M) A σ).mpr σ.property⟩
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

theorem mem_inertiaGroup_restrictScalars_iff
    (A : ValuationSubring L) (σ : decompositionGroup M A) :
    decompositionGroupRestrictScalars (K := K) (M := M) A σ ∈ inertiaGroup K A ↔
      σ ∈ inertiaGroup M A := by
  rfl

theorem inertiaGroup_range_eq_inf
    (A : ValuationSubring L) :
    Subgroup.map (decompositionGroupRestrictScalars (K := K) (M := M) A)
        (inertiaGroup M A) =
      inertiaGroup K A ⊓
        (decompositionGroupRestrictScalars (K := K) (M := M) A).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_inertiaGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_inertiaGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

def inertiaGroupRestrictScalars
    (A : ValuationSubring L) :
    inertiaGroup M A →* inertiaGroup K A where
  toFun σ :=
    ⟨decompositionGroupRestrictScalars (K := K) (M := M) A
        (σ : decompositionGroup M A),
      (mem_inertiaGroup_restrictScalars_iff
        (K := K) (M := M) A (σ : decompositionGroup M A)).mpr σ.property⟩
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

theorem mem_ramificationGroup_restrictScalars_iff
    (A : ValuationSubring L) (σ : inertiaGroup M A) :
    inertiaGroupRestrictScalars (K := K) (M := M) A σ ∈ ramificationGroup K A ↔
      σ ∈ ramificationGroup M A := by
  constructor
  · intro h
    rw [mem_ramificationGroup_iff] at h
    rw [mem_ramificationGroup_iff]
    intro x
    let τK : L ≃ₐ[K] L :=
      inertiaGroupRestrictScalars (K := K) (M := M) A σ
    let τM : L ≃ₐ[M] L := σ
    have hτ : τK.toMulEquiv = τM.toMulEquiv := by
      ext y
      rfl
    have hx := h x
    change Units.mapEquiv τK.toMulEquiv x / x ∈ A.principalUnitGroup at hx
    change Units.mapEquiv τM.toMulEquiv x / x ∈ A.principalUnitGroup
    rwa [hτ] at hx
  · intro h
    rw [mem_ramificationGroup_iff] at h
    rw [mem_ramificationGroup_iff]
    intro x
    let τK : L ≃ₐ[K] L :=
      inertiaGroupRestrictScalars (K := K) (M := M) A σ
    let τM : L ≃ₐ[M] L := σ
    have hτ : τK.toMulEquiv = τM.toMulEquiv := by
      ext y
      rfl
    have hx := h x
    change Units.mapEquiv τM.toMulEquiv x / x ∈ A.principalUnitGroup at hx
    change Units.mapEquiv τK.toMulEquiv x / x ∈ A.principalUnitGroup
    rwa [hτ]

theorem ramificationGroup_range_eq_inf
    (A : ValuationSubring L) :
    Subgroup.map (inertiaGroupRestrictScalars (K := K) (M := M) A)
        (ramificationGroup M A) =
      ramificationGroup K A ⊓
        (inertiaGroupRestrictScalars (K := K) (M := M) A).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_ramificationGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_ramificationGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

end IntermediateFieldFunctoriality

theorem inertia_subtype_mulExact_residueAction
    (A : ValuationSubring L) :
    Function.MulExact (inertiaGroup K A).subtype (residueAction K A) := by
  rw [MonoidHom.mulExact_iff, residueAction_ker]
  exact (Subgroup.range_subtype _).symm

def quotientInertiaEquivResidueActionRange
    (A : ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (residueAction K A).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (residueAction_ker K A).symm).trans
    (QuotientGroup.quotientKerEquivRange (residueAction K A))

@[simp] theorem quotientInertiaEquivResidueActionRange_mk
    (A : ValuationSubring L) (σ : decompositionGroup K A) :
    quotientInertiaEquivResidueActionRange (K := K) A
        (QuotientGroup.mk' (inertiaGroup K A) σ) =
      (residueAction K A).rangeRestrict σ :=
  rfl

def galInertiaFieldOverDecompositionEquivResidueActionRange_of_finiteDimensional
    [FiniteDimensional K L] (A : ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) ≃*
      (residueAction K A).range :=
  (decompositionGroupQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    (K := K) A).symm.trans
    (quotientInertiaEquivResidueActionRange (K := K) A)

end ValuationSubring
end HilbertRamification

end
end RamificationTheory
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.TransferNaturality
section
namespace ClassFormation

noncomputable section

open Function
open scoped Pointwise

variable {P : Type*} {Q : Type*} [Group P] [Group Q]

noncomputable def leftCosetEquivMapOfSurjective
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H) :
    P ⧸ H ≃ Q ⧸ H.map f := by
  let mapCoset : P ⧸ H → Q ⧸ H.map f :=
    Quotient.map' f fun x y hxy => by
      rw [QuotientGroup.leftRel_apply]
      rw [← f.map_inv, ← f.map_mul]
      exact ⟨x⁻¹ * y, (QuotientGroup.leftRel_apply).1 hxy, rfl⟩
  apply Equiv.ofBijective mapCoset
  constructor
  · refine Quotient.ind' fun x => ?_
    refine Quotient.ind' fun y hxy => ?_
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    have hrel : QuotientGroup.leftRel (H.map f) (f x) (f y) :=
      Quotient.eq''.1 hxy
    have hmap : f (x⁻¹ * y) ∈ H.map f := by
      rw [f.map_mul, f.map_inv]
      exact (QuotientGroup.leftRel_apply).1 hrel
    have hcomap : x⁻¹ * y ∈ (H.map f).comap f := hmap
    rwa [Subgroup.comap_map_eq_self hker] at hcomap
  · refine Quotient.ind' fun q => ?_
    obtain ⟨p, rfl⟩ := hf q
    exact ⟨QuotientGroup.mk p, rfl⟩

@[simp]
theorem leftCosetEquivMapOfSurjective_mk
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H) (p : P) :
    leftCosetEquivMapOfSurjective f hf H hker (QuotientGroup.mk p) =
      QuotientGroup.mk (f p) :=
  rfl

@[simp]
theorem leftCosetEquivMapOfSurjective_smul
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (p : P) (q : P ⧸ H) :
    leftCosetEquivMapOfSurjective f hf H hker (p • q) =
      f p • leftCosetEquivMapOfSurjective f hf H hker q := by
  refine Quotient.inductionOn' q ?_
  intro x
  simp only [MulAction.Quotient.smul_mk, leftCosetEquivMapOfSurjective_mk,
    smul_eq_mul, map_mul]

noncomputable def leftTransversalMapOfSurjective
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (T : H.LeftTransversal) : (H.map f).LeftTransversal := by
  let e := leftCosetEquivMapOfSurjective f hf H hker
  let u : Q ⧸ H.map f → Q := fun q =>
    f (T.2.leftQuotientEquiv (e.symm q) : P)
  have hu (q : Q ⧸ H.map f) : (u q : Q ⧸ H.map f) = q := by
    change e (QuotientGroup.mk
      (T.2.leftQuotientEquiv (e.symm q) : P)) = q
    have hrep : QuotientGroup.mk
        (T.2.leftQuotientEquiv (e.symm q) : P) = e.symm q :=
      T.2.quotientGroupMk_leftQuotientEquiv (e.symm q)
    exact (congrArg e hrep).trans (e.apply_symm_apply q)
  exact ⟨Set.range u, Subgroup.isComplement_range_left hu⟩

@[simp]
theorem leftTransversalMapOfSurjective_apply
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (T : H.LeftTransversal) (q : Q ⧸ H.map f) :
    ((leftTransversalMapOfSurjective f hf H hker T).2.leftQuotientEquiv q : Q) =
      f (T.2.leftQuotientEquiv
        ((leftCosetEquivMapOfSurjective f hf H hker).symm q) : P) := by
  let e := leftCosetEquivMapOfSurjective f hf H hker
  let u : Q ⧸ H.map f → Q := fun r =>
    f (T.2.leftQuotientEquiv (e.symm r) : P)
  have hu (r : Q ⧸ H.map f) : (u r : Q ⧸ H.map f) = r := by
    change e (QuotientGroup.mk
      (T.2.leftQuotientEquiv (e.symm r) : P)) = r
    have hrep : QuotientGroup.mk
        (T.2.leftQuotientEquiv (e.symm r) : P) = e.symm r :=
      T.2.quotientGroupMk_leftQuotientEquiv (e.symm r)
    exact (congrArg e hrep).trans (e.apply_symm_apply r)
  change ((Subgroup.isComplement_range_left hu).leftQuotientEquiv q : Q) = u q
  exact Subgroup.IsComplement.leftQuotientEquiv_apply hu q

private theorem leftQuotientEquiv_mk_of_mem
    (H : Subgroup P) (T : H.LeftTransversal) (p : P)
    (hp : p ∈ (T : Set P)) :
    (T.2.leftQuotientEquiv (QuotientGroup.mk p) : P) = p := by
  have heq : T.2.leftQuotientEquiv (QuotientGroup.mk p) =
      (⟨p, hp⟩ : (T : Set P)) := by
    apply T.2.leftQuotientEquiv.symm.injective
    rw [T.2.leftQuotientEquiv.symm_apply_apply]
    rfl
  exact congrArg Subtype.val heq

private theorem mem_leftTransversalMapOfSurjective_iff
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (T : H.LeftTransversal) (q : Q) :
    q ∈ (leftTransversalMapOfSurjective f hf H hker T : Set Q) ↔
      ∃ p ∈ (T : Set P), f p = q := by
  let e := leftCosetEquivMapOfSurjective f hf H hker
  change q ∈ Set.range (fun r : Q ⧸ H.map f =>
      f (T.2.leftQuotientEquiv (e.symm r) : P)) ↔ _
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨T.2.leftQuotientEquiv (e.symm r),
      (T.2.leftQuotientEquiv (e.symm r)).2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨e (QuotientGroup.mk p), ?_⟩
    change f (T.2.leftQuotientEquiv
      (e.symm (e (QuotientGroup.mk p))) : P) = f p
    rw [e.symm_apply_apply, leftQuotientEquiv_mk_of_mem H T p hp]

private theorem leftTransversalMapOfSurjective_smul
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (T : H.LeftTransversal) (p : P) :
    leftTransversalMapOfSurjective f hf H hker (p • T) =
      f p • leftTransversalMapOfSurjective f hf H hker T := by
  apply Subtype.ext
  ext q
  rw [mem_leftTransversalMapOfSurjective_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := Set.mem_smul_set.mp hx
    have hft := (mem_leftTransversalMapOfSurjective_iff
      f hf H hker T (f t)).2
      ⟨t, ht, rfl⟩
    rw [smul_eq_mul, map_mul]
    change f p * f t ∈
      (f p • (leftTransversalMapOfSurjective f hf H hker T : Set Q) : Set Q)
    exact Set.smul_mem_smul_set hft
  · intro hq
    obtain ⟨t, ht, hpt⟩ := Set.mem_smul_set.mp hq
    subst q
    obtain ⟨x, hx, hfx⟩ :=
      (mem_leftTransversalMapOfSurjective_iff
        f hf H hker T t).1 ht
    refine ⟨p * x, Set.smul_mem_smul_set (a := p) hx, ?_⟩
    simp [map_mul, hfx]

private theorem leftTransversals_diff_natural_of_surjective
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H) [H.FiniteIndex]
    (S T : H.LeftTransversal) :
    let J := H.map f
    letI : J.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, H.index_map_eq hf hker]
      exact Subgroup.FiniteIndex.index_ne_zero
    Group.Abelianization.map (f.subgroupMap H)
        (Subgroup.leftTransversals.diff
          (Group.Abelianization.of : H →* Group.Abelianization H) S T) =
      Subgroup.leftTransversals.diff
        (Group.Abelianization.of : J →* Group.Abelianization J)
        (leftTransversalMapOfSurjective f hf H hker S)
        (leftTransversalMapOfSurjective f hf H hker T) := by
  dsimp only
  let : (H.map f).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, H.index_map_eq hf hker]
    exact Subgroup.FiniteIndex.index_ne_zero
  classical
  let : Fintype (P ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let : Fintype (Q ⧸ H.map f) :=
    (H.map f).fintypeQuotientOfFiniteIndex
  let e := leftCosetEquivMapOfSurjective f hf H hker
  simp only [Subgroup.leftTransversals.diff, map_prod,
    Group.Abelianization.map_of, leftTransversalMapOfSurjective_apply]
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro q _
  apply congrArg Group.Abelianization.of
  apply Subtype.ext
  simp [e]

theorem abelianization_transfer_natural_of_surjective
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H) [H.FiniteIndex] :
    let J := H.map f
    letI : J.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, H.index_map_eq hf hker]
      exact Subgroup.FiniteIndex.index_ne_zero
    (Group.Abelianization.map (f.subgroupMap H)).comp
        (Group.Abelianization.lift
          (MonoidHom.transfer
            (Group.Abelianization.of : H →* Group.Abelianization H))) =
      (Group.Abelianization.lift
          (MonoidHom.transfer
            (Group.Abelianization.of : J →* Group.Abelianization J))).comp
        (Group.Abelianization.map f) := by
  dsimp only
  let : (H.map f).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, H.index_map_eq hf hker]
    exact Subgroup.FiniteIndex.index_ne_zero
  apply Group.Abelianization.hom_ext
  apply MonoidHom.ext
  intro p
  simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of,
    Group.Abelianization.map_of]
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def
    (Group.Abelianization.of : H →* Group.Abelianization H) T p]
  rw [MonoidHom.transfer_def
    (Group.Abelianization.of : H.map f →* Group.Abelianization (H.map f))
    (leftTransversalMapOfSurjective f hf H hker T) (f p)]
  rw [← leftTransversalMapOfSurjective_smul f hf H hker T p]
  exact leftTransversals_diff_natural_of_surjective
    f hf H hker T (p • T)

theorem abelianization_transfer_congr_subgroup
    (H J : Subgroup P) (h : H = J)
    [H.FiniteIndex] [J.FiniteIndex] :
    (MulEquiv.subgroupCongr h).abelianizationCongr.toMonoidHom.comp
        (Group.Abelianization.lift
          (MonoidHom.transfer
            (Group.Abelianization.of : H →* Group.Abelianization H))) =
      Group.Abelianization.lift
        (MonoidHom.transfer
          (Group.Abelianization.of : J →* Group.Abelianization J)) := by
  subst J
  have hc : MulEquiv.subgroupCongr (show H = H from rfl) =
      MulEquiv.refl H := by
    ext x
    rfl
  rw [hc, abelianizationCongr_refl]
  exact MonoidHom.id_comp _

end
end ClassFormation
end


-- ValuedFieldTheory.Valuation.Completion.FiniteProductNormTrace
section
noncomputable section

namespace ValuationTheory
namespace Completion

universe u v w

open Module

theorem moduleFiniteOfPi
    {R : Type u} [Semiring R]
    {ι : Type v} (M : ι → Type w)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [Module.Finite R (∀ i, M i)] (i : ι) :
    Module.Finite R (M i) := by
  classical
  apply Module.Finite.of_surjective (LinearMap.proj i)
  intro x
  exact ⟨Pi.single i x, by simp⟩

theorem algebra_lmul_prod_eq_prodMap
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (x : S × T) :
    Algebra.lmul R (S × T) x =
      (Algebra.lmul R S x.1).prodMap (Algebra.lmul R T x.2) := by
  apply LinearMap.ext
  intro y
  rcases y with ⟨y, z⟩
  rfl

theorem algebra_norm_prod_apply
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    [Module.Free R S] [Module.Finite R S]
    [Module.Free R T] [Module.Finite R T]
    (x : S × T) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  rw [Algebra.norm_apply, algebra_lmul_prod_eq_prodMap,
    LinearMap.det_prodMap, ← Algebra.norm_apply, ← Algebra.norm_apply]

noncomputable def piCongrLeftAlgEquiv
    {R : Type*} [CommSemiring R]
    {ι ι' : Type*} (A : ι' → Type*) [∀ i, Semiring (A i)]
    [∀ i, Algebra R (A i)] (e : ι ≃ ι') :
    ((i : ι) → A (e i)) ≃ₐ[R] ((i' : ι') → A i') where
  __ := RingEquiv.piCongrLeft A e
  commutes' r := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (Equiv.piCongrLeft A e
      (fun i => algebraMap R (A (e i)) r)) (e i) =
        algebraMap R (A (e i)) r
    exact Equiv.piCongrLeft_apply_apply A e _ i

noncomputable def piOptionEquivProdAlgEquiv
    {R : Type*} [CommSemiring R]
    {ι : Type*} (A : Option ι → Type*) [∀ i, Semiring (A i)]
    [∀ i, Algebra R (A i)] :
    ((i : Option ι) → A i) ≃ₐ[R] (A none × ((i : ι) → A (some i))) where
  __ := RingEquiv.piOptionEquivProd
  commutes' _ := rfl

theorem algebra_norm_pi_apply
    {R : Type u} [CommRing R]
    {ι : Type v} [Fintype ι]
    (A : ι → Type w) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]
    (x : ∀ i, A i) :
    Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  classical
  let P : ∀ (ι : Type v) [Fintype ι], Prop :=
    fun ι _ =>
      ∀ (A : ι → Type w) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
        [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]
        (x : ∀ i, A i),
        Algebra.norm R x = ∏ i, Algebra.norm R (x i)
  apply Fintype.induction_empty_option (P := P)
  · intro α β _ e h A _ _ _ _ x
    let : Fintype α := Fintype.ofEquiv β e.symm
    let E := piCongrLeftAlgEquiv (R := R) A e
    let x' : ∀ i : α, A (e i) := fun i => x (e i)
    have hEx : E x' = x := by
      apply E.symm.injective
      rw [E.symm_apply_apply]
      funext i
      rfl
    calc
      Algebra.norm R x = Algebra.norm R (E x') := congrArg _ hEx.symm
      _ = Algebra.norm R x' := Algebra.norm_eq_of_algEquiv E x'
      _ = ∏ i : α, Algebra.norm R (x' i) := h _ _
      _ = ∏ j : β, Algebra.norm R (x j) := by
        exact Fintype.prod_equiv e _ _ (fun i => rfl)
  · intro A _ _ _ _ x
    simp only [Fintype.prod_empty]
    rw [Algebra.norm_apply]
    exact LinearMap.det_eq_one_of_subsingleton _
  · intro α _ h A _ _ _ _ x
    let E := piOptionEquivProdAlgEquiv (R := R) A
    let y : A none × ((i : α) → A (some i)) := E x
    calc
      Algebra.norm R x = Algebra.norm R y :=
        (Algebra.norm_eq_of_algEquiv E x).symm
      _ = Algebra.norm R y.1 * Algebra.norm R y.2 :=
        algebra_norm_prod_apply y
      _ = Algebra.norm R (x none) *
          ∏ i : α, Algebra.norm R (x (some i)) := by
        rw [h]
        rfl
      _ = ∏ i : Option α, Algebra.norm R (x i) := by
        rw [Fintype.prod_option]

theorem algebra_trace_pi_apply
    {R : Type u} [CommRing R]
    {ι : Type v} [Fintype ι]
    (A : ι → Type w) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]
    (x : ∀ i, A i) :
    Algebra.trace R (∀ i, A i) x = ∑ i, Algebra.trace R (A i) (x i) := by
  classical
  let P : ∀ (ι : Type v) [Fintype ι], Prop :=
    fun ι _ =>
      ∀ (A : ι → Type w) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
        [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]
        (x : ∀ i, A i),
        Algebra.trace R (∀ i, A i) x =
          ∑ i, Algebra.trace R (A i) (x i)
  apply Fintype.induction_empty_option (P := P)
  · intro α β _ e h A _ _ _ _ x
    let : Fintype α := Fintype.ofEquiv β e.symm
    let E := piCongrLeftAlgEquiv (R := R) A e
    let x' : ∀ i : α, A (e i) := fun i => x (e i)
    have hEx : E x' = x := by
      apply E.symm.injective
      rw [E.symm_apply_apply]
      funext i
      rfl
    calc
      Algebra.trace R (∀ j : β, A j) x =
          Algebra.trace R (∀ i : α, A (e i)) x' := by
        rw [← Algebra.trace_eq_of_algEquiv E x']
        rw [hEx]
      _ = ∑ i : α, Algebra.trace R (A (e i)) (x' i) := h _ _
      _ = ∑ j : β, Algebra.trace R (A j) (x j) := by
        exact Fintype.sum_equiv e _ _ (fun i => rfl)
  · intro A _ _ _ _ x
    simp only [Fintype.sum_empty]
    rw [Algebra.trace_apply]
    let b : Basis (Fin 0) R ((i : PEmpty) → A i) := Basis.empty _
    rw [LinearMap.trace_eq_matrix_trace R b]
    simp [Matrix.trace]
  · intro α _ h A _ _ _ _ x
    let E := piOptionEquivProdAlgEquiv (R := R) A
    let y : A none × ((i : α) → A (some i)) := E x
    calc
      Algebra.trace R (∀ i : Option α, A i) x =
          Algebra.trace R (A none × ((i : α) → A (some i))) y :=
        (Algebra.trace_eq_of_algEquiv E x).symm
      _ = Algebra.trace R (A none) y.1 +
          Algebra.trace R ((i : α) → A (some i)) y.2 :=
        Algebra.trace_prod_apply y
      _ = Algebra.trace R (A none) (x none) +
          ∑ i : α, Algebra.trace R (A (some i)) (x (some i)) := by
        rw [h]
        rfl
      _ = ∑ i : Option α, Algebra.trace R (A i) (x i) := by
        rw [Fintype.sum_option]

end Completion
end ValuationTheory

end
end

