import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Many
import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Shear

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open OAI.NumberTheory.Transcendence Arith Artin Artin.DivisionAux
open Matrix Filter Finset
open scoped Classical Topology
noncomputable section
namespace SecondUnion.Geometry.Auxiliary

abbrev DivisionFamily := Artin.Family (W := W) P

def linear (q : ℕ) [Fact q.Prime] (g : Shear.V q ≃+ Shear.V q) : Shear.L q :=
  GeneralLinearGroup.mk'' (LinearMap.toMatrix' (g.toAddMonoidHom.toZModLinearMap q))
    ((LinearEquiv.ofBijective (g.toAddMonoidHom.toZModLinearMap q) g.bijective).isUnit_det
      (Pi.basisFun (ZMod q) (Fin 2)) (Pi.basisFun (ZMod q) (Fin 2)))

lemma linear_apply {q : ℕ} [Fact q.Prime] (g : Shear.V q ≃+ Shear.V q) (x : Shear.V q) :
    (linear q g).val *ᵥ x = g x := by
  exact LinearMap.toMatrix'_mulVec (g.toAddMonoidHom.toZModLinearMap q) x

def ρ (D : DivisionFamily) (q : ℕ) [Fact q.Prime] : GQ →* Shear.L q :=
  MonoidHom.mk' (fun σ => linear q ((D ⟨q,Fact.out⟩).g σ)) (by
    intro σ τ
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    simp only [toLin'_apply,Units.val_mul,← mulVec_mulVec,linear_apply]
    exact (D ⟨q,Fact.out⟩).lin σ τ x)

lemma rho_apply (D : DivisionFamily) (q : ℕ) [Fact q.Prime] (σ : GQ) (x : Shear.V q) :
    (ρ D q σ).val *ᵥ x = (D ⟨q,Fact.out⟩).g σ x :=
  linear_apply _ _

lemma rho_matrix (D : DivisionFamily) (q : ℕ) [Fact q.Prime] (σ : GQ) :
    (ρ D q σ).val = LinearMap.toMatrix'
      (((D ⟨q,Fact.out⟩).g σ).toAddMonoidHom.toZModLinearMap q) := rfl

lemma rho_lc (D : DivisionFamily) (q : ℕ) [Fact q.Prime] :
    IsLocallyConstant (ρ D q) :=
  (D ⟨q,Fact.out⟩).lc.comp (fun a => linear q a.1)

def fix {q : ℕ} [Fact q.Prime] (A : Shear.L q) : Prop :=
  ∃ x : Shear.V q, x ≠ 0 ∧ A.val *ᵥ x = x

lemma fix_conj_aux {q : ℕ} [Fact q.Prime] (A B : Shear.L q)
    (h : fix A) : fix (B * A * B⁻¹) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨B.val *ᵥ x,fun e => hx ?_,?_⟩
  · have eh := congrArg (fun v => (B⁻¹).val *ᵥ v) e
    simpa only [mulVec_mulVec,← Units.val_mul,inv_mul_cancel, Units.val_one,
      one_mulVec,mulVec_zero] using eh
  · rw [mulVec_mulVec,← Units.val_mul,mul_assoc,inv_mul_cancel,mul_one,Units.val_mul,
      ← mulVec_mulVec,he]

lemma fix_conj {q : ℕ} [Fact q.Prime] (A B : Shear.L q) :
    fix (B * A * B⁻¹) ↔ fix A := by
  refine ⟨fun h => ?_,fix_conj_aux A B⟩
  simpa [mul_assoc] using fix_conj_aux _ B⁻¹ h

lemma fix_pow {q : ℕ} [Fact q.Prime] (A : Shear.L q) (m : ℕ)
    (h : fix A) : fix (A ^ m) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,hx,?_⟩
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ,Units.val_mul,← mulVec_mulVec,he,ih]

lemma fails_iff_fix (D : DivisionFamily) (q : ℕ) [Fact q.Prime] (σ : GQ) :
    (D ⟨q,Fact.out⟩).toLayer.fails σ ↔ fix (ρ D q σ) := by
  let g := (D ⟨q,Fact.out⟩).g σ
  let v := (D ⟨q,Fact.out⟩).v σ
  have hv : SieveIndex.comb v = 0 := by ext; simp [SieveIndex.comb]
  change ArtinLines.deficient 0 q g v ↔ _
  rw [deficient_iff,generated,hv,AddMonoidHom.range_zero,bot_sup_eq,ne_eq,
    AddMonoidHom.range_eq_top,← Finite.injective_iff_surjective,injective_iff_map_eq_zero]
  push Not
  unfold fix
  simp only [rho_apply]
  exact ⟨fun ⟨x,hx,hn⟩ => ⟨x,hn,sub_eq_zero.mp hx⟩,
    fun ⟨x,hn,hx⟩ => ⟨x,sub_eq_zero.mpr hx,hn⟩⟩

lemma frob_iff (D : DivisionFamily) (B : Finset ℕ) (hB : Artin.Compatible (W := W) P D B)
    (q : ℕ) [Fact q.Prime] :
    ∀ᶠ p : Nat.Primes in cofinite, FiniteLevel.pass (W := W) P 0 p.val ∧
      (¬ Cutoff.ok (W := W) P q p.val ↔ fix (ρ D q (Prime.PIT.Cyclic.F p))) := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Subtype.val_injective (p := Nat.Prime)).tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (B.sup id)),
    eventually_cofinite_ne (⟨q,Fact.out⟩ : Nat.Primes)] with p hp hne
  obtain ⟨h,h'⟩ := hB p (fun e => hp.not_ge (le_sup (f := id) e))
  exact ⟨h, (h' _ hne).2.trans (fails_iff_fix D q _)⟩

-- Cyclic Chebotarev applied to the actual image of the representation.
lemma density_eq {G : Type} [Group G] [Finite G] (A : Finset ℕ) (R : GQ →* G)
    (hR : IsLocallyConstant R) (f : G → Prop)
    (hc : ∀ x y : G, f (y*x*y⁻¹) ↔ f x) (hw : ∀ x : G, ∀ n : ℕ, f x → f (x ^ n))
    (h : ∀ᶠ p : Nat.Primes in cofinite, event A p.val ↔ f (R (Prime.PIT.Cyclic.F p))) :
    δ A = (Nat.card {g : R.range // f g.val} : ℝ) / Nat.card R.range := by
  let : Thesis.LTheory := Thesis.assemblyStepLTheory
  let := Fintype.ofFinite R.range
  have hl : IsLocallyConstant R.rangeRestrict := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
    exact (hR.eventually_eq σ).mono fun τ ht => Subtype.ext ht
  have hc' (σ τ : GQ) : f (R (τ * σ * τ⁻¹)) ↔ f (R σ) := by
    rw [map_mul,map_mul,map_inv,hc]
  have hw' (σ τ : GQ) (m n : ℕ)
      (hm : R.rangeRestrict σ = R.rangeRestrict τ ^ m)
      (hn : R.rangeRestrict τ = R.rangeRestrict σ ^ n) : f (R σ) ↔ f (R τ) := by
    have hm' : R σ = R τ ^ m := congrArg Subtype.val hm
    have hn' : R τ = R σ ^ n := congrArg Subtype.val hn
    exact ⟨fun hs => hn'.symm ▸ hw _ _ hs,fun ht => hm'.symm ▸ hw _ _ ht⟩
  have ht := Prime.PIT.Cyclic.equidistribution R.rangeRestrict R.rangeRestrict_surjective
    hl (fun σ => f (R σ)) hc' hw' (fun p => event A p.val) h
  have he : R.rangeRestrict '' {σ | f (R σ)} = {g : R.range | f g.val} := by
    ext g
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact hσ
    · obtain ⟨σ,rfl⟩ := R.rangeRestrict_surjective g
      exact fun hs => ⟨σ,hs,rfl⟩
  rw [he,← Nat.card_coe_set_eq,← Nat.card_eq_fintype_card] at ht
  unfold δ Cutoff.dens
  apply Tendsto.limUnder_eq
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hd : {p : Nat.Primes | p.val ≤ n}.ncard = (FiniteLevel.primesTo n).card := by
    simpa using FiniteLevel.count_agree (fun _ => True) n
  rw [FiniteLevel.count_agree,hd]
  rfl

lemma single_eq (D : DivisionFamily) (B : Finset ℕ) (hB : Artin.Compatible (W := W) P D B)
    (q : ℕ) [Fact q.Prime] :
    δ {q} = (Nat.card {g : (ρ D q).range // fix g.val} : ℝ) / Nat.card (ρ D q).range := by
  refine density_eq {q} (ρ D q) (rho_lc D q) fix fix_conj fix_pow ?_
  filter_upwards [frob_iff D B hB q] with p hp
  simpa only [event,Cutoff.event,mem_singleton,forall_eq,notMem_empty,IsEmpty.forall_iff,
    implies_true,hp.1,true_and,and_true] using hp.2

lemma pair_eq (D : DivisionFamily) (B : Finset ℕ) (hB : Artin.Compatible (W := W) P D B)
    (q t : ℕ) [Fact q.Prime] [Fact t.Prime] :
    δ {q,t} = (Nat.card {g : ((ρ D q).prod (ρ D t)).range // fix g.val.1 ∧ fix g.val.2} : ℝ) /
      Nat.card ((ρ D q).prod (ρ D t)).range := by
  refine density_eq {q,t} ((ρ D q).prod (ρ D t)) ((rho_lc D q).prodMk (rho_lc D t))
    (fun g => fix g.1 ∧ fix g.2) (fun x y =>
      and_congr (fix_conj x.1 y.1) (fix_conj x.2 y.2))
      (fun x n hx => ⟨fix_pow x.1 n hx.1,fix_pow x.2 n hx.2⟩) ?_
  filter_upwards [frob_iff D B hB q,frob_iff D B hB t] with p hp ht
  simp only [event,Cutoff.event,forall_mem_insert,mem_singleton,forall_eq,notMem_empty,
    IsEmpty.forall_iff, implies_true,hp.1,true_and,and_true,hp.2,ht.2]
  rfl

end SecondUnion.Geometry.Auxiliary
end
