import Conjectures.Goldbach.Ogp14SecondUnion13.PartSingle

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open OAI.NumberTheory.Transcendence Arith Local
open Artin ArtinLines Artin.Actions FiniteLevel DivisionAux Finset Filter
open scoped Classical
noncomputable section
namespace SecondUnion.Small
variable {P : Fin 6 → E.Point} (D : Family (W := W) P) {S : Finset ℕ} (hp : Cutoff.primes S)

def inertKernel (l : Nat.Primes) : Subgroup GQ :=
  letI : Fact l.val.Prime := ⟨l.property⟩
  (SixFields.Kummer.linearPart (D l).toLayer).ker

lemma inert_normal (l : Nat.Primes) : (inertKernel D l).Normal := by
  unfold inertKernel
  infer_instance

lemma mem_inert (l : Nat.Primes) (σ : GQ) :
    σ ∈ inertKernel D l ↔ ∀ x, (D l).g σ x = x := by
  let : Fact l.val.Prime := ⟨l.property⟩
  change SixFields.Kummer.linearPart (D l).toLayer σ = 1 ↔ _
  exact ⟨fun h x => DFunLike.congr_fun h x,fun h => LinearEquiv.ext h⟩

lemma good_inert (p l : Nat.Primes) (h : p.val ≠ l.val) (hd : (red p.val).Δ ≠ 0)
    (ι : EmbP p) (s : GQp p.val) (hs : s ∈ inertia p.val) :
    resQ ι s ∈ inertKernel D l := by
  let : (Artin.Rational W).IsElliptic := curve_elliptic
  obtain ⟨R⟩ := red_exists (W := W) hd
  have hl : ¬ p.val ∣ l.val := fun e => h ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp e)
  rw [mem_inert]
  intro x
  rw [(unram P (D l) R hl ι s hs).1]
  rfl

-- At a good prime only the matching level can ramify. At either bad
-- prime the different inertia images have pairwise coprime exponents.
lemma isolate (hS : S ⊆ primes 3001) (i : S) (a : LocalCount.Aut i.val) :
    ∃ σ, Kummer.lin D hp σ i = a ∧ ∀ j : S, j ≠ i → ∀ x, Kummer.lin D hp σ j x = x := by
  let A := inertKernel D (pr hp i)
  let B := ⨅ j : {j : S // j ≠ i}, inertKernel D (pr hp j.val)
  have : A.Normal := inert_normal D _
  have : B.Normal := Subgroup.normal_iInf_normal (fun _ => inert_normal D _)
  let N := A ⊔ B
  have : N.Normal := by unfold N; infer_instance
  let χ := QuotientGroup.mk' N
  have ha (σ) (h : σ ∈ A) : χ σ = 1 := QuotientGroup.eq_one_iff _ |>.mpr ((show A ≤ N from le_sup_left) h)
  have hb (σ) (h : σ ∈ B) : χ σ = 1 := QuotientGroup.eq_one_iff _ |>.mpr ((show B ≤ N from le_sup_right) h)
  have hc : IsLocallyConstant χ := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(D (pr hp i)).lc.eventually_eq σ] with τ ht
    have he : (D (pr hp i)).g τ = (D (pr hp i)).g σ := congrArg Prod.fst ht
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    apply ha
    rw [show A = _ from rfl,mem_inert]
    intro x
    rw [(D _).lin,he,← (D _).lin,mul_inv_cancel]
    exact SixFields.Kummer.one_linear _ _
  have hu : ∀ p : Nat.Primes, UnramifiedAt p (fun σ => χ σ = 1) := by
    intro p ι s hs
    by_cases hd : (red p.val).Δ ≠ 0
    · by_cases h : p.val = i.val
      · apply hb
        apply Subgroup.mem_iInf.mpr
        intro j
        exact good_inert D p _ (fun e => j.property (Subtype.ext (e.symm.trans h))) hd ι s hs
      exact ha _ (good_inert D p _ h hd ι s hs)
    have he := (bad_unique _).mp (not_not.mp hd)
    let σ := resQ ι s
    have killed (j : S) : σ^j.val ∈ inertKernel D (pr hp j) := by
      have hle := (mem_Icc.mp (mem_filter.mp (hS j.property)).1).2
      have hn : p.val ≠ (pr hp j).val := by change p.val ≠ j.val; omega
      rw [mem_inert]
      intro x
      exact DFunLike.congr_fun (power_unip (D (pr hp j)) σ (semistable _ p hn ι s hs)) x
    let t := univ.erase i
    have cop : i.val.Coprime (∏ j ∈ t, j.val) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
        (fun e => (mem_erase.mp hj).1 (Subtype.ext e.symm))
    apply (pow_eq_one_iff_of_coprime cop).mp
    rw [← map_pow χ,← map_pow χ]
    refine ⟨ha _ (killed i),hb _ (Subgroup.mem_iInf.mpr fun j => ?_)⟩
    obtain ⟨n,hn⟩ := dvd_prod_of_mem (fun j : S => j.val)
      (show j.val ∈ t from mem_erase.mpr ⟨j.property,mem_univ _⟩)
    change σ^(∏ j ∈ t, j.val) ∈ inertKernel D (pr hp j.val)
    rw [hn,pow_mul]
    exact Subgroup.pow_mem _ (killed j.val) _
  obtain ⟨τ,hτ⟩ := single (D (pr hp i)) a
  have ht : τ ∈ A ⊔ B := (QuotientGroup.eq_one_iff _).mp
    (SixFields.Kummer.char_trivial χ hc hu τ)
  obtain ⟨u,hu,v,hv,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ht
  refine ⟨v,?_,fun j hj => (mem_inert D _ _).mp (Subgroup.mem_iInf.mp hv ⟨j,hj⟩)⟩
  apply AddEquiv.ext
  intro x
  exact (((D (pr hp i)).lin u v x).trans ((mem_inert D (pr hp i) _).mp hu _)).symm.trans (DFunLike.congr_fun hτ x)

lemma joint (hS : S ⊆ primes 3001) : Function.Surjective (Kummer.lin D hp) := by
  intro a
  suffices ∀ s : Finset S, ∃ σ, ∀ i : S, ∀ x, Kummer.lin D hp σ i x =
      if i ∈ s then a i x else x by
    obtain ⟨σ,hσ⟩ := this univ
    exact ⟨σ,funext fun i => AddEquiv.ext fun x => by simpa using hσ i x⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,fun i x => by rw [Kummer.ker_one D hp]; simp⟩
  | @insert i t hi ih =>
    obtain ⟨τ,hτ⟩ := ih
    obtain ⟨σ,hσ,hfix⟩ := isolate D hp hS i (a i)
    refine ⟨σ*τ,fun j x => ?_⟩
    rw [Kummer.lin_mul,hτ]
    by_cases h : j = i
    · subst j; simp [hσ,hi]
    rw [hfix j h]
    simp [h]

end SecondUnion.Small
