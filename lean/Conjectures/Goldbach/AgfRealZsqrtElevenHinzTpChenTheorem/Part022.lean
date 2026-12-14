import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part015
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part004

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part022.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.GoldenDirectSieve
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

def sf (i : Id) : Prop := (normalizedFactors i).Nodup
noncomputable def omegaI (i : Id) : ℕ := (normalizedFactors i).card
noncomputable def weight (m : ℕ) (i : Id) : ℝ := (m:ℝ)^(omegaI i)
noncomputable def sfBounded (X : ℝ) : Finset Id := (bounded X).filter sf

private theorem sf_of_dvd {i a : Id} (hi : i≠⊥) (hs : sf i) (ha : a∣i) :
    a≠⊥ ∧ sf a := by
  have ha0 : a≠0 := fun ee => hi (zero_dvd_iff.mp (ee ▸ ha))
  exact ⟨ha0,Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors ha0 hi).mp ha) hs⟩


theorem sf_weight_succ {i : Id} (hi : i≠⊥) (hs : sf i) (m : ℕ) :
    ∑ a ∈ divs i, weight m a = weight (m+1) i := by
  let T := (normalizedFactors i).toFinset
  let F (U : Finset Id) : Id := U.val.prod
  have spec (U : Finset Id) (hU : U∈T.powerset) : normalizedFactors (F U) = U.val := by
    apply normalizedFactors_prod_eq_self_of_subset (a:=i)
    intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp))
  have hinj : Set.InjOn F (T.powerset : Finset (Finset Id)) := by
    intro U hu V hv he
    apply Finset.val_inj.mp
    rw [←spec U hu,←spec V hv,he]
  have himage : T.powerset.image F = divs i := by
    ext a
    rw [Finset.mem_image,mem_divs hi]
    constructor
    · rintro ⟨U,hu,rfl⟩
      have hnon : F U ≠ 0 := by
        unfold F
        apply Multiset.prod_ne_zero
        intro hp
        have h' : (0:Id)∈normalizedFactors i := Multiset.mem_toFinset.mp
           (Finset.mem_powerset.mp hu (show (0:Id)∈U from hp))
        exact (prime_of_normalized_factor _ h').ne_zero rfl
      rw [dvd_iff_normalizedFactors_le_normalizedFactors hnon hi, spec U hu]
      apply (Multiset.le_iff_subset U.nodup).mpr
      intro p hp
      exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hu (show p∈U from hp))
    · intro h
      obtain ⟨ha,hn⟩ := sf_of_dvd hi hs h
      have hall := (dvd_iff_normalizedFactors_le_normalizedFactors ha hi).mp h
      let U := (normalizedFactors a).toFinset
      have hU : U⊆T := by
        intro p hp
        exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hall (Multiset.mem_toFinset.mp hp))
      refine ⟨U,Finset.mem_powerset.mpr hU,?_⟩
      dsimp [F,U]
      simpa [(show (normalizedFactors a).Nodup from hn).dedup] using Ideal.prod_normalizedFactors_eq_self ha
  rw [←himage,Finset.sum_image hinj]
  calc
    _ = ∑ U ∈ T.powerset, (m:ℝ)^U.card := by
      refine Finset.sum_congr rfl (fun U hU => ?_)
      simp only [weight,omegaI,spec U hU,Finset.card_def]
    _ = _ := by
      have h := Finset.prod_add_one (f:=fun _ : Id => (m:ℝ)) T
      simp only [Finset.prod_const] at h
      rw [←h,weight,omegaI,show T.card = (normalizedFactors i).card from
        Multiset.toFinset_card_of_nodup hs]
      push_cast
      rfl

end Zsqrt3Chen.GoldenDirectSieve

end

section
namespace Zsqrt3Chen.GoldenDirectSieve
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 350000 in


theorem sf_harmonic_step {X : ℝ} (hX : 1≤X) (m : ℕ) :
    (∑ a ∈ sfBounded X, weight (m+1) a / normI a) ≤
      (∑ a ∈ sfBounded X, weight m a / normI a) * (∑ a ∈ bounded X, (normI a)⁻¹) := by
  let B := bounded X
  let S := sfBounded X
  let P := S.sigma divs
  let f (p : (_ : Id) × Id) : Id×Id := (p.2, quotI p.1 p.2)
  let v (p : Id×Id) : ℝ := (weight m p.1/normI p.1)*(normI p.2)⁻¹
  have hI (p : (_ : Id) × Id) (hp : p∈P) :
      p.1≠⊥ ∧ sf p.1 ∧ normI p.1≤X ∧ p.2 ∣ p.1 := by
    obtain ⟨ha,hb⟩ := Finset.mem_sigma.mp hp
    obtain ⟨ha,hsa⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha,haN⟩ := (mem_bounded (zero_le_one.trans hX)).mp ha
    exact ⟨ha,hsa,haN,(mem_divs ha).mp hb⟩
  have hpq (p : (_ : Id) × Id) (hp : p∈P) : p.1 = p.2*(f p).2 :=
    quotI_spec (Ideal.dvd_iff_le.mp (hI p hp).2.2.2)
  have hsub : P.image f ⊆ S.product B := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ha,hs,haN,hd⟩ := hI p hp
    obtain ⟨hdn,hds⟩ := sf_of_dvd ha hs hd
    have hbdiv : (f p).2∣p.1 := ⟨p.2,(hpq p hp).trans (mul_comm _ _)⟩
    have hb0 : (f p).2≠⊥ := (sf_of_dvd ha hs hbdiv).1
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_bounded (zero_le_one.trans hX)).mpr ⟨hdn,(normI_le_of_dvd ha hd).trans haN⟩,hds⟩,
      (mem_bounded (zero_le_one.trans hX)).mpr ⟨hb0,(normI_le_of_dvd ha hbdiv).trans haN⟩⟩
  have hinj : Set.InjOn f P := by
    intro p hp q hq he
    have h2 := congrArg Prod.fst he
    have h3 := congrArg Prod.snd he
    have h1 : p.1=q.1 := calc
      p.1 = p.2*(f p).2 := hpq p hp
      _ = q.2*(f q).2 := congrArg₂ (·*·) h2 h3
      _ = q.1 := (hpq q hq).symm
    cases p
    cases q
    cases h1
    cases h2
    rfl
  have hEq (p : (_ : Id) × Id) (hp : p∈P) : weight m p.2/normI p.1 = v (f p) := by
    have h := (congrArg normI (hpq p hp)).trans (normI_mul _ _)
    change weight m p.2/normI p.1 = (weight m p.2/normI p.2)*(normI (f p).2)⁻¹
    calc
      _ = weight m p.2 / (normI p.2 * normI (f p).2) := congrArg (weight m p.2 / ·) h
      _ = _ := by ring
  calc
    _ = ∑ i ∈ S, ∑ d ∈ divs i, weight m d/normI i := by
      refine Finset.sum_congr rfl (fun i hiS => ?_)
      obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hiS
      have h0 := ((mem_bounded (zero_le_one.trans hX)).mp hi).1
      rw [←sf_weight_succ h0 hs m,Finset.sum_div]
    _ = ∑ p ∈ P, weight m p.2/normI p.1 := by
      exact (Finset.sum_sigma S divs (fun (p : (_ : Id) × Id) => weight m p.2/normI p.1)).symm
    _ = ∑ b ∈ P.image f, v b := by rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hEq
    _ ≤ ∑ b ∈ S.product B, v b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b hb _ => by
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hb
        unfold v weight
        have ha0 := (mem_bounded (zero_le_one.trans hX)).mp (Finset.mem_filter.mp ha).1
        have hb0 := (mem_bounded (zero_le_one.trans hX)).mp hb
        have hpa := zero_le_one.trans (normI_ge_one ha0.1)
        have hpb := zero_le_one.trans (normI_ge_one hb0.1)
        positivity)
    _ = _ := by
      have h := Finset.sum_product S B v
      change (∑ x ∈ S.product B, v x) = _ at h
      rw [h]
      simp only [v,←Finset.mul_sum,←Finset.sum_mul,S,B]


theorem sf_harmonic_power {X : ℝ} (hX : 1≤X) (m : ℕ) (hm : 1≤m) :
    (∑ a ∈ sfBounded X, weight m a / normI a) ≤
      (∑ a ∈ bounded X, (normI a)⁻¹)^m := by
  let H := ∑ a ∈ bounded X, (normI a)⁻¹
  have hH : 0≤H := Finset.sum_nonneg fun a ha =>
    inv_nonneg.mpr (zero_le_one.trans (normI_ge_one ((mem_bounded (zero_le_one.trans hX)).mp ha).1))
  cases m with
  | zero => omega
  | succ n =>
    induction n with
    | zero =>
      simp only [Nat.zero_add,pow_one]
      calc
        _ = ∑ a ∈ sfBounded X, (normI a)⁻¹ := by simp [weight,one_div]
        _ ≤ H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a ha _ =>
          inv_nonneg.mpr (zero_le_one.trans (normI_ge_one ((mem_bounded (zero_le_one.trans hX)).mp ha).1)))
    | succ n ih =>
      exact (sf_harmonic_step hX (n+1)).trans (by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) hH)

theorem sf_harmonic_log {r s X : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hX : 1≤X) (m : ℕ) (hm : 1≤m) :
    (∑ a ∈ sfBounded X, weight m a / normI a) ≤
      (8*(3+1/Real.log 2)*(1+Real.log X))^m := by
  have h := harmonic_ideal htr hnm hr1 hX (bounded X) (fun a ha => (mem_bounded (zero_le_one.trans hX)).mp ha)
  have hH : 0≤(∑ a ∈ bounded X, (normI a)⁻¹) := Finset.sum_nonneg fun a ha =>
    inv_nonneg.mpr (zero_le_one.trans (normI_ge_one ((mem_bounded (zero_le_one.trans hX)).mp ha).1))
  exact (sf_harmonic_power hX m hm).trans (pow_le_pow_left₀ hH h _)


theorem mobius_color_harmonic {r s X : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hX : 1≤X) (m : ℕ) (hm : 1≤m) :
    (∑ a ∈ bounded X, (muI a)^2 * weight m a/normI a) ≤
      (8*(3+1/Real.log 2)*(1+Real.log X))^m := by
  have h (a : Id) :
      (muI a)^2 * weight m a/normI a =
        if sf a then weight m a/normI a else 0 := by
    by_cases hs : (normalizedFactors a).Nodup
    · have habs : |muI a|=1 := by simp [muI,hs,abs_pow]
      have hsq : (muI a)^2=1 := by rw [←sq_abs,habs,one_pow]
      simp [sf,hs,hsq]
    · simp [sf,muI,hs]
  simp only [h,←Finset.sum_filter]
  exact sf_harmonic_log htr hnm hr1 hX m hm


theorem mobius_color_harmonic_of_finite {r s X : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hX : 1≤X) (m : ℕ) (hm : 1≤m) (B : Finset Id) (hB : ∀ i∈B,i≠⊥ ∧ normI i≤X) :
    (∑ a ∈ B, (muI a)^2 * weight m a/normI a) ≤
      (8*(3+1/Real.log 2)*(1+Real.log X))^m := by
  apply le_trans _ (mobius_color_harmonic htr hnm hr1 hX m hm)
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => (mem_bounded (zero_le_one.trans hX)).mpr (hB a ha))
  intro a ha _
  have hi := (mem_bounded (zero_le_one.trans hX)).mp ha
  have hn := zero_le_one.trans (normI_ge_one hi.1)
  unfold weight
  positivity


theorem mobius_color_count {r s X : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hX : 1≤X) (m : ℕ) (hm : 1≤m) :
    (∑ a ∈ bounded X, (muI a)^2 * weight m a) ≤
      X*(8*(3+1/Real.log 2)*(1+Real.log X))^m := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mobius_color_harmonic htr hnm hr1 hX m hm)
    (zero_le_one.trans hX))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun a ha => ?_)
  obtain ⟨h0,hN⟩ := (mem_bounded (zero_le_one.trans hX)).mp ha
  have hn := zero_lt_one.trans_le (normI_ge_one h0)
  have hw : 0≤(muI a)^2*weight m a/normI a := by unfold weight; positivity
  have h := mul_le_mul_of_nonneg_right hN hw
  rw [mul_comm (normI a),div_mul_cancel₀ _ hn.ne'] at h
  exact h


end Zsqrt3Chen.GoldenDirectSieve

end

section
namespace Zsqrt3Chen.GoldenDirectSieve
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def phi (I : Id) : ℕ := Nat.card (GZ ⧸ I)ˣ

private theorem finite_modulus {I : Id} (hi : I≠⊥) : Finite (GZ ⧸ I) := by
  obtain ⟨t,ht⟩ := (inferInstance : I.IsPrincipal).principal
  change I = Ideal.span ({t} : Set GZ) at ht
  have ht0 : t≠0 := by rintro rfl; exact hi (ht.trans Ideal.span_singleton_zero)
  rw [ht]
  let : Fintype (GoldenModulus.GMod t) := GoldenModulus.fintypeGMod ht0
  exact Finite.of_fintype _

theorem phi_pos {I : Id} (hi : I≠⊥) : 0<phi I := by
  let : Finite (GZ ⧸ I) := finite_modulus hi
  exact Nat.card_pos

-- An ideal of norm two contains the unique prime above two.
theorem ramified_eq {p : Id} (hp : Prime p) (hn : normI p = 2) :
    p = prin (⟨0,1⟩ : GZ) := by
  let π₂ : GZ := ⟨0,1⟩
  have h : Nat.card (GZ ⧸ p) = 2 := by unfold normI at hn; exact_mod_cast hn
  have hd : p ∣ prin π₂ := Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr (HinzBridge.ramified_mem_of_norm_two p h))
  have hN : Ideal.absNorm (prin π₂) = 2 := by
    rw [Ideal.absNorm_eq_natCard,prin,GoldenModulus.golden_quotient_card]
    norm_num [π₂,QuadraticAlgebra.norm_def]
  have hirr := Ideal.irreducible_of_irreducible_absNorm
    (I := prin π₂) (by rw [hN]; exact Nat.prime_two.prime.irreducible)
  exact associated_iff_eq.mp (hp.irreducible.associated_of_dvd hirr hd)

theorem norm_ne_two_of_allowed {p : Id} {ξ : GZ} (hParity : (⟨0,1⟩ : GZ) ∣ ξ)
    (hp : Prime p) (hd : ¬p ∣ prin ξ) : normI p ≠ 2 := by
  intro hh
  apply hd
  rw [ramified_eq hp hh]
  exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr hParity))

theorem ge_two_norm {p : Id} (hp : Prime p) : 2 ≤ normI p := by
  let : Finite (GZ ⧸ p) := finite_modulus hp.ne_zero
  let : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let : Field (GZ ⧸ p) := Ideal.Quotient.field p
  have h := Finite.one_lt_card (α:=GZ ⧸ p)
  unfold normI
  exact_mod_cast (show 2≤Nat.card (GZ ⧸ p) by omega)

theorem ge_three_norm {p : Id} (hp : Prime p) (hn : normI p ≠ 2) : 3 ≤ normI p := by
  have hN := ge_two_norm hp
  unfold normI at *
  have hn' : Nat.card (GZ ⧸ p) ≠ 2 := by exact_mod_cast hn
  have hN' : 2 ≤ Nat.card (GZ ⧸ p) := by exact_mod_cast hN
  exact_mod_cast (show 3≤Nat.card (GZ ⧸ p) by omega)

-- Continue the sieve factors at the excluded norm to keep all Euler products
-- positive. On every prime used for actual residue counts this is normI.
noncomputable def sieveN (p : Id) : ℝ := max 3 (normI p)

theorem sieveN_ge (p : Id) : 3 ≤ sieveN p := le_max_left _ _

theorem sieveN_at_two {p : Id} (hn : normI p = 2) : sieveN p = 3 :=
  max_eq_left (by linarith)

theorem sieveN_eq {p : Id} (hp : Prime p) (hn : normI p ≠ 2) : sieveN p = normI p :=
  max_eq_right (ge_three_norm hp hn)

theorem prod_charge_two (S : Finset Id) (hp : ∀ p∈S, Prime p)
    (f g : Id → ℝ) (hf : ∀ p∈S, 0≤f p) (hg : ∀ p∈S, 0≤g p)
    (hle : ∀ p∈S, f p ≤ (if normI p = 2 then 2 else 1)*g p) :
    (∏ p : S, f p) ≤ 2*(∏ p : S, g p) := by
  have hu (p q : S) (h : normI p.val = 2) (k : normI q.val = 2) : p=q :=
    Subtype.ext ((ramified_eq (hp _ p.property) h).trans (ramified_eq (hp _ q.property) k).symm)
  calc
    _ ≤ ∏ p : S, (if normI p.val = 2 then (2:ℝ) else 1)*g p :=
      Finset.prod_le_prod₀ (fun p _ => hf _ p.property) (fun p _ => hle _ p.property)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq_ite_exists (fun p : S => normI p.val = 2) hu]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun p _ => hg _ p.property))
      split <;> norm_num

private theorem phi_prime {P : Id} (hP : Prime P) : phi P = Nat.card (GZ ⧸ P)-1 := by
  let : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  let : Field (GZ ⧸ P) := Ideal.Quotient.field P
  exact Nat.card_units _


noncomputable def squarefree_crt (I : Id) (hI : I≠⊥) (hs : sf I) :
    (GZ ⧸ I) ≃+* (∀ p : (normalizedFactors I).toFinset, GZ ⧸ p.val) := by
  let T := (normalizedFactors I).toFinset
  have hT (p : T) : Prime p.val :=
    prime_of_normalized_factor _ (Multiset.mem_toFinset.mp p.property)
  have hp : (∏ p : T, p.val^(1:ℕ)) = I := by
    simp only [pow_one]
    rw [Finset.prod_coe_sort T (fun p : Id => p)]
    calc
      _ = T.val.prod := (Finset.prod_val T).symm
      _ = I := by
        dsimp [T]
        rw [(show (normalizedFactors I).Nodup from hs).dedup]
        exact Ideal.prod_normalizedFactors_eq_self hI
  have h := IsDedekindDomain.quotientEquivPiOfProdEq I (fun (p : T) => p.val) (fun _ => (1:ℕ))
    hT (fun _ _ h => Subtype.coe_injective.ne h) hp
  exact h.trans (RingEquiv.piCongrRight fun p : T => Ideal.quotEquivOfEq (pow_one p.val))


theorem squarefree_phi_product (I : Id) (hI : I≠⊥) (hs : sf I) :
    phi I = ∏ p : (normalizedFactors I).toFinset, (Nat.card (GZ ⧸ p.val)-1) := by
  let T := (normalizedFactors I).toFinset
  let E := squarefree_crt I hI hs
  let U := (Units.mapEquiv E.toMulEquiv).trans
    (@MulEquiv.piUnits T (fun p => GZ ⧸ p.val) (fun _ => inferInstance))
  calc
    _ = Nat.card (∀ p : T, (GZ ⧸ p.val)ˣ) := Nat.card_congr U.toEquiv
    _ = ∏ p : T, (Nat.card (GZ ⧸ p.val)-1) := by
      rw [Nat.card_pi]
      exact Finset.prod_congr rfl (fun p _ => phi_prime
        (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp p.property)))

theorem squarefree_norm_product (I : Id) (hI : I≠⊥) (hs : sf I) :
    Nat.card (GZ ⧸ I) = ∏ p : (normalizedFactors I).toFinset, Nat.card (GZ ⧸ p.val) := by
  rw [Nat.card_congr (squarefree_crt I hI hs).toEquiv,Nat.card_pi]


theorem squarefree_norm_div_phi_le (I : Id) (hI : I≠⊥) (hs : sf I) :
    normI I/(phi I:ℝ) ≤ 2*(3/2:ℝ)^(omegaI I) := by
  let T := (normalizedFactors I).toFinset
  unfold normI omegaI
  rw [squarefree_norm_product I hI hs,squarefree_phi_product I hI hs,Nat.cast_prod,Nat.cast_prod,
    ←Finset.prod_div_distrib]
  have hTc : Fintype.card T=(normalizedFactors I).card := by
    simp only [Fintype.card_coe,T]
    exact Multiset.toFinset_card_of_nodup hs
  have hh : (∏ _ : T, (3/2:ℝ)) = (3/2:ℝ)^(normalizedFactors I).card := by
    simp only [Finset.prod_const,Finset.card_univ,hTc]
  rw [←hh]
  let f (p : Id) := (Nat.card (GZ ⧸ p):ℝ) / (↑(Nat.card (GZ ⧸ p)-1):ℝ)
  have hp (p : Id) (h : p∈T) := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp h)
  apply prod_charge_two T hp f (fun _ => (3/2:ℝ)) (fun p _ => by unfold f; positivity)
    (fun p _ => by norm_num)
  intro p hm
  have hN := ge_two_norm (hp p hm)
  have h1 : 1 ≤ Nat.card (GZ ⧸ p) := by
    unfold normI at hN
    exact_mod_cast (show (1:ℝ) ≤ (Nat.card (GZ ⧸ p):ℝ) by linarith)
  rw [show f p = normI p/(normI p-1) by unfold f normI; rw [Nat.cast_sub h1,Nat.cast_one]]
  split
  · rename_i he
    norm_num [he]
  · rename_i he
    have h3 := ge_three_norm (hp p hm) he
    apply (div_le_iff₀ (by linarith)).mpr
    linarith

theorem squarefree_nine_norm_div_phi_le_fourteen (I : Id) (hI : I≠⊥) (hs : sf I) :
    weight 9 I * (normI I/(phi I:ℝ)) ≤ 2 * weight 14 I := by
  apply (mul_le_mul_of_nonneg_left (squarefree_norm_div_phi_le I hI hs) (by unfold weight; positivity)).trans
  unfold weight
  push_cast
  rw [mul_left_comm,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Zsqrt3Chen.GoldenDirectSieve

end

section
namespace Zsqrt3Chen.GoldenDirectSieve
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

abbrev coprimeResidue (ξ : GZ) (q : Id) : Prop := IsUnit (Ideal.Quotient.mk q ξ)


noncomputable def primeResidueSet {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (q : Id) : Finset GZ :=
  (cellPoints htr hnm 0 0 hr hs).filter (fun n =>
    σ r n<σ r ξ ∧ σ s n<σ s ξ ∧ Prime (Ideal.span {n}) ∧
    Ideal.Quotient.mk q n = Ideal.Quotient.mk q ξ)


noncomputable def directError {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (M : ℝ) (q : Id) : ℝ :=
  |((primeResidueSet htr hnm ξ hr hs q).card : ℝ) -
    if coprimeResidue ξ q then M/(phi q:ℝ) else 0|


def DirectAPInput {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (M Q E : ℝ) : Prop :=
  (∑ q ∈ bounded Q with coprimeResidue ξ q, directError htr hnm ξ hr hs M q) ≤ E

theorem primeResidue_count_le {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (q : Id) (hq : q≠⊥) :
    (primeResidueSet htr hnm ξ hr hs q).card ≤ ⌊σ r ξ*σ s ξ/normI q⌋₊+1 := by
  obtain ⟨d,hd⟩ := (inferInstance : q.IsPrincipal).principal
  change q = Ideal.span ({d} : Set GZ) at hd
  have hd0 : d≠0 := by rintro rfl; exact hq (hd.trans Ideal.span_singleton_zero)
  rw [hd]
  apply (Finset.card_le_card (s:=primeResidueSet htr hnm ξ hr hs (Ideal.span {d}))
    (t:=(cellPoints htr hnm 0 0 hr hs).filter
      (fun n => GoldenMultiplicativeSieve.reduce d n = GoldenMultiplicativeSieve.reduce d ξ)) ?_).trans
  · exact residue_box_count htr hnm hr hs hd0 (GoldenMultiplicativeSieve.reduce d ξ)
  · intro n hn
    obtain ⟨hn,_,_,_,he⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn,he⟩


theorem prime_dvd_bad_residue {ξ p : GZ} {q : Id}
    (hbad : ¬coprimeResidue ξ q) (hp : Prime (Ideal.span ({p}:Set GZ)))
    (he : Ideal.Quotient.mk q p = Ideal.Quotient.mk q ξ) :
    Ideal.span ({p}:Set GZ) ∣ q := by
  let f := Ideal.Quotient.mk q
  let A : Ideal (GZ ⧸ q) := Ideal.span {f ξ}
  have hA : A≠⊤ := fun h => hbad (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P,hP,hPA⟩ := Ideal.exists_le_maximal A hA
  let : P.IsPrime := hP.isPrime
  let C := Ideal.comap f P
  have hCp : C.IsPrime := Ideal.IsPrime.comap f
  have hC : C≠⊤ := hCp.ne_top
  have hx : f ξ ∈ P := hPA (Ideal.mem_span_singleton_self _)
  have hxp : p∈C := Ideal.mem_comap.mpr (he.symm ▸ hx)
  have hpc : Ideal.span ({p}:Set GZ) ≤ C := (Ideal.span_singleton_le_iff_mem _).mpr hxp
  have hpM := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have hpc' := hpM.eq_of_le hC hpc
  apply Ideal.dvd_iff_le.mpr
  rw [hpc']
  intro x hx
  exact Ideal.mem_comap.mpr (show f x∈P from
    ((Ideal.Quotient.eq_zero_iff_mem.mpr hx : f x=0).symm ▸ P.zero_mem))

theorem bad_primeResidue_count {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {Q : ℝ} (hQ : 1≤Q)
    (K : ℕ) (hK : σ r ξ*σ s ξ<(2:ℝ)^K) (q : Id) (hq : q≠⊥) (hqN : normI q≤Q)
    (hbad : ¬coprimeResidue ξ q) :
    ((primeResidueSet htr hnm ξ hr hs q).card : ℝ) ≤ K*(Q+1) := by
  have h := small_norm_box_count htr hnm hr hs (zero_lt_one.trans_le hQ) K hK
    (primeResidueSet htr hnm ξ hr hs q) (by
      intro p hp
      obtain ⟨hp0,_,_,hpP,hpe⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1,h2,h3,h4⟩ := (mem_cellPoints ..).mp hp0
      have h := (normI_le_of_dvd hq (prime_dvd_bad_residue hbad hpP hpe)).trans hqN
      have he : normI (Ideal.span ({p}:Set GZ)) = σ r p*σ s p := by
        unfold normI
        rw [GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
          abs_of_pos (mul_pos h1 h3)]
      exact ⟨h1,by simpa using h2,h3,by simpa using h4,he ▸ h⟩)
  have h' : ((primeResidueSet htr hnm ξ hr hs q).card : ℝ) ≤ K*((⌊Q⌋₊ : ℕ)+1) := by
    exact_mod_cast h
  exact h'.trans (by gcongr; exact Nat.floor_le (zero_le_one.trans hQ))

private theorem mobius_sq_indicator (q : Id) :
    (muI q)^2 = if sf q then 1 else 0 := by
  by_cases h : (UniqueFactorizationMonoid.normalizedFactors q).Nodup
  · have h1 : |muI q|=1 := by simp [muI,h,abs_pow]
    simp [sf,h,←sq_abs (muI q),h1]
  · simp [sf,muI,h]

private theorem phi_le_index {q : Id} (hq : q≠⊥) : (phi q:ℝ) ≤ normI q := by
  obtain ⟨d,hd⟩ := (inferInstance : q.IsPrincipal).principal
  change q=Ideal.span ({d}:Set GZ) at hd
  have hd0 : d≠0 := by rintro rfl; exact hq (hd.trans Ideal.span_singleton_zero)
  rw [hd]
  let : Fintype (GoldenModulus.GMod d) := GoldenModulus.fintypeGMod hd0
  change (Nat.card (GoldenModulus.GMod d)ˣ:ℝ)≤Nat.card (GoldenModulus.GMod d)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_le_of_injective _ Units.val_injective

noncomputable def directLogBound (Q : ℝ) : ℝ :=
  8*(3+1/Real.log 2)*(1+Real.log Q)

private theorem good_direct_error_le {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {q : Id} (hq : q≠⊥)
    (hqx : normI q≤σ r ξ*σ s ξ) (hg : coprimeResidue ξ q) {M : ℝ}
    (hM0 : 0≤M) (hM : M≤σ r ξ*σ s ξ) :
    directError htr hnm ξ hr hs M q ≤ 3*(σ r ξ*σ s ξ)/(phi q:ℝ) := by
  let x := σ r ξ*σ s ξ
  have hx : 0<x := mul_pos hr hs
  have hn := zero_lt_one.trans_le (normI_ge_one hq)
  have hp : 0<(phi q:ℝ) := by exact_mod_cast phi_pos hq
  have hb : 1≤x/normI q := (le_div_iff₀ hn).mpr (by simpa using hqx)
  have hc := primeResidue_count_le htr hnm ξ hr hs q hq
  have hc' : ((primeResidueSet htr hnm ξ hr hs q).card:ℝ) ≤ (⌊x/normI q⌋₊ : ℕ)+1 := by
    exact_mod_cast hc
  have hs' : ((primeResidueSet htr hnm ξ hr hs q).card:ℝ) ≤ 2*x/normI q := by
    have hh := Nat.floor_le (div_nonneg hx.le hn.le : 0≤x/normI q)
    rw [mul_div_assoc]
    linarith
  have hnp := div_le_div_of_nonneg_left (by positivity : 0≤2*x) hp (phi_le_index hq)
  unfold directError
  rw [ite_eq_left hg]
  have ha : (0:ℝ)≤(primeResidueSet htr hnm ξ hr hs q).card := Nat.cast_nonneg _
  have hb0 : (0:ℝ)≤M/(phi q:ℝ) := div_nonneg hM0 hp.le
  have he : |((primeResidueSet htr hnm ξ hr hs q).card : ℝ)-M/(phi q:ℝ)| ≤
      (primeResidueSet htr hnm ξ hr hs q).card + M/(phi q:ℝ) :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := add_le_add (hs'.trans hnp) (div_le_div_of_nonneg_right hM hp.le)
  exact he.trans (hh.trans_eq (by change 2*x/(phi q:ℝ)+x/(phi q:ℝ) = 3*x/(phi q:ℝ); ring))

private theorem mu_weight_on_sf {Q : ℝ} {q : Id} (hq : q∈sfBounded Q) :
    (muI q)^2 = 1 := by rw [mobius_sq_indicator,ite_eq_left (Finset.mem_filter.mp hq).2]

set_option maxHeartbeats 850000 in


theorem direct_lemma1_conditional {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (M Q E : ℝ) (hQ : 1≤Q)
    (hQx : Q≤σ r ξ*σ s ξ) (hM0 : 0≤M) (hMx : M≤σ r ξ*σ s ξ)
    (K : ℕ) (hK : σ r ξ*σ s ξ<(2:ℝ)^K)
    (hAP : DirectAPInput htr hnm ξ hr hs M Q E) :
    (∑ q ∈ bounded Q, (muI q)^2*weight 3 q*directError htr hnm ξ hr hs M q) ≤
      Real.sqrt (E*(6*(σ r ξ*σ s ξ)*(directLogBound Q)^14)) +
        (K:ℝ)*(Q+1)*Q*(directLogBound Q)^3 := by
  let x := σ r ξ*σ s ξ
  let H := directLogBound Q
  let S := sfBounded Q
  let G := S.filter (coprimeResidue ξ)
  let B := S.filter (fun q => ¬coprimeResidue ξ q)
  let e := directError htr hnm ξ hr hs M
  have hbq (q : Id) (hq : q ∈ S) : q≠⊥ ∧ normI q≤Q :=
    (mem_bounded (zero_le_one.trans hQ)).mp (Finset.mem_filter.mp hq).1
  have hsf (q : Id) (hq : q ∈ S) : sf q := (Finset.mem_filter.mp hq).2
  have he (q) : 0≤e q := abs_nonneg _
  have hE : 0≤E := (Finset.sum_nonneg fun q _ => he q).trans hAP
  have hEg : (∑ q ∈ G, e q) ≤ E := by
    apply le_trans _ hAP
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => he q)
    intro q hq
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,hg⟩
  have hs2 : (∑ q ∈ G, (weight 3 q)^2*e q) ≤ 6*x*H^14 := by
    have hsum : (∑ q ∈ G, (weight 3 q)^2*e q) ≤ ∑ q ∈ G, (6*x)*(weight 14 q/normI q) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      obtain ⟨hq,hg⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0,hN⟩ := hbq q hq
      have hx := mul_pos hr hs
      have herr := good_direct_error_le htr hnm ξ hr hs h0 (hN.trans hQx) hg hM0 hMx
      have hw2 : (weight 3 q)^2=weight 9 q := by unfold weight; push_cast; rw [pow_two,←mul_pow]; norm_num
      have hm := squarefree_nine_norm_div_phi_le_fourteen q h0 (hsf q hq)
      rw [hw2]
      apply (mul_le_mul_of_nonneg_left herr ?_).trans
      · exact (show weight 9 q*(3*x/(phi q:ℝ))=(3*x)*((weight 9 q*(normI q/(phi q:ℝ)))/normI q) by
          have hn := (zero_lt_one.trans_le (normI_ge_one h0)).ne'
          have hp : (phi q : ℝ) ≠ 0 := by exact_mod_cast (phi_pos h0).ne'
          field_simp).trans_le
          ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (zero_le_one.trans (normI_ge_one h0)))
            (show 0 ≤ 3*x by unfold x; positivity)).trans_eq (by ring))
      · unfold weight; positivity
    apply hsum.trans
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by unfold x; positivity)
    apply le_trans _ (mobius_color_harmonic_of_finite htr hnm hr1 hQ 14 (by norm_num) G
      (fun q hq => hbq q (Finset.mem_filter.mp hq).1))
    exact Finset.sum_congr rfl (fun q hq => by rw [mu_weight_on_sf (Finset.mem_filter.mp hq).1,one_mul]) |>.le
  have hgood : (∑ q ∈ G, weight 3 q*e q) ≤ Real.sqrt (E*(6*x*H^14)) := by
    apply Real.le_sqrt_of_sq_le
    have hh := HinzBridge.weighted_sieve_error_sq G (weight 3) e (fun q _ => he q)
    exact hh.trans (mul_le_mul hEg hs2 (Finset.sum_nonneg fun q hq => mul_nonneg (sq_nonneg _) (he q)) hE)
  have hbad : (∑ q ∈ B, weight 3 q*e q) ≤ (K:ℝ)*(Q+1)*Q*H^3 := by
    have hb : (∑ q ∈ B, weight 3 q*e q) ≤ ∑ q ∈ B, ((K:ℝ)*(Q+1))*weight 3 q := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      obtain ⟨hq,hbad⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0,hN⟩ := hbq q hq
      have h := bad_primeResidue_count htr hnm ξ hr hs hQ K hK q h0 hN hbad
      have heq : e q = ((primeResidueSet htr hnm ξ hr hs q).card : ℝ) := by
        simp [e,directError,hbad]
      rw [heq,mul_comm (weight 3 q)]
      exact mul_le_mul_of_nonneg_right h (by unfold weight; positivity)
    apply hb.trans
    rw [←Finset.mul_sum,mul_assoc ((K:ℝ)*(Q+1))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (mobius_color_count htr hnm hr1 hQ 3 (by norm_num))
    calc
      _ = ∑ q ∈ B, (muI q)^2*weight 3 q := Finset.sum_congr rfl (fun q hq => by
        rw [mu_weight_on_sf (Finset.mem_filter.mp hq).1,one_mul])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq _ => by unfold weight; positivity)
  have hsimp : (∑ q ∈ bounded Q, (muI q)^2*weight 3 q*e q) =
      ∑ q ∈ S, weight 3 q*e q := by
    unfold S sfBounded
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [mobius_sq_indicator]
    by_cases hs : sf q <;> simp [hs]
  change (∑ q ∈ bounded Q, (muI q)^2*weight 3 q*e q) ≤ _
  rw [hsimp,←Finset.sum_filter_add_sum_filter_not S (coprimeResidue ξ)]
  exact add_le_add hgood hbad


end Zsqrt3Chen.GoldenDirectSieve

end

section
namespace Zsqrt3Chen.GoldenDirectSieve
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


noncomputable def lemma2SmallPrimes (z : ℝ) : Finset Id :=
  (bounded z).filter (fun p => Prime p ∧ normI p < z)

theorem mem_lemma2SmallPrimes {z : ℝ} {p : Id} (hz : 0 ≤ z) :
    p ∈ lemma2SmallPrimes z ↔ Prime p ∧ normI p < z := by
  rw [lemma2SmallPrimes, Finset.mem_filter, mem_bounded hz]
  exact ⟨And.right, fun h => ⟨⟨h.1.ne_zero,h.2.le⟩,h⟩⟩


noncomputable def lemma2Primorial (z : ℝ) : Id := (lemma2SmallPrimes z).val.prod

private theorem lemma2Primorial_ne_bot (z : ℝ) : lemma2Primorial z ≠ ⊥ := by
  apply Multiset.prod_ne_zero
  intro hp
  have h := (Finset.mem_filter.mp (show (0:Id) ∈ lemma2SmallPrimes z from hp)).2.1
  exact h.ne_zero rfl

private theorem lemma2Primorial_factors (z : ℝ) :
    normalizedFactors (lemma2Primorial z) = (lemma2SmallPrimes z).val := by
  apply normalizedFactors_prod_of_prime
  intro p hp
  exact (Finset.mem_filter.mp (show p ∈ lemma2SmallPrimes z from hp)).2.1


def lemma2Rough (q : Id) (z : ℝ) : Prop :=
  ∀ p : Id, Prime p → normI p < z → ¬p ∣ q


noncomputable def lemma2Cutoff (x A₀ : ℝ) (q : Id) : ℝ :=
  max 1 ((Real.sqrt x / normI q) * (Real.log (Real.sqrt x / normI q)) ^ (-(2*A₀)))


theorem lemma2_product_cutoff (x A₀ : ℝ) {q : Id} (hq : q ≠ ⊥) :
    normI q * lemma2Cutoff x A₀ q =
      max (normI q) (Real.sqrt x * (Real.log (Real.sqrt x / normI q)) ^ (-(2*A₀))) := by
  have hN : 0 < normI q := zero_lt_one.trans_le (normI_ge_one hq)
  rw [lemma2Cutoff,mul_max_of_nonneg _ _ hN.le,mul_one,←mul_assoc,mul_div_cancel₀ _ hN.ne']


noncomputable def lemma2Divisors (x A₀ z : ℝ) (q : Id) : Finset Id :=
  (divs (lemma2Primorial z)).filter (fun a => normI a ≤ lemma2Cutoff x A₀ q)

theorem mem_lemma2Divisors {x A₀ z : ℝ} {q a : Id} :
    a ∈ lemma2Divisors x A₀ z q ↔
      a ∣ lemma2Primorial z ∧ normI a ≤ lemma2Cutoff x A₀ q := by
  rw [lemma2Divisors,Finset.mem_filter,mem_divs (lemma2Primorial_ne_bot z)]


noncomputable def lemma2R₀ {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (Iξ A₀ z : ℝ) (q : Id) : ℝ :=
  ∑ a ∈ lemma2Divisors (σ r ξ * σ s ξ) A₀ z q,
    weight 3 a * directError htr hnm ξ hr hs Iξ (a*q)


theorem lemma2_divisor_product_squarefree {x A₀ z : ℝ} {q a : Id}
    (hq : q ≠ ⊥) (hsq : sf q) (hrough : lemma2Rough q z)
    (ha : a ∈ lemma2Divisors x A₀ z q) :
    a ≠ ⊥ ∧ a*q ≠ ⊥ ∧ sf (a*q) := by
  have hd := (mem_lemma2Divisors.mp ha).1
  have ha0 : a≠⊥ := by
    rintro rfl
    exact lemma2Primorial_ne_bot z (zero_dvd_iff.mp hd)
  have haf := (dvd_iff_normalizedFactors_le_normalizedFactors ha0 (lemma2Primorial_ne_bot z)).mp hd
  rw [lemma2Primorial_factors] at haf
  refine ⟨ha0,mul_ne_zero ha0 hq,?_⟩
  unfold sf
  rw [normalizedFactors_mul ha0 hq, Multiset.nodup_add]
  refine ⟨Multiset.nodup_of_le haf (lemma2SmallPrimes z).nodup, hsq, Multiset.disjoint_left.mpr ?_⟩
  intro p hp hqp
  have hp' := Multiset.subset_of_le haf hp
  obtain ⟨hpP,hpN⟩ := (Finset.mem_filter.mp (show p ∈ lemma2SmallPrimes z from hp')).2
  exact hrough p hpP hpN (dvd_of_mem_normalizedFactors hqp)


theorem lemma2_divisor_coprime {x A₀ z : ℝ} {q a : Id}
    (hq : q ≠ ⊥) (hsq : sf q) (hrough : lemma2Rough q z)
    (ha : a ∈ lemma2Divisors x A₀ z q) : IsCoprime a q := by
  obtain ⟨ha0,_,hs⟩ := lemma2_divisor_product_squarefree hq hsq hrough ha
  have hn : (normalizedFactors a + normalizedFactors q).Nodup := by
    simpa only [sf,normalizedFactors_mul ha0 hq] using hs
  have hi := Multiset.inter_eq_zero_iff_disjoint.mpr (Multiset.nodup_add.mp hn).2.2
  rw [Ideal.isCoprime_iff_sup_eq,Ideal.sup_eq_prod_inf_factors ha0 hq,hi,Multiset.prod_zero,
    Ideal.one_eq_top]

noncomputable def lemma2Rows (Q : Finset Id) (z : Id → ℝ) (x A₀ : ℝ) :
    Finset ((_ : Id) × Id) :=
  Q.sigma (fun q => lemma2Divisors x A₀ (z q) q)

abbrev lemma2Product (p : (_ : Id) × Id) : Id := p.2*p.1

noncomputable def lemma2Fiber (Q : Finset Id) (z : Id → ℝ) (x A₀ : ℝ) (d : Id) :
    Finset ((_ : Id) × Id) :=
  (lemma2Rows Q z x A₀).filter (fun p => lemma2Product p = d)

private theorem lemma2FiberFacts {Q : Finset Id} {z : Id → ℝ} {x A₀ : ℝ} {d : Id}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q (z q))
    {p : (_ : Id) × Id} (hp : p ∈ lemma2Fiber Q z x A₀ d) :
    p.2 ≠ ⊥ ∧ d ≠ ⊥ ∧ sf d ∧ p.2 ∣ d := by
  obtain ⟨hrow,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,ha⟩ := Finset.mem_sigma.mp hrow
  obtain ⟨hq0,hqs,hqr⟩ := hQ p.1 hq
  obtain ⟨ha0,hd0,hds⟩ := lemma2_divisor_product_squarefree hq0 hqs hqr ha
  exact ⟨ha0,he ▸ hd0,he ▸ hds,⟨p.1,he.symm⟩⟩

private theorem lemma2Fiber_inj {Q : Finset Id} {z : Id → ℝ} {x A₀ : ℝ} {d : Id}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q (z q)) :
    Set.InjOn (fun p : (_ : Id) × Id => p.2) (lemma2Fiber Q z x A₀ d : Set ((_ : Id) × Id)) := by
  intro p hp p' hp' h
  have e : lemma2Product p = lemma2Product p' :=
    (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm
  have hq : p.1 = p'.1 := by
    apply mul_left_cancel₀ (lemma2FiberFacts hQ hp).1
    change p.2*p.1 = p.2*p'.1
    simpa only [lemma2Product,h] using e
  cases p
  cases p'
  cases hq
  cases h
  rfl


theorem lemma2_fiber_card {Q : Finset Id} {z : Id → ℝ} {x A₀ : ℝ} {d : Id}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q (z q)) :
    (lemma2Fiber Q z x A₀ d).card ≤ 2^(omegaI d) := by
  by_cases hF : (lemma2Fiber Q z x A₀ d).Nonempty
  · obtain ⟨p,hp⟩ := hF
    obtain ⟨_,hd0,hds,_⟩ := lemma2FiberFacts hQ hp
    have h := Finset.card_le_card_of_injOn (s:=lemma2Fiber Q z x A₀ d) (t:=divs d)
      (fun b => b.2) (fun b hb => (mem_divs hd0).mpr (lemma2FiberFacts hQ hb).2.2.2)
      (lemma2Fiber_inj hQ)
    have hcard : (divs d).card = 2^(omegaI d) := by
      have h1 := sf_weight_succ hd0 hds 1
      have h2 : ((divs d).card : ℝ) = (2:ℝ)^(omegaI d) := by
        simpa [weight] using h1
      exact_mod_cast h2
    exact h.trans_eq hcard
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF]


theorem lemma2_fiber_weight {Q : Finset Id} {z : Id → ℝ} {x A₀ : ℝ} {d : Id}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q (z q)) :
    (∑ p ∈ lemma2Fiber Q z x A₀ d, weight 3 p.2) ≤ weight 4 d := by
  by_cases hF : (lemma2Fiber Q z x A₀ d).Nonempty
  · obtain ⟨p,hp⟩ := hF
    obtain ⟨_,hd0,hds,_⟩ := lemma2FiberFacts hQ hp
    rw [←Finset.sum_image (f:=weight 3) (lemma2Fiber_inj hQ)]
    apply le_trans _ (sf_weight_succ hd0 hds 3).le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      exact (mem_divs hd0).mpr (lemma2FiberFacts hQ hp).2.2.2
    · intro a _ _
      unfold weight
      positivity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.sum_empty]
    unfold weight
    positivity

private theorem lemma2_fixed_low_factors {Q : Finset Id} {z x A₀ : ℝ}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q z)
    {p : (_ : Id) × Id} (hp : p ∈ lemma2Rows Q (fun _ => z) x A₀) :
    (normalizedFactors (lemma2Product p)).filter (fun P => normI P < z) =
      normalizedFactors p.2 := by
  obtain ⟨hq,ha⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hq0,hqs,hqr⟩ := hQ p.1 hq
  obtain ⟨ha0,_,_⟩ := lemma2_divisor_product_squarefree hq0 hqs hqr ha
  have hd := (mem_lemma2Divisors.mp ha).1
  have haf := (dvd_iff_normalizedFactors_le_normalizedFactors ha0 (lemma2Primorial_ne_bot z)).mp hd
  rw [lemma2Primorial_factors] at haf
  have haF : (normalizedFactors p.2).filter (fun P => normI P < z) =
      normalizedFactors p.2 := Multiset.filter_eq_self.mpr (by
        intro P hP
        have h := Multiset.subset_of_le haf hP
        exact (Finset.mem_filter.mp (show P ∈ lemma2SmallPrimes z from h)).2.2)
  have hqF : (normalizedFactors p.1).filter (fun P => normI P < z) = 0 :=
    Multiset.filter_eq_nil.mpr (by
      intro P hP hN
      exact hqr P (prime_of_normalized_factor _ hP) hN (dvd_of_mem_normalizedFactors hP))
  rw [lemma2Product,normalizedFactors_mul ha0 hq0,Multiset.filter_add,haF,hqF,add_zero]


theorem lemma2_fixed_fiber_unique {Q : Finset Id} {z x A₀ : ℝ} {d : Id}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q z)
    {p p' : (_ : Id) × Id}
    (hp : p ∈ lemma2Fiber Q (fun _ => z) x A₀ d)
    (hp' : p' ∈ lemma2Fiber Q (fun _ => z) x A₀ d) :
    p = p' := by
  obtain ⟨hr,hprod⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr',hprod'⟩ := Finset.mem_filter.mp hp'
  have h := lemma2_fixed_low_factors hQ hr
  have h' := lemma2_fixed_low_factors hQ hr'
  rw [hprod] at h
  rw [hprod'] at h'
  have ha0 := (lemma2FiberFacts hQ hp).1
  have ha0' := (lemma2FiberFacts hQ hp').1
  apply lemma2Fiber_inj hQ hp hp'
  change p.2 = p'.2
  rw [←Ideal.prod_normalizedFactors_eq_self ha0,←Ideal.prod_normalizedFactors_eq_self ha0',
    h.symm,h']

theorem lemma2_fixed_fiber_card {Q : Finset Id} {z x A₀ : ℝ} {d : Id}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q z) :
    (lemma2Fiber Q (fun _ => z) x A₀ d).card ≤ 1 := by
  rw [Finset.card_le_one]
  exact fun p hp p' hp' => lemma2_fixed_fiber_unique hQ hp hp'

theorem lemma2_fixed_fiber_weight {Q : Finset Id} {z x A₀ : ℝ} {d : Id}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q z) :
    (∑ p ∈ lemma2Fiber Q (fun _ => z) x A₀ d, weight 3 p.2) ≤ weight 3 d := by
  by_cases hF : (lemma2Fiber Q (fun _ => z) x A₀ d).Nonempty
  · obtain ⟨p,hp⟩ := hF
    obtain ⟨ha0,hd0,_,hd⟩ := lemma2FiberFacts hQ hp
    have hS : lemma2Fiber Q (fun _ => z) x A₀ d = {p} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hp,fun p' hp' => lemma2_fixed_fiber_unique hQ hp' hp⟩
    rw [hS,Finset.sum_singleton]
    unfold weight omegaI
    exact pow_le_pow_right₀ (by norm_num) (Multiset.card_le_card
      ((dvd_iff_normalizedFactors_le_normalizedFactors ha0 hd0).mp hd))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.sum_empty]
    unfold weight
    positivity


theorem lemma2_R₀_regroup {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (Iξ A₀ : ℝ)
    (Q D : Finset Id) (z : Id → ℝ)
    (hD : ∀ p ∈ lemma2Rows Q z (σ r ξ * σ s ξ) A₀, lemma2Product p ∈ D) :
    (∑ q ∈ Q, lemma2R₀ htr hnm ξ hr hs Iξ A₀ (z q) q) =
      ∑ d ∈ D, (∑ p ∈ lemma2Fiber Q z (σ r ξ * σ s ξ) A₀ d, weight 3 p.2) *
        directError htr hnm ξ hr hs Iξ d := by
  let e := directError htr hnm ξ hr hs Iξ
  let f (p : (_ : Id) × Id) := weight 3 p.2 * e (lemma2Product p)
  calc
    _ = ∑ p ∈ lemma2Rows Q z (σ r ξ * σ s ξ) A₀, f p := by
      exact (Finset.sum_sigma Q (fun q => lemma2Divisors (σ r ξ * σ s ξ) A₀ (z q) q) f).symm
    _ = ∑ d ∈ D, ∑ p ∈ lemma2Fiber Q z (σ r ξ * σ s ξ) A₀ d, f p :=
      (Finset.sum_fiberwise_of_maps_to hD f).symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      dsimp only [f,e]
      rw [(Finset.mem_filter.mp hp).2]

private theorem lemma2_rows_mem_sfBounded {x A₀ C : ℝ} (hC : 0 ≤ C)
    {Q : Finset Id} {z : Id → ℝ}
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q (z q))
    (hcap : ∀ q ∈ Q, normI q * lemma2Cutoff x A₀ q ≤ C) :
    ∀ p ∈ lemma2Rows Q z x A₀, lemma2Product p ∈ sfBounded C := by
  intro p hp
  obtain ⟨hq,ha⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hq0,hqs,hqr⟩ := hQ p.1 hq
  obtain ⟨_,hd0,hds⟩ := lemma2_divisor_product_squarefree hq0 hqs hqr ha
  have hnq := (zero_le_one.trans (normI_ge_one hq0))
  have hn : normI (lemma2Product p) ≤ C := by
    rw [lemma2Product,normI_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (mem_lemma2Divisors.mp ha).2 hnq).trans (hcap p.1 hq)
  exact Finset.mem_filter.mpr ⟨(mem_bounded hC).mpr ⟨hd0,hn⟩,hds⟩


theorem lemma2_R₀_bound {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (Iξ A₀ C : ℝ) (hC : 0 ≤ C)
    (Q : Finset Id) (z : Id → ℝ)
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q (z q))
    (hcap : ∀ q ∈ Q, normI q * lemma2Cutoff (σ r ξ * σ s ξ) A₀ q ≤ C) :
    (∑ q ∈ Q, lemma2R₀ htr hnm ξ hr hs Iξ A₀ (z q) q) ≤
      ∑ d ∈ sfBounded C, weight 4 d * directError htr hnm ξ hr hs Iξ d := by
  have hD := lemma2_rows_mem_sfBounded hC hQ hcap
  rw [lemma2_R₀_regroup htr hnm ξ hr hs Iξ A₀ Q (sfBounded C) z hD]
  refine Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_right (lemma2_fiber_weight hQ) ?_)
  unfold directError
  exact abs_nonneg _


theorem lemma2_R₀_le_lemma1_sum {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (Iξ A₀ C : ℝ) (hC : 0 ≤ C)
    (Q : Finset Id) (z : ℝ)
    (hQ : ∀ q ∈ Q, q ≠ ⊥ ∧ sf q ∧ lemma2Rough q z)
    (hcap : ∀ q ∈ Q, normI q * lemma2Cutoff (σ r ξ * σ s ξ) A₀ q ≤ C) :
    (∑ q ∈ Q, lemma2R₀ htr hnm ξ hr hs Iξ A₀ z q) ≤
      ∑ d ∈ bounded C, (muI d)^2 * weight 3 d * directError htr hnm ξ hr hs Iξ d := by
  have hD := lemma2_rows_mem_sfBounded hC hQ hcap
  rw [lemma2_R₀_regroup htr hnm ξ hr hs Iξ A₀ Q (sfBounded C) (fun _ => z) hD]
  have hb (d : Id) : (muI d)^2 * weight 3 d * directError htr hnm ξ hr hs Iξ d =
      if sf d then weight 3 d * directError htr hnm ξ hr hs Iξ d else 0 := by
    by_cases h : (normalizedFactors d).Nodup
    · have h1 : |muI d| = 1 := by simp [muI,h,abs_pow]
      have h2 : (muI d)^2 = 1 := by rw [←sq_abs,h1,one_pow]
      simp [sf,h,h2]
    · simp [sf,muI,h]
  simp only [hb,←Finset.sum_filter]
  refine Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_right (lemma2_fixed_fiber_weight hQ) ?_)
  unfold directError
  exact abs_nonneg _

end Zsqrt3Chen.GoldenDirectSieve

end

section
namespace Zsqrt3Chen.GoldenDirectSieve
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorMoment
open scoped Classical BigOperators

noncomputable def lemmaOneConstant : ℝ :=
  let F := 3+1/Real.log 2
  let C := 8*F
  Real.sqrt (6*C^14)+2*F*C^3

set_option maxHeartbeats 1000000 in


theorem direct_lemma1_log_saving {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (M Q : ℝ) (hQ : 1≤Q)
    (hM0 : 0≤M) (hMx : M≤σ r ξ*σ s ξ) (B : ℕ) (hB : 4≤B)
    (hQrange : Q≤Real.sqrt (σ r ξ*σ s ξ)/(1+Real.log (σ r ξ*σ s ξ))^B)
    (hAP : DirectAPInput htr hnm ξ hr hs M Q
      ((σ r ξ*σ s ξ)/(1+Real.log (σ r ξ*σ s ξ))^20)) :
    (∑ q ∈ bounded Q, (muI q)^2*weight 3 q*directError htr hnm ξ hr hs M q) ≤
      lemmaOneConstant*(σ r ξ*σ s ξ)/(1+Real.log (σ r ξ*σ s ξ))^3 := by
  let x := σ r ξ*σ s ξ
  let L := 1+Real.log x
  let F := 3+1/Real.log 2
  let C := 8*F
  let H := directLogBound Q
  let E := x/L^20
  have hx0 : 0<x := mul_pos hr hs
  have hx : 1≤x := by
    have hp : (0:ℝ)<((QuadraticAlgebra.norm ξ:ℤ):ℝ) := by rwa [σ_norm htr hnm]
    change 1≤σ r ξ*σ s ξ
    rw [←σ_norm htr hnm]
    exact_mod_cast (show (0:ℤ)<QuadraticAlgebra.norm ξ by exact_mod_cast hp)
  have hL : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hF : 0≤F := by
    dsimp [F]; have h : 0<Real.log 2 := Real.log_pos (by norm_num); positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hH : 0≤H := by
    change 0≤C*(1+Real.log Q)
    exact mul_nonneg hC (by linarith [Real.log_nonneg hQ])
  have hE : 0≤E := div_nonneg hx0.le (by positivity)
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have hQrange' : Q≤Real.sqrt x/L^B := hQrange
  have hQx : Q≤x := hQrange'.trans ((div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hL)).trans (by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hx0.le).mp
    rw [Real.sq_sqrt hx0.le]
    nlinarith))
  have hHL : H≤C*L := by
    change C*(1+Real.log Q) ≤ C*(1+Real.log x)
    gcongr
  obtain ⟨K,hK,hKd⟩ := choose_dyadic_depth x hx
  have hKd' : (K:ℝ)≤F*L := by change (K:ℝ)+1≤F*L at hKd; linarith
  have hcond := direct_lemma1_conditional htr hnm hr1 ξ hr hs M Q E hQ hQx hM0 hMx K hK hAP
  have hg : Real.sqrt (E*(6*x*H^14)) ≤ Real.sqrt (6*C^14)*(x/L^3) := by
    calc
      _ ≤ Real.sqrt (E*(6*x*(C*L)^14)) := by apply Real.sqrt_le_sqrt; gcongr
      _ = _ := by
        have he : E*(6*x*(C*L)^14) = (6*C^14)*(x/L^3)^2 := by
          dsimp [E]; field_simp
        rw [he,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have hbad : (K:ℝ)*(Q+1)*Q*H^3 ≤ (2*F*C^3)*(x/L^3) := by
    have hb : Q+1≤2*Q := by linarith
    have hQ2 : Q^2 ≤ x/L^(2*B) := by
      have hh := (sq_le_sq₀ hQ0.le (by positivity : 0≤Real.sqrt x/L^B)).mpr hQrange'
      rw [div_pow,Real.sq_sqrt hx0.le,←pow_mul,mul_comm B] at hh
      exact hh
    have hp : L^4*L^3≤L^(2*B) := by
      rw [←pow_add]
      exact pow_le_pow_right₀ hL (by omega)
    have hy : Q^2*L^4≤x/L^3 := by
      calc
        _ ≤ (x/L^(2*B))*L^4 := mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ ≤ _ := by
          apply (le_div_iff₀ (pow_pos hL0 3)).mpr
          have hk := (div_le_iff₀ (pow_pos hL0 (2*B))).mpr
            (mul_le_mul_of_nonneg_left hp hx0.le)
          convert (hk : x*(L^4*L^3)/L^(2*B)≤x) using 1
          ring
    calc
      _ ≤ (F*L)*(2*Q)*Q*(C*L)^3 := by gcongr
      _ = (2*F*C^3)*(Q^2*L^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
  apply hcond.trans
  have hh := add_le_add hg hbad
  convert hh using 1
  unfold lemmaOneConstant
  change (Real.sqrt (6*C^14)+2*F*C^3)*x/L^3 =
    (Real.sqrt (6*C^14))*(x/L^3)+(2*F*C^3)*(x/L^3)
  ring

end Zsqrt3Chen.GoldenDirectSieve

end
