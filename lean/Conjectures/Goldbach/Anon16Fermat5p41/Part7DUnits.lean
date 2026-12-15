import Conjectures.Goldbach.Anon16Fermat5p41.Part7DLow

import Conjectures.Goldbach.Anon16Fermat5p41.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p41.Part7Support
import Conjectures.Goldbach.Anon16Fermat5p41.Part5RamifiedCharts

noncomputable section
namespace Fermat541.D41
open NumberField IsDedekindDomain NumberField.InfinitePlace
open Fermat541.UnitCert (cover)

theorem rank_eq : NumberField.Units.rank K = 20 := by
  classical
  let pb := AdjoinRoot.powerBasis monic_f.ne_zero
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro g h
    apply Subtype.ext
    have he : g.2.embedding θ = h.2.embedding θ := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (41:ℕ))).injective
      change g.2.embedding θ ^ 41 = h.2.embedding θ ^ 41
      rw [← map_pow,← map_pow,theta_eq]
      simp only [map_neg,map_div₀,map_pow,map_ofNat]
    have hc : g.val.toRatAlgHom = h.val.toRatAlgHom := by
      apply pb.algHom_ext
      change g.val pb.gen = h.val pb.gen
      have hgen : pb.gen = θ := AdjoinRoot.powerBasis_gen monic_f.ne_zero
      rw [hgen,←g.2.coe_embedding_apply,←h.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [field_degree] at hs
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega


def Shift (S : Finset ℕ) (t : ℕ) : Prop :=
  ∃ (r : ℕ) (u : (𝓞 K)ˣ), r < 41 ∧ r ∉ S ∧
    ∀ {D : Type} [CommRing D] (φ : 𝓞 K →+* D),
       Prime (φ lambda) → IsUnit (5:D) →
       Gap (φ lambda) r (φ (125 + lambda^2 * (t : 𝓞 K)) * φ u.val)

def UnitData : Prop :=
  ∃ S : Finset ℕ, S.card = 21 ∧ (∀ r ∈ S, r < 40 ∧ BasisGap r) ∧
    (21 ∉ S ∨ Shift S 3) ∧ (31 ∉ S ∨ Shift S 1)

section
variable {D : Type} [CommRing D] {φ : 𝓞 K →+* D}
variable {I : Type*} [Fintype I] {r : ℕ}

def Family (S : Finset ℕ) (φ : 𝓞 K →+* D) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → (𝓞 K)ˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (n ∈ S) ∧
      Gap (φ lambda) n (φ (f i).val * φ (f j).val)

variable {S : Finset ℕ}

theorem family_add {s m : ℕ} (hp : Prime (φ lambda)) (h5 : IsUnit (5:D))
    (hr : r ∈ S) (hlt : r < s) (h : BasisGap r)
    (hf : Family S φ s m I) : Family S φ r (m+1) (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  have hg := hu φ hp h5
  obtain ⟨hc,g,⟨i0,h0⟩,hs⟩ := hf
  have hnd (a : (𝓞 K)ˣ) : ¬φ lambda ∣ φ a.val :=
    fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd (a.isUnit.map φ))
  have hh (i j : I) : Gap (φ lambda) r (φ u.val*(φ (g i).val*φ (g j).val)) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hg.mul_square hp (hnd (g j))
    obtain ⟨n,hn,_,hij⟩ := hs i j he
    have hab := hnd (g i*g j)
    rw [Units.val_mul,map_mul] at hab
    exact Fermat541.C41.Gap.mul_of_lt (r:=r) (s:=n) hg hij hp hab (by omega)
  refine ⟨?_,fun p => if p.1 then u * g p.2 else g p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ']
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',hij⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap _ r (φ (g i).val*φ (u*(g j)).val)
    rw [Units.val_mul,map_mul,mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap _ r (φ (u*(g i)).val*φ (g j).val)
    rw [Units.val_mul,map_mul,mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap _ n (φ (u*g i).val*φ (u*g j).val)
    simp only [Units.val_mul,map_mul]
    rw [show φ u.val * φ (g i).val * (φ u.val * φ (g j).val) =
      φ (g i).val * φ (g j).val * (φ u.val)^2 by ring]
    exact hij.mul_square hp (hnd u)

theorem family_full (hp : Prime (φ lambda)) (h5 : IsUnit (5:D))
    (T : Finset ℕ) (hT : T ⊆ S) (h : ∀ n ∈ S, n < 40 ∧ BasisGap n)
    (k : ℕ) (hk : ∀ n ∈ T, k ≤ n) :
    ∃ (I : Type) (_ : Fintype I), Family S φ k T.card I := by
  induction T using Finset.induction_on_min generalizing k with
  | empty =>
    exact ⟨Unit,inferInstance,by simp,fun _ => 1,⟨(),rfl⟩,
      fun i j h => False.elim (h (Subsingleton.elim i j))⟩
  | insert a T hlt ih =>
    have ha := hT (Finset.mem_insert_self a T)
    have hna : a ∉ T := fun e => (hlt a e).false
    have hka := hk a (Finset.mem_insert_self a T)
    obtain ⟨I,hI,hf⟩ := ih (fun n hn => hT (Finset.mem_insert_of_mem hn)) (a+1) hlt
    obtain ⟨hc,f,ho,hs⟩ := family_add hp h5 ha (Nat.lt_succ_self a) (h a ha).2 hf
    rw [Finset.card_insert_of_notMem hna]
    refine ⟨Bool × I,inferInstance,hc,f,ho,?_⟩
    intro i j hij
    obtain ⟨n,hn,hm,hg⟩ := hs i j hij
    exact ⟨n,hka.trans hn,hm,hg⟩
end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem global_bad {S : Finset ℕ} (hcS : S.card = 21) (hS : ∀ n ∈ S, n < 40 ∧ BasisGap n)
    (hodd : NoTwo) {z : K} (hz : z ≠ 0) (hn : ¬ IsSquare z)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K z))
    (v : HeightOneSpectrum (𝓞 K))
    (hv2 : (2:𝓞 K) ∈ v.asIdeal) :
    let D := Localization.AtPrime v.asIdeal
    ∃ (c : 𝓞 K) (r : ℕ), Gap (algebraMap (𝓞 K) D lambda) r (algebraMap (𝓞 K) D c) ∧
      c ∉ v.asIdeal ∧ (r ∈ S) ∧ ∃ x : K, z = (c:K)*x^2 := by
  let D := Localization.AtPrime v.asIdeal
  let φ := algebraMap (𝓞 K) D
  have hp : Prime (φ lambda) := local_prime v hv2
  have h5 : IsUnit (5:D) := five_unit v hv2
  have he : (φ lambda)^41 ∣ 2 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
    obtain ⟨d,hd⟩ := (h5.pow 23).exists_right_inv
    exact ⟨d,by rw [mul_assoc,hd,mul_one]⟩
  obtain ⟨I,hI,hc,g,⟨i0,h0⟩,hs⟩ := family_full hp h5 S (Finset.Subset.refl S) hS 0 (fun _ _ => Nat.zero_le _)
  rw [hcS] at hc
  have hi : ∀ i j, i ≠ j → ∀ w : (𝓞 K)ˣ, g i * g j ≠ w^2 := by
    intro i j hij w hw
    obtain ⟨n,_,hn',hg⟩ := hs i j hij
    have := (hS n hn').1
    apply hg.no_square hp he (by omega) (φ w.val)
    rw [←map_mul,←Units.val_mul,hw,Units.val_pow_eq_pow_val,map_pow]
  obtain ⟨u,x,hu⟩ := unit_square hodd hz hv
  obtain ⟨i,w,hw⟩ := cover field_degree rank_eq hc g hi u
  have heq : z = ((g i).val:K)*((w.val:K)*x)^2 := by
    rw [hu,hw,Units.val_mul,Units.val_pow_eq_pow_val]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]
    ring
  have hne : i ≠ i0 := by
    rintro rfl
    apply hn
    rw [heq,h0,Units.val_one,RingOfIntegers.coe_eq_algebraMap,map_one,one_mul]
    exact IsSquare.sq _
  obtain ⟨n,_,hr,hg⟩ := hs i i0 hne
  rw [h0,Units.val_one,map_one,mul_one] at hg
  exact ⟨(g i).val,n,hg,fun h => v.isPrime.ne_top
    (v.asIdeal.eq_top_of_isUnit_mem h (g i).isUnit),hr,_,heq⟩

end Fermat541.D41
end
