import Conjectures.Goldbach.Anon16Fermat5p31.Part7DHigh

import Conjectures.Goldbach.Anon16Fermat5p31.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p31.Part7Support
import Conjectures.Goldbach.Anon16Fermat5p31.Part5RamifiedCharts

noncomputable section
namespace Fermat531.D31
open NumberField IsDedekindDomain NumberField.InfinitePlace
open Fermat531.UnitCert (cover)

theorem rank_eq : NumberField.Units.rank K = 15 := by
  classical
  let pb := AdjoinRoot.powerBasis monic_f.ne_zero
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro g h
    apply Subtype.ext
    have he : g.2.embedding θ = h.2.embedding θ := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (31:ℕ))).injective
      change g.2.embedding θ ^ 31 = h.2.embedding θ ^ 31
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

theorem pivots (n : ℕ) (h : n ≤ 10 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 19) : BasisGap n := by
  have hn : n ≤ 19 := by omega
  interval_cases n <;> first | omega | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7 | exact row8 | exact row9 | exact row10 | exact row12 | exact row13 | exact row14 | exact row15 | exact row19

section
variable {D : Type} [CommRing D] {φ : 𝓞 K →+* D}
variable {I : Type*} [Fintype I] {r : ℕ}

def Family (φ : 𝓞 K →+* D) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → (𝓞 K)ˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (n ≤ 10 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 19) ∧
      Gap (φ lambda) n (φ (f i).val * φ (f j).val)

theorem family_empty (φ : 𝓞 K →+* D) : Family φ 20 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add {s m : ℕ} (hp : Prime (φ lambda)) (h5 : IsUnit (5:D))
    (hr : r ≤ 10 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 19) (hlt : r < s) (h : BasisGap r)
    (hf : Family φ s m I) : Family φ r (m+1) (Bool × I) := by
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
    exact Fermat531.C31.Gap.mul_of_lt (r:=r) (s:=n) hg hij hp hab (by omega)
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

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Unit

theorem family_full (hp : Prime (φ lambda)) (h5 : IsUnit (5:D)) : Family φ 0 16 Code := by
  apply family_add (r:=0) (s:=1) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=1) (s:=2) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=2) (s:=3) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=3) (s:=4) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=4) (s:=5) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=5) (s:=6) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=6) (s:=7) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=7) (s:=8) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=8) (s:=9) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=9) (s:=10) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=10) (s:=12) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=12) (s:=13) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=13) (s:=14) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=14) (s:=15) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=15) (s:=19) hp h5 (by decide) (by decide) (pivots _ (by decide))
  apply family_add (r:=19) (s:=20) hp h5 (by decide) (by decide) (pivots _ (by decide))
  exact family_empty φ
end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem global_bad (hodd : NoTwo) {z : K} (hz : z ≠ 0) (hn : ¬ IsSquare z)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K z))
    (v : HeightOneSpectrum (𝓞 K))
    (hv2 : (2:𝓞 K) ∈ v.asIdeal) :
    let D := Localization.AtPrime v.asIdeal
    ∃ (c : 𝓞 K) (r : ℕ), Gap (algebraMap (𝓞 K) D lambda) r (algebraMap (𝓞 K) D c) ∧
      c ∉ v.asIdeal ∧ (r ≤ 10 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 19) ∧ ∃ x : K, z = (c:K)*x^2 := by
  let D := Localization.AtPrime v.asIdeal
  let φ := algebraMap (𝓞 K) D
  have hp : Prime (φ lambda) := local_prime v hv2
  have h5 : IsUnit (5:D) := five_unit v hv2
  have he : (φ lambda)^31 ∣ 2 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
    obtain ⟨d,hd⟩ := (h5.pow 18).exists_right_inv
    exact ⟨d,by rw [mul_assoc,hd,mul_one]⟩
  obtain ⟨hc,g,⟨i0,h0⟩,hs⟩ := family_full hp h5
  have hi : ∀ i j, i ≠ j → ∀ w : (𝓞 K)ˣ, g i * g j ≠ w^2 := by
    intro i j hij w hw
    obtain ⟨n,_,hn',hg⟩ := hs i j hij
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

end Fermat531.D31
end
