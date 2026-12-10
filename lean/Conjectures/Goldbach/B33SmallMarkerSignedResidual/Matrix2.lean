import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared5
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared7
import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Mathlib

section

namespace B33HighPrimeColorMass

open Finset
open scoped Classical
noncomputable section

def colorWeight (I : Finset ℕ) (r : ℕ) : ℕ :=
  4*2^(r.primeFactors.filter (fun p => p ∈ I)).card

theorem two_pow_factor_card_le {r : ℕ} (hr : r ≠ 0) (I : Finset ℕ) :
    2^(r.primeFactors.filter (fun p => p ∈ I)).card ≤ r.divisors.card := by
  calc
    _ ≤ 2^r.primeFactors.card := Nat.pow_le_pow_right (by decide)
      (card_le_card (filter_subset _ _))
    _ = ∏ _p ∈ r.primeFactors,2 := by simp
    _ ≤ ∏ p ∈ r.primeFactors,(r.factorization p+1) := by
      apply prod_le_prod
      intro p hp
      have hf : 0 < r.factorization p := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hr
        (Nat.dvd_of_mem_primeFactors hp)
      omega
    _ = r.divisors.card := (Nat.card_divisors hr).symm

theorem colorWeight_le {r : ℕ} (hr : r ≠ 0) (I : Finset ℕ) :
    colorWeight I r ≤ 4*r.divisors.card := Nat.mul_le_mul_left 4 (two_pow_factor_card_le hr I)

theorem color_square_mass (I : Finset ℕ) (T : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 T) :
    ∑ r ∈ S,(colorWeight I r:ℝ)^2 ≤ 16*(T:ℝ)*(harmonic T:ℝ)^3 := by
  calc
    _ ≤ ∑ r ∈ S,16*(r.divisors.card:ℝ)^2 := by
      apply sum_le_sum
      intro r hr
      have h₀ : r ≠ 0 := (mem_Ioc.mp (hS hr)).1.ne'
      have hh : (colorWeight I r:ℝ) ≤ 4*(r.divisors.card:ℝ) := by
        exact_mod_cast colorWeight_le h₀ I
      exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (by ring)
    _ = 16*∑ r ∈ S,(r.divisors.card:ℝ)^2 := (mul_sum _ _ _).symm
    _ ≤ 16*∑ r ∈ Ioc 0 T,(r.divisors.card:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (B33DivisorMoment.sum_divisor_second_power_le T)
      (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

theorem color_cauchy_mass (I : Finset ℕ) (T : ℕ) (S V : Finset ℕ)
    (hV : V ⊆ Ioc 0 T) :
    ∑ r₁ ∈ S,∑ r₂ ∈ V,(colorWeight I r₂:ℝ)^2 ≤
      16*(S.card:ℝ)*(T:ℝ)*(harmonic T:ℝ)^3 := by
  calc
    _ = (S.card:ℝ)*∑ r₂ ∈ V,(colorWeight I r₂:ℝ)^2 := by simp
    _ ≤ (S.card:ℝ)*(16*(T:ℝ)*(harmonic T:ℝ)^3) :=
      mul_le_mul_of_nonneg_left (color_square_mass I T V hV) (by positivity)
    _ = _ := by ring

end
end B33HighPrimeColorMass

end

section

namespace B33HighPrimeColorAverage

open Finset B33HighPrimeColors B33HighPrimeCrossColors
open scoped Classical
noncomputable section

def coloredTerm (F : Finset ℕ) (n r : ℕ) (z : ℂ) (C : Finset ℕ) : ℂ :=
  if F ⊆ C ∧ n ∈ C ∧ r ∉ C then
    ((4*2^F.card:ℕ):ℂ)*(overlapFactor F n:ℂ)*z else 0

theorem point_sum {U F : Finset ℕ} {n r : ℕ} (z : ℂ)
    (hF : F ⊆ U) (hn : n ∈ U) (hr : r ∈ U) (hnr : r ≠ n)
    (hz : r ∈ F → z=0) :
    (∑ C ∈ U.powerset,coloredTerm F n r z C)=((2^U.card:ℕ):ℂ)*z := by
  by_cases hrF : r ∈ F
  · simp only [hz hrF,coloredTerm,mul_zero,ite_self,sum_const_zero]
  · have hset : U.powerset.filter (fun C => F ⊆ C ∧ n ∈ C ∧ r ∉ C)=
        validColors U (insert n F) r := by
      ext C
      simp only [validColors,mem_filter,insert_subset_iff]
      tauto
    have h := exact_cross_color_count hF hn hr hrF hnr
    have hC : ((4*2^F.card:ℕ):ℂ)*(overlapFactor F n:ℂ)*
        ((validColors U (insert n F) r).card:ℂ)=((2^U.card:ℕ):ℂ) := by
      exact_mod_cast h
    unfold coloredTerm
    rw [←sum_filter,hset,sum_const,nsmul_eq_mul]
    calc
      _ = (((4*2^F.card:ℕ):ℂ)*(overlapFactor F n:ℂ)*
          ((validColors U (insert n F) r).card:ℂ))*z := by ring
      _ = _ := by rw [hC]

theorem reconstruct {ι : Type*} (J : Finset ι) (U : Finset ℕ)
    (F : ι → Finset ℕ) (n r : ι → ℕ) (z : ι → ℂ)
    (hF : ∀ x ∈ J,F x ⊆ U) (hn : ∀ x ∈ J,n x ∈ U)
    (hr : ∀ x ∈ J,r x ∈ U) (hnr : ∀ x ∈ J,r x ≠ n x)
    (hz : ∀ x ∈ J,r x ∈ F x → z x=0) :
    (∑ x ∈ J,z x)=
      (∑ C ∈ U.powerset,∑ x ∈ J,coloredTerm (F x) (n x) (r x) (z x) C)/
        ((2^U.card:ℕ):ℂ) := by
  have hpow : ((2^U.card:ℕ):ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero U.card (by decide : (2:ℕ) ≠ 0)
  rw [sum_comm]
  have he : (∑ x ∈ J,∑ C ∈ U.powerset,coloredTerm (F x) (n x) (r x) (z x) C)=
      ((2^U.card:ℕ):ℂ)*∑ x ∈ J,z x := by
    rw [mul_sum]
    exact sum_congr rfl (fun x hx => point_sum (z x) (hF x hx) (hn x hx)
      (hr x hx) (hnr x hx) (hz x hx))
  rw [he,mul_div_cancel_left₀ _ hpow]

theorem average_norm_sq {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℂ) (B : ℝ) (hf : ∀ i ∈ S,‖f i‖^2 ≤ B) :
    ‖(∑ i ∈ S,f i)/(S.card:ℂ)‖^2 ≤ B := by
  have hcard : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr hS
  have h := B33FiniteCauchy.norm_sum_mul_sq S (fun _ => (1:ℂ)) f
  simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have hs : (∑ i ∈ S,‖f i‖^2) ≤ (S.card:ℝ)*B := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf
  rw [norm_div,Complex.norm_natCast,div_pow]
  exact (div_le_div_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left hs hcard.le)) (sq_nonneg _)).trans_eq (by
      field_simp [hcard.ne'])

end
end B33HighPrimeColorAverage

end

section

namespace B33HighPrimeColoredCauchy

open Finset B33HighPrimeCrossColors B33HighPrimeColorMass
open scoped Classical
noncomputable section

def inner {α : Type*} (I : Finset ℕ) (T : Finset α) (blue : α → ℕ)
    (b : α → ℕ → ℕ → ℂ) (r₁ r₂ : ℕ) : ℂ :=
  ∑ a ∈ T,(overlapFactor (r₂.primeFactors.filter (fun p => p ∈ I)) (blue a):ℂ)*b a r₁ r₂

theorem colored_cauchy {α : Type*} (I : Finset ℕ) (T : Finset α) (blue : α → ℕ)
    (b : α → ℕ → ℕ → ℂ) (S V : Finset ℕ) (R : ℕ)
    (hV : V ⊆ Ioc 0 R) (lam₁ lam₂ : ℕ → ℂ)
    (hlam₁ : ∀ r ∈ S,‖lam₁ r‖ ≤ 1) (hlam₂ : ∀ r ∈ V,‖lam₂ r‖ ≤ 1) :
    ‖∑ r₁ ∈ S,∑ r₂ ∈ V,lam₁ r₁*lam₂ r₂*(colorWeight I r₂:ℂ)*inner I T blue b r₁ r₂‖^2 ≤
      (16*(S.card:ℝ)*(R:ℝ)*(harmonic R:ℝ)^3)*
        ∑ r₁ ∈ S,∑ r₂ ∈ V,‖inner I T blue b r₁ r₂‖^2 := by
  let A := fun p : ℕ × ℕ => lam₁ p.1*lam₂ p.2*(colorWeight I p.2:ℂ)
  let B := fun p : ℕ × ℕ => inner I T blue b p.1 p.2
  have hA (p : ℕ × ℕ) (hp : p ∈ S.product V) : ‖A p‖ ≤ (colorWeight I p.2:ℝ) := by
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    dsimp only [A]
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    have hh := mul_le_mul (hlam₁ _ hp₁) (hlam₂ _ hp₂) (norm_nonneg _) zero_le_one
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) _)
  have hm : ∑ p ∈ S.product V,‖A p‖^2 ≤ 16*(S.card:ℝ)*(R:ℝ)*(harmonic R:ℝ)^3 := by
    apply (sum_le_sum (fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hA p hp) 2)).trans
    simpa only [product_eq_sprod,sum_product] using color_cauchy_mass I R S V hV
  have hc : ‖∑ p ∈ S.product V,A p*B p‖^2 ≤
      (∑ p ∈ S.product V,‖A p‖^2)*(∑ p ∈ S.product V,‖B p‖^2) := by
    have hh : ‖∑ p ∈ S.product V,A p*B p‖ ≤ ∑ p ∈ S.product V,‖A p‖*‖B p‖ := by
      simpa only [norm_mul] using norm_sum_le (S.product V) (fun p => A p*B p)
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  have ht := hc.trans (mul_le_mul_of_nonneg_right hm (sum_nonneg (fun _ _ => sq_nonneg _)))
  simpa only [A,B,product_eq_sprod,sum_product] using ht

end
end B33HighPrimeColoredCauchy

end

section

namespace B33HighPrimeCollisions

open Finset
open scoped Classical
noncomputable section

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def productKey (x : Quad) : ℕ × ℕ := (x.1.1*x.2.1,x.1.2*x.2.2)

theorem prime_factor_choice {p u v w : ℕ} (hp : p.Prime) (hu : u.Prime)
    (hv : v.Prime) (he : p*w=u*v) : p=u ∨ p=v := by
  have hd : p ∣ u*v := he ▸ dvd_mul_right p w
  rcases hp.dvd_mul.mp hd with h|h
  · exact Or.inl ((Nat.dvd_prime hu).mp h |>.resolve_left hp.ne_one)
  · exact Or.inr ((Nat.dvd_prime hv).mp h |>.resolve_left hp.ne_one)

theorem product_fiber_card (Q : Finset Quad) (y : Quad)
    (hy : y.1.1.Prime ∧ y.1.2.Prime ∧ y.2.1.Prime ∧ y.2.2.Prime)
    (hQ : ∀ x ∈ Q,x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime) :
    ((Q.filter fun x => productKey x=productKey y).card) ≤ 4 := by
  let S := Q.filter fun x => productKey x=productKey y
  let T := ({y.1.1,y.2.1} : Finset ℕ).product ({y.1.2,y.2.2} : Finset ℕ)
  have hmap : ∀ x ∈ S,x.1 ∈ T := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hb : x.1.1=y.1.1 ∨ x.1.1=y.2.1 :=
      prime_factor_choice (hQ x hx).1 hy.1 hy.2.2.1 (congrArg Prod.fst he)
    have hr : x.1.2=y.1.2 ∨ x.1.2=y.2.2 :=
      prime_factor_choice (hQ x hx).2.1 hy.2.1 hy.2.2.2 (congrArg Prod.snd he)
    exact mem_product.mpr ⟨by simpa only [mem_insert,mem_singleton] using hb,
      by simpa only [mem_insert,mem_singleton] using hr⟩
  have hinj : Set.InjOn (fun x : Quad => x.1) S := by
    intro x hx z hz he
    obtain ⟨hx,hxk⟩ := mem_filter.mp hx
    obtain ⟨hz,hzk⟩ := mem_filter.mp hz
    have h1 : x.1.1*x.2.1=z.1.1*z.2.1 := congrArg Prod.fst (hxk.trans hzk.symm)
    have h2 : x.1.2*x.2.2=z.1.2*z.2.2 := congrArg Prod.snd (hxk.trans hzk.symm)
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    have hb : x.2.1=z.2.1 := Nat.eq_of_mul_eq_mul_left (hQ x hx).1.pos (by simpa only [he1] using h1)
    have hr : x.2.2=z.2.2 := Nat.eq_of_mul_eq_mul_left (hQ x hx).2.1.pos (by simpa only [he2] using h2)
    exact Prod.ext he (Prod.ext hb hr)
  calc
    _ ≤ T.card := card_le_card_of_injOn _ hmap hinj
    _ ≤ 2*2 := by
      dsimp only [T]
      exact (Finset.card_product _ _).le.trans
        (Nat.mul_le_mul ((card_insert_le _ _).trans_eq (by simp))
          ((card_insert_le _ _).trans_eq (by simp)))
    _ = 4 := by norm_num

theorem prime_not_dvd_small {p : ℕ} {k : ℤ} (hk : k ≠ 0) (hkp : k.natAbs < p) :
    ¬ (p:ℤ) ∣ k := by
  intro hd
  have h := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_natCast] at h
  exact (not_le_of_gt hkp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hk) h)

theorem prime_not_dvd_other {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    ¬ (p:ℤ) ∣ (r:ℤ) := by
  simpa only [Int.natCast_dvd_natCast] using (fun h =>
    hne ((Nat.dvd_prime hr).mp h |>.resolve_left hp.ne_one))

def phase (k₁ k₂ : ℤ) (n₁ r₁ n₂ r₂ : ℕ) (h : ℤ × ℤ) : ℤ :=
  h.1*k₁*n₂*r₂-h.2*k₂*n₁*r₁

theorem collision_modulus {p u v : ℕ} {k A B h j h' j' : ℤ}
    (hp : p.Prime) (hu : u.Prime) (hv : v.Prime)
    (hpu : p ≠ u) (hpv : p ≠ v) (hk : k ≠ 0) (hkp : k.natAbs < p)
    (hA : A=k*u*v) (hB : (p:ℤ) ∣ B)
    (he : h*A-j*B=h'*A-j'*B) : (p:ℤ) ∣ h-h' := by
  have hpz : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hn : ¬ (p:ℤ) ∣ A := by
    rw [hA]
    intro hd
    rcases hpz.dvd_mul.mp hd with hd|hd
    · rcases hpz.dvd_mul.mp hd with hd|hd
      · exact prime_not_dvd_small hk hkp hd
      · exact prime_not_dvd_other hp hu hpu hd
    · exact prime_not_dvd_other hp hv hpv hd
  have hd : (p:ℤ) ∣ (h-h')*A := by
    have hh : (h-h')*A=(j-j')*B := by linear_combination he
    rw [hh]
    exact dvd_mul_of_dvd_right hB _
  exact (hpz.dvd_mul.mp hd).resolve_right hn

theorem phase_collision_separation {Y n₁ r₁ n₂ r₂ : ℕ} {k₁ k₂ : ℤ}
    {h j : ℤ × ℤ}
    (hn₁ : n₁.Prime) (hr₁ : r₁.Prime) (hn₂ : n₂.Prime) (hr₂ : r₂.Prime)
    (hc₁ : n₁ ≠ r₂) (hc₂ : r₁ ≠ n₂)
    (hY₁ : Y ≤ n₁) (hY₂ : Y ≤ r₁)
    (hk : k₁ ≠ 0) (hkn : k₁.natAbs < n₁) (hkr : k₁.natAbs < r₁)
    (hne : n₁ ≠ n₂ ∨ r₁ ≠ r₂)
    (he : phase k₁ k₂ n₁ r₁ n₂ r₂ h=phase k₁ k₂ n₁ r₁ n₂ r₂ j) :
    ∃ p : ℕ,p.Prime ∧ Y ≤ p ∧ (p:ℤ) ∣ h.1-j.1 := by
  rcases hne with hn|hr
  · refine ⟨n₁,hn₁,hY₁,?_⟩
    apply collision_modulus (A := k₁*n₂*r₂) (B := k₂*n₁*r₁)
      (h := h.1) (j := h.2) (h' := j.1) (j' := j.2) hn₁ hn₂ hr₂ hn hc₁ hk hkn rfl
      (by exact ⟨k₂*r₁,by ring⟩)
    simpa only [phase,mul_assoc] using he
  · refine ⟨r₁,hr₁,hY₂,?_⟩
    apply collision_modulus (A := k₁*n₂*r₂) (B := k₂*n₁*r₁)
      (h := h.1) (j := h.2) (h' := j.1) (j' := j.2) hr₁ hn₂ hr₂ hc₂ hr hk hkr rfl
      (by exact ⟨k₂*n₁,by ring⟩)
    simpa only [phase,mul_assoc] using he

end
end B33HighPrimeCollisions

end

section

namespace B33HighPrimePhase

open ZMod AddChar B33HighPrimeCollisions
open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
noncomputable section

theorem common_coprime_iff (s₁ s₂ r₁ n₁ n₂ r₂ : ℕ)
    (hcolor : (s₁*s₂).Coprime (n₁*n₂)) :
    (s₁*r₁).Coprime (n₁*r₂) ∧ (s₂*r₁).Coprime (n₂*r₂) ↔
      (s₁*s₂*r₁).Coprime (n₁*n₂*r₂) := by
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hcolor ⊢
  tauto

theorem char_lift {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q) (z : ZMod Q) :
    stdAddChar (((Q/q:ℕ):ZMod Q)*z)=stdAddChar (ZMod.castHom hq (ZMod q) z) := by
  obtain ⟨j,hj⟩ := hq
  subst Q
  have hj₀ : j ≠ 0 := by
    intro h
    exact NeZero.ne (q*j) (by rw [h,mul_zero])
  let _ : NeZero j := ⟨hj₀⟩
  simpa only [Nat.mul_div_cancel_left _ (NeZero.pos q)] using
    stdAddChar_mul_modulus_cast q j z

theorem inverse_component {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q)
    (s₁ s₂ r : ℕ) (d : ℤ)
    (hunit : IsUnit ((s₁*s₂*r:ℕ):ZMod Q)) :
    stdAddChar ((d:ZMod q)*((s₁*r:ℕ):ZMod q)⁻¹)=
      stdAddChar (((Q/q:ℕ):ZMod Q)*(((d*(s₂:ℤ):ℤ):ZMod Q)*((s₁*s₂*r:ℕ):ZMod Q)⁻¹)) := by
  let f := ZMod.castHom hq (ZMod q)
  let u : ZMod Q := ((s₁*s₂*r:ℕ):ZMod Q)⁻¹
  have hu : ((s₁*s₂*r:ℕ):ZMod Q)*u=1 := ZMod.mul_inv_of_unit _ hunit
  have hs : ((s₁*r:ℕ):ZMod q)*((s₂:ZMod q)*f u)=1 := by
    have he := congrArg f hu
    simp only [map_mul,map_one,map_natCast,Nat.cast_mul] at he
    convert he using 1 <;> simp only [Nat.cast_mul] <;> ring
  have hinv : ((s₁*r:ℕ):ZMod q)⁻¹=(s₂:ZMod q)*f u :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ hs
  rw [char_lift hq]
  change stdAddChar ((d:ZMod q)*((s₁*r:ℕ):ZMod q)⁻¹)=
    stdAddChar (f (((d*(s₂:ℤ):ℤ):ZMod Q)*u))
  congr 1
  rw [hinv]
  simp only [map_mul,map_intCast,map_natCast,Int.cast_mul,Int.cast_natCast]
  ring

theorem inverse_pair {n₁ n₂ r₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr₂ : 0 < r₂)
    (s₁ s₂ r₁ : ℕ) (a h₁ h₂ k₁ k₂ : ℤ)
    (hunit : IsUnit ((s₁*s₂*r₁:ℕ):ZMod (n₁*n₂*r₂))) :
    let _ : NeZero (n₁*r₂) := ⟨(Nat.mul_pos hn₁ hr₂).ne'⟩
    let _ : NeZero (n₂*r₂) := ⟨(Nat.mul_pos hn₂ hr₂).ne'⟩
    let _ : NeZero (n₁*n₂*r₂) := ⟨(Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr₂).ne'⟩
    stdAddChar (((a*h₁*k₁:ℤ):ZMod (n₁*r₂))*((s₁*r₁:ℕ):ZMod (n₁*r₂))⁻¹)*
      star (stdAddChar (((a*h₂*k₂:ℤ):ZMod (n₂*r₂))*((s₂*r₁:ℕ):ZMod (n₂*r₂))⁻¹))=
    stdAddChar (((a*phase k₁ k₂ n₁ s₁ n₂ s₂ (h₁,h₂):ℤ):ZMod (n₁*n₂*r₂))*
      ((s₁*s₂*r₁:ℕ):ZMod (n₁*n₂*r₂))⁻¹) := by
  let _ : NeZero (n₁*r₂) := ⟨(Nat.mul_pos hn₁ hr₂).ne'⟩
  let _ : NeZero (n₂*r₂) := ⟨(Nat.mul_pos hn₂ hr₂).ne'⟩
  let _ : NeZero (n₁*n₂*r₂) := ⟨(Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr₂).ne'⟩
  dsimp only
  have hd₁ : n₁*r₂ ∣ n₁*n₂*r₂ := ⟨n₂,by ring⟩
  have hd₂ : n₂*r₂ ∣ n₁*n₂*r₂ := ⟨n₁,by ring⟩
  have hc₁ : (n₁*n₂*r₂)/(n₁*r₂)=n₂ := by
    rw [show n₁*n₂*r₂=(n₁*r₂)*n₂ by ring]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos hn₁ hr₂)
  have hc₂ : (n₁*n₂*r₂)/(n₂*r₂)=n₁ := by
    rw [show n₁*n₂*r₂=(n₂*r₂)*n₁ by ring]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos hn₂ hr₂)
  have he₁ := inverse_component hd₁ s₁ s₂ r₁ (a*h₁*k₁) hunit
  have he₂ := inverse_component hd₂ s₂ s₁ r₁ (a*h₂*k₂)
    (by simpa only [Nat.mul_comm s₂ s₁] using hunit)
  rw [hc₁] at he₁
  rw [hc₂,Nat.mul_comm s₂ s₁] at he₂
  have hconj (z : ZMod (n₁*n₂*r₂)) : star (stdAddChar z)=stdAddChar (-z) :=
    (AddChar.map_neg_eq_conj stdAddChar z).symm
  rw [he₁,he₂,hconj,←AddChar.map_add_eq_mul]
  congr 1
  simp only [phase,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
  ring

end
end B33HighPrimePhase

end

section

namespace B33HighPrimeReciprocal

open Finset ZMod
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section

def completionBound (q : ℕ) (D : ℤ) (P : ℕ) : ℝ :=
  (1+(P:ℝ)/q)*((3+2*Real.log q)*(q.divisors.card:ℝ)*
    Real.sqrt (q.gcd D.natAbs)*Real.sqrt q)

theorem unit_inverse_nat {s q : ℕ} [NeZero q] (hs : s.Coprime q) :
    ∃ v : ℕ,v.Coprime q ∧ (s:ZMod q)*(v:ZMod q)=1 := by
  let u := ZMod.unitOfCoprime s hs
  refine ⟨((↑(u⁻¹):ZMod q)).val,ZMod.val_coe_unit_coprime u⁻¹,?_⟩
  rw [ZMod.natCast_zmod_val,←ZMod.coe_unitOfCoprime s hs,←Units.val_mul,mul_inv_cancel]
  rfl

theorem inverse_product_prefix {s q : ℕ} [NeZero q] (hs : s.Coprime q)
    (D : ℤ) (A P : ℕ) :
    ‖∑ j ∈ range P,reciprocalPhase q D ((s*(A+j):ℕ):ZMod q)‖ ≤
      completionBound q D P := by
  obtain ⟨v,hv,hsv⟩ := unit_inverse_nat hs
  simp_rw [B33RowCoprimeCompletion.rescale_unit D s v _ hsv]
  have hg : q.gcd (D*(v:ℤ)).natAbs=q.gcd D.natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.Coprime.gcd_mul_right_cancel_right D.natAbs hv
  have h := B33BalancedCompletion.interval_gate (c := q) 0 0 (D*v) (A:ℤ) P
  simpa only [zero_mul,ite_true,Nat.cast_add,Int.cast_natCast,hg,completionBound] using h

theorem weighted_inverse_product {s q : ℕ} [NeZero q] (hs : s.Coprime q)
    (D : ℤ) (A P : ℕ) (w : ℕ → ℂ) :
    ‖∑ j ∈ range P,w j*reciprocalPhase q D ((s*(A+j):ℕ):ZMod q)‖ ≤
      completionBound q D P*
        (‖w (P-1)‖+∑ j ∈ range (P-1),‖w (j+1)-w j‖) := by
  apply B33MovingWindow.weighted_prefix
  intro j hj
  apply (inverse_product_prefix hs D A j).trans
  unfold completionBound
  apply mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (by exact_mod_cast hj) (Nat.cast_nonneg q)))
  have hlog := Real.log_natCast_nonneg q
  positivity

end
end B33HighPrimeReciprocal

end

section

namespace B33HighPrimeReciprocalPair

open B33HighPrimeCollisions B33HighPrimePhase
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section

theorem reciprocal_pair {n₁ n₂ r₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr₂ : 0 < r₂)
    (s₁ s₂ r₁ : ℕ) (a h₁ h₂ k₁ k₂ : ℤ)
    (hcolor : (s₁*s₂).Coprime (n₁*n₂)) :
    let _ : NeZero (n₁*r₂) := ⟨(Nat.mul_pos hn₁ hr₂).ne'⟩
    let _ : NeZero (n₂*r₂) := ⟨(Nat.mul_pos hn₂ hr₂).ne'⟩
    let _ : NeZero (n₁*n₂*r₂) := ⟨(Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr₂).ne'⟩
    reciprocalPhase (n₁*r₂) (a*h₁*k₁) ((s₁*r₁:ℕ):ZMod (n₁*r₂))*
      star (reciprocalPhase (n₂*r₂) (a*h₂*k₂) ((s₂*r₁:ℕ):ZMod (n₂*r₂)))=
    reciprocalPhase (n₁*n₂*r₂) (a*phase k₁ k₂ n₁ s₁ n₂ s₂ (h₁,h₂))
      ((s₁*s₂*r₁:ℕ):ZMod (n₁*n₂*r₂)) := by
  letI : NeZero (n₁*r₂) := ⟨(Nat.mul_pos hn₁ hr₂).ne'⟩
  letI : NeZero (n₂*r₂) := ⟨(Nat.mul_pos hn₂ hr₂).ne'⟩
  letI : NeZero (n₁*n₂*r₂) := ⟨(Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr₂).ne'⟩
  dsimp only
  have hmask :
      (IsUnit ((s₁*r₁:ℕ):ZMod (n₁*r₂)) ∧ IsUnit ((s₂*r₁:ℕ):ZMod (n₂*r₂))) ↔
        IsUnit ((s₁*s₂*r₁:ℕ):ZMod (n₁*n₂*r₂)) := by
    simp only [ZMod.isUnit_iff_coprime]
    exact common_coprime_iff s₁ s₂ r₁ n₁ n₂ r₂ hcolor
  by_cases hunit : IsUnit ((s₁*s₂*r₁:ℕ):ZMod (n₁*n₂*r₂))
  · obtain ⟨hu₁,hu₂⟩ := hmask.mpr hunit
    simp only [reciprocalPhase,if_pos hunit,if_pos hu₁,if_pos hu₂]
    exact inverse_pair hn₁ hn₂ hr₂ s₁ s₂ r₁ a h₁ h₂ k₁ k₂ hunit
  · have hn : ¬(IsUnit ((s₁*r₁:ℕ):ZMod (n₁*r₂)) ∧
        IsUnit ((s₂*r₁:ℕ):ZMod (n₂*r₂))) := fun hh => hunit (hmask.mp hh)
    rcases not_and_or.mp hn with hu₁ | hu₂
    · simp only [reciprocalPhase,if_neg hu₁,if_neg hunit,zero_mul]
    · simp only [reciprocalPhase,if_neg hu₂,if_neg hunit,star_zero,mul_zero]

theorem weighted_pair {n₁ n₂ r₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr₂ : 0 < r₂)
    (s₁ s₂ r₁ : ℕ) (a h₁ h₂ k₁ k₂ : ℤ) (w₁ w₂ : ℂ)
    (hcolor : (s₁*s₂).Coprime (n₁*n₂)) :
    let _ : NeZero (n₁*r₂) := ⟨(Nat.mul_pos hn₁ hr₂).ne'⟩
    let _ : NeZero (n₂*r₂) := ⟨(Nat.mul_pos hn₂ hr₂).ne'⟩
    let _ : NeZero (n₁*n₂*r₂) := ⟨(Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr₂).ne'⟩
    (w₁*reciprocalPhase (n₁*r₂) (a*h₁*k₁) ((s₁*r₁:ℕ):ZMod (n₁*r₂)))*
      star (w₂*reciprocalPhase (n₂*r₂) (a*h₂*k₂) ((s₂*r₁:ℕ):ZMod (n₂*r₂)))=
      (w₁*star w₂)*reciprocalPhase (n₁*n₂*r₂) (a*phase k₁ k₂ n₁ s₁ n₂ s₂ (h₁,h₂))
        ((s₁*s₂*r₁:ℕ):ZMod (n₁*n₂*r₂)) := by
  letI : NeZero (n₁*r₂) := ⟨(Nat.mul_pos hn₁ hr₂).ne'⟩
  letI : NeZero (n₂*r₂) := ⟨(Nat.mul_pos hn₂ hr₂).ne'⟩
  letI : NeZero (n₁*n₂*r₂) := ⟨(Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr₂).ne'⟩
  dsimp only
  rw [star_mul]
  calc
    _ = (w₁*star w₂)*(reciprocalPhase (n₁*r₂) (a*h₁*k₁) ((s₁*r₁:ℕ):ZMod (n₁*r₂))*
      star (reciprocalPhase (n₂*r₂) (a*h₂*k₂) ((s₂*r₁:ℕ):ZMod (n₂*r₂)))) := by ring
    _ = _ := by rw [reciprocal_pair hn₁ hn₂ hr₂ s₁ s₂ r₁ a h₁ h₂ k₁ k₂ hcolor]

end
end B33HighPrimeReciprocalPair

end

section

namespace B33InverseFourierWeight

noncomputable section

def phase (d x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * d / x : ℝ) : ℂ) * Complex.I)

def rweight (Φ : ℝ → ℂ) (c d x : ℝ) : ℂ := Φ (c / x) * phase d x

def rweightDeriv (Φ Φ' : ℝ → ℂ) (c d x : ℝ) : ℂ :=
  ((-c / x ^ 2 : ℝ) • Φ' (c / x)) * phase d x +
    Φ (c / x) * (phase d x * (((-(2 * Real.pi * d) / x ^ 2 : ℝ) : ℂ) * Complex.I))

theorem hasDerivAt_const_div (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y) (-c / x ^ 2) x := by
  simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
    ((hasDerivAt_inv hx).const_mul c)

theorem phase_norm (d x : ℝ) : ‖phase d x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem hasDerivAt_phase (d x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (phase d)
      (phase d x * (((-(2 * Real.pi * d) / x ^ 2 : ℝ) : ℂ) * Complex.I)) x := by
  exact (((hasDerivAt_const_div (2 * Real.pi * d) x hx).ofReal_comp).mul_const Complex.I).cexp

theorem hasDerivAt_rweight (Φ Φ' : ℝ → ℂ) (c d x : ℝ) (hx : x ≠ 0)
    (hΦ : HasDerivAt Φ (Φ' (c / x)) (c / x)) :
    HasDerivAt (rweight Φ c d) (rweightDeriv Φ Φ' c d x) x := by
  exact (hΦ.scomp x (hasDerivAt_const_div c x hx)).mul (hasDerivAt_phase d x hx)

theorem rweight_norm_le (Φ : ℝ → ℂ) (c d x B0 : ℝ)
    (hΦ : ‖Φ (c / x)‖ ≤ B0) : ‖rweight Φ c d x‖ ≤ B0 := by
  simpa only [rweight, norm_mul, phase_norm, mul_one] using hΦ

theorem rweightDeriv_norm_le (Φ Φ' : ℝ → ℂ) (c d x R B0 B1 : ℝ)
    (hR : 0 < R) (hx : R ≤ x) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hΦ : ‖Φ (c / x)‖ ≤ B0) (hΦ' : ‖Φ' (c / x)‖ ≤ B1) :
    ‖rweightDeriv Φ Φ' c d x‖ ≤
      (B1 * |c| + 2 * Real.pi * B0 * |d|) / R ^ 2 := by
  have hx0 : 0 < x := hR.trans_le hx
  have hscale : |-c / x ^ 2| = |c| / x ^ 2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg x)]
  have hphase : ‖((-(2 * Real.pi * d) / x ^ 2 : ℝ) : ℂ) * Complex.I‖ =
      2 * Real.pi * |d| / x ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      abs_of_nonneg (sq_nonneg x)]
  have hfirst : ‖((-c / x ^ 2 : ℝ) • Φ' (c / x)) * phase d x‖ ≤
      (|c| / x ^ 2) * B1 := by
    rw [norm_mul, norm_smul, Real.norm_eq_abs, phase_norm, mul_one, hscale]
    exact mul_le_mul_of_nonneg_left hΦ' (by positivity)
  have hsecond : ‖Φ (c / x) *
      (phase d x * (((-(2 * Real.pi * d) / x ^ 2 : ℝ) : ℂ) * Complex.I))‖ ≤
      B0 * (2 * Real.pi * |d| / x ^ 2) := by
    rw [norm_mul, norm_mul, phase_norm, one_mul, hphase]
    exact mul_le_mul_of_nonneg_right hΦ (by positivity)
  calc
    _ ≤ (|c| / x ^ 2) * B1 + B0 * (2 * Real.pi * |d| / x ^ 2) :=
      (norm_add_le _ _).trans (add_le_add hfirst hsecond)
    _ = (B1 * |c| + 2 * Real.pi * B0 * |d|) / x ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hR)
      (pow_le_pow_left₀ hR.le hx 2)

end
end B33InverseFourierWeight

end

section

namespace B33HighPrimeSmooth

open Finset B33HighPrimeReciprocal B33InverseFourierWeight
open scoped SchwartzMap
noncomputable section

def bound0 (Φ : 𝓢(ℝ, ℂ)) : ℝ := SchwartzMap.seminorm ℝ 0 0 Φ

def bound1 (Φ : 𝓢(ℝ, ℂ)) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℂ Φ)

def smoothCost (Φ : 𝓢(ℝ, ℂ)) (c d R : ℝ) (P : ℕ) : ℝ :=
  bound0 Φ+(P:ℝ)*(bound1 Φ*|c|+2*Real.pi*bound0 Φ*|d|)/R^2

theorem schwartz_variation (Φ : 𝓢(ℝ, ℂ)) (c d R : ℝ) (hR : 0 < R)
    (A : ℤ) (P : ℕ) (hA : R ≤ (A:ℝ)) :
    ‖rweight Φ c d ((A:ℝ)+((P-1:ℕ):ℝ))‖+
      (∑ j ∈ range (P-1),‖rweight Φ c d ((A:ℝ)+((j+1:ℕ):ℝ))-
        rweight Φ c d ((A:ℝ)+(j:ℝ))‖) ≤ smoothCost Φ c d R P := by
  let V := (bound1 Φ*|c|+2*Real.pi*bound0 Φ*|d|)/R
  have hB0 : 0 ≤ bound0 Φ := apply_nonneg _ _
  have hB1 : 0 ≤ bound1 Φ := apply_nonneg _ _
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hb0 (x : ℝ) : ‖Φ x‖ ≤ bound0 Φ := SchwartzMap.norm_le_seminorm ℝ Φ x
  have hb1 (x : ℝ) : ‖deriv Φ x‖ ≤ bound1 Φ :=
    SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℂ Φ) x
  have hh := B33C1Variation.endpoint_variation (rweight Φ c d)
    (rweightDeriv Φ (deriv Φ) c d) A P hR hV
    (fun x hx => hasDerivAt_rweight Φ (deriv Φ) c d x
      (ne_of_gt (hR.trans_le (hA.trans hx.1))) (Φ.hasDerivAt _))
    (fun x hx => (rweightDeriv_norm_le Φ (deriv Φ) c d x R
      (bound0 Φ) (bound1 Φ) hR (hA.trans hx.1) hB0 hB1 (hb0 _) (hb1 _)).trans_eq
        (by dsimp only [V]; ring))
    (rweight_norm_le Φ c d _ (bound0 Φ) (hb0 _))
  exact hh.trans_eq (by dsimp only [V,smoothCost]; field_simp [hR.ne'])

theorem schwartz_inverse_product {s q : ℕ} [NeZero q] (hs : s.Coprime q)
    (D : ℤ) (A P : ℕ) (Φ : 𝓢(ℝ, ℂ)) (c d R : ℝ)
    (hR : 0 < R) (hA : R ≤ (A:ℝ)) :
    ‖∑ j ∈ range P,rweight Φ c d ((A:ℝ)+(j:ℝ))*
      B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.reciprocalPhase
        q D ((s*(A+j):ℕ):ZMod q)‖ ≤
      completionBound q D P*smoothCost Φ c d R P := by
  apply (weighted_inverse_product hs D A P (fun j => rweight Φ c d ((A:ℝ)+(j:ℝ)))).trans
  apply mul_le_mul_of_nonneg_left
    (schwartz_variation Φ c d R hR (A:ℤ) P hA)
  unfold completionBound
  have hlog := Real.log_natCast_nonneg q
  positivity

end
end B33HighPrimeSmooth

end

section

namespace B33HighPrimeGcd

open Finset B33HighPrimeCollisions
open scoped Classical
noncomputable section

theorem prime_linear_dvd_iff {p : ℕ} {A B h j : ℤ} (hp : p.Prime)
    (hA : ¬ (p:ℤ) ∣ A) (hB : (p:ℤ) ∣ B) :
    (p:ℤ) ∣ h*A-j*B ↔ (p:ℤ) ∣ h := by
  have hpz : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hj : (p:ℤ) ∣ j*B := dvd_mul_of_dvd_right hB j
  constructor
  · intro hd
    have hh : (p:ℤ) ∣ h*A := by simpa only [sub_add_cancel] using dvd_add hd hj
    exact (hpz.dvd_mul.mp hh).resolve_right hA
  · intro hd
    exact dvd_sub (dvd_mul_of_dvd_left hd A) hj

theorem prime_not_dvd_coefficient {p u v : ℕ} {k : ℤ}
    (hp : p.Prime) (hu : u.Prime) (hv : v.Prime)
    (hpu : p ≠ u) (hpv : p ≠ v) (hk : k ≠ 0) (hkp : k.natAbs < p) :
    ¬ (p:ℤ) ∣ k*u*v := by
  have hpz : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  intro hd
  rcases hpz.dvd_mul.mp hd with hd|hd
  · rcases hpz.dvd_mul.mp hd with hd|hd
    · exact prime_not_dvd_small hk hkp hd
    · exact prime_not_dvd_other hp hu hpu hd
  · exact prime_not_dvd_other hp hv hpv hd

theorem phase_left_prime {n₁ r₁ n₂ r₂ : ℕ} {k₁ k₂ : ℤ}
    (hn₁ : n₁.Prime) (hn₂ : n₂.Prime) (hr₂ : r₂.Prime)
    (hn : n₁ ≠ n₂) (hc : n₁ ≠ r₂) (hk : k₁ ≠ 0)
    (hkn : k₁.natAbs < n₁) (h : ℤ × ℤ) :
    (n₁:ℤ) ∣ phase k₁ k₂ n₁ r₁ n₂ r₂ h ↔ (n₁:ℤ) ∣ h.1 := by
  have hb : (n₁:ℤ) ∣ k₂*n₁*r₁ := ⟨k₂*r₁,by ring⟩
  have ha := prime_not_dvd_coefficient hn₁ hn₂ hr₂ hn hc hk hkn
  convert prime_linear_dvd_iff (h := h.1) (j := h.2) hn₁ ha hb using 1 <;>
    simp only [phase,mul_assoc]

theorem phase_right_prime {n₁ r₁ n₂ r₂ : ℕ} {k₁ k₂ : ℤ}
    (hn₂ : n₂.Prime) (hn₁ : n₁.Prime) (hr₁ : r₁.Prime)
    (hn : n₂ ≠ n₁) (hc : n₂ ≠ r₁) (hk : k₂ ≠ 0)
    (hkn : k₂.natAbs < n₂) (h : ℤ × ℤ) :
    (n₂:ℤ) ∣ phase k₁ k₂ n₁ r₁ n₂ r₂ h ↔ (n₂:ℤ) ∣ h.2 := by
  have hb : (n₂:ℤ) ∣ k₁*n₂*r₂ := ⟨k₁*r₂,by ring⟩
  have ha := prime_not_dvd_coefficient hn₂ hn₁ hr₁ hn hc hk hkn
  have he : -(phase k₁ k₂ n₁ r₁ n₂ r₂ h)=
      h.2*(k₂*n₁*r₁)-h.1*(k₁*n₂*r₂) := by simp only [phase]; ring
  rw [←Int.dvd_neg,he]
  exact prime_linear_dvd_iff hn₂ ha hb

theorem prime_gcd_congr {p : ℕ} {a b : ℤ} (hp : p.Prime)
    (hd : (p:ℤ) ∣ a ↔ (p:ℤ) ∣ b) : a.natAbs.gcd p=b.natAbs.gcd p := by
  have hc : p ∣ a.natAbs ↔ p ∣ b.natAbs := by
    have cast_dvd (z : ℤ) : p ∣ z.natAbs ↔ (p:ℤ) ∣ z := by
      constructor
      · intro hz
        exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hz)
      · intro hz
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hz
    exact (cast_dvd a).trans (hd.trans (cast_dvd b).symm)
  by_cases ha : p ∣ a.natAbs
  · rw [Nat.gcd_eq_right ha,Nat.gcd_eq_right (hc.mp ha)]
  · have hb : ¬ p ∣ b.natAbs := fun h => ha (hc.mpr h)
    rw [(hp.coprime_iff_not_dvd.mpr ha).symm.gcd_eq_one,
      (hp.coprime_iff_not_dvd.mpr hb).symm.gcd_eq_one]

theorem phase_gcd {n₁ r₁ n₂ r₂ : ℕ} {k₁ k₂ : ℤ}
    (hn₁ : n₁.Prime) (hr₁ : r₁.Prime) (hn₂ : n₂.Prime) (hr₂ : r₂.Prime)
    (hn : n₁ ≠ n₂) (hc₁ : n₁ ≠ r₂) (hc₂ : n₂ ≠ r₁)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hkn₁ : k₁.natAbs < n₁) (hkn₂ : k₂.natAbs < n₂) (h : ℤ × ℤ) :
    (phase k₁ k₂ n₁ r₁ n₂ r₂ h).natAbs.gcd (n₁*n₂)=
      h.1.natAbs.gcd n₁*h.2.natAbs.gcd n₂ := by
  have hcop : n₁.Coprime n₂ := hn₁.coprime_iff_not_dvd.mpr
    (fun hd => hn ((Nat.dvd_prime hn₂).mp hd |>.resolve_left hn₁.ne_one))
  rw [Nat.Coprime.gcd_mul _ hcop]
  rw [prime_gcd_congr hn₁ (phase_left_prime hn₁ hn₂ hr₂ hn hc₁ hk₁ hkn₁ h),
    prime_gcd_congr hn₂ (phase_right_prime hn₂ hn₁ hr₁ hn.symm hc₂ hk₂ hkn₂ h)]

theorem residue_phase_gcd {a n₁ r₁ n₂ r₂ : ℕ} {k₁ k₂ : ℤ}
    (hn₁ : n₁.Prime) (hr₁ : r₁.Prime) (hn₂ : n₂.Prime) (hr₂ : r₂.Prime)
    (hn : n₁ ≠ n₂) (hc₁ : n₁ ≠ r₂) (hc₂ : n₂ ≠ r₁)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hkn₁ : k₁.natAbs < n₁) (hkn₂ : k₂.natAbs < n₂)
    (ha : a.Coprime (n₁*n₂)) (h : ℤ × ℤ) :
    ((a:ℤ)*phase k₁ k₂ n₁ r₁ n₂ r₂ h).natAbs.gcd (n₁*n₂)=
      h.1.natAbs.gcd n₁*h.2.natAbs.gcd n₂ := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.Coprime.gcd_mul_left_cancel _ ha]
  exact phase_gcd hn₁ hr₁ hn₂ hr₂ hn hc₁ hc₂ hk₁ hk₂ hkn₁ hkn₂ h

theorem sqrt_gcd_mass (H n : ℕ) (hn : 0 < n) :
    ∑ h ∈ Icc 1 H,Real.sqrt (h.gcd n:ℝ) ≤ (H:ℝ)*n.divisors.card := by
  calc
    _ ≤ ∑ h ∈ Icc 1 H,(h.gcd n:ℝ) := by
      apply sum_le_sum
      intro h hh
      have h₁ : (1:ℝ) ≤ h.gcd n := by exact_mod_cast Nat.gcd_pos_of_pos_right h hn
      apply (Real.sqrt_le_left (zero_le_one.trans h₁)).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (zero_le_one.trans h₁)]
    _ ≤ _ := by exact_mod_cast B33GcdFrequency.gcd_sum_le H n hn

theorem prime_sqrt_gcd_mass (H : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ h ∈ Icc 1 H,Real.sqrt (h.gcd p:ℝ) ≤ 2*(H:ℝ) := by
  have hc : p.divisors.card=2 := by rw [hp.divisors,Finset.card_pair hp.ne_one.symm]
  simpa only [hc,Nat.cast_ofNat,mul_comm] using sqrt_gcd_mass H p hp.pos

theorem phase_frequency_mass {a n₁ r₁ n₂ r₂ : ℕ} {k₁ k₂ : ℤ}
    (hn₁ : n₁.Prime) (hr₁ : r₁.Prime) (hn₂ : n₂.Prime) (hr₂ : r₂.Prime)
    (hn : n₁ ≠ n₂) (hc₁ : n₁ ≠ r₂) (hc₂ : n₂ ≠ r₁)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hkn₁ : k₁.natAbs < n₁) (hkn₂ : k₂.natAbs < n₂)
    (ha : a.Coprime (n₁*n₂)) (H : ℕ) (s₁ s₂ : ℤ)
    (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) :
    (∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
      Real.sqrt (((a:ℤ)*phase k₁ k₂ n₁ r₁ n₂ r₂ (s₁*u,s₂*v)).natAbs.gcd (n₁*n₂):ℝ)) ≤
      4*(H:ℝ)^2 := by
  have he (u v : ℕ) :
      Real.sqrt (((a:ℤ)*phase k₁ k₂ n₁ r₁ n₂ r₂ (s₁*u,s₂*v)).natAbs.gcd (n₁*n₂):ℝ)=
      Real.sqrt (u.gcd n₁:ℝ)*Real.sqrt (v.gcd n₂:ℝ) := by
    rw [residue_phase_gcd hn₁ hr₁ hn₂ hr₂ hn hc₁ hc₂ hk₁ hk₂ hkn₁ hkn₂ ha]
    simp only [Int.natAbs_mul,hs₁,hs₂,Int.natAbs_natCast,one_mul,Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
  simp_rw [he]
  rw [←sum_mul_sum]
  exact (mul_le_mul (prime_sqrt_gcd_mass H hn₁) (prime_sqrt_gcd_mass H hn₂)
    (sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (by positivity)).trans_eq (by ring)

end
end B33HighPrimeGcd

end

section

namespace B33HighPrimeModulusAverage

open Finset B33HighPrimeReciprocal B33HighPrimeGcd
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section

def inverseRow (t s r : ℕ) (D : ℤ) (A P : ℕ) (w : ℕ → ℂ) : ℂ :=
  if hq : t*r=0 then 0 else
    let _ : NeZero (t*r) := ⟨hq⟩
    ∑ j ∈ range P,w j*reciprocalPhase (t*r) D ((s*(A+j):ℕ):ZMod (t*r))

def variation (w : ℕ → ℂ) (P : ℕ) : ℝ :=
  ‖w (P-1)‖+∑ j ∈ range (P-1),‖w (j+1)-w j‖

theorem gcd_product_le {t r K : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (t*r).gcd K ≤ t.gcd K*r.gcd K := by
  have hd : K.gcd (t*r) ∣ K.gcd t*K.gcd r := gcd_mul_dvd_mul_gcd K t r
  simp only [Nat.gcd_comm K] at hd
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ht) (Nat.gcd_pos_of_pos_left _ hr)) hd

theorem completion_bound_factor {t r R P : ℕ} {D : ℤ} {F : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R) (hP : P ≤ t*r)
    (hF : (3+2*Real.log (t*r:ℕ))*((t*r).divisors.card:ℝ) ≤ F) :
    completionBound (t*r) D P ≤
      2*F*Real.sqrt t*Real.sqrt R*Real.sqrt (t.gcd D.natAbs)*Real.sqrt (r.gcd D.natAbs) := by
  have hq : (0:ℝ) < ((t*r:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ht hr
  have hpR : (P:ℝ) ≤ ((t*r:ℕ):ℝ) := by exact_mod_cast hP
  have hp : (P:ℝ)/(t*r:ℕ) ≤ 1 := (div_le_one hq).mpr hpR
  have hF₀ : 0 ≤ (3+2*Real.log (t*r:ℕ))*((t*r).divisors.card:ℝ) := by
    have hl := Real.log_natCast_nonneg (t*r)
    positivity
  have hFpos : 0 ≤ F := hF₀.trans hF
  unfold completionBound
  calc
    _ ≤ 2*F*Real.sqrt (t.gcd D.natAbs*r.gcd D.natAbs:ℕ)*Real.sqrt (t*R:ℕ) := by
      have hg := gcd_product_le (K := D.natAbs) ht hr
      have hs : (t*r:ℕ) ≤ t*R := Nat.mul_le_mul_left t hrR
      have hgR : ((t*r).gcd D.natAbs:ℝ) ≤ (t.gcd D.natAbs*r.gcd D.natAbs:ℕ) := by exact_mod_cast hg
      have hsR : (t*r:ℕ) ≤ (t*R:ℕ) := hs
      calc
        _ = (1+(P:ℝ)/(t*r:ℕ))*
            ((3+2*Real.log (t*r:ℕ))*((t*r).divisors.card:ℝ))*
            Real.sqrt ((t*r).gcd D.natAbs)*Real.sqrt (t*r:ℕ) := by ring
        _ ≤ _ := by
          have hfirst : (1+(P:ℝ)/(t*r:ℕ))*
              ((3+2*Real.log (t*r:ℕ))*((t*r).divisors.card:ℝ)) ≤ 2*F :=
            mul_le_mul (by linarith only [hp]) hF hF₀ (by norm_num)
          exact mul_le_mul
            (mul_le_mul hfirst (Real.sqrt_le_sqrt hgR) (Real.sqrt_nonneg _) (by positivity))
            (Real.sqrt_le_sqrt (by exact_mod_cast hsR)) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [Nat.cast_mul,Nat.cast_mul,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]; ring

theorem inverse_modulus_average {t s R A P : ℕ} (ht : 0 < t)
    {D : ℤ} (hD : D ≠ 0) (V : Finset ℕ) (hV : V ⊆ Icc 1 R)
    (w : ℕ → ℕ → ℂ) {F W : ℝ} (hF : 0 ≤ F) (hW : 0 ≤ W)
    (hunit : ∀ r ∈ V,s.Coprime (t*r))
    (hP : ∀ r ∈ V,P ≤ t*r)
    (hcap : ∀ r ∈ V,(3+2*Real.log (t*r:ℕ))*((t*r).divisors.card:ℝ) ≤ F)
    (hvar : ∀ r ∈ V,variation (w r) P ≤ W) :
    ‖∑ r ∈ V,inverseRow t s r D A P (w r)‖ ≤
      2*F*W*Real.sqrt t*Real.sqrt R*Real.sqrt (t.gcd D.natAbs)*
        (R:ℝ)*D.natAbs.divisors.card := by
  let C := 2*F*W*Real.sqrt t*Real.sqrt R*Real.sqrt (t.gcd D.natAbs)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hrow (r : ℕ) (hr : r ∈ V) :
      ‖inverseRow t s r D A P (w r)‖ ≤ C*Real.sqrt (r.gcd D.natAbs) := by
    obtain ⟨hr₀,hrR⟩ := mem_Icc.mp (hV hr)
    have hq : t*r ≠ 0 := (Nat.mul_pos ht hr₀).ne'
    let _ : NeZero (t*r) := ⟨hq⟩
    rw [inverseRow,dif_neg hq]
    apply (weighted_inverse_product (hunit r hr) D A P (w r)).trans
    change completionBound (t*r) D P*variation (w r) P ≤ _
    have hb := completion_bound_factor (D := D) ht hr₀ hrR (hP r hr) (hcap r hr)
    exact (mul_le_mul hb (hvar r hr) (by unfold variation; positivity) (by positivity)).trans_eq (by
      dsimp only [C]
      ring)
  calc
    _ ≤ ∑ r ∈ V,‖inverseRow t s r D A P (w r)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ V,C*Real.sqrt (r.gcd D.natAbs) := sum_le_sum hrow
    _ = C*∑ r ∈ V,Real.sqrt (r.gcd D.natAbs) := (mul_sum _ _ _).symm
    _ ≤ C*∑ r ∈ Icc 1 R,Real.sqrt (r.gcd D.natAbs) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hV (by intros; positivity)) hC
    _ ≤ C*((R:ℝ)*D.natAbs.divisors.card) :=
      mul_le_mul_of_nonneg_left (sqrt_gcd_mass R D.natAbs (Int.natAbs_pos.mpr hD)) hC
    _ = _ := by dsimp only [C]; ring

end
end B33HighPrimeModulusAverage

end

section

namespace B33HighPrimeProductWeights

open Finset B33HighPrimeModulusAverage
noncomputable section

theorem variation_const_mul (c : ℂ) (w : ℕ → ℂ) (P : ℕ) :
    variation (fun j => c*w j) P=‖c‖*variation w P := by
  unfold variation
  simp only [←mul_sub,norm_mul,mul_add,mul_sum]

theorem variation_conj (w : ℕ → ℂ) (P : ℕ) :
    variation (fun j => star (w j)) P=variation w P := by
  unfold variation
  simp only [←star_sub,norm_star]

theorem variation_mul (f g : ℕ → ℂ) (P : ℕ) {F G : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ j ≤ P,‖f j‖ ≤ F) (hg : ∀ j ≤ P,‖g j‖ ≤ G) :
    variation (fun j => f j*g j) P ≤ F*variation g P+G*variation f P := by
  have he : ‖f (P-1)*g (P-1)‖ ≤ F*‖g (P-1)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf _ (Nat.sub_le _ _)) (norm_nonneg _)
  have hstep (j : ℕ) (hj : j ∈ range (P-1)) :
      ‖f (j+1)*g (j+1)-f j*g j‖ ≤
        F*‖g (j+1)-g j‖+G*‖f (j+1)-f j‖ := by
    have hjP : j+1 ≤ P := by have := mem_range.mp hj; omega
    have hEq : f (j+1)*g (j+1)-f j*g j=
        f (j+1)*(g (j+1)-g j)+(f (j+1)-f j)*g j := by ring
    rw [hEq]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hf _ hjP) (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left (hg _ (by omega)) (norm_nonneg _)).trans_eq (by ring))
  unfold variation
  calc
    _ ≤ F*‖g (P-1)‖+
        ∑ j ∈ range (P-1),(F*‖g (j+1)-g j‖+G*‖f (j+1)-f j‖) := add_le_add he (sum_le_sum hstep)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      have hh : 0 ≤ G*‖f (P-1)‖ := mul_nonneg hG (norm_nonneg _)
      nlinarith only [hh]

theorem variation_mul_conj (f g : ℕ → ℂ) (P : ℕ) {F G : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ j ≤ P,‖f j‖ ≤ F) (hg : ∀ j ≤ P,‖g j‖ ≤ G) :
    variation (fun j => f j*star (g j)) P ≤ F*variation g P+G*variation f P := by
  simpa only [variation_conj] using variation_mul f (fun j => star (g j)) P hF hG hf
    (fun j hj => by simpa only [norm_star] using hg j hj)

end
end B33HighPrimeProductWeights

end

section

namespace B33HighPrimePrimeFibers

open Finset ArithmeticFunction B33RHKernelMain B33UnbalancedCharacters
open scoped Classical
noncomputable section

def maskedPrimes (a c lo hi : ℕ) : Finset ℕ := B33PrimeWindowGRH.primeWindow (a*c) lo hi

def weight (N p : ℕ) : ℂ := (vonMangoldt p:ℂ)/(L N:ℂ)

def units (δ : ℕ) [NeZero δ] : Finset (ZMod δ) := univ.filter IsUnit

def fiber {δ : ℕ} (N a c lo hi : ℕ) : ZMod δ → ℂ :=
  B33CharacterFibers.push (maskedPrimes a c lo hi) (fun p : ℕ => (p:ZMod δ)) (weight N)

theorem prime_unit {δ a c lo hi p : ℕ} [NeZero δ] (hd : δ ∣ c)
    (hp : p ∈ maskedPrimes a c lo hi) : IsUnit (p:ZMod δ) := by
  have hpc : p.Coprime (a*c) := (mem_filter.mp hp).2.2
  apply (ZMod.isUnit_iff_coprime p δ).mpr
  exact (hpc.coprime_dvd_right (show c ∣ a*c from ⟨a,by ring⟩)).coprime_dvd_right hd

theorem unit_wave {δ : ℕ} [NeZero δ] (N a c lo hi : ℕ) (hd : δ ∣ c)
    (χ : DirichletCharacter ℂ δ) :
    wave (units δ) (fiber N a c lo hi) χ=
      ∑ p ∈ maskedPrimes a c lo hi,weight N p*χ (p:ZMod δ) := by
  let S := maskedPrimes a c lo hi
  let f := fun p : ℕ => (p:ZMod δ)
  let A := S.image f
  have hA : A ⊆ units δ := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,prime_unit hd hp⟩
  have he : wave (units δ) (fiber N a c lo hi) χ=wave A (fiber N a c lo hi) χ := by
    unfold wave
    symm
    apply sum_subset hA
    intro x hx hnot
    have hzero : S.filter (fun p => f p=x)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp he
      exact hnot (mem_image.mpr ⟨p,hp,he⟩)
    change B33CharacterFibers.push S f (weight N) x*χ x=0
    simp only [B33CharacterFibers.push,hzero,sum_empty,zero_mul]
  exact he.trans (B33CharacterFibers.wave_push S f (weight N) χ)

theorem log_product {N a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (haN : a ≤ N) (hcN : c ≤ N) :
    L (a*c) ≤ 2*L N := by
  have ha₀ : (0:ℝ) < a := by exact_mod_cast zero_lt_one.trans_le ha
  have hc₀ : (0:ℝ) < c := by exact_mod_cast zero_lt_one.trans_le hc
  have hal : Real.log (a:ℝ) ≤ Real.log (N:ℝ) := Real.log_le_log ha₀ (by exact_mod_cast haN)
  have hcl : Real.log (c:ℝ) ≤ Real.log (N:ℝ) := Real.log_le_log hc₀ (by exact_mod_cast hcN)
  unfold L
  rw [Nat.cast_mul,Real.log_mul ha₀.ne' hc₀.ne']
  linarith

theorem nonprincipal_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c → a ≤ N → c ≤ N → 16 ≤ lo → δ ≤ lo →
      lo ≤ hi → hi ≤ a+1 → ∀ χ : DirichletCharacter ℂ δ,χ ≠ 1 →
      ‖∑ p ∈ maskedPrimes a c lo hi,weight N p*χ (p:ZMod δ)‖ ≤
        K*L N*Real.sqrt hi := by
  obtain ⟨K,hK,hb⟩ := B33PrimeWindowGRH.window_bound hGRH
  refine ⟨4*K,by positivity,?_⟩
  intro N a c lo hi δ inst ha hc haN hcN hlo hd hlohi hhi χ hχ
  have hprod : 1 ≤ a*c := Nat.mul_pos (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hc)
  have hac : a ≤ a*c := by simpa only [mul_one] using Nat.mul_le_mul_left a hc
  have hhi' : hi ≤ a*c+1 := hhi.trans (Nat.add_le_add_right hac 1)
  have hh := hb (a*c) lo hi δ hprod hlo hd hlohi hhi' χ hχ
  have hL : 0 < L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  have hLprod : 0 ≤ L (a*c) := by unfold L; linarith [Real.log_natCast_nonneg (a*c)]
  have he : (∑ p ∈ maskedPrimes a c lo hi,weight N p*χ (p:ZMod δ))=
      (∑ p ∈ maskedPrimes a c lo hi,(vonMangoldt p:ℂ)*χ (p:ZMod δ))/(L N:ℂ) := by
    rw [sum_div]
    apply sum_congr rfl
    intro p hp
    unfold weight
    ring
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ K*(L (a*c))^2*Real.sqrt hi := hh
    _ ≤ K*(2*L N)^2*Real.sqrt hi := by
      gcongr
      exact log_product ha hc haN hcN
    _ = _ := by ring

theorem masked_fiber_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c → a ≤ N → c ≤ N → 16 ≤ lo → δ ≤ lo →
      lo ≤ hi → hi ≤ a+1 → δ ∣ c →
      ∀ χ : DirichletCharacter ℂ δ,χ ≠ 1 →
      ‖wave (units δ) (fiber N a c lo hi) χ‖ ≤ K*L N*Real.sqrt hi := by
  obtain ⟨K,hK,hb⟩ := nonprincipal_bound hGRH
  refine ⟨K,hK,?_⟩
  intro N a c lo hi δ inst ha hc haN hcN hlo hd hlohi hhi hdiv χ hχ
  rw [unit_wave N a c lo hi hdiv χ]
  exact hb N a c lo hi δ ha hc haN hcN hlo hd hlohi hhi χ hχ

end
end B33HighPrimePrimeFibers

end

section

namespace B33HighPrimePrimeVariance

open Finset B33HighPrimePrimeFibers B33UnbalancedCharacters B33RHKernelMain
open scoped Classical
noncomputable section

theorem unit_mul_sum {δ : ℕ} [NeZero δ] {A : Type*} [AddCommMonoid A]
    (u : (ZMod δ)ˣ) (f : ZMod δ → A) :
    (∑ r ∈ B33CenteredParseval.unitsSet δ,f ((u:ZMod δ)*r))=
      ∑ r ∈ B33CenteredParseval.unitsSet δ,f r := by
  apply sum_bij (fun r _ => (u:ZMod δ)*r)
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _,u.isUnit.mul (mem_filter.mp hr).2⟩
  · intro r hr s hs he
    have hh := congrArg (fun z : ZMod δ => (↑(u⁻¹) : ZMod δ)*z) he
    simpa only [←mul_assoc,Units.inv_mul,one_mul] using hh
  · intro r hr
    refine ⟨(↑(u⁻¹) : ZMod δ)*r,
      mem_filter.mpr ⟨mem_univ _,(u⁻¹).isUnit.mul (mem_filter.mp hr).2⟩,?_⟩
    simp only [←mul_assoc,Units.mul_inv,one_mul]
  · intro r hr
    rfl

theorem centered_covariance {δ : ℕ} [NeZero δ] (x y : ZMod δ → ℂ) :
    (∑ r ∈ B33CenteredParseval.unitsSet δ,
      B33CenteredParseval.center x r*star (B33CenteredParseval.center y r))=
    (∑ r ∈ B33CenteredParseval.unitsSet δ,x r*star (y r))-
      (∑ r ∈ B33CenteredParseval.unitsSet δ,x r)*
        star (∑ r ∈ B33CenteredParseval.unitsSet δ,y r)/(δ.totient:ℂ) := by
  have hφ : (δ.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos δ)).ne'
  simp only [B33CenteredParseval.center,star_sub,star_div₀,star_natCast,
    sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,←star_sum,
    sum_const,nsmul_eq_mul,B33CenteredParseval.unitsSet_card_complex]
  field_simp
  ring

theorem fiber_total {δ : ℕ} [NeZero δ] (N a c lo hi : ℕ) (hd : δ ∣ c) :
    ∑ r ∈ units δ,fiber N a c lo hi r=
      ∑ p ∈ maskedPrimes a c lo hi,weight N p := by
  have h := unit_wave N a c lo hi hd (1 : DirichletCharacter ℂ δ)
  have hleft : wave (units δ) (fiber N a c lo hi) 1=
      ∑ r ∈ units δ,fiber N a c lo hi r := by
    unfold wave
    apply sum_congr rfl
    intro r hr
    rw [MulChar.one_apply (mem_filter.mp hr).2,mul_one]
  have hright : (∑ p ∈ maskedPrimes a c lo hi,weight N p*(1 : DirichletCharacter ℂ δ) (p:ZMod δ))=
      ∑ p ∈ maskedPrimes a c lo hi,weight N p := by
    apply sum_congr rfl
    intro p hp
    rw [MulChar.one_apply (prime_unit hd hp),mul_one]
  exact hleft.symm.trans (h.trans hright)

theorem actual_prime_variance (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c → a ≤ N → c ≤ N → 16 ≤ lo → δ ≤ lo →
      lo ≤ hi → hi ≤ a+1 → δ ∣ c →
      (∑ r ∈ units δ,‖B33CenteredParseval.center (fiber N a c lo hi) r‖^2) ≤
        K^2*(L N)^2*(hi:ℝ) := by
  obtain ⟨K,hK,hb⟩ := masked_fiber_bound hGRH
  refine ⟨K,hK,?_⟩
  intro N a c lo hi δ inst ha hc haN hcN hlo hd hlohi hhi hdiv
  have hL : 0 < L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  have hchar (χ : DirichletCharacter ℂ δ) (hχ : χ ≠ 1) :
      ‖wave (B33CenteredParseval.unitsSet δ) (fiber N a c lo hi) χ‖ ≤ K*L N*Real.sqrt hi :=
    hb N a c lo hi δ ha hc haN hcN hlo hd hlohi hhi hdiv χ hχ
  have hh := B33CenteredParseval.centered_energy_le (fiber N a c lo hi)
    (K*L N*Real.sqrt hi) (by positivity) hchar
  apply hh.trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem actual_prime_covariance (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c₁ c₂ lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c₁ → 1 ≤ c₂ → a ≤ N → c₁ ≤ N → c₂ ≤ N →
      16 ≤ lo → δ ≤ lo → lo ≤ hi → hi ≤ a+1 → δ ∣ c₁ → δ ∣ c₂ →
      ‖∑ r ∈ units δ,B33CenteredParseval.center (fiber N a c₁ lo hi) r*
        star (B33CenteredParseval.center (fiber N a c₂ lo hi) r)‖ ≤
          K^2*(L N)^2*(hi:ℝ) := by
  obtain ⟨K,hK,hb⟩ := actual_prime_variance hGRH
  refine ⟨K,hK,?_⟩
  intro N a c₁ c₂ lo hi δ inst ha hc₁ hc₂ haN hc₁N hc₂N hlo hd hlohi hhi hdiv₁ hdiv₂
  let x : ZMod δ → ℂ := B33CenteredParseval.center (fiber N a c₁ lo hi)
  let y : ZMod δ → ℂ := B33CenteredParseval.center (fiber N a c₂ lo hi)
  let E := K^2*(L N)^2*(hi:ℝ)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hx : (∑ r ∈ units δ,‖x r‖^2) ≤ E := hb N a c₁ lo hi δ ha hc₁ haN hc₁N hlo hd hlohi hhi hdiv₁
  have hy : (∑ r ∈ units δ,‖star (y r)‖^2) ≤ E := by
    simpa only [norm_star] using hb N a c₂ lo hi δ ha hc₂ haN hc₂N hlo hd hlohi hhi hdiv₂
  apply (sq_le_sq₀ (norm_nonneg _) hE).mp
  exact (B33FiniteCauchy.norm_sum_mul_sq (units δ) x (fun r => star (y r))).trans
    ((mul_le_mul hx hy (sum_nonneg (fun _ _ => sq_nonneg _)) hE).trans_eq (by ring))

theorem actual_prime_permuted_covariance (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c₁ c₂ lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c₁ → 1 ≤ c₂ → a ≤ N → c₁ ≤ N → c₂ ≤ N →
      16 ≤ lo → δ ≤ lo → lo ≤ hi → hi ≤ a+1 → δ ∣ c₁ → δ ∣ c₂ →
      ∀ u v : (ZMod δ)ˣ,
      ‖∑ r ∈ units δ,
        B33CenteredParseval.center (fiber N a c₁ lo hi) ((u:ZMod δ)*r)*
          star (B33CenteredParseval.center (fiber N a c₂ lo hi) ((v:ZMod δ)*r))‖ ≤
            K^2*(L N)^2*(hi:ℝ) := by
  obtain ⟨K,hK,hb⟩ := actual_prime_variance hGRH
  refine ⟨K,hK,?_⟩
  intro N a c₁ c₂ lo hi δ inst ha hc₁ hc₂ haN hc₁N hc₂N hlo hd hlohi hhi hdiv₁ hdiv₂ u v
  let x := fun r => B33CenteredParseval.center (fiber N a c₁ lo hi) ((u:ZMod δ)*r)
  let y := fun r => B33CenteredParseval.center (fiber N a c₂ lo hi) ((v:ZMod δ)*r)
  let E := K^2*(L N)^2*(hi:ℝ)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hx : (∑ r ∈ units δ,‖x r‖^2) ≤ E := by
    change (∑ r ∈ B33CenteredParseval.unitsSet δ,
      ‖B33CenteredParseval.center (fiber N a c₁ lo hi) ((u:ZMod δ)*r)‖^2) ≤ E
    rw [unit_mul_sum u (fun r => ‖B33CenteredParseval.center (fiber N a c₁ lo hi) r‖^2)]
    exact hb N a c₁ lo hi δ ha hc₁ haN hc₁N hlo hd hlohi hhi hdiv₁
  have hy : (∑ r ∈ units δ,‖star (y r)‖^2) ≤ E := by
    simp only [norm_star]
    dsimp only [y]
    rw [show units δ=B33CenteredParseval.unitsSet δ from rfl,
      unit_mul_sum v (fun r => ‖B33CenteredParseval.center (fiber N a c₂ lo hi) r‖^2)]
    exact hb N a c₂ lo hi δ ha hc₂ haN hc₂N hlo hd hlohi hhi hdiv₂
  apply (sq_le_sq₀ (norm_nonneg _) hE).mp
  exact (B33FiniteCauchy.norm_sum_mul_sq (units δ) x (fun r => star (y r))).trans
    ((mul_le_mul hx hy (sum_nonneg (fun _ _ => sq_nonneg _)) hE).trans_eq (by ring))

end
end B33HighPrimePrimeVariance

end

section

namespace B33HighPrimePrimeIndicators

open Finset ArithmeticFunction B33HighPrimePrimeFibers B33RHKernelMain
open B33UnbalancedCharacters
open scoped Classical
noncomputable section

theorem antitone_variation (w : ℕ → ℝ) (P : ℕ)
    (hpos : ∀ j,0 ≤ w j) (hw : Antitone w) :
    ‖(w (P-1):ℂ)‖+
      (∑ j ∈ range (P-1),‖(w (j+1):ℂ)-(w j:ℂ)‖)=w 0 := by
  have hstep (j : ℕ) : ‖(w (j+1):ℂ)-(w j:ℂ)‖=w j-w (j+1) := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ j)))]
    ring
  simp_rw [hstep]
  rw [sum_range_sub',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos _)]
  ring

theorem antitone_abel (z : ℕ → ℂ) (w : ℕ → ℝ) (P : ℕ) (E : ℝ)
    (hpos : ∀ j,0 ≤ w j) (hw : Antitone w)
    (hz : ∀ j ≤ P,‖∑ k ∈ range j,z k‖ ≤ E) :
    ‖∑ j ∈ range P,(w j:ℂ)*z j‖ ≤ E*w 0 := by
  simpa only [antitone_variation w P hpos hw] using
    B33MovingWindow.weighted_prefix z (fun j => (w j:ℂ)) P E hz

theorem shifted_prefix {δ : ℕ} (N a c lo j : ℕ) (χ : DirichletCharacter ℂ δ) :
    (∑ k ∈ range j,if (lo+k).Prime ∧ (lo+k).Coprime (a*c) then
      weight N (lo+k)*χ (lo+k:ZMod δ) else 0)=
      ∑ p ∈ maskedPrimes a c lo (lo+j),weight N p*χ (p:ZMod δ) := by
  unfold maskedPrimes B33PrimeWindowGRH.primeWindow
  rw [sum_filter,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left,Nat.cast_add]

theorem nonprincipal_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c → a ≤ N → c ≤ N → 16 ≤ lo → δ ≤ lo →
      lo ≤ hi → hi ≤ a+1 → ∀ χ : DirichletCharacter ℂ δ,χ ≠ 1 →
      ‖∑ p ∈ maskedPrimes a c lo hi,χ (p:ZMod δ)‖ ≤
        K*(L N)^2*Real.sqrt hi := by
  obtain ⟨K,hK,hb⟩ := B33HighPrimePrimeFibers.nonprincipal_bound hGRH
  refine ⟨K,hK,?_⟩
  intro N a c lo hi δ inst ha hc haN hcN hlo hd hlohi hhi χ hχ
  have hL : 0 < L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  have hlog : 1 ≤ Real.log (lo:ℝ) := TwistedGRH.log_ge_one_of_16 (by exact_mod_cast hlo)
  have hlj (j : ℕ) : 1 ≤ Real.log ((lo+j:ℕ):ℝ) := by
    apply hlog.trans
    apply Real.log_le_log (by exact_mod_cast (show 0 < lo by omega))
    exact_mod_cast Nat.le_add_right lo j
  let w : ℕ → ℝ := fun j => L N/Real.log ((lo+j:ℕ):ℝ)
  let z : ℕ → ℂ := fun j => if (lo+j).Prime ∧ (lo+j).Coprime (a*c) then
    weight N (lo+j)*χ (lo+j:ZMod δ) else 0
  have hwpos (j : ℕ) : 0 ≤ w j := div_nonneg hL.le (by linarith [hlj j])
  have hw : Antitone w := by
    intro j k hjk
    apply div_le_div_of_nonneg_left hL.le (by linarith [hlj j])
    apply Real.log_le_log (by exact_mod_cast (show 0 < lo+j by omega))
    exact_mod_cast Nat.add_le_add_left hjk lo
  have hz (j : ℕ) (hj : j ≤ hi-lo) :
      ‖∑ k ∈ range j,z k‖ ≤ K*L N*Real.sqrt hi := by
    rw [show (∑ k ∈ range j,z k)=
      ∑ p ∈ maskedPrimes a c lo (lo+j),weight N p*χ (p:ZMod δ) from
        shifted_prefix N a c lo j χ]
    have hjhi : lo+j ≤ hi := by omega
    exact (hb N a c lo (lo+j) δ ha hc haN hcN hlo hd (by omega)
      (hjhi.trans hhi) χ hχ).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hjhi)) (by positivity))
  have hab := antitone_abel z w (hi-lo) (K*L N*Real.sqrt hi) hwpos hw hz
  have he : (∑ j ∈ range (hi-lo),(w j:ℂ)*z j)=
      ∑ p ∈ maskedPrimes a c lo hi,χ (p:ZMod δ) := by
    unfold maskedPrimes B33PrimeWindowGRH.primeWindow
    rw [sum_filter,sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro j hj
    dsimp only [w,z]
    by_cases hp : (lo+j).Prime ∧ (lo+j).Coprime (a*c)
    · rw [if_pos hp,if_pos hp]
      unfold weight
      rw [vonMangoldt_apply_prime hp.1]
      have hpLog : (Real.log ((lo+j:ℕ):ℝ):ℂ) ≠ 0 := by
        exact_mod_cast hp.1.log_pos.ne'
      have hLC : (L N:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast
      have hpLog' : (Real.log ((lo:ℝ)+j):ℂ) ≠ 0 := by
        simpa only [Nat.cast_add] using hpLog
      field_simp [hLC,hpLog']
    · simp only [if_neg hp,mul_zero]
  rw [he] at hab
  apply hab.trans
  calc
    _ ≤ (K*L N*Real.sqrt hi)*L N := mul_le_mul_of_nonneg_left
      (by dsimp only [w]; simpa only [Nat.add_zero] using (div_le_self hL.le hlog)) (by positivity)
    _ = _ := by ring

def fiber {δ : ℕ} (a c lo hi : ℕ) : ZMod δ → ℂ :=
  B33CharacterFibers.push (maskedPrimes a c lo hi) (fun p : ℕ => (p:ZMod δ)) (fun _ => 1)

theorem unit_wave {δ : ℕ} [NeZero δ] (a c lo hi : ℕ) (hd : δ ∣ c)
    (χ : DirichletCharacter ℂ δ) :
    wave (units δ) (fiber a c lo hi) χ=
      ∑ p ∈ maskedPrimes a c lo hi,χ (p:ZMod δ) := by
  let S := maskedPrimes a c lo hi
  let f := fun p : ℕ => (p:ZMod δ)
  let A := S.image f
  have hA : A ⊆ units δ := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,prime_unit hd hp⟩
  have he : wave (units δ) (fiber a c lo hi) χ=wave A (fiber a c lo hi) χ := by
    unfold wave
    symm
    apply sum_subset hA
    intro x hx hnot
    have hzero : S.filter (fun p => f p=x)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp he
      exact hnot (mem_image.mpr ⟨p,hp,he⟩)
    change B33CharacterFibers.push S f (fun _ => 1) x*χ x=0
    simp only [B33CharacterFibers.push,hzero,sum_empty,zero_mul]
  exact he.trans (by simpa only [one_mul,S,f,A,fiber] using
    B33CharacterFibers.wave_push S f (fun _ => 1) χ)

theorem fiber_total {δ : ℕ} [NeZero δ] (a c lo hi : ℕ) (hd : δ ∣ c) :
    (∑ r ∈ units δ,fiber a c lo hi r)=(maskedPrimes a c lo hi).card := by
  have h := unit_wave a c lo hi hd (1 : DirichletCharacter ℂ δ)
  have hleft : wave (units δ) (fiber a c lo hi) 1=
      ∑ r ∈ units δ,fiber a c lo hi r := by
    unfold wave
    apply sum_congr rfl
    intro r hr
    rw [MulChar.one_apply (mem_filter.mp hr).2,mul_one]
  have hright : (∑ p ∈ maskedPrimes a c lo hi,(1 : DirichletCharacter ℂ δ) (p:ZMod δ))=
      (maskedPrimes a c lo hi).card := by
    have he : (∑ p ∈ maskedPrimes a c lo hi,(1 : DirichletCharacter ℂ δ) (p:ZMod δ))=
        ∑ _p ∈ maskedPrimes a c lo hi,(1:ℂ) := by
      apply sum_congr rfl
      intro p hp
      exact MulChar.one_apply (prime_unit hd hp)
    rw [he]
    simp
  exact hleft.symm.trans (h.trans hright)

theorem actual_prime_variance (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c → a ≤ N → c ≤ N → 16 ≤ lo → δ ≤ lo →
      lo ≤ hi → hi ≤ a+1 → δ ∣ c →
      (∑ r ∈ units δ,‖B33CenteredParseval.center (fiber a c lo hi) r‖^2) ≤
        K^2*(L N)^4*(hi:ℝ) := by
  obtain ⟨K,hK,hb⟩ := nonprincipal_bound hGRH
  refine ⟨K,hK,?_⟩
  intro N a c lo hi δ inst ha hc haN hcN hlo hd hlohi hhi hdiv
  have hchar (χ : DirichletCharacter ℂ δ) (hχ : χ ≠ 1) :
      ‖wave (B33CenteredParseval.unitsSet δ) (fiber a c lo hi) χ‖ ≤ K*(L N)^2*Real.sqrt hi := by
    rw [show B33CenteredParseval.unitsSet δ=units δ from rfl,unit_wave a c lo hi hdiv χ]
    exact hb N a c lo hi δ ha hc haN hcN hlo hd hlohi hhi χ hχ
  have hh := B33CenteredParseval.centered_energy_le (fiber a c lo hi)
    (K*(L N)^2*Real.sqrt hi) (by positivity) hchar
  apply hh.trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem center_comp_unit {δ : ℕ} [NeZero δ] (u : (ZMod δ)ˣ)
    (x : ZMod δ → ℂ) (r : ZMod δ) :
    B33CenteredParseval.center (fun s => x ((u:ZMod δ)*s)) r=
      B33CenteredParseval.center x ((u:ZMod δ)*r) := by
  unfold B33CenteredParseval.center
  rw [B33HighPrimePrimeVariance.unit_mul_sum u x]

theorem actual_prime_covariance (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c₁ c₂ lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c₁ → 1 ≤ c₂ → a ≤ N → c₁ ≤ N → c₂ ≤ N →
      16 ≤ lo → δ ≤ lo → lo ≤ hi → hi ≤ a+1 → δ ∣ c₁ → δ ∣ c₂ →
      ∀ u v : (ZMod δ)ˣ,
      ‖(∑ r ∈ units δ,fiber a c₁ lo hi ((u:ZMod δ)*r)*
          star (fiber a c₂ lo hi ((v:ZMod δ)*r)))-
        ((maskedPrimes a c₁ lo hi).card:ℂ)*(maskedPrimes a c₂ lo hi).card/(δ.totient:ℂ)‖ ≤
            K^2*(L N)^4*(hi:ℝ) := by
  obtain ⟨K,hK,hb⟩ := actual_prime_variance hGRH
  refine ⟨K,hK,?_⟩
  intro N a c₁ c₂ lo hi δ inst ha hc₁ hc₂ haN hc₁N hc₂N hlo hd hlohi hhi hdiv₁ hdiv₂ u v
  let x : ZMod δ → ℂ := fun r => B33CenteredParseval.center (fiber a c₁ lo hi) ((u:ZMod δ)*r)
  let y : ZMod δ → ℂ := fun r => B33CenteredParseval.center (fiber a c₂ lo hi) ((v:ZMod δ)*r)
  let E := K^2*(L N)^4*(hi:ℝ)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hx : (∑ r ∈ units δ,‖x r‖^2) ≤ E := by
    change (∑ r ∈ B33CenteredParseval.unitsSet δ,
      ‖B33CenteredParseval.center (fiber a c₁ lo hi) ((u:ZMod δ)*r)‖^2) ≤ E
    rw [B33HighPrimePrimeVariance.unit_mul_sum u
      (fun r => ‖B33CenteredParseval.center (fiber a c₁ lo hi) r‖^2)]
    exact hb N a c₁ lo hi δ ha hc₁ haN hc₁N hlo hd hlohi hhi hdiv₁
  have hy : (∑ r ∈ units δ,‖star (y r)‖^2) ≤ E := by
    simp only [norm_star]
    dsimp only [y]
    rw [show units δ=B33CenteredParseval.unitsSet δ from rfl,
      B33HighPrimePrimeVariance.unit_mul_sum v
        (fun r => ‖B33CenteredParseval.center (fiber a c₂ lo hi) r‖^2)]
    exact hb N a c₂ lo hi δ ha hc₂ haN hc₂N hlo hd hlohi hhi hdiv₂
  have hc : ‖∑ r ∈ units δ,x r*star (y r)‖ ≤ E := by
    apply (sq_le_sq₀ (norm_nonneg _) hE).mp
    exact (B33FiniteCauchy.norm_sum_mul_sq (units δ) x (fun r => star (y r))).trans
      ((mul_le_mul hx hy (sum_nonneg (fun _ _ => sq_nonneg _)) hE).trans_eq (by ring))
  have he := B33HighPrimePrimeVariance.centered_covariance
    (fun r => fiber a c₁ lo hi ((u:ZMod δ)*r))
    (fun r => fiber a c₂ lo hi ((v:ZMod δ)*r))
  simp_rw [center_comp_unit] at he
  rw [B33HighPrimePrimeVariance.unit_mul_sum u (fiber a c₁ lo hi),
    B33HighPrimePrimeVariance.unit_mul_sum v (fiber a c₂ lo hi)] at he
  change _= (∑ r ∈ units δ,fiber a c₁ lo hi ((u:ZMod δ)*r)*
    star (fiber a c₂ lo hi ((v:ZMod δ)*r)))-
      (∑ r ∈ units δ,fiber a c₁ lo hi r)*star (∑ r ∈ units δ,fiber a c₂ lo hi r)/
        (δ.totient:ℂ) at he
  rw [fiber_total a c₁ lo hi hdiv₁,fiber_total a c₂ lo hi hdiv₂,star_natCast] at he
  rw [←he]
  exact hc

end
end B33HighPrimePrimeIndicators

end

section

namespace B33HighPrimeSquaredWeight

open Finset B33HighPrimeSmooth B33HighPrimeModulusAverage B33HighPrimeProductWeights
open B33InverseFourierWeight
open scoped SchwartzMap
noncomputable section

def geometry (R : ℝ) (A j : ℕ) : ℝ := (R/((A:ℝ)+j))^2

theorem geometry_bound {R : ℝ} (hR : 0 < R) {A : ℕ} (hA : R ≤ (A:ℝ)) (j : ℕ) :
    0 ≤ geometry R A j ∧ geometry R A j ≤ 1 := by
  have hx : 0 < (A:ℝ)+j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hh : 0 ≤ R/((A:ℝ)+j) := div_nonneg hR.le hx.le
  have h₁ : R/((A:ℝ)+j) ≤ 1 := (div_le_one hx).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  dsimp only [geometry]
  constructor
  · positivity
  · nlinarith

theorem geometry_variation {R : ℝ} (hR : 0 < R) {A : ℕ} (hA : R ≤ (A:ℝ)) (P : ℕ) :
    variation (fun j => (geometry R A j:ℂ)) P ≤ 1 := by
  have hanti : Antitone (geometry R A) := by
    intro i j hij
    have hx : 0 < (A:ℝ)+i := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    apply pow_le_pow_left₀ (div_nonneg hR.le (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
    apply div_le_div_of_nonneg_left hR.le hx
    have hijR : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith
  unfold variation
  rw [B33HighPrimePrimeIndicators.antitone_variation (geometry R A) P
    (fun j => (geometry_bound hR hA j).1) hanti]
  exact (geometry_bound hR hA 0).2

def squaredWeight (Φ : 𝓢(ℝ,ℂ)) (c₁ d₁ c₂ d₂ R : ℝ) (A j : ℕ) : ℂ :=
  (geometry R A j:ℂ)*
    (rweight Φ c₁ d₁ ((A:ℝ)+j)*star (rweight Φ c₂ d₂ ((A:ℝ)+j)))

def squaredCost (Φ : 𝓢(ℝ,ℂ)) (c₁ d₁ c₂ d₂ R : ℝ) (P : ℕ) : ℝ :=
  (bound0 Φ)^2+bound0 Φ*(smoothCost Φ c₁ d₁ R P+smoothCost Φ c₂ d₂ R P)

theorem squaredCost_le (Φ : 𝓢(ℝ,ℂ)) (c₁ d₁ c₂ d₂ R C D : ℝ) (P : ℕ)
    (hc₁ : |c₁| ≤ C) (hc₂ : |c₂| ≤ C) (hd₁ : |d₁| ≤ D) (hd₂ : |d₂| ≤ D) :
    squaredCost Φ c₁ d₁ c₂ d₂ R P ≤
      3*(bound0 Φ)^2+2*bound0 Φ*(P:ℝ)*(bound1 Φ*C+2*Real.pi*bound0 Φ*D)/R^2 := by
  have hB : 0 ≤ bound0 Φ := apply_nonneg _ _
  have hB1 : 0 ≤ bound1 Φ := apply_nonneg _ _
  have h₁ : smoothCost Φ c₁ d₁ R P ≤
      bound0 Φ+(P:ℝ)*(bound1 Φ*C+2*Real.pi*bound0 Φ*D)/R^2 := by
    unfold smoothCost
    gcongr
  have h₂ : smoothCost Φ c₂ d₂ R P ≤
      bound0 Φ+(P:ℝ)*(bound1 Φ*C+2*Real.pi*bound0 Φ*D)/R^2 := by
    unfold smoothCost
    gcongr
  unfold squaredCost
  calc
    _ ≤ (bound0 Φ)^2+bound0 Φ*
        ((bound0 Φ+(P:ℝ)*(bound1 Φ*C+2*Real.pi*bound0 Φ*D)/R^2)+
          (bound0 Φ+(P:ℝ)*(bound1 Φ*C+2*Real.pi*bound0 Φ*D)/R^2)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hB)
    _ = _ := by ring

theorem squared_variation (Φ : 𝓢(ℝ,ℂ)) (c₁ d₁ c₂ d₂ R : ℝ) (hR : 0 < R)
    (A P : ℕ) (hA : R ≤ (A:ℝ)) :
    variation (squaredWeight Φ c₁ d₁ c₂ d₂ R A) P ≤ squaredCost Φ c₁ d₁ c₂ d₂ R P := by
  let f : ℕ → ℂ := fun j => rweight Φ c₁ d₁ ((A:ℝ)+j)
  let g : ℕ → ℂ := fun j => rweight Φ c₂ d₂ ((A:ℝ)+j)
  let geom : ℕ → ℂ := fun j => (geometry R A j:ℂ)
  have hB : 0 ≤ bound0 Φ := apply_nonneg _ _
  have hf (j : ℕ) : ‖f j‖ ≤ bound0 Φ :=
    rweight_norm_le Φ c₁ d₁ _ (bound0 Φ) (SchwartzMap.norm_le_seminorm ℝ Φ _)
  have hg (j : ℕ) : ‖g j‖ ≤ bound0 Φ :=
    rweight_norm_le Φ c₂ d₂ _ (bound0 Φ) (SchwartzMap.norm_le_seminorm ℝ Φ _)
  have hfg (j : ℕ) : ‖f j*star (g j)‖ ≤ (bound0 Φ)^2 := by
    rw [norm_mul,norm_star,pow_two]
    exact mul_le_mul (hf j) (hg j) (norm_nonneg _) hB
  have hgeom (j : ℕ) : ‖geom j‖ ≤ 1 := by
    dsimp only [geom]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (geometry_bound hR hA j).1]
    exact (geometry_bound hR hA j).2
  have hfV : variation f P ≤ smoothCost Φ c₁ d₁ R P :=
    schwartz_variation Φ c₁ d₁ R hR (A:ℤ) P hA
  have hgV : variation g P ≤ smoothCost Φ c₂ d₂ R P :=
    schwartz_variation Φ c₂ d₂ R hR (A:ℤ) P hA
  have hfgV : variation (fun j => f j*star (g j)) P ≤
      bound0 Φ*(smoothCost Φ c₁ d₁ R P+smoothCost Φ c₂ d₂ R P) := by
    exact (variation_mul_conj f g P hB hB (fun j _ => hf j) (fun j _ => hg j)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hgV hB) (mul_le_mul_of_nonneg_left hfV hB)).trans_eq (by ring))
  have hh := variation_mul geom (fun j => f j*star (g j)) P
    (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg (bound0 Φ)) (fun j _ => hgeom j) (fun j _ => hfg j)
  apply hh.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hfgV zero_le_one)
    (mul_le_mul_of_nonneg_left (geometry_variation hR hA P) (sq_nonneg _))).trans_eq (by
      dsimp only [squaredCost]
      ring)

theorem squared_norm (Φ : 𝓢(ℝ,ℂ)) (c₁ d₁ c₂ d₂ R : ℝ) (hR : 0 < R)
    (A : ℕ) (hA : R ≤ (A:ℝ)) (j : ℕ) :
    ‖squaredWeight Φ c₁ d₁ c₂ d₂ R A j‖ ≤ (bound0 Φ)^2 := by
  have hB : 0 ≤ bound0 Φ := apply_nonneg _ _
  have hgeom : ‖(geometry R A j:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (geometry_bound hR hA j).1]
    exact (geometry_bound hR hA j).2
  unfold squaredWeight
  rw [norm_mul,norm_mul,norm_star]
  apply (mul_le_mul hgeom
    (mul_le_mul (rweight_norm_le Φ c₁ d₁ _ (bound0 Φ) (SchwartzMap.norm_le_seminorm ℝ Φ _))
      (rweight_norm_le Φ c₂ d₂ _ (bound0 Φ) (SchwartzMap.norm_le_seminorm ℝ Φ _)) (norm_nonneg _) hB)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq
  ring

end
end B33HighPrimeSquaredWeight

end

section

namespace B33HighPrimeGcdMass

open Finset B33HighPrimeCollisions B33HighPrimeGcd
open scoped Classical
noncomputable section

def primeInterval (Y : ℕ) : Finset ℕ := Ioc Y (2*Y)

theorem primeInterval_card (Y : ℕ) : (primeInterval Y).card=Y := by
  rw [primeInterval,Nat.card_Ioc]
  omega

theorem quad_card {Y : ℕ} (Q : Finset Quad)
    (hQ : ∀ x ∈ Q,x.1.1 ∈ primeInterval Y ∧ x.1.2 ∈ primeInterval Y ∧
      x.2.1 ∈ primeInterval Y ∧ x.2.2 ∈ primeInterval Y) : Q.card ≤ Y^4 := by
  let I := primeInterval Y
  have hsub : Q ⊆ (I.product I).product (I.product I) := by
    intro x hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hQ x hx
    exact mem_product.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,mem_product.mpr ⟨h₃,h₄⟩⟩
  apply (card_le_card hsub).trans_eq
  simp only [product_eq_sprod,card_product,I,primeInterval_card]
  ring

theorem shared_blue_card {Y : ℕ} (Q : Finset Quad)
    (hQ : ∀ x ∈ Q,x.1.1 ∈ primeInterval Y ∧ x.1.2 ∈ primeInterval Y ∧
      x.2.1 ∈ primeInterval Y ∧ x.2.2 ∈ primeInterval Y) :
    (Q.filter (fun x => x.1.1=x.2.1)).card ≤ Y^3 := by
  let I := primeInterval Y
  let S := Q.filter (fun x => x.1.1=x.2.1)
  let f := fun x : Quad => (x.1.1,(x.1.2,x.2.2))
  have hmap : ∀ x ∈ S,f x ∈ I.product (I.product I) := by
    intro x hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hQ x (mem_filter.mp hx).1
    exact mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,h₄⟩⟩
  have hinj : Set.InjOn f (S : Set Quad) := by
    intro x hx z hz he
    change (x.1.1,(x.1.2,x.2.2))=(z.1.1,(z.1.2,z.2.2)) at he
    have hn : x.1.1=z.1.1 := congrArg (fun q : ℕ × (ℕ × ℕ) => q.1) he
    have hr₁ : x.1.2=z.1.2 := congrArg (fun q : ℕ × (ℕ × ℕ) => q.2.1) he
    have hr₂ : x.2.2=z.2.2 := congrArg (fun q : ℕ × (ℕ × ℕ) => q.2.2) he
    have hn₂ : x.2.1=z.2.1 := (mem_filter.mp hx).2.symm.trans (hn.trans (mem_filter.mp hz).2)
    exact Prod.ext (Prod.ext hn hr₁) (Prod.ext hn₂ hr₂)
  apply (card_le_card_of_injOn f hmap hinj).trans_eq
  simp only [product_eq_sprod,card_product,I,primeInterval_card]
  ring

def mass (a H : ℕ) (k : ℕ × ℕ → ℤ) (s₁ s₂ : ℤ) (x : Quad) : ℝ :=
  ∑ u ∈ Icc 1 H,∑ v ∈ Icc 1 H,
    Real.sqrt (((a:ℤ)*phase (k x.1) (k x.2) x.1.1 x.1.2 x.2.1 x.2.2
      (s₁*u,s₂*v)).natAbs.gcd (x.1.1*x.2.1):ℝ)

theorem shared_blue_mass {Y : ℕ} (a H : ℕ) (k : ℕ × ℕ → ℤ) (s₁ s₂ : ℤ)
    (x : Quad) (he : x.1.1=x.2.1) (hxn : 0 < x.1.1) (hx : x.1.1 ≤ 2*Y) :
    mass a H k s₁ s₂ x ≤ 2*(Y:ℝ)*(H:ℝ)^2 := by
  have hbound (u v : ℕ) :
      Real.sqrt (((a:ℤ)*phase (k x.1) (k x.2) x.1.1 x.1.2 x.2.1 x.2.2
        (s₁*u,s₂*v)).natAbs.gcd (x.1.1*x.2.1):ℝ) ≤ 2*(Y:ℝ) := by
    apply (Real.sqrt_le_sqrt (show
      ((((a:ℤ)*phase (k x.1) (k x.2) x.1.1 x.1.2 x.2.1 x.2.2
        (s₁*u,s₂*v)).natAbs.gcd (x.1.1*x.2.1):ℕ):ℝ) ≤
        ((x.1.1*x.2.1:ℕ):ℝ) from by
          exact_mod_cast Nat.gcd_le_right _ (Nat.mul_pos hxn (he ▸ hxn)))).trans
    rw [←he,Nat.cast_mul,←pow_two,Real.sqrt_sq (Nat.cast_nonneg _)]
    exact_mod_cast hx
  unfold mass
  apply (sum_le_sum (fun u hu => sum_le_sum (fun v hv => hbound u v))).trans_eq
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem total_mass {Y : ℕ} (a H : ℕ) (k : ℕ × ℕ → ℤ) (s₁ s₂ : ℤ)
    (hs₁ : s₁.natAbs=1) (hs₂ : s₂.natAbs=1) (Q : Finset Quad)
    (hbox : ∀ x ∈ Q,x.1.1 ∈ primeInterval Y ∧ x.1.2 ∈ primeInterval Y ∧
      x.2.1 ∈ primeInterval Y ∧ x.2.2 ∈ primeInterval Y)
    (hprime : ∀ x ∈ Q,x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime)
    (hc : ∀ x ∈ Q,x.1.1 ≠ x.2.2 ∧ x.2.1 ≠ x.1.2)
    (hk : ∀ x ∈ Q,k x.1 ≠ 0 ∧ k x.2 ≠ 0 ∧
      (k x.1).natAbs < x.1.1 ∧ (k x.2).natAbs < x.2.1)
    (ha : ∀ x ∈ Q,a.Coprime (x.1.1*x.2.1)) :
    ∑ x ∈ Q,mass a H k s₁ s₂ x ≤ 6*(H:ℝ)^2*(Y:ℝ)^4 := by
  have hpoint (x : Quad) (hx : x ∈ Q) :
      mass a H k s₁ s₂ x ≤ 4*(H:ℝ)^2+
        (if x.1.1=x.2.1 then 2*(Y:ℝ)*(H:ℝ)^2 else 0) := by
    by_cases he : x.1.1=x.2.1
    · rw [ite_eq_left he]
      apply (shared_blue_mass a H k s₁ s₂ x he (hprime x hx).1.pos (mem_Ioc.mp (hbox x hx).1).2).trans
      linarith only [sq_nonneg (H:ℝ)]
    · rw [ite_eq_right he,add_zero]
      obtain ⟨hp,hq,hr,hs⟩ := hprime x hx
      obtain ⟨hc₁,hc₂⟩ := hc x hx
      obtain ⟨hk₁,hk₂,hkn,hkr⟩ := hk x hx
      exact phase_frequency_mass hp hq hr hs he hc₁ hc₂ hk₁ hk₂ hkn hkr (ha x hx) H s₁ s₂ hs₁ hs₂
  calc
    _ ≤ ∑ x ∈ Q,(4*(H:ℝ)^2+(if x.1.1=x.2.1 then 2*(Y:ℝ)*(H:ℝ)^2 else 0)) := sum_le_sum hpoint
    _ = (Q.card:ℝ)*(4*(H:ℝ)^2)+
        ((Q.filter (fun x => x.1.1=x.2.1)).card:ℝ)*(2*(Y:ℝ)*(H:ℝ)^2) := by
      rw [sum_add_distrib,←sum_filter]
      simp
    _ ≤ (Y:ℝ)^4*(4*(H:ℝ)^2)+(Y:ℝ)^3*(2*(Y:ℝ)*(H:ℝ)^2) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast quad_card Q hbox) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast shared_blue_card Q hbox) (by positivity)
    _ = _ := by ring

end
end B33HighPrimeGcdMass

end
