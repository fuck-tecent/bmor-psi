import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle003
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle018

section
section
open Finset
open scoped BigOperators

namespace SmoothPred.D6

section PivotGeometry

variable {F : Type*} [Field F]



theorem pivot_line_forces_coordinate {p G D Z T h u₁ u₂ : F} (hp : p=0) (hG : G≠0)
    (hu : (u₁,u₂) ≠ (0,0))
    (hline : h*u₂-(G-D*p*Z*T)*u₁=0) :
    u₂≠0 ∧ h=u₁*G/u₂ := by
  have hmul : h*u₂=G*u₁ := by
    rw [hp,mul_zero,zero_mul,zero_mul,sub_zero,sub_eq_zero] at hline
    exact hline
  have h2 : u₂≠0 := by
    intro h2
    rw [h2,mul_zero] at hmul
    have h1 := (mul_eq_zero.mp hmul.symm).resolve_left hG
    exact hu (Prod.ext h1 h2)
  exact ⟨h2,(eq_div_iff h2).mpr (hmul.trans (mul_comm _ _))⟩



theorem pivot_lift {p : ℕ} {h h₀ : ℤ} (hh : (h:ZMod p)=(h₀:ZMod p)) :
    ∃ q : ℤ, h=h₀+(p:ℤ)*q := by
  obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub h₀ h p).mp hh.symm
  exact ⟨q, by omega⟩




def registeredPivotResidue (p G : ℕ) (u₁ u₂ : ZMod p) : ℤ :=
  ZMod.cast (u₁*(G:ZMod p)*u₂⁻¹)

theorem registered_pivot_lift {p G n T : ℕ} [Fact p.Prime] {h : ℤ} {u₁ u₂ : ZMod p}
    (hG : (G:ZMod p)≠0) (hu : (u₁,u₂)≠(0,0))
    (hline : (h:ZMod p)*u₂-((G:ZMod p)-(p:ZMod p)*(n:ZMod p)*(T:ZMod p))*u₁=0) :
    u₂≠0 ∧ ∃ q : ℤ, h = registeredPivotResidue p G u₁ u₂ + (p:ℤ)*q := by
  have hline' : (h:ZMod p)*u₂-((G:ZMod p)-1*(p:ZMod p)*(n:ZMod p)*(T:ZMod p))*u₁=0 := by
    simpa only [one_mul] using hline
  obtain ⟨h2,he⟩ := pivot_line_forces_coordinate (ZMod.natCast_self p) hG hu hline'
  have hr : (h:ZMod p)=(registeredPivotResidue p G u₁ u₂:ZMod p) := by
    rw [registeredPivotResidue,ZMod.intCast_zmod_cast]
    simpa only [div_eq_mul_inv] using he
  exact ⟨h2,pivot_lift hr⟩

variable [LinearOrder F] [IsStrictOrderedRing F]



def CircleClose (x y ε : F) : Prop := ∃ q : ℤ, |x-y-(q:F)|≤ε

theorem circle_close_same_center {x x' y ε : F}
    (h : CircleClose x y ε) (h' : CircleClose x' y ε) :
    CircleClose x x' (2*ε) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨q',hq'⟩ := h'
  refine ⟨q-q',?_⟩
  have he : x-x'-((q-q':ℤ):F) = (x-y-(q:F))-(x'-y-(q':F)) := by
    push_cast
    ring
  rw [he]
  calc
    _ ≤ |x-y-(q:F)|+|x'-y-(q':F)| := abs_sub _ _
    _ ≤ 2*ε := by linarith


theorem pivot_circle_close {p G n T : ℕ} {h h₀ q : ℤ} {ρ R : F}
    (hp : 0 < p) (hh : h=h₀+(p:ℤ)*q)
    (hstep : |(h:F)+((G:F)-(p:F)*(n:F)*(T:F))*ρ|≤R) :
    CircleClose ((n:F)*(T:F)*ρ) (((G:F)*ρ+(h₀:F))/(p:F)) (R/(p:F)) := by
  have hp' : 0<(p:F) := Nat.cast_pos.mpr hp
  refine ⟨q,?_⟩
  have hcast : (h:F)=(h₀:F)+(p:F)*(q:F) := by exact_mod_cast hh
  have hrewrite :
      (n:F)*(T:F)*ρ-((G:F)*ρ+(h₀:F))/(p:F)-(q:F) =
        -((h:F)+((G:F)-(p:F)*(n:F)*(T:F))*ρ)/(p:F) := by
    rw [hcast]
    field_simp
    ring
  rw [hrewrite,abs_div,abs_neg,abs_of_pos hp']
  exact (div_le_div_iff_of_pos_right hp').mpr hstep



theorem good_spacing_unique_key {p G T n n' : ℕ} {h h' h₀ q q' : ℤ} {ρ R Δ : F}
    (hp : 0 < p) (hgap : 2*(R/(p:F)) < Δ)
    (hgood : n≠n' → ∀ z : ℤ, Δ≤|(n:F)*(T:F)*ρ-(n':F)*(T:F)*ρ-(z:F)|)
    (hh : h=h₀+(p:ℤ)*q) (hh' : h'=h₀+(p:ℤ)*q')
    (hstep : |(h:F)+((G:F)-(p:F)*(n:F)*(T:F))*ρ|≤R)
    (hstep' : |(h':F)+((G:F)-(p:F)*(n':F)*(T:F))*ρ|≤R) :
    n=n' := by
  by_contra hneq
  obtain ⟨z,hz⟩ := circle_close_same_center
    (pivot_circle_close hp hh hstep) (pivot_circle_close hp hh' hstep')
  exact (not_lt_of_ge ((hgood hneq z).trans hz)) hgap


theorem paper_pivot_radius_margin {p : ℕ} {X : F}
    (hX : 0 < X) (hp : X<(p:F)) :
    2*((256:F)/(p:F)) < 1000/X := by
  have hp' := hX.trans hp
  rw [←mul_div_assoc,div_lt_div_iff₀ hp' hX]
  linarith

end PivotGeometry

section RecoverChoices



theorem recover_retained_from_key {D G Z : ℕ}
    (hD : D∣G) (hcop : Nat.Coprime Z G) :
    Nat.gcd (D*Z) G = D := by
  obtain ⟨m,hm⟩ := hD
  have hmG : m∣G := by rw [hm]; exact dvd_mul_left _ _
  have hz : Nat.Coprime Z m := hcop.coprime_dvd_right hmG
  rw [hm,Nat.gcd_mul_left,hz.gcd_eq_one,mul_one]

theorem recover_both_from_key {D D' G Z Z' : ℕ}
    (hD : D∣G) (hD' : D'∣G) (hpos : 0 < D)
    (hcop : Nat.Coprime Z G) (hcop' : Nat.Coprime Z' G)
    (hkey : D*Z=D'*Z') :
    D=D' ∧ Z=Z' := by
  have hd : D=D' := calc
    _ = Nat.gcd (D*Z) G := (recover_retained_from_key hD hcop).symm
    _ = Nat.gcd (D'*Z') G := by rw [hkey]
    _ = _ := recover_retained_from_key hD' hcop'
  exact ⟨hd,Nat.eq_of_mul_eq_mul_left hpos (by simpa only [←hd] using hkey)⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]


def retainedSlotsProduct (label : ι × κ → ℕ) (slot : ι → κ) : ℕ :=
  ∏ q∈(univ.filter fun q : ι × κ => q.2≠slot q.1), label q

theorem retainedSlotsProduct_dvd_pos (label : ι × κ → ℕ) (slot : ι → κ)
    (hprime : ∀ q, (label q).Prime) :
    retainedSlotsProduct label slot ∣ (∏ q, label q) ∧
    0 < retainedSlotsProduct label slot := by
  refine ⟨prod_dvd_prod_of_subset _ _ label (filter_subset _ _),?_⟩
  exact prod_pos (fun q _ => (hprime q).pos)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in


theorem disjoint_prime_products_coprime {α : Type*}
    (old current : Finset α) (a b : α → ℕ)
    (ha : ∀ i∈old, (a i).Prime) (hb : ∀ j∈current, (b j).Prime)
    (hdisj : ∀ i∈old, ∀ j∈current, a i≠b j) :
    Nat.Coprime (∏ i∈old,a i) (∏ j∈current,b j) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  apply ((ha i hi).coprime_iff_not_dvd).mpr
  exact fun Hd => hdisj i hi j hj ((Nat.prime_dvd_prime_iff_eq (ha i hi) (hb j hj)).mp Hd)

theorem pivot_field_nonzero_of_old {α : Type*} (p : ℕ) (S : Finset α) (a : α → ℕ)
    (hp : p.Prime) (hprime : ∀ i∈S, (a i).Prime) (hnot : ∀ i∈S, p≠a i) :
    ((∏ i∈S,a i:ℕ):ZMod p)≠0 := by
  intro H
  have Hd := (ZMod.natCast_eq_zero_iff _ _).mp H
  obtain ⟨i,hi,Hdi⟩ := (hp.prime.dvd_finsetProd_iff a).mp Hd
  exact hnot i hi ((Nat.prime_dvd_prime_iff_eq hp (hprime i hi)).mp Hdi)



theorem retainedSlotsProduct_injective (label : ι × κ → ℕ)
    (hprime : ∀ q, (label q).Prime) (hinj : Function.Injective label) :
    Function.Injective (retainedSlotsProduct label) := by
  intro s t he
  funext i
  by_contra hne
  let q : ι × κ := (i,s i)
  have hqt : q∈(univ.filter fun q : ι × κ => q.2≠t q.1) :=
    mem_filter.mpr ⟨mem_univ _,hne⟩
  have hd : label q∣retainedSlotsProduct label t := dvd_prod_of_mem label hqt
  rw [←he] at hd
  obtain ⟨q',hq',hdiv⟩ := ((hprime q).prime.dvd_finsetProd_iff label).mp hd
  have hqe : q=q' := hinj ((Nat.prime_dvd_prime_iff_eq (hprime q) (hprime q')).mp hdiv)
  subst q'
  exact (mem_filter.mp hq').2 rfl

omit [Fintype ι] in


theorem band_prime_products_injective (S : Finset ι) (band : ι → Finset ℕ)
    (hdisj : ∀ i j, i≠j → Disjoint (band i) (band j))
    (a b : ι → ℕ)
    (ha : ∀ i∈S, a i∈band i ∧ (a i).Prime)
    (hb : ∀ i∈S, b i∈band i ∧ (b i).Prime)
    (he : (∏ i∈S, a i) = ∏ i∈S, b i) :
    ∀ i∈S, a i=b i := by
  intro i hi
  have hd : a i∣∏ j∈S,b j := by rw [←he]; exact dvd_prod_of_mem a hi
  obtain ⟨j,hj,hdj⟩ := ((ha i hi).2.prime.dvd_finsetProd_iff b).mp hd
  have heq := (Nat.prime_dvd_prime_iff_eq (ha i hi).2 (hb j hj).2).mp hdj
  have hij : i=j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i j hne) (ha i hi).1 (heq.symm ▸ (hb j hj).1)
  simpa [←hij] using heq

end RecoverChoices


section ProductSupport


theorem slot_choice_card (M K : ℕ) :
    (univ : Finset (Fin K → Fin M)).card=M^K := by
  classical
  simp



theorem old_tuple_card {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (old : ι → Finset ℕ) {A K : ℕ} (hA : 0 < A) (hIK : I.card ≤ K)
    (hold : ∀ i∈I, (old i).card ≤ A) :
    (I.pi old).card ≤ A^K := by
  rw [Finset.card_pi]
  calc
    _ ≤ ∏ _i∈I,A := prod_le_prod hold
    _ = A^I.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hA hIK



theorem pivot_only_product_one {ι : Type*} [DecidableEq ι] (i₀ : ι) (a : ι → ℕ) :
    (∏ i∈({i₀}:Finset ι).erase i₀, a i)=1 := by simp

theorem all_reuse_fresh_product_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) :
    (∏ i∈(univ:Finset ι) \ univ, a i)=1 := by
  classical
  simp

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem independent_new_mass_le {ι : Type*} [DecidableEq ι] {α : Type*}
    (J : Finset ι) (choices : ι → Finset α) (w : ι → α → F)
    (hw : ∀ i∈J, ∀ v∈choices i, 0 ≤ w i v)
    (hrows : ∀ i∈J, (∑ v∈choices i,w i v)≤1) :
    (∑ c∈J.pi choices, ∏ i∈J.attach, w i.1 (c i.1 i.2))≤1 := by
  rw [← Finset.prod_sum]
  calc
    _ ≤ ∏ _i∈J,(1:F) := prod_le_prod₀ (fun i hi => sum_nonneg (hw i hi)) hrows
    _ = 1 := prod_const_one

end ProductSupport

section StructuralUniqueness

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]






theorem good_pair_pivot_injective {Ω Slot : Type*} (accepted : Finset (Ω × Slot))
    (pivot rest : Ω → ℕ) (D : Slot → ℕ) (G T : ℕ) (h₀ : ℕ → ℤ) (ρ R Δ : F)
    (hD : Function.Injective D)
    (hold : ∀ a b, pivot a=pivot b → rest a=rest b → a=b)
    (hdiv : ∀ x∈accepted, D x.2∣G ∧ 0 < D x.2 ∧ Nat.Coprime (rest x.1) G)
    (hstep : ∀ x∈accepted, let p:=pivot x.1; let n:=D x.2*rest x.1
      0 < p ∧ 2*(R/(p:F))<Δ ∧ ∃ h q : ℤ,
        h=h₀ p+(p:ℤ)*q ∧ |(h:F)+((G:F)-(p:F)*(n:F)*(T:F))*ρ|≤R)
    (hspacing : ∀ x∈accepted, ∀ y∈accepted, D x.2*rest x.1≠D y.2*rest y.1 →
      ∀ m : ℤ, Δ≤|((D x.2*rest x.1:ℕ):F)*(T:F)*ρ-
        ((D y.2*rest y.1:ℕ):F)*(T:F)*ρ-(m:F)|) :
    Set.InjOn (fun x : Ω × Slot => pivot x.1) ↑accepted := by
  intro x hx y hy hpeq
  change pivot x.1 = pivot y.1 at hpeq
  obtain ⟨hpx,hmargin,h,q,hform,hvalid⟩ := hstep x hx
  obtain ⟨_,_,h',q',hform',hvalid'⟩ := hstep y hy
  rw [←hpeq] at hform' hvalid'
  have hkey : D x.2*rest x.1=D y.2*rest y.1 :=
    good_spacing_unique_key hpx hmargin (hspacing x hx y hy) hform hform' hvalid hvalid'
  obtain ⟨hDx,hpos,hcopx⟩ := hdiv x hx
  obtain ⟨hDy,_,hcopy⟩ := hdiv y hy
  obtain ⟨hs,ha⟩ := recover_both_from_key hDx hDy hpos hcopx hcopy hkey
  exact Prod.ext (hold x.1 y.1 hpeq ha) (hD hs)

end StructuralUniqueness

section HighReuseRow

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {Φ Ω Slot P H : Type*}





theorem high_reuse_row (fresh : Finset Φ) (isGood : Φ → Prop) [DecidablePred isGood]
    (freshW : Φ → F) (oldUniverse : Φ → Finset Ω) (slotUniverse : Finset Slot)
    (accepted : Φ → Finset (Ω × Slot)) (pivotUniverse : Φ → Finset P) (pivot : Ω → P)
    (targets : Φ → Ω × Slot → Finset H) (edgeW : Φ → Ω × Slot → H → F)
    (A M K L : ℕ) (ε C : F) (hM : 0 < M) (_hε : 0≤ε) (hC : 0 ≤ C)
    (hfw : ∀ f∈fresh, 0 ≤ freshW f)
    (hfull : (∑ f∈fresh,freshW f)≤1)
    (hbad : (∑ f∈fresh.filter (fun f => ¬isGood f),freshW f)≤ε)
    (hslot : slotUniverse.card=M^K)
    (hold : ∀ f∈fresh, (oldUniverse f).card ≤ A^K)
    (hsupp : ∀ f∈fresh, accepted f ⊆ oldUniverse f ×ˢ slotUniverse)
    (hpiv : ∀ f∈fresh, (pivotUniverse f).card ≤ A)
    (hpivmaps : ∀ f∈fresh, ∀ x∈accepted f, pivot x.1∈pivotUniverse f)
    (hgood : ∀ f∈fresh, isGood f → Set.InjOn (fun x : Ω × Slot => pivot x.1) ↑(accepted f))
    (hlocal : ∀ f∈fresh, ∀ x∈accepted f, (targets f x).card ≤ L)
    (he : ∀ f∈fresh, ∀ x∈accepted f, ∀ v∈targets f x, edgeW f x v ≤ C) :
    (∑ f∈fresh, freshW f * ∑ x∈accepted f,
      ((M:F)^K)⁻¹ * ∑ v∈targets f x, edgeW f x v) ≤
      ((L:F)*C) * ((A:F)*((M:F)^K)⁻¹+(A:F)^K*ε) := by
  classical
  let m : F := (M:F)^K
  let E : F := (L:F)*C
  have hm : 0 < m := pow_pos (Nat.cast_pos.mpr hM) _
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) hC
  let W (f : Φ) : F := ∑ x∈accepted f, m⁻¹ * ∑ v∈targets f x,edgeW f x v
  have hpair (f : Φ) (hf : f∈fresh) (cap : ℕ) (hcap : (accepted f).card ≤ cap) :
      W f ≤ (cap:F)*(m⁻¹*E) := by
    calc
      _ ≤ ∑ _x∈accepted f, m⁻¹*E := by
        apply sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
        calc
          _ ≤ ∑ _v∈targets f x,C := sum_le_sum (he f hf x hx)
          _ = ((targets f x).card:F)*C := by rw [sum_const,nsmul_eq_mul]
          _ ≤ E := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlocal f hf x hx)) hC
      _ = ((accepted f).card:F)*(m⁻¹*E) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap) (mul_nonneg (inv_nonneg.mpr hm.le) hE)
  have hbcap (f : Φ) (hf : f∈fresh) : (accepted f).card ≤ A^K*M^K := by
    exact (card_le_card (hsupp f hf)).trans (by rw [card_product,hslot]; exact Nat.mul_le_mul_right _ (hold f hf))
  have hgcap (f : Φ) (hf : f∈fresh) (hg : isGood f) : (accepted f).card ≤ A :=
    (card_le_card_of_injOn (fun x : Ω × Slot => pivot x.1) (fun x hx => hpivmaps f hf x hx)
      (hgood f hf hg)).trans (hpiv f hf)
  have hgb (f : Φ) (hf : f∈fresh) (hg : isGood f) :
      W f ≤ E*((A:F)*m⁻¹) := by
    convert hpair f hf A (hgcap f hf hg) using 1
    ring
  have hbb (f : Φ) (hf : f∈fresh) :
      W f ≤ E*((A:F)^K) := by
    refine (hpair f hf (A^K*M^K) (hbcap f hf)).trans_eq ?_
    push_cast
    change (A:F)^K*m*(m⁻¹*E)=_
    calc
      _ = (A:F)^K*(m*m⁻¹)*E := by ring
      _ = _ := by rw [mul_inv_cancel₀ hm.ne',mul_one,mul_comm]
  let Fg := fresh.filter isGood
  let Fb := fresh.filter (fun f => ¬isGood f)
  have hfg : (∑ f∈Fg,freshW f)≤1 := (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun f hf _ => hfw f hf)).trans hfull
  change (∑ f∈fresh,freshW f*W f) ≤ E*((A:F)*m⁻¹+(A:F)^K*ε)
  rw [← sum_filter_add_sum_filter_not fresh isGood (fun f => freshW f*W f)]
  calc
    _ ≤ (∑ f∈Fg,freshW f*(E*((A:F)*m⁻¹)))+
        (∑ f∈Fb,freshW f*(E*((A:F)^K))) := by
      apply add_le_add
      · apply sum_le_sum
        intro f hf
        obtain ⟨hf,hg⟩ := mem_filter.mp hf
        exact mul_le_mul_of_nonneg_left (hgb f hf hg) (hfw f hf)
      · apply sum_le_sum
        intro f hf
        obtain ⟨hf,_⟩ := mem_filter.mp hf
        exact mul_le_mul_of_nonneg_left (hbb f hf) (hfw f hf)
    _ = (∑ f∈Fg,freshW f)*(E*((A:F)*m⁻¹))+
        (∑ f∈Fb,freshW f)*(E*((A:F)^K)) := by rw [←sum_mul,←sum_mul]
    _ ≤ (1:F)*(E*((A:F)*m⁻¹))+ ε*(E*((A:F)^K)) :=
      (add_le_add) (mul_le_mul_of_nonneg_right hfg (mul_nonneg hE
        (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hm.le))))
        (mul_le_mul_of_nonneg_right hbad (mul_nonneg hE (pow_nonneg (Nat.cast_nonneg _) _)))
    _ = _ := by ring

end HighReuseRow

end SmoothPred.D6
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.D6

variable {α : Type*} [DecidableEq α]


def Valid (N : ℕ) (active : ℕ → Finset α) (arrival release : ℕ → α) : Prop :=
  ∀ j < N, release j ∈ active j ∧ arrival j ∉ active j ∧
    active (j+1) = insert (arrival j) ((active j).erase (release j))

def seen (active : ℕ → Finset α) (j : ℕ) : Finset α :=
  (range (j+1)).biUnion active

def retired (active : ℕ → Finset α) (j : ℕ) : Finset α :=
  seen active j \ active j

private theorem active_subset_seen (active : ℕ → Finset α) (j : ℕ) :
    active j ⊆ seen active j := by
  intro p hp
  exact mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_self _), hp⟩

theorem seen_step {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {j : ℕ} (hj : j < N) :
    seen active (j+1) = insert (a j) (seen active j) := by
  ext p
  rw [seen, range_add_one, biUnion_insert, mem_union,
    v j hj |>.2.2, mem_insert, mem_erase, mem_insert]
  change (p = a j ∨ p ≠ b j ∧ p ∈ active j) ∨ p ∈ seen active j ↔ _
  by_cases h : p ∈ active j
  · have hs := active_subset_seen active j h
    simp [hs]
  · simp [h]



theorem retired_step {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {j : ℕ} (hj : j < N) :
    retired active (j+1) = insert (b j) ((retired active j).erase (a j)) := by
  obtain ⟨hb, ha, hs⟩ := v j hj
  have hab : a j ≠ b j := fun e => ha (e.symm ▸ hb)
  have hbs := active_subset_seen active j hb
  ext p
  rw [retired, hs, seen_step v hj, mem_sdiff, mem_insert, mem_insert, mem_erase,
    mem_insert, mem_erase, retired, mem_sdiff]
  by_cases hpa : p = a j
  · subst p
    simp [hab]
  by_cases hpb : p = b j
  · subst p
    simp [hbs, Ne.symm hab]
  · simp [hpa, hpb]

theorem retired_card_le {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {j : ℕ} (hj : j ≤ N) :
    (retired active j).card ≤ j := by
  induction j with
  | zero =>
      simp [retired, seen, range_add_one]
  | succ j ih =>
      rw [retired_step v (by omega : j < N)]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_le_card (erase_subset _ _)).trans (ih (by omega))))

private theorem absent_at_next {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {j : ℕ} (hj : j < N) : b j ∉ active (j+1) := by
  obtain ⟨hb,ha,hs⟩ := v j hj
  have h' : b j ≠ a j := fun e => ha (e ▸ hb)
  simp [hs,h']


private theorem birth_between {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {t s : ℕ} (hst : s ≤ t) (ht : t ≤ N) {p : α}
    (ha : p ∉ active s) (hb : p ∈ active t) : ∃ k, s ≤ k ∧ k < t ∧ a k=p := by
  induction t generalizing s with
  | zero =>
      have h : s=0 := by omega
      subst s
      exact (ha hb).elim
  | succ t ih =>
      have hlt : t < N := by omega
      by_cases hst' : s ≤ t
      · obtain ⟨_,_,hs⟩ := v t hlt
        rw [hs, mem_insert, mem_erase] at hb
        rcases hb with e | ⟨_,hp⟩
        · exact ⟨t,hst',by omega,e.symm⟩
        · obtain ⟨k,hk,hkt,hke⟩ := ih hst' (by omega) ha hp
          exact ⟨k,hk,by omega,hke⟩
      · have he : s=t+1 := by omega
        subst s
        exact (ha hb).elim

private theorem birth_between_releases {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {j l : ℕ} (hjl : j < l) (hl : l < N) (h : b j=b l) :
    ∃ k, j < k ∧ k < l ∧ a k=b j := by
  have hmem : b j ∈ active l := h.symm ▸ (v l hl).1
  obtain ⟨k,hk,hkl,he⟩ := birth_between v (by omega : j+1 ≤ l) (by omega)
    (absent_at_next v (hjl.trans hl)) hmem
  exact ⟨k,by omega,hkl,he⟩

private theorem birth_is_reuse {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {j k : ℕ} (hjk : j < k) (hk : k < N) (he : a k=b j) :
    a k ∈ retired active k := by
  apply mem_sdiff.mpr
  refine ⟨?_, (v k hk).2.1⟩
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),he.symm ▸ (v j (hjk.trans hk)).1⟩



def Earlier (b : ℕ → α) (j : ℕ) : Prop :=
  ∃ l, l < j ∧ b l=b j


def Later (N : ℕ) (a b : ℕ → α) (j : ℕ) : Prop :=
  ∃ k, j < k ∧ k < N ∧ a k=b j

noncomputable def earlierSteps (N : ℕ) (b : ℕ → α) : Finset ℕ := by
  classical
  exact (range N).filter (Earlier b)

noncomputable def laterSteps (N : ℕ) (a b : ℕ → α) : Finset ℕ := by
  classical
  exact (range N).filter (Later N a b)

noncomputable def initialReleaseSteps (N : ℕ) (active : ℕ → Finset α) (b : ℕ → α) : Finset ℕ :=
  ((range N).filter (fun j => b j ∈ active 0)) \ earlierSteps N b

noncomputable def goodSteps (N : ℕ) (active : ℕ → Finset α) (a b : ℕ → α)
    (allReuse : Finset ℕ) : Finset ℕ :=
  range N \ (earlierSteps N b ∪ laterSteps N a b ∪ initialReleaseSteps N active b ∪ allReuse)

omit [DecidableEq α] in
@[simp] theorem mem_earlierSteps {N j : ℕ} {b : ℕ → α} :
    j ∈ earlierSteps N b ↔ j < N ∧ Earlier b j := by
  classical
  simp [earlierSteps]

omit [DecidableEq α] in
@[simp] theorem mem_laterSteps {N j : ℕ} {a b : ℕ → α} :
    j ∈ laterSteps N a b ↔ j < N ∧ Later N a b j := by
  classical
  simp [laterSteps]

@[simp] theorem mem_goodSteps {N j : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    {allReuse : Finset ℕ} :
    j ∈ goodSteps N active a b allReuse ↔
    j < N ∧ ¬ Earlier b j ∧ ¬ Later N a b j ∧ b j ∉ active 0 ∧ j ∉ allReuse := by
  simp only [goodSteps, initialReleaseSteps, mem_sdiff, mem_union, mem_range, mem_filter,
    mem_earlierSteps, mem_laterSteps]
  tauto

private theorem relation_card_le (s t : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hex : ∀ j∈s, ∃ k∈t, rel j k)
    (hinj : ∀ j j' k, rel j k → rel j' k → j=j') : s.card ≤ t.card := by
  classical
  let f (j : ℕ) : ℕ := if h : j∈s then Classical.choose (hex j h) else 0
  have hf (j : ℕ) (hj : j∈s) : f j∈t ∧ rel j (f j) := by
    simpa only [f,dite_eq_left hj] using Classical.choose_spec (hex j hj)
  refine card_le_card_of_injOn f (fun j hj => (hf j hj).1) ?_
  intro j hj j' hj' h
  exact hinj j j' (f j) (hf j hj).2 (h ▸ (hf j' hj').2)



theorem earlierSteps_card_le {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) (allReuse : Finset ℕ)
    (hcover : ∀ k < N, a k ∈ retired active k → k ∈ allReuse) :
    (earlierSteps N b).card ≤ allReuse.card := by
  let rel := fun j k => k < j ∧ a k=b j ∧ ∀ l, k ≤ l → l < j → b l ≠ b j
  refine relation_card_le _ _ rel ?_ ?_
  · intro j hj
    obtain ⟨hjn,l0,hl0,e0⟩ := mem_earlierSteps.mp hj
    let S := (range j).filter fun l => b l=b j
    have hne : S.Nonempty := ⟨l0, mem_filter.mpr ⟨mem_range.mpr hl0,e0⟩⟩
    let l := S.max' hne
    obtain ⟨hl,hlb⟩ := mem_filter.mp (max'_mem S hne)
    have hlj : l < j := mem_range.mp hl
    obtain ⟨k,hlk,hkj,hke⟩ := birth_between_releases v hlj hjn hlb
    refine ⟨k,hcover k (hkj.trans hjn) (birth_is_reuse v hlk (hkj.trans hjn) hke),
      hkj,hke.trans hlb,?_⟩
    intro t hkt htj htb
    have ht : t∈S := mem_filter.mpr ⟨mem_range.mpr htj,htb⟩
    have ht' : t ≤ l := le_max' S t ht
    omega
  · intro j j' k h h'
    obtain ⟨hk,he,hu⟩ := h
    obtain ⟨hk',he',hu'⟩ := h'
    rcases lt_trichotomy j j' with hjj' | hjj' | hjj'
    · exact (hu' j (by omega) hjj' (he.symm.trans he')).elim
    · exact hjj'
    · exact (hu j' (by omega) hjj' (he'.symm.trans he)).elim



theorem laterSteps_card_le {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) (allReuse : Finset ℕ)
    (hcover : ∀ k < N, a k ∈ retired active k → k ∈ allReuse) :
    (laterSteps N a b).card ≤ allReuse.card := by
  let rel := fun j k => j < k ∧ k < N ∧ a k=b j ∧
    ∀ l, j < l → l < k → a l ≠ b j
  refine relation_card_le _ _ rel ?_ ?_
  · intro j hj
    obtain ⟨_,k0,hjk0,hk0,he0⟩ := mem_laterSteps.mp hj
    let S := (range N).filter fun k => j < k ∧ a k=b j
    have hne : S.Nonempty := ⟨k0, mem_filter.mpr ⟨mem_range.mpr hk0,hjk0,he0⟩⟩
    let k := S.min' hne
    obtain ⟨hk,hjk,hke⟩ := mem_filter.mp (min'_mem S hne)
    have hkn : k < N := mem_range.mp hk
    refine ⟨k,hcover k hkn (birth_is_reuse v hjk hkn hke),hjk,hkn,hke,?_⟩
    intro t hjt htk hta
    have ht : t∈S := mem_filter.mpr ⟨mem_range.mpr (htk.trans hkn),hjt,hta⟩
    have ht' : k ≤ t := min'_le S t ht
    omega
  · intro j j' k h h'
    obtain ⟨hk,hkn,he,hu⟩ := h
    obtain ⟨hk',hkn',he',hu'⟩ := h'
    rcases lt_trichotomy j j' with hjj' | hjj' | hjj'
    · obtain ⟨t,hjt,htj',hte⟩ := birth_between_releases v hjj' (hk'.trans hkn') (he.symm.trans he')
      exact (hu t hjt (htj'.trans hk') hte).elim
    · exact hjj'
    · obtain ⟨t,hj't,htj,hte⟩ := birth_between_releases v hjj' (hk.trans hkn) (he'.symm.trans he)
      exact (hu' t hj't (htj.trans hk) hte).elim

theorem initialReleaseSteps_card_le (N : ℕ) (active : ℕ → Finset α) (b : ℕ → α) :
    (initialReleaseSteps N active b).card ≤ (active 0).card := by
  have hm {j : ℕ} (hj : j ∈ initialReleaseSteps N active b) :
      j < N ∧ b j ∈ active 0 ∧ ¬ Earlier b j := by
    have h := mem_sdiff.mp hj
    have h' := mem_filter.mp h.1
    have hjn := mem_range.mp h'.1
    exact ⟨hjn,h'.2, fun he => h.2 (mem_earlierSteps.mpr ⟨hjn,he⟩)⟩
  refine card_le_card_of_injOn b (fun j hj => (hm hj).2.1) ?_
  intro j hj j' hj' e
  rcases lt_trichotomy j j' with h | h | h
  · exact ((hm hj').2.2 ⟨j,h,e⟩).elim
  · exact h
  · exact ((hm hj).2.2 ⟨j',h,e.symm⟩).elim


theorem goodSteps_card {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) (allReuse : Finset ℕ)
    (hcover : ∀ k < N, a k ∈ retired active k → k ∈ allReuse) :
    N - (3*allReuse.card + (active 0).card) ≤ (goodSteps N active a b allReuse).card := by
  have h1 := earlierSteps_card_le v allReuse hcover
  have h2 := laterSteps_card_le v allReuse hcover
  have h3 := initialReleaseSteps_card_le N active b
  let e := earlierSteps N b
  let l := laterSteps N a b
  let i := initialReleaseSteps N active b
  have h4 := card_union_le e l
  have h5 := card_union_le (e∪l) i
  have h6 := card_union_le (e∪l∪i) allReuse
  have h7 := card_sdiff (t := range N) (s := e∪l∪i∪allReuse)
  have h8 := card_le_card (inter_subset_left : (e∪l∪i∪allReuse) ∩ range N ⊆ _)
  rw [card_range] at h7
  change (goodSteps N active a b allReuse).card =
    N - ((e∪l∪i∪allReuse) ∩ range N).card at h7
  dsimp only [e,l,i] at h4 h5 h6 h8 h7
  omega


theorem goodSteps_card_low_reuse {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) (allReuse : Finset ℕ)
    (hcover : ∀ k < N, a k ∈ retired active k → k ∈ allReuse)
    (hr : 4*allReuse.card < N) (hM : 20*(active 0).card ≤ N) :
    (N+4)/5 ≤ (goodSteps N active a b allReuse).card := by
  have h := goodSteps_card v allReuse hcover
  omega


private theorem active_at_birth {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {j : ℕ} (hj : j < N) : a j ∈ active (j+1) := by
  rw [(v j hj).2.2]
  exact mem_insert_self _ _

private theorem persist {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) {p : α} {t s : ℕ} (hst : s ≤ t) (htN : t ≤ N)
    (hnob : ∀ k, s ≤ k → k < t → b k≠p) (hp : p ∈ active s) :
    p ∈ active t := by
  induction t generalizing s with
  | zero =>
      have he : s=0 := by omega
      exact he ▸ hp
  | succ t ih =>
      by_cases hst' : s ≤ t
      · have hp' := ih hst' (by omega) (fun k hsk hkt => hnob k hsk (by omega)) hp
        rw [(v t (by omega)).2.2]
        exact mem_insert_of_mem (mem_erase.mpr ⟨(hnob t hst' (by omega)).symm,hp'⟩)
      · have he : s=t+1 := by omega
        exact he ▸ hp



theorem goodStep_unique_run {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    {allReuse : Finset ℕ} {j : ℕ} (v : Valid N active a b)
    (hj : j ∈ goodSteps N active a b allReuse) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ j < N ∧ j∉allReuse ∧
      ∀ t ≤ N, b j ∈ active t ↔ i ≤ t ∧ t ≤ j := by
  obtain ⟨hjn,hprev,hnext,hinit,hfresh⟩ := mem_goodSteps.mp hj
  obtain ⟨q,_,hqj,hqa⟩ :=
    birth_between v (Nat.zero_le j) (by omega) hinit (v j hjn).1
  have hqp : b j ∈ active (q+1) := hqa ▸ active_at_birth v (hqj.trans hjn)
  refine ⟨q+1,by omega,by omega,hjn,hfresh,?_⟩
  intro t ht
  constructor
  · intro hp
    constructor
    · by_contra h
      have htq : t ≤ q := by omega
      have hpq := persist v htq (by omega)
        (fun k _ hk he => hprev ⟨k,by omega,he⟩) hp
      exact (v q (hqj.trans hjn)).2.1 (hqa.symm ▸ hpq)
    · by_contra h
      have hjt : j+1 ≤ t := by omega
      obtain ⟨k,hjk,hkt,hke⟩ := birth_between v hjt ht (absent_at_next v hjn) hp
      exact hnext ⟨k,by omega,by omega,hke⟩
  · rintro ⟨hqt,htj⟩
    exact persist v hqt ht (fun k _ hkt he => hprev ⟨k,hkt.trans_le htj,he⟩) hqp


theorem many_singleRun_releases {N : ℕ} {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) (allReuse : Finset ℕ)
    (hcover : ∀ k < N, a k ∈ retired active k → k ∈ allReuse)
    (hr : 4*allReuse.card < N) (hM : 20*(active 0).card ≤ N) :
    ∃ J : Finset ℕ, (N+4)/5 ≤ J.card ∧
      ∀ j ∈ J, ∃ i, 1 ≤ i ∧ i ≤ j ∧ j < N ∧ j∉allReuse ∧
        ∀ t ≤ N, b j ∈ active t ↔ i ≤ t ∧ t ≤ j := by
  refine ⟨goodSteps N active a b allReuse, goodSteps_card_low_reuse v allReuse hcover hr hM,?_⟩
  exact fun _ hj => goodStep_unique_run v hj


section D8Arithmetic

variable {F : Type*} [Field F]

def det {R : Type*} [CommRing R] (x y : R × R) : R := x.1*y.2-x.2*y.1

def mixed {R : Type*} [CommRing R] (x y : R × R) : R := x.1*y.2+x.2*y.1

def axisCoordinates (v w x : F × F) : F × F := (det x w, det v x)

theorem exists_det_one {v : F × F} (hv : v ≠ (0,0)) : ∃ w, det v w=1 := by
  by_cases ha : v.1=0
  · have hb : v.2 ≠ 0 := by
      intro e
      exact hv (Prod.ext ha e)
    exact ⟨(-v.2⁻¹, 0), by simp [det,hb]⟩
  · exact ⟨(0, v.1⁻¹), by simp [det,ha]⟩

theorem det_axisCoordinates {v w x y : F × F} (hw : det v w=1) :
    det (axisCoordinates v w x) (axisCoordinates v w y) = det x y := by
  calc
    _ = det v w * det x y := by simp only [axisCoordinates,det]; ring
    _ = _ := by rw [hw, one_mul]



theorem axis_mixed_eq {u v w x y : F × F} (hbasis : det u v=1) (hx : det u w=0) :
    let w' := axisCoordinates u v w
    let x' := axisCoordinates u v x
    let y' := axisCoordinates u v y
    mixed w' (x'.1-y'.1,x'.2-y'.2) = det w x-det w y := by
  dsimp
  rw [← det_axisCoordinates (x := w) (y := x) hbasis,
    ← det_axisCoordinates (x := w) (y := y) hbasis]
  change det w v * (det u x - det u y) + det u w * (det x v - det y v) =
    det w v * det u x - det u w * det x v -
      (det w v * det u y - det u w * det y v)
  rw [hx]
  ring


theorem endpoint_det_sum {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (G D : ℕ → F)
    (hzero : ∀ k∈Icc i j, G k=0) :
    (∑ k ∈ Icc i j, (G (k-1)-G (k+1))/D k) =
      G (i-1)/D i - G (j+1)/D j := by
  have hleft : (∑ k ∈ Icc i j, G (k-1)/D k) = G (i-1)/D i := by
    refine sum_eq_single i ?_ (fun h => (h (mem_Icc.mpr ⟨le_rfl,hij⟩)).elim)
    intro k hk hki
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
    simp [hzero (k-1) (mem_Icc.mpr ⟨by omega,by omega⟩)]
  have hright : (∑ k ∈ Icc i j, G (k+1)/D k) = G (j+1)/D j := by
    refine sum_eq_single j ?_ (fun h => (h (mem_Icc.mpr ⟨hij,le_rfl⟩)).elim)
    intro k hk hkj
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
    simp [hzero (k+1) (mem_Icc.mpr ⟨by omega,by omega⟩)]
  simp_rw [sub_div, sum_sub_distrib, hleft, hright]



theorem forced_fresh_residue {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (G D : ℕ → F) (z : ℕ → F × F) (u v : F × F) (C a : F)
    (hbasis : det u v=1)
    (hline : ∀ k∈Icc i j, det u (z k)=0)
    (hzero : ∀ k∈Icc i j, G k=0)
    (hedge : ∀ k, i-1 ≤ k → k ≤ j → det (z k) (z (k+1))=G k-G (k+1))
    (hnz1 : D i≠0) (hnz2 : D j≠0) (hC : C≠0)
    (ha : G (j+1)=C*a)
    (hmixed : (∑ k ∈ Icc i j,
      mixed (axisCoordinates u v (z k))
        ((axisCoordinates u v (z (k+1))).1-(axisCoordinates u v (z (k-1))).1,
          (axisCoordinates u v (z (k+1))).2-(axisCoordinates u v (z (k-1))).2) / D k) = 0) :
    a = G (i-1)*D j / (D i*C) := by
  have h : (∑ k ∈ Icc i j, (G (k-1)-G (k+1))/D k) = 0 := by
    rw [← hmixed]
    symm
    apply sum_congr rfl
    intro k hk
    obtain ⟨hl,hh⟩ := mem_Icc.mp hk
    rw [axis_mixed_eq hbasis (hline k hk), hedge k (by omega) hh]
    have he : det (z (k-1)) (z k) = G (k-1) - G k := by
      simpa only [show k-1+1=k by omega] using hedge (k-1) (by omega) (by omega)
    have hs : det (z k) (z (k-1)) = -(G (k-1)-G k) := by
      rw [← he]
      simp only [det]
      ring
    rw [hs]
    ring
  rw [endpoint_det_sum hi hij G D hzero, sub_eq_zero] at h
  have he := (div_eq_div_iff hnz1 hnz2).mp h
  rw [ha] at he
  apply (eq_div_iff (mul_ne_zero hnz1 hC)).mpr
  calc
    _ = (C*a)*D i := by ring
    _ = _ := he.symm





theorem local_reduce_zero_sum (p : ℕ) (hp : 0 < p) (hpF : (p:F)=0)
    (s t : Finset ℕ) (ht : t ⊆ s) (G D : ℕ → ℕ) (n : ℕ → ℤ)
    (hG : ∀ k∈s, G k = (if k∈t then p else 1)*D k)
    (hD : ∀ k∈s, (D k:F)≠0)
    (hQ : (∑ k∈s, (n k:ℚ)/(G k:ℚ)) = 0) :
    (∑ k∈t, (n k:F)/(D k:F)) = 0 := by
  let C : ℕ := ∏ k∈s, D k
  let W (k : ℕ) : ℕ := (if k∈t then 1 else p)*(C/D k)
  have hCD (k : ℕ) (hk : k∈s) : C/D k * D k=C :=
    Nat.div_mul_cancel (dvd_prod_of_mem D hk)
  have hDF (k : ℕ) (hk : k∈s) : 0 < D k := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hD k hk (by simp [h])
  have hWG (k : ℕ) (hk : k∈s) : W k * G k = p*C := by
    dsimp only [W]
    rw [hG k hk]
    by_cases h : k∈t
    · simp only [h, ite_true, one_mul]
      calc
        _ = p*(C/D k*D k) := by ac_rfl
        _ = _ := by rw [hCD k hk]
    · simp [h, mul_assoc, hCD k hk]
  have hGpos (k : ℕ) (hk : k∈s) : 0 < G k := by
    rw [hG k hk]
    split
    · exact Nat.mul_pos hp (hDF k hk)
    · exact Nat.mul_pos Nat.one_pos (hDF k hk)
  have hclearQ : (∑ k∈s, (W k:ℚ)*(n k:ℚ))=0 := by
    calc
      _ = ((p:ℚ)*(C:ℚ))*∑ k∈s, (n k:ℚ)/(G k:ℚ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        have hq : (W k:ℚ)*(G k:ℚ) = (p:ℚ)*(C:ℚ) := by
          exact_mod_cast hWG k hk
        have hgq : (G k:ℚ)≠0 := by exact_mod_cast (hGpos k hk).ne'
        rw [← hq]
        field_simp
      _ = _ := by rw [hQ, mul_zero]
  have hclearZ : (∑ k∈s, (W k:ℤ)*(n k))=0 := by exact_mod_cast hclearQ
  have hclearF := congrArg (fun x : ℤ => (x:F)) hclearZ
  push_cast at hclearF
  have hC : (C:F)≠0 := by
    dsimp [C]
    push_cast
    exact prod_ne_zero_iff.mpr hD
  apply (mul_eq_zero.mp ?_).resolve_left hC
  calc
    (C:F)*(∑ k∈t, (n k:F)/(D k:F)) =
      ∑ k∈t, (W k:F)*(n k:F) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        have hd := hD k (ht hk)
        have hcast : ((C/D k:ℕ):F)*(D k:F)=(C:F) := by rw [← Nat.cast_mul, hCD k (ht hk)]
        rw [← hcast]
        simp [W,hk]
        field_simp
    _ = ∑ k∈s, (W k:F)*(n k:F) := by
      apply sum_subset ht
      intro k _ hk
      simp [W,hk,hpF]
    _ = 0 := hclearF





theorem mixed_after_basis_zero (t : Finset ℕ) (D : ℕ → F) (u v : F × F)
    (x y : ℕ → F × F)
    (hxx : (∑ k∈t, ((x k).1*(y k).1)/D k)=0)
    (hxy : (∑ k∈t, mixed (x k) (y k)/D k)=0)
    (hyy : (∑ k∈t, ((x k).2*(y k).2)/D k)=0) :
    (∑ k∈t, mixed (axisCoordinates u v (x k)) (axisCoordinates u v (y k))/D k)=0 := by
  let A := -2*v.2*u.2
  let B := v.2*u.1+v.1*u.2
  let C := -2*v.1*u.1
  have h (k : ℕ) :
      mixed (axisCoordinates u v (x k)) (axisCoordinates u v (y k)) =
      A*((x k).1*(y k).1)+B*mixed (x k) (y k)+C*((x k).2*(y k).2) := by
    simp only [A,B,C,axisCoordinates,det,mixed]
    ring
  have hd (k : ℕ) :
      mixed (axisCoordinates u v (x k)) (axisCoordinates u v (y k))/D k =
      A*(((x k).1*(y k).1)/D k)+B*(mixed (x k) (y k)/D k)+
        C*(((x k).2*(y k).2)/D k) := by
    rw [h,add_div,add_div,mul_div_assoc A,mul_div_assoc B,mul_div_assoc C]
  simp_rw [hd,sum_add_distrib]
  rw [← mul_sum t _ A, ← mul_sum t _ B, ← mul_sum t _ C, hxx, hxy, hyy]
  simp

end D8Arithmetic

section CoefficientTransfer


def quadPair {R : Type*} [CommRing R] (x y : R × R) (m : Fin 3) : R :=
  if m=0 then x.1*y.1 else if m=1 then x.1*y.2+x.2*y.1 else x.2*y.2

theorem quadPair_sub {R : Type*} [CommRing R] (x y z : R × R) (m : Fin 3) :
    quadPair x y m - quadPair x z m =
      quadPair x (y.1-z.1,y.2-z.2) m := by
  unfold quadPair
  split_ifs <;> dsimp <;> ring

def castPosition {F : Type*} [Field F] (x : ℤ × ℤ) : F × F := (x.1,x.2)

theorem cast_quadPair {F : Type*} [Field F] (x y : ℤ × ℤ) (m : Fin 3) :
    ((quadPair x y m:ℤ):F) = quadPair (castPosition x) (castPosition y) m := by
  unfold quadPair castPosition
  split_ifs <;> push_cast <;> rfl



theorem edge_to_vertices {R : Type*} [CommRing R] (N : ℕ) (w f : ℕ → R) :
    (∑ k∈range N, (w k-w (k+1))*f k) =
      ∑ k∈range (N+1), w k*((if k < N then f k else 0)-(if 0 < k then f (k-1) else 0)) := by
  have hA : (∑ k∈range (N+1), w k*(if k < N then f k else 0)) =
      ∑ k∈range N, w k*f k := by
    rw [sum_range_succ]
    simp only [lt_irrefl, ite_false, mul_zero, add_zero]
    apply sum_congr rfl
    intro k hk
    rw [ite_eq_left (mem_range.mp hk)]
  have hB : (∑ k∈range (N+1), w k*(if 0 < k then f (k-1) else 0)) =
      ∑ k∈range N, w (k+1)*f k := by
    rw [sum_range_succ']
    simp
  simp_rw [sub_mul,mul_sub,sum_sub_distrib,hA,hB]

variable {F : Type*} [Field F]



theorem mixed_transfer_zero {i j N : ℕ} (hi : 0 < i) (hj : j < N)
    (p : ℕ) (hp : 0 < p) (hpF : (p:F)=0)
    (G D : ℕ → ℕ) (z : ℕ → ℤ × ℤ) (u v : F × F)
    (hG : ∀ k ≤ N, G k = (if k∈Icc i j then p else 1)*D k)
    (hD : ∀ k ≤ N, (D k:F)≠0)
    (hQ : ∀ m : Fin 3, (∑ k∈range N, ((G k:ℚ)⁻¹-(G (k+1):ℚ)⁻¹)*
      ((quadPair (z k) (z (k+1)) m:ℤ):ℚ))=0) :
    let w : ℕ → F × F := fun k => castPosition (z k)
    (∑ k∈Icc i j, mixed (axisCoordinates u v (w k))
      ((axisCoordinates u v (w (k+1))).1-(axisCoordinates u v (w (k-1))).1,
        (axisCoordinates u v (w (k+1))).2-(axisCoordinates u v (w (k-1))).2)/(D k:F))=0 := by
  dsimp only
  let w : ℕ → F × F := fun k => castPosition (z k)
  let d : ℕ → F × F := fun k => ((w (k+1)).1-(w (k-1)).1,(w (k+1)).2-(w (k-1)).2)
  have ht : Icc i j ⊆ range (N+1) := by
    intro k hk
    have hl := (mem_Icc.mp hk).2
    exact mem_range.mpr (by omega)
  have hred (m : Fin 3) : (∑ k∈Icc i j, quadPair (w k) (d k) m/(D k:F))=0 := by
    let f (k : ℕ) : ℤ := quadPair (z k) (z (k+1)) m
    let n (k : ℕ) : ℤ := (if k < N then f k else 0)-(if 0 < k then f (k-1) else 0)
    have hn (k : ℕ) :
        (n k:ℚ)/(G k:ℚ) = (G k:ℚ)⁻¹*
          ((if k < N then (f k:ℚ) else 0)-(if 0 < k then (f (k-1):ℚ) else 0)) := by
      by_cases h1 : k < N <;> by_cases h2 : 0 < k <;>
        simp [n,h1,h2,div_eq_mul_inv,mul_comm]
    have hvertex : (∑ k∈range (N+1), (n k:ℚ)/(G k:ℚ))=0 := by
      simp_rw [hn]
      rw [← edge_to_vertices]
      exact hQ m
    calc
      _ = ∑ k∈Icc i j, (n k:F)/(D k:F) := by
        apply sum_congr rfl
        intro k hk
        obtain ⟨hil,hjk⟩ := mem_Icc.mp hk
        have hkN : k < N := hjk.trans_lt hj
        have hkP : 0 < k := hi.trans_le hil
        have hts : k-1+1=k := by omega
        simp only [n, ite_eq_left hkN, ite_eq_left hkP, Int.cast_sub, f, hts, cast_quadPair]
        change quadPair (w k) (d k) m/(D k:F) =
          (quadPair (w k) (w (k+1)) m - quadPair (w (k-1)) (w k) m)/(D k:F)
        have hcomm : quadPair (w (k-1)) (w k) m=quadPair (w k) (w (k-1)) m := by
          unfold quadPair
          split_ifs <;> ring
        rw [hcomm,quadPair_sub]
      _ = 0 := local_reduce_zero_sum p hp hpF _ _ ht G D n
        (fun k hk => hG k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
        (fun k hk => hD k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
        hvertex
  have h0 : (∑ k∈Icc i j, mixed (axisCoordinates u v (w k))
      (axisCoordinates u v (d k))/(D k:F))=0 := by
    apply mixed_after_basis_zero
    · simpa [quadPair] using hred 0
    · simpa [quadPair,mixed] using hred 1
    · simpa [quadPair] using hred 2
  convert h0 using 1
  apply sum_congr rfl
  intro k _
  simp only [d,w,axisCoordinates,det]
  congr 2; ring_nf


theorem cast_det (x y : ℤ × ℤ) :
    ((det x y:ℤ):F) = det (castPosition x) (castPosition y) := by
  simp [det,castPosition]



theorem rational_zero_forces_fresh_residue {i j N : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j < N)
    (p : ℕ) (hp : 0 < p) (hpF : (p:F)=0)
    (G D : ℕ → ℕ) (z : ℕ → ℤ × ℤ) (u : F × F) (C a : F)
    (hu : u ≠ (0,0))
    (hline : ∀ k∈Icc i j, det u (castPosition (z k)) = 0)
    (hG : ∀ k ≤ N, G k = (if k∈Icc i j then p else 1)*D k)
    (hD : ∀ k ≤ N, (D k:F)≠0)
    (hQ : ∀ m : Fin 3, (∑ k∈range N, ((G k:ℚ)⁻¹-(G (k+1):ℚ)⁻¹)*
      ((quadPair (z k) (z (k+1)) m:ℤ):ℚ))=0)
    (hedge : ∀ k < N, det (z k) (z (k+1)) = (G k:ℤ)-(G (k+1):ℤ))
    (hC : C≠0) (ha : (G (j+1):F)=C*a) :
    a = (G (i-1):F)*(D j:F) / ((D i:F)*C) := by
  obtain ⟨v,hv⟩ := exists_det_one hu
  apply forced_fresh_residue hi hij (fun k => (G k:F)) (fun k => (D k:F))
    (fun k => castPosition (z k)) u v C a hv hline
  · intro k hk
    have hkn : k ≤ N := (mem_Icc.mp hk).2.trans hj.le
    simp [hG k hkn,hk,hpF]
  · intro k _ hkj
    have hz := hedge k (hkj.trans_lt hj)
    have hcast := congrArg (fun n : ℤ => (n:F)) hz
    simpa [cast_det] using hcast
  · exact hD i (hij.trans hj.le)
  · exact hD j hj.le
  · exact hC
  · exact ha
  · exact mixed_transfer_zero hi hj p hp hpF G D z u v hG hD hQ

end CoefficientTransfer

end SmoothPred.D6
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.D6



theorem dyadic_residue_card {s : Finset ℕ} {Z p r : ℕ}
    (_hZ : 0 < Z)
    (hbox : ∀ n∈s, Z ≤ n ∧ n<2*Z)
    (hres : ∀ n∈s, n ≡ r [MOD p]) :
    s.card ≤ Z/p+1 := by
  have h : s.card ≤ (range (Z/p+1)).card := by
    refine card_le_card_of_injOn (fun n => (n-Z)/p) ?_ ?_
    · intro n hn
      have hs := hbox n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro m hm n hn hq
      change (m-Z)/p=(n-Z)/p at hq
      have hmZ := (hbox m hm).1
      have hnZ := (hbox n hn).1
      have hr : m-Z ≡ n-Z [MOD p] :=
        Nat.ModEq.sub hmZ hnZ ((hres m hm).trans (hres n hn).symm) (Nat.ModEq.refl _)
      change (m-Z) % p=(n-Z) % p at hr
      have he : m-Z=n-Z := calc
        m-Z = p*((m-Z)/p)+(m-Z) % p := (Nat.div_add_mod _ _).symm
        _ = p*((n-Z)/p)+(n-Z) % p := by rw [hq,hr]
        _ = n-Z := Nat.div_add_mod _ _
      omega
  simpa using h

section OrderedField
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]



theorem dyadic_residue_weight {s : Finset ℕ} {Z p r : ℕ}
    (hZ : 0 < Z) (hp : 0 < p)
    (hbox : ∀ n∈s, Z ≤ n ∧ n<2*Z)
    (hres : ∀ n∈s, n ≡ r [MOD p]) :
    (∑ n∈s, (n:F)⁻¹) ≤ (Z:F)⁻¹+(p:F)⁻¹ := by
  have hz : 0<(Z:F) := Nat.cast_pos.mpr hZ
  have hp' : 0<(p:F) := Nat.cast_pos.mpr hp
  have hc : (s.card:F) ≤ ((Z/p:ℕ):F)+1 := by
    exact_mod_cast dyadic_residue_card hZ hbox hres
  have hdiv : ((Z/p:ℕ):F) ≤ (Z:F)/(p:F) := by
    rw [le_div_iff₀ hp', ← Nat.cast_mul]
    exact_mod_cast Nat.div_mul_le_self Z p
  calc
    _ ≤ ∑ _n∈s, (Z:F)⁻¹ := by
      apply sum_le_sum
      intro n hn
      exact inv_anti₀ hz (Nat.cast_le.mpr (hbox n hn).1)
    _ = (s.card:F)*(Z:F)⁻¹ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((Z:F)/(p:F)+1)*(Z:F)⁻¹ :=
      mul_le_mul_of_nonneg_right (hc.trans (add_le_add hdiv le_rfl)) (inv_nonneg.mpr hz.le)
    _ = _ := by field_simp; ring



theorem weighted_cover_le {α β : Type*} [DecidableEq β]
    (T : Finset α) (B : α → Finset β) (S : Finset β) (w : β → F)
    (hw : ∀ x, 0 ≤ w x) (hcover : ∀ x∈S, ∃ j∈T, x∈B j) :
    (∑ x∈S, w x) ≤ ∑ j∈T, ∑ x∈B j, w x := by
  classical
  have h1 : (∑ x∈S,w x) ≤ ∑ x∈T.biUnion B,w x :=
    sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_biUnion.mpr (hcover x hx)) (fun x _ _ => hw x)
  refine h1.trans ?_
  clear hcover h1
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hnot ih =>
      rw [biUnion_insert,sum_insert hnot]
      have hunion : (∑ x∈B j ∪ (T.biUnion B),w x) ≤
          (∑ x∈B j,w x)+(∑ x∈(T.biUnion B),w x) := by
        rw [←sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun x _ => hw x)
      exact hunion.trans (add_le_add le_rfl ih)

private theorem mem_some_dyadic {B m R : ℕ} (hB : B ≤ m) (hu : m < B*2^R) :
    ∃ k < R, B*2^k ≤ m ∧ m<2*(B*2^k) := by
  induction R with
  | zero => simp at hu; omega
  | succ R ih =>
      by_cases h : m < B*2^R
      · obtain ⟨k,hk,hl,hh⟩ := ih h
        exact ⟨k,by omega,hl,hh⟩
      · refine ⟨R,by omega,by omega,?_⟩
        simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hu


theorem dyadic_inv_sum_add {B : ℕ} (hB : 0 < B) (R : ℕ) :
    (∑ k∈range R, ((B*2^k:ℕ):F)⁻¹) + 2/((B*2^R:ℕ):F) = 2/(B:F) := by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [sum_range_succ]
      have hBD : (0:F)<((B*2^R:ℕ):F) := Nat.cast_pos.mpr (by positivity)
      have he : ((B*2^(R+1):ℕ):F)=((B*2^R:ℕ):F)*2 := by simp [pow_succ,mul_assoc]
      rw [he,add_assoc]
      have hloc : ((B*2^R:ℕ):F)⁻¹ + 2/(((B*2^R:ℕ):F)*2) = 2/((B*2^R:ℕ):F) := by
        field_simp [hBD.ne']; ring
      rw [hloc,ih]



theorem band_residue_weight {s : Finset ℕ} {B p r bins : ℕ}
    (hB : 0 < B) (hp : 0 < p)
    (hbox : ∀ n∈s, B ≤ n ∧ n < B*2^bins)
    (hres : ∀ n∈s, n ≡ r [MOD p]) :
    (∑ n∈s, (n:F)⁻¹) ≤ 2/(B:F)+(bins:F)/(p:F) := by
  let box (k : ℕ) : Finset ℕ := s.filter fun n => B*2^k ≤ n ∧ n<2*(B*2^k)
  have hcover : ∀ x∈s, ∃ k∈range bins, x∈box k := by
    intro x hx
    obtain ⟨k,hk,hl,hu⟩ := mem_some_dyadic (hbox x hx).1 (hbox x hx).2
    exact ⟨k,mem_range.mpr hk,mem_filter.mpr ⟨hx,hl,hu⟩⟩
  have H := weighted_cover_le (F := F) (range bins) box s (fun n => (n:F)⁻¹)
    (fun n => inv_nonneg.mpr (Nat.cast_nonneg _)) hcover
  refine H.trans ?_
  calc
    _ ≤ ∑ k∈range bins, (((B*2^k:ℕ):F)⁻¹+(p:F)⁻¹) := by
      apply sum_le_sum
      intro k _
      apply dyadic_residue_weight (r := r) (by positivity) hp
      · exact fun n hn => (mem_filter.mp hn).2
      · exact fun n hn => hres n (mem_filter.mp hn).1
    _ = (∑ k∈range bins, ((B*2^k:ℕ):F)⁻¹)+(bins:F)/(p:F) := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ _ := by
      have hG := dyadic_inv_sum_add (F := F) hB bins
      have hlast : 0≤(2:F)/((B*2^bins:ℕ):F) := by positivity
      have hh : (∑ k∈range bins, ((B*2^k:ℕ):F)⁻¹) ≤ 2/(B:F) := by linarith
      exact add_le_add hh le_rfl



theorem band_residue_normalized_weight {s : Finset ℕ} {B p r bins : ℕ} {V : F}
    (hB : 0 < B) (hp : 0 < p) (hV : 0 < V)
    (hbox : ∀ n∈s, B ≤ n ∧ n < B*2^bins)
    (hres : ∀ n∈s, n ≡ r [MOD p]) :
    (∑ n∈s, ((n:F)*V)⁻¹) ≤ (2/(B:F)+(bins:F)/(p:F))/V := by
  have h (n : ℕ) : ((n:F)*V)⁻¹=(n:F)⁻¹/V := by
    simp [mul_inv_rev,div_eq_mul_inv,mul_comm]
  simp_rw [h,div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [div_eq_mul_inv] using band_residue_weight (F := F) hB hp hbox hres)
    (inv_nonneg.mpr hV.le)

variable {σ : Type*}




def chronologicalMass (next : ℕ → σ → Finset σ) (w : ℕ → σ → σ → F) :
    (n t : ℕ) → σ → F
  | 0, _, _ => 1
  | n+1, t, s => ∑ v∈next t s, w t s v * chronologicalMass next w n (t+1) v


theorem chronologicalMass_le_prod (next : ℕ → σ → Finset σ) (w : ℕ → σ → σ → F)
    (u : ℕ → F) (hw : ∀ k s v, 0 ≤ w k s v) (hu : ∀ k, 0 ≤ u k)
    (n t : ℕ) (s : σ)
    (hrows : ∀ k < t+n, ∀ x, (∑ v∈next k x,w k x v) ≤ u k) :
    chronologicalMass next w n t s ≤ ∏ j∈range n, u (t+j) := by
  induction n generalizing t s with
  | zero => simp [chronologicalMass]
  | succ n ih =>
      let P := ∏ j∈range n, u ((t+1)+j)
      have hP : 0 ≤ P := prod_nonneg (fun i _ => hu _)
      have hrows' : ∀ k < t+1+n, ∀ x, (∑ v∈next k x,w k x v) ≤ u k :=
        fun k hk x => hrows k (by omega) x
      calc
        _ ≤ ∑ v∈next t s, w t s v * P := by
          apply sum_le_sum
          intro v _
          exact mul_le_mul_of_nonneg_left (ih (t+1) v hrows') (hw _ _ _)
        _ = (∑ v∈next t s,w t s v)*P := by rw [sum_mul]
        _ ≤ u t*P := mul_le_mul_of_nonneg_right (hrows t (by omega) s) hP
        _ = _ := by
          rw [prod_range_succ']
          simp only [Nat.add_zero,P]
          rw [mul_comm]
          congr 1
          apply prod_congr rfl
          intro k _
          congr 1
          omega



def maskedNext (J : Finset ℕ) (next : ℕ → σ → Finset σ)
    (test : ℕ → σ → σ → Bool) (k : ℕ) (s : σ) : Finset σ :=
  if k∈J then (next k s).filter (fun v => test k s v = true) else next k s


theorem masked_chronologicalMass_le
    (next : ℕ → σ → Finset σ) (w : ℕ → σ → σ → F)
    (test : ℕ → σ → σ → Bool) (N : ℕ) (s : σ) (J : Finset ℕ)
    (hJ : J ⊆ range N) {C δ : F} (hC : 0 ≤ C) (hd : 0≤δ)
    (hw : ∀ k x v, 0 ≤ w k x v)
    (hfree : ∀ k < N, ∀ x, (∑ v∈next k x,w k x v)≤ C)
    (hforced : ∀ k < N, ∀ x,
      (∑ v∈(next k x).filter (fun v => test k x v = true),w k x v) ≤ C*δ) :
    chronologicalMass (maskedNext J next test) w N 0 s ≤ C^N*δ^J.card := by
  let u (k : ℕ) := C*(if k∈J then δ else 1)
  have hu (k : ℕ) : 0 ≤ u k := by
    dsimp [u]
    split
    · exact mul_nonneg hC hd
    · exact mul_nonneg hC zero_le_one
  have hrows : ∀ k<0+N, ∀ x, (∑ v∈maskedNext J next test k x,w k x v) ≤ u k := by
    intro k hk x
    have hkn : k < N := by omega
    by_cases h : k∈J
    · simpa [u,maskedNext,h] using hforced k hkn x
    · simpa [u,maskedNext,h] using hfree k hkn x
  calc
    _ ≤ ∏ k∈range N, u (0+k) :=
      chronologicalMass_le_prod _ _ _ hw hu N 0 s hrows
    _ = C^N*δ^J.card := by
      simp only [Nat.zero_add,u]
      rw [prod_mul_distrib,prod_const,card_range,prod_ite_mem,inter_eq_right.mpr hJ,prod_const]



theorem enumerated_mask_mass_le
    (next : ℕ → σ → Finset σ) (w : ℕ → σ → σ → F)
    (test : ℕ → σ → σ → Bool) (N q : ℕ) (s : σ)
    {C δ : F} (hC : 0 ≤ C) (hd : 0≤δ)
    (hw : ∀ k x v, 0 ≤ w k x v)
    (hfree : ∀ k < N, ∀ x, (∑ v∈next k x,w k x v)≤ C)
    (hforced : ∀ k < N, ∀ x,
      (∑ v∈(next k x).filter (fun v => test k x v = true),w k x v) ≤ C*δ) :
    (∑ J∈(range N).powersetCard q, chronologicalMass (maskedNext J next test) w N 0 s) ≤
      (2:F)^N * (C^N*δ^q) := by
  have hcard : ((range N).powersetCard q).card ≤ 2^N := by
    calc
      _ ≤ ((range N).powerset).card := card_le_card (fun _ hJ => mem_powerset.mpr (mem_powersetCard.mp hJ).1)
      _ = _ := by simp
  calc
    _ ≤ ∑ _J∈(range N).powersetCard q, C^N*δ^q := by
      apply sum_le_sum
      intro J hJ
      obtain ⟨hsub,hq⟩ := mem_powersetCard.mp hJ
      simpa [hq] using
        masked_chronologicalMass_le next w test N s J hsub hC hd hw hfree hforced
    _ = (((range N).powersetCard q).card:F)*(C^N*δ^q) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (mul_nonneg (pow_nonneg hC _) (pow_nonneg hd _))




def PrefixPath (σ : Type*) : ℕ → Type _
  | 0 => PUnit
  | n+1 => Σ _ : σ, PrefixPath σ n

def rootedPaths (next : ℕ → σ → Finset σ) :
    (n t : ℕ) → σ → Finset (PrefixPath σ n)
  | 0, _, _ => {PUnit.unit}
  | n+1, t, s => (next t s).sigma fun v => rootedPaths next n (t+1) v

def chronologicalWeight (w : ℕ → σ → σ → F) :
    (n t : ℕ) → σ → PrefixPath σ n → F
  | 0, _, _, _ => 1
  | n+1, t, s, ⟨v, tail⟩ => w t s v * chronologicalWeight w n (t+1) v tail

theorem chronologicalWeight_nonneg (w : ℕ → σ → σ → F)
    (hw : ∀ k x v, 0 ≤ w k x v) :
    ∀ n t s (γ : PrefixPath σ n), 0 ≤ chronologicalWeight w n t s γ := by
  intro n
  induction n with
  | zero => intros; exact zero_le_one
  | succ n ih =>
      intro t s γ
      obtain ⟨v,tail⟩ := γ
      exact mul_nonneg (hw _ _ _) (ih _ _ _)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem chronologicalMass_eq_sum_paths (next : ℕ → σ → Finset σ)
    (w : ℕ → σ → σ → F) (n t : ℕ) (s : σ) :
    chronologicalMass next w n t s =
      ∑ γ∈rootedPaths next n t s, chronologicalWeight w n t s γ := by
  induction n generalizing t s with
  | zero =>
      change 1 = ∑ _x∈({PUnit.unit}:Finset PUnit), (1:F)
      rw [sum_singleton]
  | succ n ih =>
      change (∑ v∈next t s,w t s v * chronologicalMass next w n (t+1) v) =
        ∑ γ∈(next t s).sigma (fun v => rootedPaths next n (t+1) v),
          w t s γ.1 * chronologicalWeight w n (t+1) γ.1 γ.2
      rw [sum_sigma]
      apply sum_congr rfl
      intro v _
      change w t s v * chronologicalMass next w n (t+1) v =
        ∑ tail∈rootedPaths next n (t+1) v, w t s v * chronologicalWeight w n (t+1) v tail
      rw [ih,mul_sum]

def markedPrefixSteps (test : ℕ → σ → σ → Bool) :
    (n t : ℕ) → σ → PrefixPath σ n → Finset ℕ
  | 0, _, _, _ => ∅
  | n+1, t, s, ⟨v,tail⟩ =>
    if test t s v = true then insert t (markedPrefixSteps test n (t+1) v tail)
    else markedPrefixSteps test n (t+1) v tail

theorem markedPrefixSteps_bounds (test : ℕ → σ → σ → Bool) :
    ∀ n t s (γ : PrefixPath σ n) k,
      k ∈ markedPrefixSteps test n t s γ → t ≤ k ∧ k < t+n := by
  intro n
  induction n with
  | zero => intros; simp [markedPrefixSteps] at *
  | succ n ih =>
      intro t s γ k hk
      obtain ⟨v,tail⟩ := γ
      change k ∈ (if test t s v = true then insert t (markedPrefixSteps test n (t+1) v tail)
        else markedPrefixSteps test n (t+1) v tail) at hk
      split at hk
      · rcases mem_insert.mp hk with h | h
        · omega
        · have := ih _ _ _ _ h
          omega
      · have := ih _ _ _ _ hk
        omega



theorem in_masked_paths (next : ℕ → σ → Finset σ) (test : ℕ → σ → σ → Bool) (J : Finset ℕ) :
    ∀ n t s (γ : PrefixPath σ n), γ ∈ rootedPaths next n t s →
      (∀ k ∈ J, t ≤ k → k < t+n → k∈markedPrefixSteps test n t s γ) →
      γ∈rootedPaths (maskedNext J next test) n t s := by
  intro n
  induction n with
  | zero => intro t s γ hg _; exact hg
  | succ n ih =>
      intro t s γ hg hmarks
      obtain ⟨v,tail⟩ := γ
      change (⟨v,tail⟩ : Sigma (fun _ : σ => PrefixPath σ n)) ∈
        (next t s).sigma (fun v => rootedPaths next n (t+1) v) at hg
      obtain ⟨hv,htail⟩ := mem_sigma.mp hg
      apply mem_sigma.mpr
      constructor
      · by_cases ht : t ∈ J
        · rw [maskedNext,ite_eq_left ht,mem_filter]
          refine ⟨hv,?_⟩
          by_contra hno
          have hcurrent := hmarks t ht le_rfl (by omega)
          have htailmark : t∈markedPrefixSteps test n (t+1) v tail := by
            simpa [markedPrefixSteps,hno] using hcurrent
          have hb := (markedPrefixSteps_bounds test _ _ _ _ _ htailmark).1
          omega
        · simpa [maskedNext,ht] using hv
      · apply ih (t+1) v tail htail
        intro k hk htk hkn
        have h := hmarks k hk (by omega) (by omega)
        have htne : k≠t := by omega
        by_cases htest : test t s v = true
        · simpa [markedPrefixSteps,htest,htne] using h
        · simpa [markedPrefixSteps,htest] using h



theorem successful_path_mass_le
    (next : ℕ → σ → Finset σ) (w : ℕ → σ → σ → F)
    (test : ℕ → σ → σ → Bool) {N q : ℕ} (s : σ) (S : Finset (PrefixPath σ N))
    {C δ : F} (hC : 0 ≤ C) (hd : 0≤δ)
    (hw : ∀ k x v, 0 ≤ w k x v)
    (hfree : ∀ k < N, ∀ x, (∑ v∈next k x,w k x v)≤ C)
    (hforced : ∀ k < N, ∀ x,
      (∑ v∈(next k x).filter (fun v => test k x v = true),w k x v) ≤ C*δ)
    (hvalid : S ⊆ rootedPaths next N 0 s)
    (hgood : ∀ γ∈S, q≤(markedPrefixSteps test N 0 s γ).card) :
    (∑ γ∈S,chronologicalWeight w N 0 s γ) ≤ (2:F)^N*(C^N*δ^q) := by
  classical
  let U := (range N).powersetCard q
  let B (J : Finset ℕ) := rootedPaths (maskedNext J next test) N 0 s
  have hcover : ∀ γ∈S, ∃ J∈U, γ∈B J := by
    intro γ hγ
    obtain ⟨J,hJsub,hJcard⟩ := exists_subset_card_eq (hgood γ hγ)
    have hJrange : J⊆range N := by
      intro k hk
      have hb := (markedPrefixSteps_bounds test _ _ _ _ _ (hJsub hk)).2
      exact mem_range.mpr (by omega)
    exact ⟨J, mem_powersetCard.mpr ⟨hJrange,hJcard⟩,
      in_masked_paths next test J _ _ _ γ (hvalid hγ) (fun k hk _ _ => hJsub hk)⟩
  calc
    _ ≤ ∑ J∈U, ∑ γ∈B J, chronologicalWeight w N 0 s γ :=
      weighted_cover_le U B S _ (chronologicalWeight_nonneg w hw N 0 s) hcover
    _ = ∑ J∈U, chronologicalMass (maskedNext J next test) w N 0 s := by
      apply sum_congr rfl
      intro J _
      exact (chronologicalMass_eq_sum_paths _ _ _ _ _).symm
    _ ≤ _ := enumerated_mask_mass_le next w test N q s hC hd hw hfree hforced




theorem bounded_integer_targets_card {s : Finset ℤ} {c : F} {R : ℕ}
    (h : ∀ k∈s, |(k:F)+c|≤(R:F)) : s.card ≤ 2*R+1 := by
  classical
  by_cases hne : s.Nonempty
  · let k0 := s.min' hne
    have hk0 : k0∈s := min'_mem s hne
    have h1 := (abs_le.mp (h k0 hk0)).1
    have hs : s.card ≤ (range (2*R+1)).card := by
      refine card_le_card_of_injOn (fun k => (k-k0).toNat) ?_ ?_
      · intro k hk
        have hmin : k0 ≤ k := min'_le s k hk
        have h2 := (abs_le.mp (h k hk)).2
        have hc : (k:F)-(k0:F) ≤ 2*(R:F) := by linarith
        have hc' : k-k0≤2*(R:ℤ) := by exact_mod_cast hc
        apply mem_range.mpr
        change (k-k0).toNat < 2*R+1
        omega
      · intro k hk l hl he
        change (k-k0).toNat=(l-k0).toNat at he
        have hk' : k0 ≤ k := min'_le s k hk
        have hl' : k0 ≤ l := min'_le s l hl
        omega
    simpa using hs
  · simp [not_nonempty_iff_eq_empty.mp hne]




theorem forced_row_from_dyadic {α β : Type*} (cfg : Finset α) (ω : α → F)
    (fresh : α → Finset ℕ) (targets : α → ℕ → Finset β) (e : α → ℕ → β → F)
    (B p r bins : α → ℕ) (V : α → F) (L : ℕ) (δ : F)
    (hω : ∀ q∈cfg, 0≤ω q) (hcfg : (∑ q∈cfg,ω q)≤1) (hδ : 0≤δ)
    (hB : ∀ q∈cfg, 0 < B q) (hp : ∀ q∈cfg, 0 < p q) (hV : ∀ q∈cfg, 0 < V q)
    (hbox : ∀ q∈cfg, ∀ n∈fresh q, B q ≤ n ∧ n < B q*2^bins q)
    (hres : ∀ q∈cfg, ∀ n∈fresh q, n ≡ r q [MOD p q])
    (hmass : ∀ q∈cfg, (2/(B q:F)+(bins q:F)/(p q:F))/V q ≤ δ)
    (htargets : ∀ q∈cfg, ∀ n∈fresh q, (targets q n).card ≤ L)
    (he : ∀ q∈cfg, ∀ n∈fresh q, ∀ x∈targets q n, e q n x≤1) :
    (∑ q∈cfg, ω q * ∑ n∈fresh q, ((n:F)*V q)⁻¹ * ∑ x∈targets q n, e q n x) ≤
      (L:F)*δ := by
  have hrow (q : α) (hq : q∈cfg) :
      (∑ n∈fresh q, ((n:F)*V q)⁻¹ * ∑ x∈targets q n, e q n x) ≤ (L:F)*δ := by
    have hweight : (∑ n∈fresh q, ((n:F)*V q)⁻¹) ≤ δ :=
      (band_residue_normalized_weight (hB q hq) (hp q hq) (hV q hq)
        (hbox q hq) (hres q hq)).trans (hmass q hq)
    calc
      _ ≤ ∑ n∈fresh q, ((n:F)*V q)⁻¹ * (L:F) := by
        apply sum_le_sum
        intro n hn
        have hfirst : (∑ x∈targets q n,e q n x)≤(L:F) := by
          calc
            _ ≤ ∑ _x∈targets q n, (1:F) := sum_le_sum (he q hq n hn)
            _ = ((targets q n).card:F) := by simp
            _ ≤ _ := Nat.cast_le.mpr (htargets q hq n hn)
        exact mul_le_mul_of_nonneg_left hfirst
          (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hV q hq).le))
      _ = (∑ n∈fresh q, ((n:F)*V q)⁻¹)*(L:F) := by rw [sum_mul]
      _ ≤ (L:F)*δ := by rw [mul_comm (L:F) δ]; exact mul_le_mul_of_nonneg_right hweight (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ q∈cfg, ω q * ((L:F)*δ) :=
      sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hrow q hq) (hω q hq))
    _ = (∑ q∈cfg,ω q)*((L:F)*δ) := by rw [sum_mul]
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hcfg (mul_nonneg (Nat.cast_nonneg L) hδ)

end OrderedField

end SmoothPred.D6
end

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P : ℕ}

def G (c : Code n W K (J+1) P) (j : ℕ) := labelProd (active c j)

theorem slope_zero_coeff (c : Code n W K (J+1) P) (hz : ¬ NZ c)
    (m : Fin 3) :
    (∑ k ∈ range n, ((G c k:ℚ)⁻¹-(G c (k+1):ℚ)⁻¹)*
      ((quadPair (vertex c k) (vertex c (k+1)) m:ℤ):ℚ))=0 := by
  have hzero (p : Point) : pathSlope (range n) (codedEdges c) p = 0 :=
    by_contra fun h => hz ⟨p,h⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  have h1 := hzero (1,0)
  have h2 := hzero (0,1)
  have h3 := hzero (1,1)
  have hm : pathSlope (range n) (codedEdges c) (1,1) -
      pathSlope (range n) (codedEdges c) (1,0) -
      pathSlope (range n) (codedEdges c) (0,1) = 0 := by rw [h1,h2,h3]; ring
  unfold pathSlope at h1 h2 hm
  rw [← sum_sub_distrib,← sum_sub_distrib] at hm
  fin_cases m
  · refine Eq.trans (sum_congr rfl fun k _ => ?_) h1
    simp [quadPair,edgeSlope,codedEdges,consecutive,G,dotV,mul_assoc]
  · refine Eq.trans (sum_congr rfl fun k _ => ?_) hm
    simp [quadPair,edgeSlope,codedEdges,consecutive,G,dotV,mixed]
    <;> ring
  · refine Eq.trans (sum_congr rfl fun k _ => ?_) h2
    simp [quadPair,edgeSlope,codedEdges,consecutive,G,dotV,mul_assoc]

variable (m : MarkBox K)

structure Realized (m : MarkBox K) (d : ℕ) (c : Code n W K (J+1) P) (a b : Point) : Prop where
  unit : unitRow a b
  prim : ∀ k ≤ n, IsCoprime (vertex c k).1 (vertex c k).2
  label : ∀ k ≤ n, ∀ i j, listAt c k i j ∈ m.s i
  divides : ∀ k ≤ n, ∀ l ∈ active c k,
    (l:ℤ) ∣ a.1*(vertex c k).1 + a.2*(vertex c k).2
  ops : ∀ j, (codeOp c j).Valid m.bands ∧ padGate d (codeOp c j).sharedProd
  edge : ∀ j < n, crossV (vertex c j) (vertex c (j+1)) = (G c j:ℤ)-(G c (j+1):ℤ)

theorem realized_path (hdis : m.disjoint) {d : ℕ}
    {good : PhysicalState K J → Prop} {c : Code n W K (J+1) P} {a b : Point}
    (hcan : canonical (PhysicalPath.startOf a b) (PhysicalPath.complementOf a b))
    (hpath : PhysicalPath.fromIndex (c,a,b) ∈
      PhysicalWalk.paths (m.trimmed J d good) (m.fullChoices J d P) n) :
    Realized m d c a b := by
  let q := PhysicalPath.fromIndex (c,a,b)
  have hup : PhysicalWalk.RespectsLists (m.fullChoices J d P) :=
    PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate (padGate d)
  obtain ⟨_,hS,hC⟩ := (PhysicalWalk.mem_paths_iff hup q).mp hpath
  have hu : unitRow a b := by
    have he := hcan.1
    simp only [unitRow,PhysicalPath.startOf,PhysicalPath.complementOf] at he
    unfold unitRow
    linear_combination he
  have heq (k) (hk : k ≤ n) :
      PhysicalWalk.stateAt q k = (place (PhysicalPath.startOf a b)
        (PhysicalPath.complementOf a b) (vertex c k),listAt c k) := by
    unfold PhysicalWalk.stateAt q
    rw [PhysicalPath.pos_fromIndex _ hk,PhysicalPath.labels_fromIndex]
  have hs (k) (hk : k ≤ n) : (place (PhysicalPath.startOf a b)
      (PhysicalPath.complementOf a b) (vertex c k),listAt c k) ∈ m.complete J d := by
    rw [← heq k hk]
    exact (mem_filter.mp (hS k hk)).1
  have hstep (j : Fin n) :
      (codeOp c j).Valid m.bands ∧ padGate d (codeOp c j).sharedProd ∧
      crossV (vertex c j.val) (vertex c (j.val+1)) =
        ((codeOp c j).srcProd:ℤ) - ((codeOp c j).dstProd:ℤ) := by
    let x := PhysicalWalk.stateAt q j.val
    let y := PhysicalWalk.stateAt q (j.val+1)
    have ho : decodeSlot (x,y,q.data.changes j) = codeOp c j := by
      change SlotOp.ofSrc (fun i => (q.data.changes j i).1)
        (q.labels j.val) (fun i => (q.data.changes j i).2) = _
      unfold q
      rw [PhysicalPath.labels_fromIndex]
      rfl
    have hf := (PhysicalWalk.mem_admissibleChoices.mp (hC j)).2
    have hv : (decodeSlot (x,y,q.data.changes j)).Valid m.bands := hf.1
    have hg : padGate d (decodeSlot (x,y,q.data.changes j)).sharedProd := hf.2.2.2.2.1
    have he : crossV x.1 y.1 = ((decodeSlot (x,y,q.data.changes j)).srcProd:ℤ) -
        ((decodeSlot (x,y,q.data.changes j)).dstProd:ℤ) := hf.2.2.2.2.2
    rw [ho] at hv hg he
    unfold x y at he
    rw [heq _ j.isLt.le,heq _ j.isLt] at he
    exact ⟨hv,hg,(place_cross hcan.1 _ _).symm.trans he⟩
  refine ⟨hu,?_,?_,?_,fun j => ⟨(hstep j).1,(hstep j).2.1⟩,?_⟩
  · intro k hk
    have hprim := ((m.mem_complete _).mp (hs k hk)).1.2
    exact (place_primitive hcan.1 (vertex c k)).mp hprim
  · intro k hk
    exact (m.geometry (hs k hk)).2.2.2.1
  · intro k hk l hl
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hl
    obtain ⟨x,_,_,_,_,he⟩ := m.short_witness (hs k hk)
    have hv : listAt c k i j ∣ ∏ i, ∏ j, listAt c k i j :=
      (dvd_prod_of_mem (listAt c k i) (mem_univ j)).trans
        (dvd_prod_of_mem (fun i => ∏ j, listAt c k i j) (mem_univ i))
    have ht : ((listAt c k i j):ℤ) ∣ ((∏ i, ∏ j, listAt c k i j : ℕ):ℤ) :=
      by exact_mod_cast hv
    change a.1*(vertex c k).1 + a.2*(vertex c k).2 = ((∏ i, ∏ j, listAt c k i j : ℕ):ℤ) * x at he
    rw [he]
    exact dvd_mul_of_dvd_left ht (x:ℤ)
  · intro j hj
    let k : Fin n := ⟨j,hj⟩
    have hb := codeOp_denoms c k (B := m.bands) hdis (hstep k).1
    unfold G
    rw [show labelProd (active c j) = _ from hb.1,
      show labelProd (active c (j+1)) = _ from hb.2]
    exact (hstep k).2.2

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {c : Code n W K (J+1) P} {a b : Point}

def Gwithout (c : Code n W K (J+1) P) (p k : ℕ) := labelProd ((active c k).erase p)

def otherFactor (c : Code n W K (J+1) P) (j : Fin n) (l : Fin K) : ℕ :=
  (codeOp c j).sharedProd * ∏ i ∈ univ.erase l, (codeOp c j).new i

theorem Realized.prime (h : Realized m d c a b) {k p : ℕ} (hk : k ≤ n) (hp : p ∈ active c k) :
    p.Prime := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
  exact m.hp i _ (h.label k hk i j)

theorem Realized.without_unit (h : Realized m d c a b) {p : ℕ} (hp : p.Prime)
    (k : ℕ) (hk : k ≤ n) : (Gwithout c p k:ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold Gwithout labelProd
  rw [Nat.cast_prod]
  apply prod_ne_zero_iff.mpr
  intro q hq hq₀
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  exact hne (((Nat.dvd_prime (h.prime hk hm)).mp
    ((ZMod.natCast_eq_zero_iff q p).mp hq₀)).resolve_left hp.ne_one).symm

def lineVec (p : ℕ) (a : Point) : ZMod p × ZMod p := (-(a.2:ZMod p),(a.1:ZMod p))

theorem Realized.line_ne (h : Realized m d c a b) {p : ℕ} (hp : p.Prime) :
    lineVec p a ≠ (0,0) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro he
  have h₁ : (a.1:ZMod p) = 0 := congrArg Prod.snd he
  have h₂ : -(a.2:ZMod p) = 0 := congrArg Prod.fst he
  have h₀ := congrArg (fun x : ℤ => (x:ZMod p)) h.unit
  simp only [neg_eq_zero] at h₂
  simp [h₁,h₂] at h₀

theorem Realized.on_line (h : Realized m d c a b) {k p : ℕ} [Fact p.Prime] (hk : k ≤ n)
    (hmem : p ∈ active c k) :
    D6.det (lineVec p a) (D6.castPosition (vertex c k)) = 0 := by
  obtain ⟨t,ht⟩ := h.divides k hk p hmem
  have hc := congrArg (fun x : ℤ => (x:ZMod p)) ht
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul] at hc
  unfold lineVec D6.det D6.castPosition
  dsimp only
  linear_combination -hc

theorem Realized.fresh_factor (h : Realized m d c a b) (hdis : m.disjoint)
    (j : Fin n) (l : Fin K) :
    G c (j.val+1) = otherFactor c j l * (codeOp c j).new l := by
  have hd := (codeOp_denoms c j (B := m.bands) hdis (h.ops j).1).2
  unfold G otherFactor
  rw [hd,SlotOp.dstProd_eq,mul_assoc,prod_erase_mul _ _ (mem_univ l),mul_comm]
  rfl

theorem Realized.forced_slot (h : Realized m d c a b) (hdis : m.disjoint) (hz : ¬ NZ c)
    (l : Fin K) {i j p : ℕ} [Fact p.Prime] (hi : 0 < i) (hij : i ≤ j) (hj : j < n)
    (hrun : ∀ k ≤ n, p ∈ active c k ↔ i ≤ k ∧ k ≤ j) :
    ((codeOp c ⟨j,hj⟩).new l : ZMod p) =
      (G c (i-1):ZMod p) * (Gwithout c p j : ZMod p) /
      ((Gwithout c p i : ZMod p) * (otherFactor c ⟨j,hj⟩ l:ZMod p)) := by
  have hp := h.prime hj.le ((hrun j hj.le).mpr ⟨hij,le_rfl⟩)
  letI : Fact p.Prime := ⟨hp⟩
  have hG : ∀ k ≤ n, G c k = (if k ∈ Icc i j then p else 1)*Gwithout c p k := by
    intro k hk
    unfold G Gwithout labelProd
    split
    · rename_i he
      exact (mul_prod_erase _ _ ((hrun k hk).mpr (mem_Icc.mp he))).symm
    · rename_i he
      rw [one_mul,erase_eq_of_notMem (fun hm => he (mem_Icc.mpr ((hrun k hk).mp hm)))]
  have hm := hG (j+1) hj
  rw [ite_eq_right (show j+1 ∉ Icc i j by simp),one_mul] at hm
  have hnext : (G c (j+1):ZMod p) ≠ 0 := by
    rw [hm]
    exact h.without_unit hp _ hj
  have hfact : (G c (j+1):ZMod p) =
      (otherFactor c ⟨j,hj⟩ l:ZMod p)*((codeOp c ⟨j,hj⟩).new l:ZMod p) := by
    rw [show G c (j+1) = _ from h.fresh_factor hdis ⟨j,hj⟩ l, Nat.cast_mul]
  have hC : (otherFactor c ⟨j,hj⟩ l:ZMod p) ≠ 0 := by
    intro he
    rw [he,zero_mul] at hfact
    exact hnext hfact
  exact D6.rational_zero_forces_fresh_residue hi hij hj p hp.pos (ZMod.natCast_self p)
    (G c) (Gwithout c p) (vertex c) (lineVec p a) _ _ (h.line_ne hp)
    (fun k hk => h.on_line ((mem_Icc.mp hk).2.trans hj.le)
      ((hrun k ((mem_Icc.mp hk).2.trans hj.le)).mpr (mem_Icc.mp hk)))
    hG (h.without_unit hp) (slope_zero_coeff c hz) h.edge hC hfact

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
open Filter Finset

namespace SmoothPred.D6



theorem joint_charge_count {α : Type*} [DecidableEq α] {N : ℕ}
    {active : ℕ → Finset α} {a b : ℕ → α}
    (v : Valid N active a b) (reuse charged : Finset ℕ)
    (hcover : ∀ j < N, a j ∈ retired active j → j ∈ reuse)
    (hr : reuse ⊆ charged)
    (hf : ∀ j, (∃ i, 1 ≤ i ∧ i ≤ j ∧ j < N ∧ j ∉ reuse ∧
      ∀ t ≤ N, b j ∈ active t ↔ i ≤ t ∧ t ≤ j) → j ∈ charged) :
    N ≤ 3 * charged.card + (active 0).card := by
  let g := goodSteps N active a b reuse
  have hdis : Disjoint g reuse := Finset.disjoint_left.mpr fun _ hj =>
    (mem_goodSteps.mp hj).2.2.2.2
  have hsub : g ∪ reuse ⊆ charged := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact hf j (goodStep_unique_run v h)
    · exact hr h
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hc
  have hg : N - (3 * reuse.card + (active 0).card) ≤ g.card :=
    goodSteps_card v reuse hcover
  omega




theorem joint_charge_mass {σ α : Type*} [DecidableEq α] {N : ℕ}
    (next : ℕ → σ → Finset σ) (w : ℕ → σ → σ → ℝ)
    (test : ℕ → σ → σ → Bool) (s : σ) (S : Finset (PrefixPath.{_,0} σ N))
    {L E C r : ℝ} (hL : 1 ≤ L) (hE : 0 ≤ E) (hC : 0 ≤ C) (hCL : 2*C ≤ L)
    (hr : 0 ≤ r) (hrL : r ≤ L^(-(4*(E+2))))
    (hw : ∀ k x v, 0 ≤ w k x v)
    (hfree : ∀ k < N, ∀ x, (∑ v ∈ next k x, w k x v) ≤ C)
    (hforced : ∀ k < N, ∀ x,
      (∑ v ∈ (next k x).filter (fun v => test k x v = true), w k x v) ≤ C*r)
    (hvalid : S ⊆ rootedPaths next N 0 s)
    (hruns : ∀ γ ∈ S, ∃ (active : ℕ → Finset α) (a b : ℕ → α) (reuse : Finset ℕ),
      Valid N active a b ∧ 4*(active 0).card ≤ N ∧
      (∀ j < N, a j ∈ retired active j → j ∈ reuse) ∧
      reuse ⊆ markedPrefixSteps test N 0 s γ ∧
      (∀ j, (∃ i, 1 ≤ i ∧ i ≤ j ∧ j < N ∧ j ∉ reuse ∧
        ∀ t ≤ N, b j ∈ active t ↔ i ≤ t ∧ t ≤ j) →
        j ∈ markedPrefixSteps test N 0 s γ)) :
    (∑ γ ∈ S, chronologicalWeight w N 0 s γ) ≤ L^(-((E+1)*(N:ℝ))) := by
  have hsuccess (γ) (hγ : γ ∈ S) :
      (N+3)/4 ≤ (markedPrefixSteps test N 0 s γ).card := by
    obtain ⟨active,a,b,reuse,hv,hm,hcover,hr',hf⟩ := hruns γ hγ
    have hc := joint_charge_count hv reuse _ hcover hr' hf
    omega
  apply (successful_path_mass_le next w test s S hC hr hw hfree hforced hvalid hsuccess).trans
  rw [← mul_assoc, ← mul_pow]
  apply d6_charged_power (d := 4) hL hE (by positivity) hCL hr
  · norm_num
    exact hrL
  · omega

end SmoothPred.D6

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {c : Code n W K (J+1) P} {a b : Point}

def rows (c : Code n W K (J+1) P) (i : Fin K) (k : ℕ) :=
  univ.image (listAt c k i)

def enter (c : Code n W K (J+1) P) (i : Fin K) (j : ℕ) :=
  if hj : j < n then (codeOp c ⟨j,hj⟩).new i else 0

def leave (c : Code n W K (J+1) P) (i : Fin K) (j : ℕ) :=
  if hj : j < n then (codeOp c ⟨j,hj⟩).old i else 0

theorem Realized.valid_rows (h : Realized m d c a b) (i : Fin K) :
    D6.Valid n (rows c i) (enter c i) (leave c i) := by
  intro j hj
  let k : Fin n := ⟨j,hj⟩
  let e := codeOp c k
  have hs := (e.valid_iff_src m.bands).mp (h.ops k).1 i
  have ho : e.src i (e.pick i) = e.old i := Fin.insertNth_apply_same _ _ _
  unfold leave enter rows
  rw [dite_eq_left hj,dite_eq_left hj,← show e.src = listAt c j from codeOp_src c k,
    ← show e.dst = listAt c (j+1) from codeOp_dst c k,e.dst_eq_update]
  refine ⟨mem_image.mpr ⟨e.pick i,mem_univ _,ho⟩,?_,?_⟩
  · intro he
    obtain ⟨t,_,ht⟩ := mem_image.mp he
    exact hs.2.2.2 ⟨t,ht⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨t,_,rfl⟩ := mem_image.mp hp
      by_cases he : t = e.pick i
      · rw [he,Function.update_self]
        exact mem_insert_self _ _
      · rw [Function.update_of_ne he]
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun hh => he (hs.1 (hh.trans ho.symm)),
          mem_image.mpr ⟨t,mem_univ _,rfl⟩⟩)
    · intro hp
      rcases mem_insert.mp hp with he | he
      · exact mem_image.mpr ⟨e.pick i,mem_univ _,(Function.update_self _ _ _).trans he.symm⟩
      obtain ⟨hne,hp⟩ := mem_erase.mp he
      obtain ⟨t,_,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨t,mem_univ _,Function.update_of_ne
        (show t ≠ e.pick i from fun h' => hne (h' ▸ ho)) _ _⟩

theorem Realized.band_iff (h : Realized m d c a b) (hd : m.disjoint)
    {k p : ℕ} {i : Fin K} (hk : k ≤ n) (hp : p ∈ m.s i) :
    p ∈ active c k ↔ p ∈ rows c i k := by
  constructor
  · intro he
    obtain ⟨⟨l,t⟩,_,rfl⟩ := mem_image.mp he
    have hi := hd l i _ (h.label k hk l t) hp
    subst i
    exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
  · intro he
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨(i,t),mem_univ _,rfl⟩

def reuseSet (c : Code n W K (J+1) P) :=
  (range n).filter (fun j => ∃ i, enter c i j ∈ D6.retired (rows c i) j)

def forcedTest (c : Code n W K (J+1) P) (f l : Fin K) (j : ℕ) : Prop :=
  ∃ hj : j < n, ∃ i, 1 ≤ i ∧ i ≤ j ∧
    let p := leave c f j
    ∃ _ : Fact p.Prime, (enter c l j : ZMod p) =
      (G c (i-1):ZMod p) * (Gwithout c p j : ZMod p) /
      ((Gwithout c p i : ZMod p) * (otherFactor c ⟨j,hj⟩ l:ZMod p))

def chargeSet (c : Code n W K (J+1) P) (f l : Fin K) :=
  reuseSet c ∪ (range n).filter (forcedTest c f l)

theorem Realized.charge_count (h : Realized m d c a b) (hd : m.disjoint)
    (hz : ¬ NZ c) (f l : Fin K) (hn : 4*(J+1) ≤ n) :
    (n+3)/4 ≤ (chargeSet c f l).card := by
  have hv := h.valid_rows f
  have hc : (rows c f 0).card ≤ J+1 := by
    apply card_image_le.trans
    simp
  have hh := joint_charge_count hv (reuseSet c) (chargeSet c f l)
    (fun j hj hret => mem_filter.mpr ⟨mem_range.mpr hj, f, hret⟩) subset_union_left
  suffices hq : n ≤ 3 * (chargeSet c f l).card + (rows c f 0).card by omega
  apply hh
  rintro j ⟨i,hi,hij,hj,_,hrun⟩
  let p := leave c f j
  have hp : p ∈ m.s f := by
    obtain ⟨t,_,ht⟩ := mem_image.mp (hv j hj).1
    change listAt c j f t = p at ht
    rw [← ht]
    exact h.label j hj.le f t
  letI : Fact p.Prime := ⟨m.hp f p hp⟩
  refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr hj,hj,i,hi,hij,inferInstance,?_⟩))
  unfold enter
  rw [dite_eq_left hj]
  exact h.forced_slot hd hz l (p := p) hi hij hj fun k hk =>
    (h.band_iff hd hk hp).trans (hrun k hk)

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {good : PhysicalState K J → Prop}

def tags (c : Code n W K (J+1) P) := (range (n+1)).biUnion (active c)

def rootId (a b : Point) : D3.Root := ⟨a.1.natAbs,a.2.natAbs,b.1.natAbs,b.2⟩

def fibre (T : Finset (PhysicalPath.Index n W K (J+1) P)) (c : Code n W K (J+1) P) :=
  ((PhysicalPath.rootBox T c).S).sigma ((PhysicalPath.rootBox T c).R)

theorem mem_fibre {T : Finset (PhysicalPath.Index n W K (J+1) P)}
    {c : Code n W K (J+1) P} {a b : Point} :
    (⟨a,b⟩ : Σ _ : Point, Point) ∈ fibre T c ↔ (c,a,b) ∈ T := by
  rw [fibre,mem_sigma,PhysicalPath.mem_secondRows]
  exact and_iff_right_of_imp fun h => mem_image.mpr ⟨(c,a,b),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

variable {T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}
    {c : Code n (coordRadius n (m.H d)) K (J+1) P}

theorem exactIndices.realize (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    {a b : Point} (h : (c,a,b) ∈ T) : Realized m d c a b :=
  m.realized_path hd ((ht _).mp h).1 ((ht _).mp h).2

theorem exactIndices.root_range (ht : m.exactIndices J d n P good T)
    {a b : Point} (h : (c,a,b) ∈ T) :
    (0 ≤ a.1 ∧ 0 ≤ a.2 ∧ 0 ≤ b.1) ∧
    (m.U d ≤ a.1.natAbs ∧ a.1.natAbs ≤ 16*m.U d) ∧
    ((m.N+1)/2 ≤ b.1.natAbs ∧ b.1.natAbs ≤ 2*((m.N+1)/2)) := by
  obtain ⟨hc,hq⟩ := (ht _).mp h
  have hu : PhysicalWalk.RespectsLists (m.fullChoices J d P) :=
    PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate (padGate d)
  have hz := (PhysicalWalk.mem_paths_iff hu _).mp hq
  have hg := m.geometry (mem_filter.mp (hz.2.1 0 (Nat.zero_le _))).1
  exact ⟨⟨hg.1.1,hc.2.1,hg.1.2⟩,hg.2.1,hg.2.2.1⟩

theorem exactIndices.code_realized (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    (hc : c ∈ PhysicalPath.codes T) : ∃ a b, Realized m d c a b := by
  obtain ⟨⟨c',a,b⟩,h,rfl⟩ := mem_image.mp hc
  exact ⟨a,b,ht.realize hd h⟩

theorem exactIndices.root_inj (ht : m.exactIndices J d n P good T) :
    Set.InjOn (fun r : Σ _ : Point, Point => rootId r.1 r.2) ↑(fibre T c) := by
  rintro ⟨a,b⟩ ha ⟨a',b'⟩ hb he
  have h1 := (ht.root_range (mem_fibre.mp ha)).1
  have h2 := (ht.root_range (mem_fibre.mp hb)).1
  simp only [rootId,D3.Root.mk.injEq] at he
  have h₁ : a = a' := Prod.ext (by omega) (by omega)
  have h₂ : b = b' := Prod.ext (by omega) he.2.2.2
  rw [h₁,h₂]

def rootRatio (q : D3.Root) := (q.c:ℝ)/q.u

theorem exactIndices.card_cover (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    (h₀ : 0 < d) (hUV : m.U d ≤ (m.N+1)/2) (hc : c ∈ PhysicalPath.codes T)
    {ι : Type*} (I : Finset ι) (lo hi : ι → ℝ)
    (hab : ∀ i ∈ I, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1)
    (hcov : ∀ a b, (c,a,b) ∈ T → ∃ i ∈ I, rootRatio (rootId a b) ∈ Set.Icc (lo i) (hi i)) :
    let S : ℝ := labelProd (tags c)
    ((fibre T c).card:ℝ)/((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
      16*(16^2*(∑ i ∈ I, (hi i-lo i))/S +
        (I.card:ℝ)*(3*16/(m.U d:ℝ)+2*S/(m.U d:ℝ)^2)) := by
  let U := m.U d
  let V := (m.N+1)/2
  let Q := (fibre T c).image fun r => rootId r.1 r.2
  let R := fun i => Q.filter fun q => rootRatio q ∈ Set.Icc (lo i) (hi i)
  have hQ : I.biUnion R = Q := by
    ext q
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,_,h⟩
      exact (mem_filter.mp h).1
    · intro h
      obtain ⟨⟨a,b⟩,hr,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi',hp⟩ := hcov a b (mem_fibre.mp hr)
      exact ⟨i,hi',mem_filter.mpr ⟨h,hp⟩⟩
  obtain ⟨a,b,hr⟩ := ht.code_realized hd hc
  have hprime : ∀ p ∈ tags c, p.Prime := by
    intro p hp
    obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hp
    exact hr.prime (Nat.le_of_lt_succ (mem_range.mp hj)) hp'
  have hunit : ∀ i ∈ I, ∀ q ∈ R i, q.IsUnit := by
    intro i _ q hq
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    have ht' := mem_fibre.mp h
    obtain ⟨h1,h2,h3⟩ := (ht.root_range ht').1
    simp only [Root.IsUnit,rootId,Int.natCast_natAbs,abs_of_nonneg h1,abs_of_nonneg h2,abs_of_nonneg h3]
    exact (ht.realize hd ht').unit
  have hw : ∀ i ∈ I, ∀ q ∈ R i, U ≤ q.u ∧ q.u ≤ U+15*U ∧
      lo i ≤ rootRatio q ∧ rootRatio q ≤ hi i ∧ V ≤ q.v ∧ q.v ≤ V+V := by
    intro i _ q hq
    obtain ⟨hq',hl,hh⟩ := mem_filter.mp hq
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hq'
    obtain ⟨_,⟨h1,h2⟩,h3,h4⟩ := ht.root_range (mem_fibre.mp h)
    refine ⟨h1,?_,hl,hh,h3,?_⟩ <;> simp only [rootId,U,V] <;> omega
  have htag : ∀ p ∈ tags c, ∃ x y z w : ℤ, x*w-y*z=1 ∧
      ∀ i ∈ I, ∀ q ∈ R i, (p:ℤ) ∣ (q.u:ℤ)*x+(q.c:ℤ)*y := by
    intro p hp
    obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hp
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    obtain ⟨w,z,he⟩ := hr.prim j hj'
    refine ⟨(vertex c j).1,(vertex c j).2,-z,w,?_,?_⟩
    · show (vertex c j).1*w - (vertex c j).2*(-z) = 1
      linear_combination he
    · intro i _ q hq
      obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
      have ht' := mem_fibre.mp h
      obtain ⟨h1,h2,_⟩ := (ht.root_range ht').1
      simp only [rootId,Int.natCast_natAbs,abs_of_nonneg h1,abs_of_nonneg h2]
      exact (ht.realize hd ht').divides j hj' p hp'
  have hf := card_labelled_real_wedges_normalized (X := 15*U) (Y := V) (tags c)
    I lo hi R (m.hU h₀) hUV 15 (by norm_num)
    (by simp [U]) (by dsimp [V]; linarith [Nat.cast_nonneg (α := ℝ) ((m.N+1)/2)])
    hprime hab hunit hw htag
  rw [hQ,show Q.card = (fibre T c).card from card_image_of_injOn ht.root_inj] at hf
  simp only [show (15:ℝ)+1=16 by norm_num] at hf
  exact hf

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K} {good : PhysicalState K J → Prop}

def rootCells (T : Finset (PhysicalPath.Index n W K (J+1) P))
    (c : Code n W K (J+1) P) (Q : ℕ) : Finset ℕ :=
  (range Q).filter (fun i => ∃ a b, (c,a,b) ∈ T ∧
    rootRatio (rootId a b) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q))

theorem grid_err {S U q B : ℝ} (hS : 0 < S) (hU : 0 < U) (hq : 1 ≤ q)
    (hB : 0 ≤ B) (hh : q*S ≤ U) :
    16*(16^2*(B*(1/q))/S + B*(3*16/U+2*S/U^2)) ≤ 4896 * B / q / S := by
  have hq' : 0 < q := by linarith
  have hsu : S ≤ U := (le_mul_of_one_le_left hS.le hq).trans hh
  have h₁ : 3*16/U ≤ 48/(q*S) := by
    norm_num
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hh
  have h₂ : 2*S/U^2 ≤ 2/(q*S) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul hsu hh (by positivity) hU.le)
      (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hB)) (by norm_num))
  field_simp
  linarith

variable {T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}
    {c : Code n (coordRadius n (m.H d)) K (J+1) P}

theorem Realized.tags_pos {a b : Point} (hr : Realized m d c a b) : 0 < labelProd (tags c) := by
  apply Finset.prod_pos
  intro p hp
  obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hp
  exact (hr.prime (Nat.le_of_lt_succ (mem_range.mp hj)) hp').pos

theorem exactIndices.card_grid (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    (h₀ : 0 < d) (hUV : m.U d ≤ (m.N+1)/2) (hc : c ∈ PhysicalPath.codes T)
    (hQ : 0 < Q) (hQU : Q*labelProd (tags c) ≤ m.U d) :
    ((fibre T c).card:ℝ)/((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
      4896 * ((rootCells T c Q).card:ℝ) / Q / labelProd (tags c) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hab : ∀ i ∈ rootCells T c Q, 0 ≤ (i:ℝ)/Q ∧ (i:ℝ)/Q ≤ ((i:ℝ)+1)/Q ∧
        ((i:ℝ)+1)/Q ≤ 1 := by
    intro i hi
    have hi' : (i:ℝ)+1 ≤ Q := by exact_mod_cast (mem_range.mp (mem_filter.mp hi).1)
    exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) hq.le,(div_le_one hq).mpr hi'⟩
  have hcov : ∀ a b, (c,a,b) ∈ T → ∃ i ∈ rootCells T c Q, rootRatio (rootId a b) ∈
      Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q) := by
    intro a b he
    let t := rootRatio (rootId a b)
    have hc' := ((ht _).mp he).1
    have h1 : 0 ≤ a.2 := hc'.2.1
    have h2 : a.2 < a.1 := hc'.2.2
    have h3 : a.2.natAbs < a.1.natAbs := by omega
    have h4 : (a.2.natAbs:ℝ) < a.1.natAbs := by exact_mod_cast h3
    have ht0 : 0 ≤ t := by unfold t rootRatio; positivity
    have ht1 : t < 1 := (div_lt_one (lt_of_le_of_lt (by positivity) h4)).mpr h4
    let i := ⌊t*Q⌋₊
    have hf : (i:ℝ) ≤ t*Q := Nat.floor_le (mul_nonneg ht0 hq.le)
    have hi : i < Q := by exact_mod_cast hf.trans_lt (mul_lt_of_lt_one_left hq ht1)
    have hm : t ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q) :=
      ⟨(div_le_iff₀ hq).mpr hf,(le_div_iff₀ hq).mpr (Nat.lt_floor_add_one _).le⟩
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,a,b,he,hm⟩,hm⟩
  have hf := ht.card_cover hd h₀ hUV hc (rootCells T c Q) (fun i => (i:ℝ)/Q)
    (fun i => ((i:ℝ)+1)/Q) hab hcov
  simp only [← sub_div,add_sub_cancel_left,sum_const,nsmul_eq_mul] at hf
  obtain ⟨a,b,hr⟩ := ht.code_realized hd hc
  exact hf.trans (grid_err (Nat.cast_pos.mpr hr.tags_pos) (Nat.cast_pos.mpr (m.hU h₀))
    (by exact_mod_cast hQ) (by positivity) (by exact_mod_cast hQU))

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K} {good : PhysicalState K J → Prop}

theorem tags_le (c : Code n W K (J+1) P) : labelProd (tags c) ≤ P^(K*(J+1+n)) := by
  have hs : tags c ⊆ alphabet c := by
    intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact active_subset c j hj
  by_cases hP : P = 0
  · have h := (alphabet_card c)
    by_cases hK : K = 0
    · rw [show K*(J+1+n)=0 by simp [hK]] at h ⊢
      have hh := (card_le_card hs).trans h
      rw [show tags c = ∅ from card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)]
      simp [labelProd]
    · have hh := c.2.1 ⟨0,Nat.pos_of_ne_zero hK⟩ ⟨0,by omega⟩
      have hi := hh.isLt
      omega
  calc
    _ ≤ ∏ _p ∈ tags c, P := prod_le_prod fun p hp => (alphabet_range c (hs hp)).2
    _ = P^(tags c).card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP) ((card_le_card hs).trans (alphabet_card c))

def cellCodes (T : Finset (PhysicalPath.Index n W K (J+1) P)) (Q i : ℕ) (f l : Fin K) :=
  (PhysicalPath.codes T).filter (fun c => i ∈ rootCells T c Q ∧ (n+3)/4 ≤ (chargeSet c f l).card)

def codeMass (c : Code n W K (J+1) P) (V : Fin K → ℝ) :=
  (∏ i, (V i)⁻¹)^(J+1) * ((((J+1:ℕ):ℝ)^K)⁻¹ * (∏ i, (V i)⁻¹))^n / labelProd (tags c)

variable {T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}
    {c : Code n (coordRadius n (m.H d)) K (J+1) P}

theorem exactIndices.one_weight (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    (h₀ : 0 < d) (hc : c ∈ PhysicalPath.codes T) (V : Fin K → ℝ) (α : ℝ) (ξ : ℕ → ℂ)
    (hv : ∀ i, 0 < V i) (hx : ∀ i, ‖ξ i‖ ≤ 1) :
    ‖(PhysicalPath.rootBox T c).physical c V d α ξ‖ ≤
      ((fibre T c).card:ℝ)*((∏ i, (V i)⁻¹)^(J+1) *
        ((((J+1:ℕ):ℝ)^K)⁻¹ * (∏ i, (V i)⁻¹))^n) := by
  obtain ⟨a,b,hr⟩ := ht.code_realized hd hc
  have hvalid := fun j => (hr.ops j).1
  have hh := path_weight_bound (M := J+1) (D := sharedValues c) (labelPhase_norm ξ hx c)
    hv (le_refl _) (Nat.cast_pos.mpr h₀) (fun j => Nat.cast_le.mpr (hr.ops j).2.1) (Nat.succ_pos J)
  unfold RootBox.physical
  rw [sum_sigma']
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  rw [physical_weight_eq _ _ _ _ _ _ _ hd hvalid]
  change ‖(1:ℂ) * (_ * _)‖ ≤ _
  rw [one_mul,norm_mul,e_norm,mul_one]
  exact hh

theorem exactIndices.code_mass (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    (h₀ : 0 < d) (hUV : m.U d ≤ (m.N+1)/2) (hc : c ∈ PhysicalPath.codes T)
    (hQ : 0 < Q) (hQU : Q*P^(K*(J+1+n)) ≤ m.U d)
    (V : Fin K → ℝ) (α : ℝ) (ξ : ℕ → ℂ)
    (hv : ∀ i, 0 < V i) (hx : ∀ i, ‖ξ i‖ ≤ 1) :
    ‖(PhysicalPath.rootBox T c).physical c V d α ξ‖ /
      ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
      4896 / (Q:ℝ) * ((rootCells T c Q).card:ℝ) * codeMass c V := by
  have hg := ht.card_grid hd h₀ hUV hc hQ ((Nat.mul_le_mul_left Q (tags_le c)).trans hQU)
  have hh := ht.one_weight hd h₀ hc V α ξ hv hx
  have hp : 0 < ∏ i, (V i)⁻¹ := prod_pos fun i _ => inv_pos.mpr (hv i)
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  rw [mul_div_right_comm]
  apply (mul_le_mul_of_nonneg_right hg (by positivity)).trans
  unfold codeMass
  exact le_of_eq (by ring)

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K} {good : PhysicalState K J → Prop}

theorem codeMass_nn (c : Code n W K (J+1) P) (V : Fin K → ℝ) (hv : ∀ i, 0 < V i) :
    0 ≤ codeMass c V := by
  have h : 0 < ∏ i, (V i)⁻¹ := prod_pos fun i _ => inv_pos.mpr (hv i)
  unfold codeMass
  positivity

variable {T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}

theorem exactIndices.charged_average (ht : m.exactIndices J d n P good T) (hd : m.disjoint)
    (h₀ : 0 < d) (hUV : m.U d ≤ (m.N+1)/2) (hn : 4*(J+1) ≤ n)
    (hQ : 0 < Q) (hQU : Q*P^(K*(J+1+n)) ≤ m.U d)
    (V : Fin K → ℝ) (α : ℝ) (ξ : ℕ → ℂ)
    (hv : ∀ i, 0 < V i) (hx : ∀ i, ‖ξ i‖ ≤ 1) (f l : Fin K) :
    ‖zeroSum T V d α ξ‖ / ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
      4896 / (Q:ℝ) * ∑ i ∈ range Q, ∑ c ∈ cellCodes T Q i f l, codeMass c V := by
  let Z := (PhysicalPath.codes T).filter (fun c => ¬ NZ c)
  have hZ : ∀ c ∈ Z, (n+3)/4 ≤ (chargeSet c f l).card := by
    intro c hc
    obtain ⟨hm,hz⟩ := mem_filter.mp hc
    obtain ⟨a,b,hr⟩ := ht.code_realized hd hm
    exact hr.charge_count hd hz f l hn
  unfold zeroSum
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [sum_div]
  apply le_trans (sum_le_sum fun c hc => ht.code_mass hd h₀ hUV
    (mem_filter.mp hc).1 hQ hQU V α ξ hv hx)
  simp only [mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ∀ c ∈ Z, ((rootCells T c Q).card:ℝ)*codeMass c V =
      ∑ i ∈ range Q, if i ∈ rootCells T c Q then codeMass c V else 0 := by
    intro c _
    rw [← sum_filter,show (range Q).filter (fun i => i ∈ rootCells T c Q) =
        rootCells T c Q from filter_mem_eq_inter |>.trans
          (inter_eq_right.mpr (filter_subset _ _)), sum_const,nsmul_eq_mul]
  rw [sum_congr rfl he,sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro c hc
    obtain ⟨hm,hc'⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,hc',hZ c hm⟩
  · exact fun c _ _ => codeMass_nn c V hv

end
end SmoothPred.TransitionMarkFibre.MarkBox

end
