import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared12
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared16
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared7
import Mathlib

section

namespace B33ActualCorrelation

open Finset B33ActualCRTArithmetic B33ActualRowPhase B33PhysicalCRTCompletion
open B33PhysicalFiberCount B33PhysicalMomentNorm B33CorrelationExpansion
open B33EffectiveCRT
open scoped Classical
noncomputable section

abbrev Label := (ℕ×ℕ)×ℕ

def phase (m : ℕ) (A B : ℕ → ℤ) (j : Label) (z : ℤ×ℤ) : ℂ :=
  rowPhase m j.1.1 j.1.2 (j.2:ℤ) (A j.1.1) (B j.1.2) z.1 z.2

def weight (m : ℕ) (κ : ℤ) (Y : ℝ) (hY : 0 < Y) (z : ℤ×ℤ) : ℝ :=
  let f := B33WindowDilation.window B33FixedMajorant.majorant Y hY
  (f (z.1:ℝ)).re*(f (z.2:ℝ)).re*
    (if (z.2:ZMod m)=(κ:ZMod m)*(z.1:ZMod m) then 1 else 0)

def actualCorr (m : ℕ) (κ : ℤ) (Y : ℝ) (hY : 0 < Y)
    (J : Finset Label) (coef : Label → ℂ) (A B : ℕ → ℤ) : ℝ :=
  corr J (physicalBox Y ×ˢ physicalBox Y) (weight m κ Y hY) coef (phase m A B)

theorem actual_corr_le_pair_norms (m : ℕ) (κ : ℤ) (Y : ℝ) (hY : 0 < Y)
    (J : Finset Label) (coef : Label → ℂ) (A B : ℕ → ℤ)
    (hcoef : ∀ j ∈ J,‖coef j‖ ≤ 1) :
    actualCorr m κ Y hY J coef A B ≤
      ∑ j ∈ J,∑ k ∈ J,
        ‖pairMoment (physicalBox Y ×ˢ physicalBox Y) (weight m κ Y hY) (phase m A B) j k‖ := by
  exact corr_le_pair_norms _ _ _ _ _ hcoef

theorem pairMoment_to_physical {m t v t' v' H H' : ℕ}
    [NeZero (m*(t*t'))] [NeZero (v*v')]
    (hm : 0 < m) (ht : 0 < t) (hv : 0 < v) (ht' : 0 < t') (hv' : 0 < v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (hcomplete : m.Coprime (v*v'))
    (A B : ℕ → ℤ) (κ : ℤ) (Y : ℝ) (hY : 0 < Y) (hκ : IsUnit (κ:ZMod m))
    (hba : (B v:ZMod m)=(κ:ZMod m)*(A t:ZMod m))
    (hba' : (B v':ZMod m)=(κ:ZMod m)*(A t':ZMod m)) :
    let f := B33WindowDilation.window B33FixedMajorant.majorant Y hY
    pairMoment (physicalBox Y ×ˢ physicalBox Y) (weight m κ Y hY) (phase m A B)
      ((t,v),H) ((t',v'),H') =
      physicalMoment (r:=t*t') hcomplete κ
        (leftCoefficient (leftLift m t v (A t)) (leftLift m t' v' (A t')) H H' t t')
        (leftCoefficient (rightLift m t v (B v)) (rightLift m t' v' (B v')) H H' v v')
        (fun u => f (u:ℝ)) (fun w => f (w:ℝ)) := by
  dsimp only
  let f := B33WindowDilation.window B33FixedMajorant.majorant Y hY
  have hre (u : ℤ) : ((f (u:ℝ)).re:ℂ)=f (u:ℝ) := by
    have hz : (f (u:ℝ)).im=0 := by
      change (B33FixedMajorant.majorant ((u:ℝ)/Y)).im=0
      exact B33FixedMajorant.majorant_im _
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simpa only [Complex.ofReal_im] using hz.symm
  rw [physical_moment_box hcomplete κ _ _ Y hY]
  unfold pairMoment
  rw [Finset.sum_product]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro w _
  have hk := rowPhase_pair_kernel hm ht hv ht' hv' hc hc' hcomplete
    (A t) (A t') (B v) (B v') H H' κ u w hκ hba hba'
  change ((weight m κ Y hY (u,w):ℝ):ℂ)*
    rowPhase m t v H (A t) (B v) u w*
      star (rowPhase m t' v' H' (A t') (B v') u w) = _
  unfold weight
  change (((f (u:ℝ)).re*(f (w:ℝ)).re*
    (if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then (1:ℝ) else 0):ℝ):ℂ)*
      rowPhase m t v H (A t) (B v) u w*
        star (rowPhase m t' v' H' (A t') (B v') u w) = _
  push_cast
  rw [hre u,hre w,←hk]
  by_cases hs : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)
  · simp only [hs,ite_true,Complex.ofReal_one,mul_one]
    dsimp only [f]
    ring
  · simp only [hs,ite_false,Complex.ofReal_zero,mul_zero,zero_mul]

end
end B33ActualCorrelation

end

section

namespace B33FrequencyDiagonal

open Finset
open scoped Classical
noncomputable section

def positivePairs (H n n' : ℕ) : Finset (ℕ×ℕ) :=
  ((Ioc 0 H) ×ˢ (Ioc 0 H)).filter (fun hh => hh.1*n'=hh.2*n)

theorem ratio_parametrization {n n' h h' : ℕ} (hn : 0<n) (hn' : 0<n') :
    h*n'=h'*n ↔ ∃ k : ℕ,h=k*(n/(n.gcd n')) ∧ h'=k*(n'/(n.gcd n')) := by
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left n' hn
  have hga : g*a=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n n')
  have hgb : g*b=n' := Nat.mul_div_cancel' (Nat.gcd_dvd_right n n')
  have ha : 0<a := by nlinarith
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro he
    have hr : h*b=h'*a := Nat.eq_of_mul_eq_mul_left hg (by
      calc
        _ = h*n' := by rw [←hgb]; ring
        _ = h'*n := he
        _ = _ := by rw [←hga]; ring)
    have hd : a∣h*b := by rw [hr]; exact dvd_mul_left a h'
    obtain ⟨k,hk⟩ := hab.dvd_of_dvd_mul_right hd
    have hk' : h'=k*b := Nat.eq_of_mul_eq_mul_left ha (by
      rw [hk] at hr
      nlinarith [hr])
    exact ⟨k,by simpa only [a,mul_comm] using hk,hk'⟩
  · rintro ⟨k,hk,hk'⟩
    change h=k*a at hk
    change h'=k*b at hk'
    rw [hk,hk',←hga,←hgb]
    ring

theorem positivePairs_card (H n n' : ℕ) (hn : 0<n) (hn' : 0<n') :
    (positivePairs H n n').card=H/max (n/(n.gcd n')) (n'/(n.gcd n')) := by
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  let m := max a b
  have hg : 0<g := Nat.gcd_pos_of_pos_left n' hn
  have hga : g*a=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n n')
  have hgb : g*b=n' := Nat.mul_div_cancel' (Nat.gcd_dvd_right n n')
  have ha : 0<a := by nlinarith
  have hb : 0<b := by nlinarith
  have hm : 0 < m := ha.trans_le (le_max_left _ _)
  have heq : (Ioc 0 (H/m)).card=(positivePairs H n n').card := by
    apply card_bij (fun k _ => (k*a,k*b))
    · intro k hk
      obtain ⟨hk₀,hkH⟩ := mem_Ioc.mp hk
      have hkH' : k*m≤H := (Nat.le_div_iff_mul_le hm).1 hkH
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hk₀ ha,?_⟩,
        mem_Ioc.mpr ⟨Nat.mul_pos hk₀ hb,?_⟩⟩,?_⟩
      · exact (Nat.mul_le_mul_left k (le_max_left _ _)).trans hkH'
      · exact (Nat.mul_le_mul_left k (le_max_right _ _)).trans hkH'
      · change (k*a)*n'=(k*b)*n
        rw [←hga,←hgb]
        ring
    · intro k _ l _ hkl
      have he := congrArg Prod.fst hkl
      change k*a=l*a at he
      exact Nat.eq_of_mul_eq_mul_right ha he
    · intro hh hhh
      obtain ⟨hmem,he⟩ := mem_filter.mp hhh
      obtain ⟨hh₀,hhH⟩ := mem_Ioc.mp (mem_product.mp hmem).1
      obtain ⟨hh'₀,hh'H⟩ := mem_Ioc.mp (mem_product.mp hmem).2
      obtain ⟨k,hk,hk'⟩ := (ratio_parametrization hn hn').1 he
      change hh.1=k*a at hk
      change hh.2=k*b at hk'
      have hk₀ : 0<k := by nlinarith
      have hkm : k*m≤H := by
        dsimp only [m]
        rw [mul_max]
        exact max_le (hk ▸ hhH) (hk' ▸ hh'H)
      exact ⟨k,mem_Ioc.mpr ⟨hk₀,(Nat.le_div_iff_mul_le hm).2 hkm⟩,Prod.ext hk.symm hk'.symm⟩
  simpa only [Nat.card_Ioc,Nat.sub_zero,g,a,b,m] using heq.symm

theorem positivePairs_card_mul_max (H n n' : ℕ) (hn : 0<n) (hn' : 0<n') :
    (positivePairs H n n').card*max n n'≤H*(n.gcd n') := by
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  have hga : g*a=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n n')
  have hgb : g*b=n' := Nat.mul_div_cancel' (Nat.gcd_dvd_right n n')
  have hm : max n n'=g*max a b := by rw [mul_max,hga,hgb]
  rw [positivePairs_card H n n' hn hn',hm]
  change (H/max a b)*(g*max a b)≤H*g
  calc
    _ = ((H/max a b)*max a b)*g := by ring
    _ ≤ _ := Nat.mul_le_mul_right g (Nat.div_mul_le_self H (max a b))

theorem positivePairs_sum_bound (H L M : ℕ) (hL : 0<L) :
    L*(∑ n ∈ Icc L M,∑ n' ∈ Icc L M,(positivePairs H n n').card)≤
      H*(∑ n ∈ Icc L M,∑ n' ∈ Icc L M,n.gcd n') := by
  simp only [mul_sum]
  apply sum_le_sum
  intro n hn
  apply sum_le_sum
  intro n' hn'
  have hn₀ := hL.trans_le (mem_Icc.mp hn).1
  have hn'₀ := hL.trans_le (mem_Icc.mp hn').1
  calc
    _ = (positivePairs H n n').card*L := by ring
    _ ≤ (positivePairs H n n').card*max n n' :=
      Nat.mul_le_mul_left _ ((mem_Icc.mp hn).1.trans (le_max_left _ _))
    _ ≤ _ := positivePairs_card_mul_max H n n' hn₀ hn'₀

end
end B33FrequencyDiagonal

end

section

namespace B33GcdSquareMass

open Finset
open scoped Classical
noncomputable section

theorem gcd_square_sum (M : ℕ) :
    (∑ n ∈ Ioc 0 M,∑ n' ∈ Ioc 0 M,(n.gcd n')^2)≤M^3 := by
  have hpoint {n n' : ℕ} (hn : n∈Ioc 0 M) (hn' : n'∈Ioc 0 M) :
      (n.gcd n')^2≤∑ d ∈ Ioc 0 M,if d∣n ∧ d∣n' then d^2 else 0 := by
    have hg : n.gcd n'∈Ioc 0 M := mem_Ioc.mpr
      ⟨Nat.gcd_pos_of_pos_left n' (mem_Ioc.mp hn).1,
        (Nat.gcd_le_left n' (mem_Ioc.mp hn).1).trans (mem_Ioc.mp hn).2⟩
    have hs := single_le_sum (fun d (_ : d∈Ioc 0 M) =>
      Nat.zero_le (if d∣n ∧ d∣n' then d^2 else 0)) hg
    simpa only [Nat.gcd_dvd_left,Nat.gcd_dvd_right,and_self,ite_true] using hs
  have hterm (d n n' : ℕ) : (if d∣n ∧ d∣n' then d^2 else 0)=
      (if d∣n then d else 0)*(if d∣n' then d else 0) := by
    split_ifs <;> simp_all [pow_two]
  have hinner (d : ℕ) :
      (∑ n ∈ Ioc 0 M,∑ n' ∈ Ioc 0 M,if d∣n ∧ d∣n' then d^2 else 0)=
        ((M/d)*d)^2 := by
    simp_rw [hterm,←mul_sum,←sum_mul]
    simp_rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    norm_cast
    ring
  calc
    _ ≤ ∑ n ∈ Ioc 0 M,∑ n' ∈ Ioc 0 M,
        ∑ d ∈ Ioc 0 M,if d∣n ∧ d∣n' then d^2 else 0 := by
      exact sum_le_sum (fun n hn => sum_le_sum (fun n' hn' => hpoint hn hn'))
    _ = ∑ n ∈ Ioc 0 M,∑ d ∈ Ioc 0 M,
        ∑ n' ∈ Ioc 0 M,if d∣n ∧ d∣n' then d^2 else 0 := by
      apply sum_congr rfl
      intro n _
      rw [sum_comm]
    _ = ∑ d ∈ Ioc 0 M,((M/d)*d)^2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      exact hinner d
    _ ≤ ∑ _d ∈ Ioc 0 M,M^2 := by
      exact sum_le_sum (fun d _ => Nat.pow_le_pow_left (Nat.div_mul_le_self M d) 2)
    _ = _ := by simp [pow_succ,Nat.mul_comm]

end
end B33GcdSquareMass

end

section

namespace B33RamanujanMass

open Finset
open scoped Classical
noncomputable section

def shortPairs (T : ℕ) : Finset (ℕ×ℕ) := Ioc 0 T ×ˢ Ioc 0 T
def shortProduct (a : ℕ×ℕ) : ℕ := a.1*a.2
def frequencyMass (H n : ℕ) : ℕ := ∑ h ∈ Icc 1 H,h.gcd n

private theorem shortProduct_mem {T : ℕ} {a : ℕ×ℕ} (ha : a∈shortPairs T) :
    shortProduct a∈Ioc 0 (T^2) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp ha
  obtain ⟨h₁₀,h₁T⟩ := mem_Ioc.mp h₁
  obtain ⟨h₂₀,h₂T⟩ := mem_Ioc.mp h₂
  exact mem_Ioc.mpr ⟨Nat.mul_pos h₁₀ h₂₀,
    by simpa only [shortProduct,pow_two] using Nat.mul_le_mul h₁T h₂T⟩

theorem shortProduct_card (T n : ℕ) (hn : 0<n) :
    ((shortPairs T).filter (fun a => shortProduct a=n)).card≤n.divisors.card := by
  let S := (shortPairs T).filter (fun a => shortProduct a=n)
  have hinj : Set.InjOn Prod.fst (↑S : Set (ℕ×ℕ)) := by
    intro a ha b hb hab
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have h₀ : 0<a.1 := (mem_Ioc.mp (mem_product.mp ha'.1).1).1
    have he := ha'.2.trans hb'.2.symm
    change a.1*a.2=b.1*b.2 at he
    exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left h₀ (by simpa only [←hab] using he))
  rw [←card_image_of_injOn hinj]
  apply card_le_card
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have he := (mem_filter.mp hb).2
  exact Nat.mem_divisors.mpr ⟨⟨b.2,he.symm⟩,hn.ne'⟩

theorem product_sum_le (T : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ shortPairs T,f (shortProduct a))≤
      ∑ n ∈ Ioc 0 (T^2),n.divisors.card*f n := by
  have hmap : ∀ a∈shortPairs T,shortProduct a∈Ioc 0 (T^2) := fun _ ha => shortProduct_mem ha
  rw [←sum_fiberwise_of_maps_to hmap (fun a => f (shortProduct a))]
  apply sum_le_sum
  intro n hn
  rw [sum_congr rfl (fun _ ha => congrArg f (mem_filter.mp ha).2),sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right (f n) (shortProduct_card T n (mem_Ioc.mp hn).1)

theorem short_frequency_mass (T H F : ℕ)
    (hτ : ∀ n∈Ioc 0 (T^2),n.divisors.card≤F) :
    (∑ a∈shortPairs T,∑ b∈shortPairs T,
      ((shortProduct a).gcd (shortProduct b))^2*
        frequencyMass H (shortProduct a)*frequencyMass H (shortProduct b))≤
      F^4*H^2*T^6 := by
  let M := T^2
  let K (n n' : ℕ) : ℕ := (n.gcd n')^2*frequencyMass H n*frequencyMass H n'
  have hfreq (n : ℕ) (hn : n∈Ioc 0 M) : frequencyMass H n≤H*F :=
    (B33GcdFrequency.gcd_sum_le H n (mem_Ioc.mp hn).1).trans (Nat.mul_le_mul_left H (hτ n hn))
  have hpair (n n' : ℕ) (hn : n∈Ioc 0 M) (hn' : n'∈Ioc 0 M) :
      n.divisors.card*(n'.divisors.card*K n n')≤F^4*H^2*(n.gcd n')^2 := by
    calc
      _ ≤ F*(F*((n.gcd n')^2*(H*F)*(H*F))) := by
        dsimp only [K]
        exact Nat.mul_le_mul (hτ n hn)
          (Nat.mul_le_mul (hτ n' hn')
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hfreq n hn)) (hfreq n' hn')))
      _ = _ := by ring
  change (∑ a∈shortPairs T,∑ b∈shortPairs T,K (shortProduct a) (shortProduct b))≤_
  calc
    _ ≤ ∑ n∈Ioc 0 M,n.divisors.card*∑ b∈shortPairs T,K n (shortProduct b) :=
      product_sum_le T _
    _ ≤ ∑ n∈Ioc 0 M,n.divisors.card*∑ n'∈Ioc 0 M,n'.divisors.card*K n n' := by
      apply sum_le_sum
      intro n _
      exact Nat.mul_le_mul_left _ (product_sum_le T _)
    _ ≤ F^4*H^2*∑ n∈Ioc 0 M,∑ n'∈Ioc 0 M,(n.gcd n')^2 := by
      simp only [mul_sum]
      exact sum_le_sum (fun n hn => sum_le_sum (fun n' hn' => hpair n n' hn hn'))
    _ ≤ F^4*H^2*M^3 := Nat.mul_le_mul_left _ (B33GcdSquareMass.gcd_square_sum M)
    _ = _ := by dsimp only [M]; ring

end
end B33RamanujanMass

end

section

namespace B33DiagonalLabelCount

open Finset B33FrequencyDiagonal B33RamanujanMass
open scoped Classical
noncomputable section

theorem positivePairs_card_symm (H n n' : ℕ) (hn : 0<n) (hn' : 0<n') :
    (positivePairs H n n').card=(positivePairs H n' n).card := by
  rw [positivePairs_card H n n' hn hn',positivePairs_card H n' n hn' hn,Nat.gcd_comm n' n]
  congr 1
  exact max_comm _ _

theorem triangle_bound (H n : ℕ) (hn : 0<n) :
    (∑ a∈Ioc 0 n,(positivePairs H a n).card)≤H*n.divisors.card := by
  have hmul : (∑ a∈Ioc 0 n,(positivePairs H a n).card)*n≤H*∑ a∈Ioc 0 n,a.gcd n := by
    simp only [sum_mul,mul_sum]
    apply sum_le_sum
    intro a ha
    have hmax : max a n=n := max_eq_right (mem_Ioc.mp ha).2
    simpa only [hmax] using positivePairs_card_mul_max H a n (mem_Ioc.mp ha).1 hn
  have hgcd : (∑ a∈Ioc 0 n,a.gcd n)≤n*n.divisors.card := by
    have hs : Ioc 0 n=Icc 1 n := by ext a; simp only [mem_Ioc,mem_Icc]; omega
    rw [hs]
    exact B33GcdFrequency.gcd_sum_le n n hn
  have hfin : (∑ a∈Ioc 0 n,(positivePairs H a n).card)*n≤(H*n.divisors.card)*n := by
    calc
      _ ≤ H*∑ a∈Ioc 0 n,a.gcd n := hmul
      _ ≤ H*(n*n.divisors.card) := Nat.mul_le_mul_left H hgcd
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hfin hn

theorem products_count_bound (H M F : ℕ)
    (hτ : ∀ n∈Ioc 0 M,n.divisors.card≤F) :
    (∑ n∈Ioc 0 M,∑ n'∈Ioc 0 M,(positivePairs H n n').card)≤2*H*M*F := by
  let A := ∑ n∈Ioc 0 M,∑ n'∈Ioc 0 M,
    if n≤n' then (positivePairs H n n').card else 0
  let B := ∑ n∈Ioc 0 M,∑ n'∈Ioc 0 M,
    if n'≤n then (positivePairs H n n').card else 0
  have hfilter (n : ℕ) (hn : n≤M) : (Ioc 0 M).filter (fun a => a≤n)=Ioc 0 n := by
    ext a
    simp only [mem_filter,mem_Ioc]
    omega
  have hA : A≤H*F*M := by
    dsimp only [A]
    rw [sum_comm]
    calc
      _ ≤ ∑ _n'∈Ioc 0 M,H*F := by
        apply sum_le_sum
        intro n' hn'
        rw [←sum_filter,hfilter n' (mem_Ioc.mp hn').2]
        exact (triangle_bound H n' (mem_Ioc.mp hn').1).trans (Nat.mul_le_mul_left H (hτ n' hn'))
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
        norm_cast
        ring
  have hB : B≤H*F*M := by
    dsimp only [B]
    calc
      _ ≤ ∑ _n∈Ioc 0 M,H*F := by
        apply sum_le_sum
        intro n hn
        rw [←sum_filter,hfilter n (mem_Ioc.mp hn).2]
        calc
          _ = ∑ a∈Ioc 0 n,(positivePairs H a n).card := by
            apply sum_congr rfl
            intro a ha
            exact positivePairs_card_symm H n a (mem_Ioc.mp hn).1 (mem_Ioc.mp ha).1
          _ ≤ H*n.divisors.card := triangle_bound H n (mem_Ioc.mp hn).1
          _ ≤ H*F := Nat.mul_le_mul_left H (hτ n hn)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
        norm_cast
        ring
  have hsplit : (∑ n∈Ioc 0 M,∑ n'∈Ioc 0 M,(positivePairs H n n').card)≤A+B := by
    dsimp only [A,B]
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro n _
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro n' _
    by_cases h : n≤n'
    · simp only [h,ite_true]
      exact Nat.le_add_right _ _
    · have h' : n'≤n := by omega
      simp only [h,h',ite_false,ite_true,zero_add]
      exact le_rfl
  exact hsplit.trans ((Nat.add_le_add hA hB).trans_eq (by ring))

def labelCount (T H : ℕ) : ℕ :=
  ∑ a∈shortPairs T,∑ b∈shortPairs T,
    (positivePairs H (shortProduct a) (shortProduct b)).card

theorem label_count_bound (T H F : ℕ)
    (hτ : ∀ n∈Ioc 0 (T^2),n.divisors.card≤F) :
    labelCount T H≤2*F^3*H*T^2 := by
  let M := T^2
  let K (n n' : ℕ) := (positivePairs H n n').card
  have hpair (n n' : ℕ) (hn : n∈Ioc 0 M) (hn' : n'∈Ioc 0 M) :
      n.divisors.card*(n'.divisors.card*K n n')≤F^2*K n n' := by
    calc
      _ ≤ F*(F*K n n') := Nat.mul_le_mul (hτ n hn) (Nat.mul_le_mul_right _ (hτ n' hn'))
      _ = _ := by ring
  unfold labelCount
  change (∑ a∈shortPairs T,∑ b∈shortPairs T,K (shortProduct a) (shortProduct b))≤_
  calc
    _ ≤ ∑ n∈Ioc 0 M,n.divisors.card*∑ b∈shortPairs T,K n (shortProduct b) :=
      product_sum_le T _
    _ ≤ ∑ n∈Ioc 0 M,n.divisors.card*∑ n'∈Ioc 0 M,n'.divisors.card*K n n' := by
      apply sum_le_sum
      intro n _
      exact Nat.mul_le_mul_left _ (product_sum_le T _)
    _ ≤ F^2*∑ n∈Ioc 0 M,∑ n'∈Ioc 0 M,K n n' := by
      simp only [mul_sum]
      exact sum_le_sum (fun n hn => sum_le_sum (fun n' hn' => hpair n n' hn hn'))
    _ ≤ F^2*(2*H*M*F) := Nat.mul_le_mul_left _ (products_count_bound H M F hτ)
    _ = _ := by dsimp only [M]; ring

end
end B33DiagonalLabelCount

end

section

namespace B33ActualDiagonalMass

open Finset B33ActualCorrelation B33CorrelationExpansion B33DiagonalLabelCount
open B33PhysicalFiberCount B33PhysicalMomentNorm B33RamanujanMass B33FrequencyDiagonal
open scoped Classical
noncomputable section

def isDiagonal (j k : Label) : Prop := j.2*shortProduct k.1=k.2*shortProduct j.1

def diagonalCount (J : Finset Label) : ℕ :=
  ∑ j ∈ J,∑ k ∈ J,if isDiagonal j k then 1 else 0

theorem isDiagonal_iff (j k : Label) :
    isDiagonal j k ↔ B33CompletedPhaseArithmetic.determinant (j.2:ℤ) (k.2:ℤ)
      (j.1.1:ℤ) (j.1.2:ℤ) (k.1.1:ℤ) (k.1.2:ℤ)=0 := by
  have he : B33CompletedPhaseArithmetic.determinant (j.2:ℤ) (k.2:ℤ)
      (j.1.1:ℤ) (j.1.2:ℤ) (k.1.1:ℤ) (k.1.2:ℤ) =
      ((j.2*shortProduct k.1:ℕ):ℤ)-((k.2*shortProduct j.1:ℕ):ℤ) := by
    unfold B33CompletedPhaseArithmetic.determinant shortProduct
    push_cast
    ring
  unfold isDiagonal
  rw [he,sub_eq_zero]
  norm_cast

theorem diagonal_count_bound (T H F : ℕ) (J : Finset Label)
    (hJ : J ⊆ shortPairs T ×ˢ Ioc 0 H)
    (hτ : ∀ n ∈ Ioc 0 (T^2),n.divisors.card ≤ F) :
    diagonalCount J ≤ 2*F^3*H*T^2 := by
  let K := shortPairs T ×ˢ Ioc 0 H
  have hm : diagonalCount J ≤ diagonalCount K := by
    unfold diagonalCount
    calc
      _ ≤ ∑ j ∈ K,∑ k ∈ J,if isDiagonal j k then 1 else 0 :=
        sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := sum_le_sum (fun _ _ =>
        sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => Nat.zero_le _))
  have he : diagonalCount K=labelCount T H := by
    unfold diagonalCount labelCount
    dsimp only [K]
    simp only [Finset.sum_product]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    unfold positivePairs
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product,isDiagonal]
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro h' _
    by_cases hd : h*shortProduct b=h'*shortProduct a <;> simp [hd]
  apply hm.trans
  rw [he]
  exact label_count_bound T H F hτ

theorem actual_diagonal_bound {m : ℕ} [NeZero m]
    (T H F : ℕ) (J : Finset Label) (A B : ℕ → ℤ) (κ : ℤ)
    {Y D : ℝ} (hY : 1 ≤ Y) (hD : 0 < D) (hDM : D ≤ m)
    (hκ : IsUnit (κ:ZMod m))
    (hJ : J ⊆ shortPairs T ×ˢ Ioc 0 H)
    (hτ : ∀ n ∈ Ioc 0 (T^2),n.divisors.card ≤ F)
    (hvalid : ∀ j ∈ J,0 < j.1.1 ∧ 0 < j.1.2 ∧ (m*j.1.1).Coprime j.1.2)
    (htarget : ∀ j ∈ J,(B j.1.2:ZMod m)=(κ:ZMod m)*(A j.1.1:ZMod m)) :
    let hY₀ : 0 < Y := zero_lt_one.trans_le hY
    (∑ j ∈ J,∑ k ∈ J,if isDiagonal j k then
      ‖pairMoment (physicalBox Y ×ˢ physicalBox Y) (weight m κ Y hY₀) (phase m A B) j k‖ else 0) ≤
      (2*(F:ℝ)^3*H*T^2)*(225*Y*(1+Y/D)) := by
  dsimp only
  let hY₀ : 0 < Y := zero_lt_one.trans_le hY
  let E := 225*Y*(1+Y/D)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hp (j : Label) (hj : j ∈ J) (k : Label) (hk : k ∈ J) :
      ‖pairMoment (physicalBox Y ×ˢ physicalBox Y) (weight m κ Y hY₀) (phase m A B) j k‖ ≤ E := by
    obtain ⟨ht,hv,hc⟩ := hvalid j hj
    obtain ⟨ht',hv',hc'⟩ := hvalid k hk
    have hm : 0 < m := NeZero.pos m
    have hn : 0 < j.1.2*k.1.2 := Nat.mul_pos hv hv'
    have hr : 0 < j.1.1*k.1.1 := Nat.mul_pos ht ht'
    letI : NeZero (j.1.2*k.1.2) := ⟨hn.ne'⟩
    letI : NeZero (j.1.1*k.1.1) := ⟨hr.ne'⟩
    letI : NeZero (m*(j.1.2*k.1.2)) := ⟨(Nat.mul_pos hm hn).ne'⟩
    letI : NeZero (m*(j.1.1*k.1.1)) := ⟨(Nat.mul_pos hm hr).ne'⟩
    have hcomplete : m.Coprime (j.1.2*k.1.2) :=
      (hc.coprime_dvd_left (dvd_mul_right m j.1.1)).mul_right
        (hc'.coprime_dvd_left (dvd_mul_right m k.1.1))
    rw [pairMoment_to_physical hm ht hv ht' hv' hc hc' hcomplete A B κ Y hY₀ hκ
      (htarget j hj) (htarget k hk)]
    exact physical_moment_norm hcomplete κ _ _ hY hD hDM
  have he : (∑ j ∈ J,∑ k ∈ J,if isDiagonal j k then E else 0) =
      (diagonalCount J:ℝ)*E := by
    unfold diagonalCount
    push_cast
    simp only [sum_mul]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    by_cases hd : isDiagonal j k <;> simp only [hd,ite_true,ite_false,one_mul,zero_mul]
  calc
    _ ≤ ∑ j ∈ J,∑ k ∈ J,if isDiagonal j k then E else 0 := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro k hk
      split
      · exact hp j hj k hk
      · exact le_rfl
    _ = (diagonalCount J:ℝ)*E := he
    _ ≤ (2*(F:ℝ)^3*H*T^2)*E :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast diagonal_count_bound T H F J hJ hτ) hE

end
end B33ActualDiagonalMass

end

section

namespace B33FourierLattice

open Real MeasureTheory Filter
open scoped SchwartzMap

noncomputable section

def kernel (a x : ℝ) : ℝ := (1 + (a*x)^2)⁻¹

set_option maxHeartbeats 600000 in
theorem kernel_int_bound {a : ℝ} (ha : 0<a) :
    Summable (fun n : ℤ => kernel a n) ∧
      (∑' n : ℤ,kernel a n) ≤ 1+Real.pi/a := by
  let f : ℝ → ℝ := kernel a
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    apply inv_anti₀ (by positivity)
    change 1+(a*x)^2 ≤ 1+(a*y)^2
    have hax : 0 ≤ a*x := mul_nonneg ha.le hx
    have hxy' : a*x ≤ a*y := mul_le_mul_of_nonneg_left hxy ha.le
    nlinarith
  have hint : IntegrableOn f (Set.Ioi 0) :=
    (integrable_inv_one_add_mul_sq ha.ne').integrableOn
  have hnon : ∀ x ∈ Set.Ioi (0:ℝ),0≤f x := by
    intro x hx
    unfold f kernel
    positivity
  have hnat : Summable (fun n : ℕ => f n) :=
    hanti.summable_of_integrableOn_Ioi_zero hint hnon
  have hsuc : Summable (fun n : ℕ => f (n+1:ℕ)) :=
    (summable_nat_add_iff 1).2 hnat
  have hnegsuc : Summable (fun n : ℕ => kernel a (-(n+1:ℤ))) := by
    simpa only [f,kernel,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Nat.cast_add,Nat.cast_one,mul_neg,neg_sq] using hsuc
  have hnat' : Summable (fun n : ℕ => kernel a (n:ℤ)) := by
    simpa only [f,Int.cast_natCast] using hnat
  refine ⟨Summable.of_nat_of_neg_add_one hnat' hnegsuc,?_⟩
  have hformula : (∫ x in Set.Ioi (0:ℝ),f x)=Real.pi/(2*a) := by
    change (∫ x in Set.Ioi (0:ℝ),(1+(a*x)^2)⁻¹)=_
    rw [integral_comp_mul_left_Ioi (fun x : ℝ => (1+x^2)⁻¹) 0 ha]
    simp only [mul_zero,integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero,
      smul_eq_mul]
    ring
  have hpos := hanti.tsum_add_one_le_integral hint hnon
  rw [hformula] at hpos
  have hsplit := tsum_of_nat_of_neg_add_one
    (f:=fun n : ℤ => kernel a n) hnat' hnegsuc
  have hsplit' : (∑' n : ℤ,kernel a n)=
      (∑' n : ℕ,f n)+(∑' n : ℕ,f (n+1:ℕ)) := by
    simpa only [f,kernel,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Nat.cast_add,Nat.cast_one,mul_neg,neg_sq] using hsplit
  have hnat_eq : (∑' n : ℕ,f n)=1+∑' n : ℕ,f (n+1:ℕ) := by
    simpa only [f,kernel,Nat.cast_zero,mul_zero,zero_pow,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,inv_one] using
      hnat.tsum_eq_zero_add
  rw [hsplit',hnat_eq]
  have he : 2*(Real.pi/(2*a))=Real.pi/a := by ring
  linarith only [hpos,he]

theorem schwartz_envelope (f : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0<C ∧ ∀ x : ℝ,‖f x‖≤C*kernel 1 x := by
  let A := SchwartzMap.seminorm ℝ 0 0 f
  let B := SchwartzMap.seminorm ℝ 2 0 f
  refine ⟨|A|+|B|+1,by positivity,?_⟩
  intro x
  have h0 : ‖f x‖≤|A| := (f.norm_le_seminorm ℝ x).trans (le_abs_self A)
  have h2 : x^2*‖f x‖≤|B| := by
    have h := (f.norm_pow_mul_le_seminorm ℝ 2 x).trans (le_abs_self B)
    simpa only [Real.norm_eq_abs,sq_abs] using h
  unfold kernel
  rw [one_mul,←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<1+x^2)).2
  nlinarith

theorem schwartz_scaled_mass (f : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0<C ∧ ∀ a : ℝ,0<a →
      Summable (fun n : ℤ => a*‖f (a*n)‖) ∧
      (∑' n : ℤ,a*‖f (a*n)‖)≤C*(a+Real.pi) := by
  obtain ⟨C,hC,henv⟩ := schwartz_envelope f
  refine ⟨C,hC,?_⟩
  intro a ha
  obtain ⟨hk,hbound⟩ := kernel_int_bound ha
  have hp : ∀ n : ℤ,‖f (a*n)‖≤C*kernel a n := by
    intro n
    simpa only [kernel,one_mul] using henv (a*n)
  have hs : Summable (fun n : ℤ => ‖f (a*n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hp (hk.mul_left C)
  refine ⟨hs.mul_left a,?_⟩
  rw [tsum_mul_left]
  have hb := hs.tsum_le_tsum hp (hk.mul_left C)
  rw [tsum_mul_left] at hb
  calc
    _ ≤ a*(C*(1+Real.pi/a)) := mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left hbound hC.le)) ha.le
    _ = _ := by field_simp

end
end B33FourierLattice

end

section

namespace B33FourierDecay

open Real
open scoped SchwartzMap
noncomputable section

def inverseCube (n : ℤ) : ℝ := (|(n:ℝ)|^3)⁻¹

theorem inverseCube_summable : Summable inverseCube := by
  change Summable (fun n : ℤ => (|(n:ℝ)|^3)⁻¹)
  have h := Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<3)
  simpa only [Real.rpow_neg (abs_nonneg _),Real.rpow_ofNat] using h

def nonzeroMass (f : 𝓢(ℝ,ℂ)) (a : ℝ) : ℝ :=
  ∑' n : ℤ,if n=0 then 0 else a*‖f (a*n)‖

theorem schwartz_nonzero_decay (f : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0<C ∧ ∀ a : ℝ,0<a →
      Summable (fun n : ℤ => if n=0 then 0 else a*‖f (a*n)‖) ∧
      nonzeroMass f a≤C/a^2 := by
  obtain ⟨K,hK,hdec⟩ := f.decay 3 0
  let B := ∑' n : ℤ,inverseCube n
  have hB : 0≤B := tsum_nonneg (fun n => by unfold inverseCube; positivity)
  refine ⟨K*B+1,by positivity,?_⟩
  intro a ha
  have hp : ∀ n : ℤ,(if n=0 then 0 else a*‖f (a*n)‖)≤(K/a^2)*inverseCube n := by
    intro n
    by_cases hn : n=0
    · subst n
      simp only [ite_true,inverseCube,Int.cast_zero,abs_zero,zero_pow,
        ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,inv_zero,mul_zero,le_refl]
    rw [if_neg hn]
    have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
    have hn0 : 0 < |(n:ℝ)| := abs_pos.mpr hn'
    have hd : (a*|(n:ℝ)|)^3*‖f (a*n)‖≤K := by
      have h := hdec (a*n)
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_mul,abs_of_pos ha] using h
    have he : (K/a^2)*inverseCube n=K/(a^2*|(n:ℝ)|^3) := by
      unfold inverseCube
      field_simp
    rw [he]
    apply (le_div_iff₀ (mul_pos (pow_pos ha _) (pow_pos hn0 _))).2
    convert hd using 1 <;> ring
  have hs : Summable (fun n : ℤ => if n=0 then 0 else a*‖f (a*n)‖) :=
    Summable.of_nonneg_of_le (fun n => by split <;> positivity) hp
      (inverseCube_summable.mul_left (K/a^2))
  refine ⟨hs,?_⟩
  unfold nonzeroMass
  calc
    _ ≤ ∑' n : ℤ,(K/a^2)*inverseCube n :=
      hs.tsum_le_tsum hp (inverseCube_summable.mul_left (K/a^2))
    _ = (K*B)/a^2 := by rw [tsum_mul_left]; dsimp only [B]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

end
end B33FourierDecay

end

section

namespace B33FourierPairMass

open Finset
open scoped Classical
noncomputable section

def offMass (s t : Finset ℤ) (f g : ℤ → ℝ) : ℝ :=
  ∑ i∈s,∑ j∈t,if i=0 ∧ j=0 then 0 else f i*g j

theorem offMass_identity (s t : Finset ℤ) (f g : ℤ → ℝ) :
    offMass s t f g=
      (∑ i∈s,if i=0 then 0 else f i)*(∑ j∈t,g j)+
      (if 0∈s then f 0 else 0)*(∑ j∈t,if j=0 then 0 else g j) := by
  have hp (i j : ℤ) :
      (if i=0 ∧ j=0 then 0 else f i*g j)=
      (if i=0 then 0 else f i)*g j+
      (if i=0 then f 0 else 0)*(if j=0 then 0 else g j) := by
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [hi,hj]
  unfold offMass
  simp_rw [hp,sum_add_distrib,←mul_sum]
  rw [←sum_mul,←sum_mul]
  simp only [sum_ite_eq']

theorem scalar_bound {a b C D K fn fz gt gn : ℝ}
    (ha : 0<a) (hb : 0<b) (hC : 0≤C) (hD : 0≤D) (hK : 1≤K)
    (hab : a≤K*b) (hba : b≤K*a)
    (hfn : 0≤fn) (hfz : 0≤fz) (hgt : 0≤gt) (hgn : 0≤gn)
    (hfg : fn+fz≤C*(1+a)) (hg : gt≤D*(1+b)) (hgn' : gn≤gt)
    (hfn' : fn≤C/a^2) (hfz' : fz≤C*a) (hgd : gn≤D/b^2) :
    fn*gt+fz*gn≤C*D*(K^2+3*K+3) := by
  have hK0 : 0≤K := zero_le_one.trans hK
  by_cases ha1 : a≤1
  · have hbK : b≤K := hba.trans (by nlinarith)
    have hsum : fn+fz≤2*C := hfg.trans (by nlinarith)
    have hgt' : gt≤D*(1+K) := hg.trans (by nlinarith)
    calc
      _ ≤ (fn+fz)*gt := by nlinarith
      _ ≤ (2*C)*(D*(1+K)) := mul_le_mul hsum hgt' hgt (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC hD) (sq_nonneg K)]
  · have ha1' : 1≤a := (lt_of_not_ge ha1).le
    have hg' : gt≤D*((1+K)*a) := hg.trans (by nlinarith)
    have hfirst : fn*gt≤C*D*(1+K) := by
      calc
        _ ≤ (C/a^2)*(D*((1+K)*a)) := mul_le_mul hfn' hg' hgt (by positivity)
        _ = (C*D*(1+K))/a := by field_simp
        _ ≤ _ := div_le_self (by positivity) ha1'
    have hsquare : a^2≤K^2*b^2 := by
      have h := pow_le_pow_left₀ ha.le hab 2
      simpa only [mul_pow] using h
    have hratio : a/b^2≤K^2 := by
      apply (div_le_iff₀ (pow_pos hb _)).2
      nlinarith
    have hsecond : fz*gn≤C*D*K^2 := by
      calc
        _ ≤ (C*a)*(D/b^2) := mul_le_mul hfz' hgd hgn (by positivity)
        _ = (C*D)*(a/b^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hratio (mul_nonneg hC hD)
    nlinarith [mul_nonneg (mul_nonneg hC hD) hK0]

end
end B33FourierPairMass

end

section

namespace B33SchwartzPair

open Finset Real B33FourierDecay B33FourierPairMass
open scoped Classical SchwartzMap
noncomputable section

def sample (f : 𝓢(ℝ,ℂ)) (a : ℝ) (n : ℤ) : ℝ := a*‖f (a*n)‖

theorem sampling_bounds (f : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0<C ∧ ∀ a : ℝ,0<a →
      Summable (sample f a) ∧
      Summable (fun n : ℤ => if n=0 then 0 else sample f a n) ∧
      (∑' n : ℤ,sample f a n)≤C*(1+a) ∧
      nonzeroMass f a≤C/a^2 ∧ sample f a 0≤C*a := by
  obtain ⟨A,hA,hfull⟩ := B33FourierLattice.schwartz_scaled_mass f
  obtain ⟨B,hB,hdec⟩ := schwartz_nonzero_decay f
  let C := A*(1+Real.pi)+B+‖f 0‖+1
  have hC : 0<C := by dsimp only [C]; positivity
  have hApi : 0≤A*(1+Real.pi) := by positivity
  have hAC : A*(1+Real.pi)≤C := by dsimp only [C]; linarith [norm_nonneg (f 0)]
  have hBC : B≤C := by dsimp only [C]; linarith [norm_nonneg (f 0)]
  have hzC : ‖f 0‖≤C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro a ha
  obtain ⟨hs,ht⟩ := hfull a ha
  obtain ⟨hsn,hn⟩ := hdec a ha
  refine ⟨hs,hsn,?_,hn.trans (div_le_div_of_nonneg_right hBC (by positivity)),?_⟩
  · apply ht.trans
    calc
      _ ≤ (A*(1+Real.pi))*(1+a) := by nlinarith [Real.pi_pos,mul_pos ha Real.pi_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_right hAC (by positivity)
  · change a*‖f (a*(0:ℤ))‖≤C*a
    simp only [Int.cast_zero,mul_zero]
    calc
      _ = ‖f 0‖*a := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hzC ha.le

private theorem finite_split (s : Finset ℤ) (f : ℤ → ℝ) :
    (∑ i∈s,if i=0 then 0 else f i)+(if 0∈s then f 0 else 0)=∑ i∈s,f i := by
  have he : (∑ i∈s,if i=0 then f 0 else 0)=(if 0∈s then f 0 else 0) := by simp
  rw [←he,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i=0 <;> simp [hi]

theorem finite_nonzero_pair_bound (f g : 𝓢(ℝ,ℂ)) :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∀ (a b K : ℝ),0<a → 0<b → 1≤K →
      a≤K*b → b≤K*a → ∀ s t : Finset ℤ,
      offMass s t (sample f a) (sample g b)≤C*D*(K^2+3*K+3) := by
  obtain ⟨C,hC,hf⟩ := sampling_bounds f
  obtain ⟨D,hD,hg⟩ := sampling_bounds g
  refine ⟨C,D,hC,hD,?_⟩
  intro a b K ha hb hK hab hba s t
  obtain ⟨hfs,hfns,hft,hfn,hfz⟩ := hf a ha
  obtain ⟨hgs,hgns,hgt,hgn,hgz⟩ := hg b hb
  have hf0 : ∀ i : ℤ,0 ≤ sample f a i := fun i => mul_nonneg ha.le (norm_nonneg _)
  have hg0 : ∀ i : ℤ,0 ≤ sample g b i := fun i => mul_nonneg hb.le (norm_nonneg _)
  have hfn0 : 0≤∑ i∈s,if i=0 then 0 else sample f a i :=
    sum_nonneg (fun i _ => by split; exact le_rfl; exact hf0 i)
  have hfz0 : 0≤(if 0∈s then sample f a 0 else 0) := by
    split
    · exact hf0 0
    · exact le_rfl
  have hgt0 : 0≤∑ j∈t,sample g b j := sum_nonneg (fun j _ => hg0 j)
  have hgn0 : 0≤∑ j∈t,if j=0 then 0 else sample g b j :=
    sum_nonneg (fun j _ => by split; exact le_rfl; exact hg0 j)
  have hsumf : (∑ i∈s,if i=0 then 0 else sample f a i)+
      (if 0∈s then sample f a 0 else 0)≤C*(1+a) := by
    rw [finite_split]
    exact (hfs.sum_le_tsum s (fun i _ => hf0 i)).trans hft
  have hsumg : (∑ j∈t,sample g b j)≤D*(1+b) :=
    (hgs.sum_le_tsum t (fun j _ => hg0 j)).trans hgt
  have hng : (∑ j∈t,if j=0 then 0 else sample g b j)≤∑ j∈t,sample g b j := by
    apply sum_le_sum
    intro j _
    by_cases hj : j=0
    · simp only [hj,ite_true]
      exact hg0 0
    · simp only [if_neg hj,le_refl]
  have hnf : (∑ i∈s,if i=0 then 0 else sample f a i)≤C/a^2 :=
    (hfns.sum_le_tsum s (fun i _ => by split; exact le_rfl; exact hf0 i)).trans hfn
  have hnz : (∑ j∈t,if j=0 then 0 else sample g b j)≤D/b^2 :=
    (hgns.sum_le_tsum t (fun j _ => by split; exact le_rfl; exact hg0 j)).trans hgn
  have hfzz : (if 0∈s then sample f a 0 else 0)≤C*a := by
    split
    · exact hfz
    · positivity
  rw [offMass_identity]
  exact scalar_bound ha hb hC.le hD.le hK hab hba hfn0 hfz0 hgt0 hgn0
    hsumf hsumg hng hnf hfzz hnz

end
end B33SchwartzPair

end

section

namespace B33DualCompletedBound

open Finset B33TwoStageCompletion B33SchwartzPair B33FourierPairMass
open scoped Classical SchwartzMap
noncomputable section

def dualWeight (f : 𝓢(ℝ,ℂ)) (a : ℝ) (l : ℤ) : ℂ := (a:ℂ)*f (a*l)

theorem dualWeight_norm (f : 𝓢(ℝ,ℂ)) {a : ℝ} (ha : 0≤a) (l : ℤ) :
    ‖dualWeight f a l‖=sample f a l := by
  rw [dualWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  rfl

theorem finite_dual_bound (f g : 𝓢(ℝ,ℂ)) :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∀ (a b K : ℝ),0<a → 0<b → 1≤K →
      a≤K*b → b≤K*a → ∀ (w z : ℤ → ℂ),
      (∀ i,‖w i‖ ≤ sample f a i) → (∀ j,‖z j‖ ≤ sample g b j) → ∀ (m n r : ℕ)
      [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
      (h : m.Coprime n) (κ c₁ c₂ : ℤ) (s t : Finset ℤ),
      ‖∑ i∈s,∑ j∈t,if i=0 ∧ j=0 then 0 else
        w i*z j*completedMoment (r:=r) h κ i j c₁ c₂‖≤
      C*D*(K^2+3*K+3)*
        (((m*r).divisors.card:ℝ)*n.divisors.card*
          Real.sqrt (m*r:ℕ)*Real.sqrt n*
          Real.sqrt (((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ):ℝ)) := by
  obtain ⟨C,D,hC,hD,hfg⟩ := finite_nonzero_pair_bound f g
  refine ⟨C,D,hC,hD,?_⟩
  intro a b K ha hb hK hab hba w z hw hz m n r _ _ _ _ _ h κ c₁ c₂ s t
  let B := ((m*r).divisors.card:ℝ)*n.divisors.card*
    Real.sqrt (m*r:ℕ)*Real.sqrt n*
    Real.sqrt (((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ):ℝ)
  have hB : 0≤B := by dsimp only [B]; positivity
  have hnorm (i j : ℤ) : ‖completedMoment (r:=r) h κ i j c₁ c₂‖≤B := by
    exact completedMoment_gcd_product h κ i j c₁ c₂ le_rfl
  have hp (i j : ℤ) :
      ‖if i=0 ∧ j=0 then 0 else
        w i*z j*completedMoment (r:=r) h κ i j c₁ c₂‖≤
      B*(if i=0 ∧ j=0 then 0 else sample f a i*sample g b j) := by
    split
    · simp only [norm_zero,mul_zero,le_refl]
    · rw [norm_mul,norm_mul]
      have hp' : ‖w i‖*‖z j‖ ≤ sample f a i*sample g b j :=
        mul_le_mul (hw i) (hz j) (norm_nonneg _) (by unfold sample; positivity)
      calc
        _ ≤ (sample f a i*sample g b j)*B :=
          mul_le_mul hp' (hnorm i j) (norm_nonneg _) (by unfold sample; positivity)
        _ = _ := mul_comm _ _
  calc
    _ ≤ ∑ i∈s,∑ j∈t,B*(if i=0 ∧ j=0 then 0 else sample f a i*sample g b j) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j hj => hp i j))
    _ = B*offMass s t (sample f a) (sample g b) := by
      unfold offMass
      simp only [mul_sum]
    _ ≤ B*(C*D*(K^2+3*K+3)) :=
      mul_le_mul_of_nonneg_left (hfg a b K ha hb hK hab hba s t) hB
    _ = _ := mul_comm _ _

end
end B33DualCompletedBound

end

section

namespace B33RectangularLimit

open Filter Finset
open scoped Topology
noncomputable section

theorem product_bound_summability {ι κ : Type*} (F : ι → κ → ℂ)
    (f : ι → ℝ) (g : κ → ℝ) (B : ℝ)
    (hf : Summable f) (hg : Summable g)
    (h : ∀ i j,‖F i j‖≤f i*g j*B) :
    (∀ i,Summable (F i)) ∧ Summable (fun i => ∑' j,F i j) := by
  have hrow (i : ι) : Summable (F i) :=
    Summable.of_norm_bounded ((hg.mul_left (f i)).mul_right B) (h i)
  refine ⟨hrow,?_⟩
  apply Summable.of_norm_bounded (hf.mul_right ((∑' j,g j)*B))
  intro i
  have hb := tsum_of_norm_bounded ((hg.hasSum.mul_left (f i)).mul_right B) (h i)
  simpa only [mul_assoc] using hb

theorem norm_tsum_tsum_le_of_rectangles {ι κ : Type*}
    (F : ι → κ → ℂ) (B : ℝ)
    (hrow : ∀ i,Summable (F i))
    (hout : Summable (fun i => ∑' j,F i j))
    (hrect : ∀ s : Finset ι,∀ t : Finset κ,‖∑ i∈s,∑ j∈t,F i j‖≤B) :
    ‖∑' i,∑' j,F i j‖≤B := by
  have hs (s : Finset ι) : ‖∑ i∈s,∑' j,F i j‖≤B := by
    have ht : Tendsto (fun t : Finset κ => ∑ i∈s,∑ j∈t,F i j)
        atTop (𝓝 (∑ i∈s,∑' j,F i j)) :=
      tendsto_finsetSum s (fun i hi => (hrow i).hasSum)
    exact le_of_tendsto ht.norm (Eventually.of_forall (hrect s))
  exact le_of_tendsto hout.hasSum.norm (Eventually.of_forall hs)

end
end B33RectangularLimit

end

section

namespace B33CompletedSchwartzBound

open Finset B33TwoStageCompletion B33SchwartzPair B33RectangularLimit
open scoped Classical SchwartzMap
noncomputable section

def momentBound (m n r : ℕ) (c₁ c₂ : ℤ) : ℝ :=
  ((m*r).divisors.card:ℝ)*n.divisors.card*
    Real.sqrt (m*r:ℕ)*Real.sqrt n*
    Real.sqrt (((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ):ℝ)

theorem moment_norm_le {m n r : ℕ}
    [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
    (h : m.Coprime n) (κ i j c₁ c₂ : ℤ) :
    ‖completedMoment (r:=r) h κ i j c₁ c₂‖ ≤ momentBound m n r c₁ c₂ := by
  exact completedMoment_gcd_product h κ i j c₁ c₂ le_rfl

theorem infinite_dual_bound (f g : 𝓢(ℝ,ℂ)) :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∀ (a b K : ℝ),0<a → 0<b → 1≤K →
      a≤K*b → b≤K*a → ∀ (w z : ℤ → ℂ),
      (∀ i,‖w i‖ ≤ sample f a i) → (∀ j,‖z j‖ ≤ sample g b j) → ∀ (m n r : ℕ)
      [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
      (h : m.Coprime n) (κ c₁ c₂ : ℤ),
      ‖∑' i : ℤ,∑' j : ℤ,if i=0 ∧ j=0 then 0 else
        w i*z j*completedMoment (r:=r) h κ i j c₁ c₂‖≤
      C*D*(K^2+3*K+3)*momentBound m n r c₁ c₂ := by
  obtain ⟨C,D,hC,hD,hfinite⟩ := B33DualCompletedBound.finite_dual_bound f g
  obtain ⟨A,hA,hfs⟩ := sampling_bounds f
  obtain ⟨E,hE,hgs⟩ := sampling_bounds g
  refine ⟨C,D,hC,hD,?_⟩
  intro a b K ha hb hK hab hba w z hw hz m n r _ _ _ _ _ h κ c₁ c₂
  let B := momentBound m n r c₁ c₂
  let F (i j : ℤ) : ℂ := if i=0 ∧ j=0 then 0 else
    w i*z j*completedMoment (r:=r) h κ i j c₁ c₂
  have hB : 0≤B := by dsimp only [B,momentBound]; positivity
  have henv (i j : ℤ) : ‖F i j‖ ≤ sample f a i*sample g b j*B := by
    dsimp only [F]
    split
    · rw [norm_zero]
      unfold sample
      positivity
    · rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_mul (hw i) (hz j) (norm_nonneg _) (by unfold sample; positivity)
      · exact moment_norm_le h κ i j c₁ c₂
      · exact norm_nonneg _
      · unfold sample
        positivity
  obtain ⟨hrow,hout⟩ := product_bound_summability F (sample f a) (sample g b) B
    (hfs a ha).1 (hgs b hb).1 henv
  apply norm_tsum_tsum_le_of_rectangles F _ hrow hout
  intro s t
  exact hfinite a b K ha hb hK hab hba w z hw hz m n r h κ c₁ c₂ s t

end
end B33CompletedSchwartzBound

end

section

namespace B33RamanujanCompletion

open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open B33TwoStageCompletion B33EffectiveCRT
open scoped Classical
noncomputable section

theorem zero_congr {c d : ℕ} [NeZero c] [NeZero d] (hc : c=d) (b : ℤ) :
    completeKloosterman c 0 b=completeKloosterman d 0 b := by
  subst d
  rfl

theorem prime_power_zero_bound (p : ℕ) [Fact p.Prime] (k : ℕ) (b : ℤ) :
    ‖completeKloosterman (p^k) 0 b‖≤((p^k).gcd b.natAbs:ℝ) := by
  have hp : p.Prime := Fact.out
  induction k generalizing b with
  | zero =>
    rw [zero_congr (pow_zero p) b]
    rw [show completeKloosterman 1 0 b=1 from localGlobal_completeKloosterman_one 0 b]
    simp
  | succ k ih =>
    by_cases hb : (p:ℤ)∣b
    · obtain ⟨d,rfl⟩ := hb
      have hg : (p^(k+1)).gcd ((p:ℤ)*d).natAbs=p*((p^k).gcd d.natAbs) := by
        rw [pow_succ',Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]
      calc
        _ ≤ (p:ℝ)*‖completeKloosterman (p^k) 0 d‖ := by
          simpa only [mul_zero,Int.cast_zero] using localGlobal_prime_power_descent_norm p k 0 d
        _ ≤ (p:ℝ)*((p^k).gcd d.natAbs:ℝ) :=
          mul_le_mul_of_nonneg_left (ih d) (Nat.cast_nonneg p)
        _ = _ := by rw [hg,Nat.cast_mul]
    · cases k with
      | zero =>
        have he : completeKloosterman (p^(0+1)) 0 b = -1 := by
          rw [zero_congr (c:=p^(0+1)) (d:=p) (by simp) b]
          exact completeKloosterman_prime_zero_left p b hb
        rw [he,norm_neg,norm_one]
        exact_mod_cast Nat.gcd_pos_of_pos_left b.natAbs (pow_pos hp.pos _)
      | succ k =>
        have he : completeKloosterman (p^(k+1+1)) 0 b=0 := by
          rw [zero_congr (pow_succ' p (k+1)) b]
          simpa only [Int.cast_zero] using completeKloosterman_prime_power_vanish_left p k 0 b
            (dvd_zero _) hb
        rw [he,norm_zero]
        positivity

theorem zero_bound (c : ℕ) [NeZero c] (b : ℤ) :
    ‖completeKloosterman c 0 b‖≤(c.gcd b.natAbs:ℝ) := by
  have hall : ∀ (c : ℕ) (_ : NeZero c) (b : ℤ),
      ‖completeKloosterman c 0 b‖≤(c.gcd b.natAbs:ℝ) := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_
    · intro hc
      exact False.elim (hc.out rfl)
    · intro p k hp hc b
      let : Fact p.Prime := ⟨hp⟩
      exact prime_power_zero_bound p k b
    · intro m n hm hn hmn hmb hnb hc b
      let : NeZero m := ⟨by omega⟩
      let : NeZero n := ⟨by omega⟩
      have ht := localGlobal_bezout_coprime m n hmn
      have hleft := hmb inferInstance (b*m.gcdB n)
      have hright := hnb inferInstance (b*m.gcdA n)
      have hl := localGlobal_gcd_twist m (m.gcdB n) 0 b ht.1
      have hr := localGlobal_gcd_twist n (m.gcdA n) 0 b ht.2
      simp only [zero_mul,Int.natAbs_zero,Nat.gcd_zero_left] at hl hr
      rw [hl] at hleft
      rw [hr] at hright
      have he := completeKloosterman_crt m n hmn 0 b
      simp only [zero_mul,Int.cast_zero] at he
      rw [he,norm_mul,localGlobal_gcd_coprime_mul m n b.natAbs hmn,Nat.cast_mul]
      exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
  exact hall c inferInstance b

theorem completed_zero_eq {m n r : ℕ}
    [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
    (h : m.Coprime n) (κ C₁ C₂ : ℤ) :
    completedMoment (r:=r) h κ 0 0 C₁ C₂=
      completeKloosterman (m*r) 0 C₁*completeKloosterman n 0 C₂ := by
  rw [completedMoment_eq]
  simp only [mul_zero,zero_mul,zero_add,Int.cast_zero]

theorem completed_zero_bound {m n r : ℕ}
    [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
    (h : m.Coprime n) (κ C₁ C₂ : ℤ) :
    ‖completedMoment (r:=r) h κ 0 0 C₁ C₂‖≤
      (((m*r).gcd C₁.natAbs)*(n.gcd C₂.natAbs):ℕ) := by
  rw [completed_zero_eq,norm_mul,Nat.cast_mul]
  exact mul_le_mul (zero_bound _ _) (zero_bound _ _) (norm_nonneg _) (by positivity)

theorem effective_zero_bound {q S t v t' v' : ℕ}
    [NeZero (q*S)] [NeZero (v*v')] [NeZero (t*t')]
    {A A' B B' a a' h h' κ : ℤ}
    (hq : q.Prime) (hS : 0<S) (ht : 0<t) (hv : 0<v) (ht' : 0<t') (hv' : 0<v')
    (hmn : (q*S).Coprime (v*v'))
    (htv : t.Coprime v) (ht'v' : t'.Coprime v')
    (hAt : IsCoprime (t:ℤ) A) (hAt' : IsCoprime (t':ℤ) A')
    (hBv : IsCoprime (v:ℤ) B) (hBv' : IsCoprime (v':ℤ) B')
    (ha : IsCoprime (q:ℤ) a) (haa : a ≡ a' [ZMOD (q:ℤ)])
    (hA : A*(v:ℤ) ≡ a [ZMOD (q:ℤ)])
    (hA' : A'*(v':ℤ) ≡ a' [ZMOD (q:ℤ)])
    (hsize : |B33CompletedPhaseArithmetic.determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ)| < (q:ℤ))
    (hneq : B33CompletedPhaseArithmetic.determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ) ≠ 0) :
    ‖completedMoment (r:=t*t') hmn κ 0 0
      (leftCoefficient A A' h h' t t') (leftCoefficient B B' h h' v v')‖≤
        (S*((t*v).gcd (t'*v'))^2*(Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ)):ℕ) := by
  let C₁ := leftCoefficient A A' h h' t t'
  let C₂ := leftCoefficient B B' h h' v v'
  let G := S*((t*v).gcd (t'*v'))^2*(Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ))
  have hunit (n : ℕ) : IsCoprime (n:ℤ) (1:ℤ) := ⟨0,1,by simp⟩
  have hd := effective_gcd_product_dvd (S:=S) hq ht hv htv ht'v' hAt hAt' hBv hBv'
    ha haa hA hA' (hunit _) (hunit _) hsize hneq
  have hd' : (((q*S)*(t*t')).gcd C₁.natAbs)*(v*v').gcd C₂.natAbs∣G := by
    simpa only [one_mul,Int.gcd_def,Int.natAbs_natCast,Nat.gcd_comm,C₁,C₂,G] using hd
  have hg : 0<(t*v).gcd (t'*v') := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht hv)
  have hg₁ : 0<Int.gcd h (t*v:ℕ) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ht hv)
  have hg₂ : 0<Int.gcd h' (t'*v':ℕ) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ht' hv')
  have hG : 0<G := by dsimp only [G]; positivity
  exact (completed_zero_bound hmn κ C₁ C₂).trans (by exact_mod_cast Nat.le_of_dvd hG hd')

end
end B33RamanujanCompletion

end

section

namespace B33FullCompletedBound

open Finset B33TwoStageCompletion B33SchwartzPair B33RectangularLimit
open B33CompletedSchwartzBound
open scoped Classical SchwartzMap
noncomputable section

theorem rectangle_split (F : ℤ → ℤ → ℂ) (s t : Finset ℤ) :
    (∑ j∈t,∑ i∈s,F i j)=
      (∑ j∈t,∑ i∈s,if i=0 ∧ j=0 then 0 else F i j)+
        (if 0∈s ∧ 0∈t then F 0 0 else 0) := by
  calc
    _ = ∑ j∈t,∑ i∈s,((if i=0 ∧ j=0 then 0 else F i j)+
        (if i=0 then if j=0 then F 0 0 else 0 else 0)) := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [hi,hj]
    _ = _ := by
      simp only [sum_add_distrib]
      congr 1
      by_cases hs : 0∈s <;> by_cases ht : 0∈t <;> simp [hs,ht]

theorem full_dual_bound (f g : 𝓢(ℝ,ℂ)) :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∀ (a b K : ℝ),0<a → 0<b → 1≤K →
      a≤K*b → b≤K*a → ∀ (w z : ℤ → ℂ),
      (∀ i,‖w i‖ ≤ sample f a i) → (∀ j,‖z j‖ ≤ sample g b j) → ∀ (m n r : ℕ)
      [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
      (h : m.Coprime n) (κ c₁ c₂ : ℤ),
      ‖∑' j : ℤ,∑' i : ℤ,w i*z j*completedMoment (r:=r) h κ i j c₁ c₂‖≤
      C*D*(K^2+3*K+3)*momentBound m n r c₁ c₂+
        ‖w 0‖*‖z 0‖*(((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ):ℝ) := by
  obtain ⟨C,D,hC,hD,hfinite⟩ := B33DualCompletedBound.finite_dual_bound f g
  obtain ⟨A,hA,hfs⟩ := sampling_bounds f
  obtain ⟨E,hE,hgs⟩ := sampling_bounds g
  refine ⟨C,D,hC,hD,?_⟩
  intro a b K ha hb hK hab hba w z hw hz m n r _ _ _ _ _ h κ c₁ c₂
  let B := momentBound m n r c₁ c₂
  let G : ℝ := ((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ)
  let F (i j : ℤ) : ℂ := w i*z j*completedMoment (r:=r) h κ i j c₁ c₂
  have henv (j i : ℤ) : ‖F i j‖ ≤ sample g b j*sample f a i*B := by
    dsimp only [F]
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (sample f a i*sample g b j)*B := by
        apply mul_le_mul
        · exact mul_le_mul (hw i) (hz j) (norm_nonneg _) (by unfold sample; positivity)
        · exact moment_norm_le h κ i j c₁ c₂
        · exact norm_nonneg _
        · unfold sample
          positivity
      _ = _ := by ring
  obtain ⟨hrow,hout⟩ := product_bound_summability (fun j i => F i j)
    (sample g b) (sample f a) B (hgs b hb).1 (hfs a ha).1 henv
  apply norm_tsum_tsum_le_of_rectangles (fun j i => F i j) _ hrow hout
  intro t s
  rw [rectangle_split F s t]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [Finset.sum_comm]
    exact hfinite a b K ha hb hK hab hba w z hw hz m n r h κ c₁ c₂ s t
  · change ‖if 0∈s ∧ 0∈t then F 0 0 else 0‖≤‖w 0‖*‖z 0‖*G
    split
    · dsimp only [F]
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left
        (B33RamanujanCompletion.completed_zero_bound h κ c₁ c₂) (by positivity)
    · rw [norm_zero]
      dsimp only [G]
      positivity

end
end B33FullCompletedBound

end

section

namespace B33PhysicalPairBound

open B33SchwartzPair B33CompletedSchwartzBound B33PhysicalCRTCompletion
open B33WindowDilation B33FixedMajorant
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem physical_pair_bound :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∀ (Y K : ℝ) (hY : 0<Y),1≤K →
      ∀ (m n r : ℕ) [NeZero m] [NeZero n] [NeZero r]
      [NeZero (m*n)] [NeZero (m*r)] (h : m.Coprime n) (κ c₁ c₂ : ℤ),
      Y/((m*r:ℕ):ℝ) ≤ K*(Y/((m*n:ℕ):ℝ)) →
      Y/((m*n:ℕ):ℝ) ≤ K*(Y/((m*r:ℕ):ℝ)) →
      ‖physicalMoment (r:=r) h κ c₁ c₂
        (fun u => (window majorant Y hY) (u:ℝ))
        (fun w => (window majorant Y hY) (w:ℝ))‖ ≤
      C*D*(K^2+3*K+3)*momentBound m n r c₁ c₂+
        (Y/((m*r:ℕ):ℝ))*(Y/((m*n:ℕ):ℝ))*‖(𝓕 majorant) 0‖^2*
          (((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ):ℝ) := by
  obtain ⟨C,D,hC,hD,hfull⟩ := B33FullCompletedBound.full_dual_bound (𝓕 majorant) (𝓕 majorant)
  refine ⟨C,D,hC,hD,?_⟩
  intro Y K hY hK m n r _ _ _ _ _ h κ c₁ c₂ hab hba
  let fY := window majorant Y hY
  let a : ℝ := Y/((m*r:ℕ):ℝ)
  let b : ℝ := Y/((m*n:ℕ):ℝ)
  let w (i : ℤ) : ℂ := B33ProgressionPoisson.frequency fY ((m*r:ℕ):ℝ) i
  let z (j : ℤ) : ℂ := B33ProgressionPoisson.frequency fY ((m*n:ℕ):ℝ) j
  have ha : 0<a := by dsimp only [a]; exact div_pos hY (by exact_mod_cast NeZero.pos (m*r))
  have hb : 0<b := by dsimp only [b]; exact div_pos hY (by exact_mod_cast NeZero.pos (m*n))
  have hw (i : ℤ) : ‖w i‖=sample (𝓕 majorant) a i := by
    dsimp only [w,fY]
    rw [frequency_window]
    exact B33DualCompletedBound.dualWeight_norm (𝓕 majorant) ha.le i
  have hz (j : ℤ) : ‖z j‖=sample (𝓕 majorant) b j := by
    dsimp only [z,fY]
    rw [frequency_window]
    exact B33DualCompletedBound.dualWeight_norm (𝓕 majorant) hb.le j
  have he : physicalMoment (r:=r) h κ c₁ c₂
      (fun u => fY (u:ℝ)) (fun v => fY (v:ℝ))=
      ∑' j : ℤ,∑' i : ℤ,w i*z j*
        B33TwoStageCompletion.completedMoment (r:=r) h κ i j c₁ c₂ := by
    rw [physical_double_completion h κ c₁ c₂ fY fY
      (B33PhysicalPeriodization.majorant_finite_support Y hY)
      (B33PhysicalPeriodization.majorant_finite_support Y hY)]
    apply tsum_congr
    intro j
    change z j*(∑' i : ℤ,w i*B33TwoStageCompletion.completedMoment (r:=r) h κ i j c₁ c₂)=_
    rw [←tsum_mul_left]
    apply tsum_congr
    intro i
    ring
  calc
    _ = ‖∑' j : ℤ,∑' i : ℤ,w i*z j*
        B33TwoStageCompletion.completedMoment (r:=r) h κ i j c₁ c₂‖ := congrArg norm he
    _ ≤ C*D*(K^2+3*K+3)*momentBound m n r c₁ c₂+
        ‖w 0‖*‖z 0‖*(((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ):ℝ) :=
      hfull a b K ha hb hK hab hba w z (fun i => (hw i).le) (fun j => (hz j).le)
        m n r h κ c₁ c₂
    _ = _ := by
      rw [hw,hz]
      simp only [sample,Int.cast_zero,mul_zero]
      dsimp only [a,b]
      ring

end
end B33PhysicalPairBound

end

section

namespace B33ActualCompletedCoefficient

open B33ActualCRTArithmetic B33EffectiveCRT B33CompletedPhaseArithmetic
noncomputable section

theorem actual_gcd_product_le {q S t v t' v' : ℕ} {a a' b b' h h' : ℤ}
    (hq : q.Prime) (hS : 0 < S)
    (ht : 0 < t) (hv : 0 < v) (ht' : 0 < t') (hv' : 0 < v')
    (hc : ((q*S)*t).Coprime v) (hc' : ((q*S)*t').Coprime v')
    (ha : IsCoprime (((q*S)*t:ℕ):ℤ) a) (ha' : IsCoprime (((q*S)*t':ℕ):ℤ) a')
    (hb : IsCoprime (v:ℤ) b) (hb' : IsCoprime (v':ℤ) b')
    (haa : a ≡ a' [ZMOD (q:ℤ)])
    (hsize : |determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ)| < (q:ℤ))
    (hneq : determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ) ≠ 0) :
    let C₁ := leftCoefficient (leftLift (q*S) t v a) (leftLift (q*S) t' v' a') h h' t t'
    let C₂ := leftCoefficient (rightLift (q*S) t v b) (rightLift (q*S) t' v' b') h h' v v'
    (((q*S)*(t*t')).gcd C₁.natAbs)*(v*v').gcd C₂.natAbs ≤
      S*((t*v).gcd (t'*v'))^2*(Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ)) := by
  dsimp only
  have hg : 0 < (t*v).gcd (t'*v') := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht hv)
  have hg₁ : 0 < Int.gcd h (t*v:ℕ) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ht hv)
  have hg₂ : 0 < Int.gcd h' (t'*v':ℕ) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ht' hv')
  have hPos : 0 < S*((t*v).gcd (t'*v'))^2*
      (Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ)) := by positivity
  have hh := Nat.le_of_dvd hPos
    (actual_gcd_product_dvd hq ht hv hc hc' ha ha' hb hb' haa hsize hneq)
  simpa only [Int.gcd_def,Int.natAbs_natCast,Nat.gcd_comm] using hh

private theorem sqrt_product_bound {M N G q s T d a b : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hG : 0 ≤ G) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hT : 0 ≤ T) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hMN : M*N ≤ q*s*T^4) (hGb : G ≤ s*d^2*a*b) :
    Real.sqrt M*Real.sqrt N*Real.sqrt G ≤
      Real.sqrt q*s*T^2*d*Real.sqrt a*Real.sqrt b := by
  have hLeft : (Real.sqrt M*Real.sqrt N*Real.sqrt G)^2=M*N*G := by
    simp only [mul_pow,Real.sq_sqrt hM,Real.sq_sqrt hN,Real.sq_sqrt hG]
  have hRight : (Real.sqrt q*s*T^2*d*Real.sqrt a*Real.sqrt b)^2 =
      q*s^2*T^4*d^2*a*b := by
    simp only [mul_pow,Real.sq_sqrt hq,Real.sq_sqrt ha,Real.sq_sqrt hb]
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [hLeft,hRight]
  calc
    _ ≤ (q*s*T^4)*(s*d^2*a*b) := mul_le_mul hMN hGb hG (by positivity)
    _ = _ := by ring

theorem actual_coefficient_bound {q S t v t' v' : ℕ} {a a' b b' h h' : ℤ}
    {F T : ℝ} (hq : q.Prime) (hS : 0 < S)
    (ht : 0 < t) (hv : 0 < v) (ht' : 0 < t') (hv' : 0 < v')
    (hc : ((q*S)*t).Coprime v) (hc' : ((q*S)*t').Coprime v')
    (ha : IsCoprime (((q*S)*t:ℕ):ℤ) a) (ha' : IsCoprime (((q*S)*t':ℕ):ℤ) a')
    (hb : IsCoprime (v:ℤ) b) (hb' : IsCoprime (v':ℤ) b')
    (haa : a ≡ a' [ZMOD (q:ℤ)])
    (hsize : |determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ)| < (q:ℤ))
    (hneq : determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ) ≠ 0)
    (hF : 0 ≤ F) (hT : 0 ≤ T)
    (htT : (t:ℝ) ≤ T) (hvT : (v:ℝ) ≤ T) (ht'T : (t':ℝ) ≤ T) (hv'T : (v':ℝ) ≤ T)
    (hτ₁ : (((q*S)*(t*t')).divisors.card:ℝ) ≤ F)
    (hτ₂ : ((v*v').divisors.card:ℝ) ≤ F) :
    let C₁ := leftCoefficient (leftLift (q*S) t v a) (leftLift (q*S) t' v' a') h h' t t'
    let C₂ := leftCoefficient (rightLift (q*S) t v b) (rightLift (q*S) t' v' b') h h' v v'
    (((q*S)*(t*t')).divisors.card:ℝ)*(v*v').divisors.card*
      Real.sqrt ((q*S)*(t*t'):ℕ)*Real.sqrt (v*v':ℕ)*
      Real.sqrt ((((q*S)*(t*t')).gcd C₁.natAbs*(v*v').gcd C₂.natAbs:ℕ):ℝ) ≤
    F^2*Real.sqrt q*S*T^2*((t*v).gcd (t'*v'):ℕ)*
      Real.sqrt (Int.gcd h (t*v:ℕ))*Real.sqrt (Int.gcd h' (t'*v':ℕ)) := by
  dsimp only
  let C₁ := leftCoefficient (leftLift (q*S) t v a) (leftLift (q*S) t' v' a') h h' t t'
  let C₂ := leftCoefficient (rightLift (q*S) t v b) (rightLift (q*S) t' v' b') h h' v v'
  let M := (q*S)*(t*t')
  let N := v*v'
  let d := (t*v).gcd (t'*v')
  let f₁ := Int.gcd h (t*v:ℕ)
  let f₂ := Int.gcd h' (t'*v':ℕ)
  let G := M.gcd C₁.natAbs*N.gcd C₂.natAbs
  have hd : G ∣ S*d^2*(f₁*f₂) := by
    have hh := actual_gcd_product_dvd hq ht hv hc hc' ha ha' hb hb' haa hsize hneq
    simpa only [C₁,C₂,M,N,d,f₁,f₂,G,Int.gcd_def,Int.natAbs_natCast,Nat.gcd_comm] using hh
  have hd₀ : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht hv)
  have hf₁ : 0 < f₁ := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ht hv)
  have hf₂ : 0 < f₂ := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ht' hv')
  have hgNat : G ≤ S*d^2*(f₁*f₂) := Nat.le_of_dvd (by positivity) hd
  have hg : (G:ℝ) ≤ (S:ℝ)*(d:ℝ)^2*(f₁:ℝ)*(f₂:ℝ) := by
    have hr : (G:ℝ) ≤ (S:ℝ)*(d:ℝ)^2*((f₁:ℝ)*(f₂:ℝ)) := by exact_mod_cast hgNat
    simpa only [mul_assoc] using hr
  have hShort : (t:ℝ)*t'*((v:ℝ)*v') ≤ T^4 := calc
    _ ≤ (T*T)*(T*T) := by gcongr
    _ = _ := by ring
  have hMN : (M:ℝ)*(N:ℝ) ≤ (q:ℝ)*S*T^4 := calc
    _ = ((q:ℝ)*S)*((t:ℝ)*t'*((v:ℝ)*v')) := by dsimp only [M,N]; push_cast; ring
    _ ≤ ((q:ℝ)*S)*T^4 := mul_le_mul_of_nonneg_left hShort (by positivity)
    _ = _ := by ring
  have hRoot := sqrt_product_bound (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (Nat.cast_nonneg G) (Nat.cast_nonneg q) (Nat.cast_nonneg S) hT
    (Nat.cast_nonneg d) (Nat.cast_nonneg f₁) (Nat.cast_nonneg f₂) hMN hg
  have hτ : (M.divisors.card:ℝ)*N.divisors.card ≤ F^2 := by
    simpa only [pow_two] using mul_le_mul hτ₁ hτ₂ (Nat.cast_nonneg _) hF
  change (M.divisors.card:ℝ)*N.divisors.card*Real.sqrt (M:ℝ)*Real.sqrt (N:ℝ)*Real.sqrt (G:ℝ) ≤ _
  calc
    _ = ((M.divisors.card:ℝ)*N.divisors.card)*
        (Real.sqrt (M:ℝ)*Real.sqrt (N:ℝ)*Real.sqrt (G:ℝ)) := by ring
    _ ≤ F^2*(Real.sqrt q*S*T^2*d*Real.sqrt f₁*Real.sqrt f₂) :=
      mul_le_mul hτ hRoot (by positivity) (sq_nonneg F)
    _ = _ := by dsimp only [d,f₁,f₂]; ring

end
end B33ActualCompletedCoefficient

end

section

namespace B33ActualPhysicalPairBound

open B33ActualCRTArithmetic B33EffectiveCRT B33CompletedPhaseArithmetic
open B33ActualCompletedCoefficient B33CompletedSchwartzBound B33PhysicalCRTCompletion
open B33WindowDilation B33FixedMajorant
open scoped FourierTransform SchwartzMap
noncomputable section

theorem short_period_comparable {m t v t' v' : ℕ} [NeZero m]
    {Y T B : ℝ} (hY : 0 < Y) (hT : 0 < T) (hB : 1 ≤ B)
    (ht : T ≤ (t:ℝ)) (hv : T ≤ (v:ℝ)) (ht' : T ≤ (t':ℝ)) (hv' : T ≤ (v':ℝ))
    (htB : (t:ℝ) ≤ B*T) (hvB : (v:ℝ) ≤ B*T)
    (ht'B : (t':ℝ) ≤ B*T) (hv'B : (v':ℝ) ≤ B*T) :
    Y/((m*(t*t'):ℕ):ℝ) ≤ B^2*(Y/((m*(v*v'):ℕ):ℝ)) ∧
      Y/((m*(v*v'):ℕ):ℝ) ≤ B^2*(Y/((m*(t*t'):ℕ):ℝ)) := by
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have ht₀ : (0:ℝ) < t := hT.trans_le ht
  have hv₀ : (0:ℝ) < v := hT.trans_le hv
  have ht'₀ : (0:ℝ) < t' := hT.trans_le ht'
  have hv'₀ : (0:ℝ) < v' := hT.trans_le hv'
  let p₁ := (m:ℝ)*((t:ℝ)*t')
  let p₂ := (m:ℝ)*((v:ℝ)*v')
  have h₁ : p₂ ≤ B^2*p₁ := calc
    _ ≤ (m:ℝ)*((B*T)*(B*T)) := by dsimp only [p₂]; gcongr
    _ = B^2*((m:ℝ)*(T*T)) := by ring
    _ ≤ B^2*p₁ := by dsimp only [p₁]; gcongr
  have h₂ : p₁ ≤ B^2*p₂ := calc
    _ ≤ (m:ℝ)*((B*T)*(B*T)) := by dsimp only [p₁]; gcongr
    _ = B^2*((m:ℝ)*(T*T)) := by ring
    _ ≤ B^2*p₂ := by dsimp only [p₂]; gcongr
  have hdiv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ B^2*a) :
      Y/a ≤ B^2*(Y/b) := by
    have he : B^2*(Y/b)=(B^2*Y)/b := by ring
    rw [he]
    apply (div_le_div_iff₀ ha hb).2
    nlinarith only [mul_le_mul_of_nonneg_left hba hY.le]
  push_cast
  exact ⟨hdiv (by positivity) (by positivity) h₁,
    hdiv (by positivity) (by positivity) h₂⟩

set_option maxHeartbeats 800000 in

theorem actual_physical_pair_bound :
    ∃ C D : ℝ,0 < C ∧ 0 < D ∧
      ∀ {q S t v t' v' : ℕ} [NeZero ((q*S)*(t*t'))] [NeZero (v*v')]
      {a a' b b' h h' κ : ℤ} {F T Y K : ℝ},
      q.Prime → 0 < S → 0 < t → 0 < v → 0 < t' → 0 < v' →
      ((q*S)*t).Coprime v → ((q*S)*t').Coprime v' →
      ∀ hcomplete : (q*S).Coprime (v*v'),
      IsCoprime (((q*S)*t:ℕ):ℤ) a → IsCoprime (((q*S)*t':ℕ):ℤ) a' →
      IsCoprime (v:ℤ) b → IsCoprime (v':ℤ) b' →
      a ≡ a' [ZMOD (q:ℤ)] →
      |determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ)| < (q:ℤ) →
      determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ) ≠ 0 →
      0 ≤ F → 0 ≤ T → ∀ hY : 0 < Y,1 ≤ K →
      (t:ℝ) ≤ T → (v:ℝ) ≤ T → (t':ℝ) ≤ T → (v':ℝ) ≤ T →
      (((q*S)*(t*t')).divisors.card:ℝ) ≤ F → ((v*v').divisors.card:ℝ) ≤ F →
      Y/(((q*S)*(t*t'):ℕ):ℝ) ≤ K*(Y/(((q*S)*(v*v'):ℕ):ℝ)) →
      Y/(((q*S)*(v*v'):ℕ):ℝ) ≤ K*(Y/(((q*S)*(t*t'):ℕ):ℝ)) →
      let C₁ := leftCoefficient (leftLift (q*S) t v a) (leftLift (q*S) t' v' a') h h' t t'
      let C₂ := leftCoefficient (rightLift (q*S) t v b) (rightLift (q*S) t' v' b') h h' v v'
      let fY := window majorant Y hY
      ‖physicalMoment (r:=t*t') hcomplete κ C₁ C₂
        (fun u => fY (u:ℝ)) (fun w => fY (w:ℝ))‖ ≤
        C*D*(K^2+3*K+3)*F^2*Real.sqrt q*S*T^2*((t*v).gcd (t'*v'):ℕ)*
          Real.sqrt (Int.gcd h (t*v:ℕ))*Real.sqrt (Int.gcd h' (t'*v':ℕ))+
        ‖(𝓕 majorant) 0‖^2*Y^2/((q:ℝ)^2*S)*
          (((((t*v).gcd (t'*v'))^2*(Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ)):ℕ):ℝ)/
            (((t*v:ℕ):ℝ)*((t'*v':ℕ):ℝ))) := by
  obtain ⟨C,D,hC,hD,hphysical⟩ := B33PhysicalPairBound.physical_pair_bound
  refine ⟨C,D,hC,hD,?_⟩
  intro q S t v t' v' _ _ a a' b b' h h' κ F T Y K hq hS ht hv ht' hv' hc hc' hcomplete
    ha ha' hb hb' haa hsize hneq hF hT hY hK htT hvT ht'T hv'T hτ₁ hτ₂ hab hba
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  letI : NeZero (q*S) := ⟨(Nat.mul_pos hq.pos hS).ne'⟩
  letI : NeZero (t*t') := ⟨(Nat.mul_pos ht ht').ne'⟩
  letI : NeZero ((q*S)*(v*v')) := ⟨(Nat.mul_pos (Nat.mul_pos hq.pos hS) (Nat.mul_pos hv hv')).ne'⟩
  dsimp only
  let C₁ := leftCoefficient (leftLift (q*S) t v a) (leftLift (q*S) t' v' a') h h' t t'
  let C₂ := leftCoefficient (rightLift (q*S) t v b) (rightLift (q*S) t' v' b') h h' v v'
  have hCoef : momentBound (q*S) (v*v') (t*t') C₁ C₂ ≤
      F^2*Real.sqrt q*S*T^2*((t*v).gcd (t'*v'):ℕ)*
        Real.sqrt (Int.gcd h (t*v:ℕ))*Real.sqrt (Int.gcd h' (t'*v':ℕ)) :=
    actual_coefficient_bound hq hS ht hv ht' hv' hc hc' ha ha' hb hb' haa hsize hneq
      hF hT htT hvT ht'T hv'T hτ₁ hτ₂
  have hG : ((((q*S)*(t*t')).gcd C₁.natAbs*(v*v').gcd C₂.natAbs:ℕ):ℝ) ≤
      ((S*((t*v).gcd (t'*v'))^2*(Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ)):ℕ):ℝ) := by
    exact_mod_cast actual_gcd_product_le hq hS ht hv ht' hv' hc hc' ha ha' hb hb' haa hsize hneq
  have hqr : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  have hvr : (0:ℝ) < v := by exact_mod_cast hv
  have ht'r : (0:ℝ) < t' := by exact_mod_cast ht'
  have hv'r : (0:ℝ) < v' := by exact_mod_cast hv'
  calc
    _ ≤ C*D*(K^2+3*K+3)*momentBound (q*S) (v*v') (t*t') C₁ C₂+
        (Y/(((q*S)*(t*t'):ℕ):ℝ))*(Y/(((q*S)*(v*v'):ℕ):ℝ))*‖(𝓕 majorant) 0‖^2*
          ((((q*S)*(t*t')).gcd C₁.natAbs*(v*v').gcd C₂.natAbs:ℕ):ℝ) :=
      by
        exact hphysical Y K hY hK (q*S) (v*v') (t*t') hcomplete κ C₁ C₂ hab hba
    _ ≤ C*D*(K^2+3*K+3)*
        (F^2*Real.sqrt q*S*T^2*((t*v).gcd (t'*v'):ℕ)*
          Real.sqrt (Int.gcd h (t*v:ℕ))*Real.sqrt (Int.gcd h' (t'*v':ℕ)))+
        (Y/(((q*S)*(t*t'):ℕ):ℝ))*(Y/(((q*S)*(v*v'):ℕ):ℝ))*‖(𝓕 majorant) 0‖^2*
          ((S*((t*v).gcd (t'*v'))^2*(Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ)):ℕ):ℝ) :=
      by
        exact add_le_add (mul_le_mul_of_nonneg_left hCoef (by positivity))
          (mul_le_mul_of_nonneg_left hG (by positivity))
    _ = _ := by
      push_cast
      field_simp [ne_of_gt hqr,ne_of_gt hSr,ne_of_gt htr,ne_of_gt hvr,ne_of_gt ht'r,ne_of_gt hv'r] <;> ring

end
end B33ActualPhysicalPairBound

end

section

namespace B33DivisorHarmonicBudget

open Finset ArithmeticFunction B33DivisorMoment
open scoped Classical ArithmeticFunction.zeta
noncomputable section

def inverseWeight (f : ArithmeticFunction ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (f n:ℝ)*(n:ℝ)⁻¹,by simp⟩

@[simp] theorem inverseWeight_apply (f : ArithmeticFunction ℕ) (n : ℕ) :
    inverseWeight f n=(f n:ℝ)*(n:ℝ)⁻¹ := rfl

private theorem inverseWeight_mul (f g : ArithmeticFunction ℕ) :
    inverseWeight (f*g)=inverseWeight f*inverseWeight g := by
  ext n
  rw [inverseWeight_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro p hp
  have hn := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [inverseWeight_apply,inverseWeight_apply,Nat.cast_mul,←hn,Nat.cast_mul,mul_inv_rev]
  ring

theorem convolution_harmonic (k T : ℕ) :
    (∑ n ∈ Ioc 0 T,inverseWeight (ζ^k) n)≤(harmonic T:ℝ)^k := by
  induction k generalizing T with
  | zero =>
    simp only [pow_zero]
    calc
      _ = ∑ n ∈ Ioc 0 T,if n=1 then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro n _
        by_cases hn : n=1
        · subst n
          simp [ArithmeticFunction.one_apply]
        · simp [ArithmeticFunction.one_apply,hn]
      _ ≤ _ := by
        rw [sum_ite_eq']
        split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ',inverseWeight_mul,sum_Ioc_mul_eq_sum_sum]
    calc
      _ ≤ ∑ n ∈ Ioc 0 T,(n:ℝ)⁻¹*(harmonic T:ℝ)^k := by
        apply sum_le_sum
        intro n hn
        rw [inverseWeight_apply,zeta_apply_ne (mem_Ioc.mp hn).1.ne',Nat.cast_one,one_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (ih (T/n)).trans (pow_le_pow_left₀ (real_harmonic_nonneg _)
          (real_harmonic_mono (Nat.div_le_self T n)) k)
      _ = _ := by rw [←sum_mul,←real_harmonic_eq_sum,pow_succ']

theorem divisor_harmonic (T : ℕ) :
    (∑ n ∈ Ioc 0 T,(n.divisors.card:ℝ)*(n:ℝ)⁻¹)≤(harmonic T:ℝ)^2 := by
  have hz : (ζ:ArithmeticFunction ℕ)^2=sigma 0 := by
    rw [pow_two,← zeta_mul_pow_eq_sigma,pow_zero_eq_zeta]
  simpa only [hz,inverseWeight_apply,sigma_zero_apply] using convolution_harmonic 2 T

theorem divisor_mass (T : ℕ) :
    (∑ n ∈ Ioc 0 T,(n.divisors.card:ℝ))≤(T:ℝ)*(harmonic T:ℝ) := by
  have hz : (ζ:ArithmeticFunction ℕ)^2=sigma 0 := by
    rw [pow_two,← zeta_mul_pow_eq_sigma,pow_zero_eq_zeta]
  simpa only [hz,sigma_zero_apply,Nat.cast_sum,pow_one] using sum_zeta_pow_le_harmonic 1 T

theorem totient_harmonic (T : ℕ) :
    (∑ n ∈ Ioc 0 T,(n.divisors.card:ℝ)^2/(n.totient:ℝ))≤(harmonic T:ℝ)^16 := by
  apply (sum_le_sum (g := fun n : ℕ => inverseWeight (ζ^16) n) ?_).trans
    (convolution_harmonic 16 T)
  intro n hn
  have hn₀ := (mem_Ioc.mp hn).1
  have hφ : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn₀
  have hn₁ : (0:ℝ)<n := by exact_mod_cast hn₀
  have hτ : (1:ℝ)≤n.divisors.card := by
    have h := card_pos.mpr (show n.divisors.Nonempty from ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn₀.ne'⟩⟩)
    exact_mod_cast h
  have ht : (n:ℝ)≤(n.totient:ℝ)*(n.divisors.card:ℝ) := by
    exact_mod_cast B33PrincipalWeights.totient_mul_card hn₀
  calc
    _ ≤ (n.divisors.card:ℝ)^3/(n:ℝ) := by
      apply (div_le_div_iff₀ hφ hn₁).2
      have h := mul_le_mul_of_nonneg_left ht (sq_nonneg (n.divisors.card:ℝ))
      simpa only [pow_succ,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
    _ ≤ (n.divisors.card:ℝ)^4/(n:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hτ (by decide)) hn₁.le
    _ ≤ _ := by
      rw [inverseWeight_apply,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_divisors_fourth_le_zeta_sixteen n)
        (by positivity)

theorem reciprocal_lcm (T : ℕ) :
    (∑ d ∈ Ioc 0 T,∑ e ∈ Ioc 0 T,((d.lcm e:ℕ):ℝ)⁻¹)≤(harmonic T:ℝ)^3 := by
  have hSet : Ioc 0 T=Icc 1 T := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  calc
    _ ≤ ∑ d ∈ Ioc 0 T,(d.divisors.card:ℝ)*(d:ℝ)⁻¹*(harmonic T:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd₀ := (mem_Ioc.mp hd).1
      calc
        _ = (d:ℝ)⁻¹*∑ e ∈ Ioc 0 T,(e.gcd d:ℝ)/e := by
          rw [mul_sum]
          apply sum_congr rfl
          intro e he
          have hd' : (0:ℝ)<d := by exact_mod_cast hd₀
          have he' : (0:ℝ)<e := by exact_mod_cast (mem_Ioc.mp he).1
          have hL : (0:ℝ)<d.lcm e := by exact_mod_cast Nat.lcm_pos hd₀ (mem_Ioc.mp he).1
          have hp : (e.gcd d:ℝ)*(d.lcm e:ℝ)=(d:ℝ)*e := by
            exact_mod_cast (by rw [Nat.gcd_comm e d]; exact Nat.gcd_mul_lcm d e :
              e.gcd d*d.lcm e=d*e)
          field_simp
          linarith only [hp]
        _ ≤ (d:ℝ)⁻¹*((d.divisors.card:ℝ)*(harmonic T:ℝ)) := by
          rw [hSet]
          exact mul_le_mul_of_nonneg_left (B33TagCounting.gcd_harmonic hd₀ T) (by positivity)
        _ = _ := by ring
    _ = (∑ d ∈ Ioc 0 T,(d.divisors.card:ℝ)*(d:ℝ)⁻¹)*(harmonic T:ℝ) := by rw [sum_mul]
    _ ≤ ((harmonic T:ℝ)^2)*(harmonic T:ℝ) :=
      mul_le_mul_of_nonneg_right (divisor_harmonic T) (real_harmonic_nonneg T)
    _ = _ := by ring

end
end B33DivisorHarmonicBudget

end

section

namespace B33OffDiagonalMass

open Finset B33DivisorHarmonicBudget
open scoped Classical
noncomputable section

private def shortPairs (T : ℕ) : Finset (ℕ×ℕ) := Ioc 0 T ×ˢ Ioc 0 T
private def shortProduct (a : ℕ×ℕ) : ℕ := a.1*a.2

private theorem shortProduct_mem {T : ℕ} {a : ℕ×ℕ} (ha : a ∈ shortPairs T) :
    shortProduct a ∈ Ioc 0 (T^2) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp ha
  obtain ⟨h₁₀,h₁T⟩ := mem_Ioc.mp h₁
  obtain ⟨h₂₀,h₂T⟩ := mem_Ioc.mp h₂
  exact mem_Ioc.mpr ⟨Nat.mul_pos h₁₀ h₂₀,by simpa only [shortProduct,pow_two] using Nat.mul_le_mul h₁T h₂T⟩

private theorem shortProduct_card (T n : ℕ) (hn : 0<n) :
    ((shortPairs T).filter (fun a => shortProduct a=n)).card≤n.divisors.card := by
  let S := (shortPairs T).filter (fun a => shortProduct a=n)
  have hinj : Set.InjOn Prod.fst (↑S : Set (ℕ×ℕ)) := by
    intro a ha b hb hab
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have h₀ : 0<a.1 := (mem_Ioc.mp (mem_product.mp ha'.1).1).1
    have he := ha'.2.trans hb'.2.symm
    change a.1*a.2=b.1*b.2 at he
    exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left h₀ (by simpa only [←hab] using he))
  rw [←card_image_of_injOn hinj]
  apply card_le_card
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have he := (mem_filter.mp hb).2
  exact Nat.mem_divisors.mpr ⟨⟨b.2,he.symm⟩,hn.ne'⟩

private theorem product_sum_le (T : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n ∈ Ioc 0 (T^2),0≤f n) :
    (∑ a ∈ shortPairs T,f (shortProduct a))≤
      ∑ n ∈ Ioc 0 (T^2),(n.divisors.card:ℝ)*f n := by
  have hmap : ∀ a ∈ shortPairs T,shortProduct a ∈ Ioc 0 (T^2) := fun _ ha => shortProduct_mem ha
  rw [←sum_fiberwise_of_maps_to hmap (fun a => f (shortProduct a))]
  apply sum_le_sum
  intro n hn
  rw [sum_congr rfl (fun _ ha => congrArg f (mem_filter.mp ha).2),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shortProduct_card T n (mem_Ioc.mp hn).1) (hf n hn)

private def freqMass (H n : ℕ) : ℝ :=
  ∑ h ∈ Ioc 0 H,Real.sqrt (h.gcd n:ℝ)

private theorem freqMass_le (H n : ℕ) (hn : 0<n) :
    freqMass H n≤(H:ℝ)*n.divisors.card := by
  have hset : Ioc 0 H=Icc 1 H := by ext j; simp only [mem_Ioc,mem_Icc]; omega
  unfold freqMass
  rw [hset]
  calc
    _ ≤ ∑ h ∈ Icc 1 H,(h.gcd n:ℝ) := by
      apply sum_le_sum
      intro h _
      have h₁ : (1:ℝ)≤h.gcd n := by exact_mod_cast Nat.gcd_pos_of_pos_right h hn
      apply (Real.sqrt_le_left (zero_le_one.trans h₁)).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (zero_le_one.trans h₁)]
    _ ≤ _ := by exact_mod_cast B33GcdFrequency.gcd_sum_le H n hn

private theorem gcd_mass (M : ℕ) :
    (∑ n ∈ Ioc 0 M,∑ n' ∈ Ioc 0 M,(n.gcd n':ℝ))≤(M:ℝ)^2*(harmonic M:ℝ) := by
  have hset : Ioc 0 M=Icc 1 M := by ext j; simp only [mem_Ioc,mem_Icc]; omega
  calc
    _ ≤ ∑ n ∈ Ioc 0 M,(M:ℝ)*n.divisors.card := by
      apply sum_le_sum
      intro n hn
      simp_rw [Nat.gcd_comm n]
      rw [hset]
      exact_mod_cast B33GcdFrequency.gcd_sum_le M n (mem_Ioc.mp hn).1
    _ ≤ _ := by
      rw [←mul_sum,pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left (divisor_mass M) (by positivity)

set_option maxHeartbeats 800000 in

theorem offDiagonal_gcd_sum (T H : ℕ) {F : ℝ} (hF : 0≤F)
    (hτ : ∀ n ∈ Ioc 0 (T^2),(n.divisors.card:ℝ)≤F) :
    (∑ a ∈ shortPairs T,∑ b ∈ shortPairs T,
      ((shortProduct a).gcd (shortProduct b):ℝ)*freqMass H (shortProduct a)*freqMass H (shortProduct b)) ≤
      F^4*(H:ℝ)^2*(T:ℝ)^4*(harmonic (T^2):ℝ) := by
  let M := T^2
  let K (n n' : ℕ) : ℝ := (n.gcd n':ℝ)*freqMass H n*freqMass H n'
  have hK (n n' : ℕ) : 0≤K n n' := by unfold K freqMass; positivity
  have hpair (n n' : ℕ) (hn : n∈Ioc 0 M) (hn' : n'∈Ioc 0 M) :
      (n.divisors.card:ℝ)*((n'.divisors.card:ℝ)*K n n')≤(F^4*(H:ℝ)^2)*(n.gcd n':ℝ) := by
    have h₁ := freqMass_le H n (mem_Ioc.mp hn).1
    have h₂ := freqMass_le H n' (mem_Ioc.mp hn').1
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (hτ _ hn) (Nat.cast_nonneg (α:=ℝ) H))
    have h₄ := h₂.trans (mul_le_mul_of_nonneg_left (hτ _ hn') (Nat.cast_nonneg (α:=ℝ) H))
    have hc : (n.divisors.card:ℝ)*(n'.divisors.card:ℝ)≤F*F :=
      mul_le_mul (hτ _ hn) (hτ _ hn') (by positivity) hF
    have hd : K n n'≤(n.gcd n':ℝ)*((H:ℝ)*F)*((H:ℝ)*F) := by
      unfold K
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by positivity)) h₄
        (by unfold freqMass; positivity) (by positivity)
    rw [←mul_assoc]
    exact (mul_le_mul hc hd (hK _ _) (by positivity)).trans_eq (by ring)
  change (∑ a ∈ shortPairs T,∑ b ∈ shortPairs T,K (shortProduct a) (shortProduct b))≤_
  calc
    _ ≤ ∑ n ∈ Ioc 0 M,(n.divisors.card:ℝ)*∑ b ∈ shortPairs T,K n (shortProduct b) :=
      product_sum_le T _ (fun _ _ => sum_nonneg (fun _ _ => hK _ _))
    _ ≤ ∑ n ∈ Ioc 0 M,(n.divisors.card:ℝ)*∑ n' ∈ Ioc 0 M,(n'.divisors.card:ℝ)*K n n' := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (product_sum_le T _ (fun _ _ => hK _ _)) (by positivity)
    _ ≤ (F^4*(H:ℝ)^2)*∑ n ∈ Ioc 0 M,∑ n' ∈ Ioc 0 M,(n.gcd n':ℝ) := by
      simp only [mul_sum]
      exact sum_le_sum (fun n hn => sum_le_sum (fun n' hn' => hpair n n' hn hn'))
    _ ≤ (F^4*(H:ℝ)^2)*((M:ℝ)^2*(harmonic M:ℝ)) :=
      mul_le_mul_of_nonneg_left (gcd_mass M) (by positivity)
    _ = _ := by dsimp only [M]; push_cast; ring

end
end B33OffDiagonalMass

end
