import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared2
import Mathlib

section

namespace B33MovingBoundaryMass

open Finset ArithmeticFunction B33DivisorMoment
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

private theorem tau_mono_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : tau a ≤ tau b := by
  unfold tau
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hb.ne' h)

private theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

private theorem one_le_tau {n : ℕ} (hn : 0 < n) : 1 ≤ tau n := by
  unfold tau
  exact_mod_cast (one_le_card.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩)

def remainder (n : ℕ) (j : ℕ × ℕ) : ℕ := n-j.1*j.2

def valid (n : ℕ) (j : ℕ × ℕ) : Prop := 0 < j.1 ∧ 0 < j.2 ∧ j.1*j.2 < n

private theorem fiber_bound {n m : ℕ} (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S,valid n j) (hm : m ∈ Ioo 0 n) :
    (S.filter (fun j => remainder n j=m)).card ≤ (n-m).divisors.card := by
  have hn : 0 < n-m := Nat.sub_pos_of_lt (mem_Ioo.mp hm).2
  have heq (j : ℕ × ℕ) (hj : j ∈ S.filter (fun j => remainder n j=m)) :
      j.1*j.2=n-m := by
    obtain ⟨hs,h⟩ := mem_filter.mp hj
    have hjn := (hS j hs).2.2
    unfold remainder at h
    omega
  apply card_le_card_of_injOn Prod.fst
  · intro j hj
    exact Nat.mem_divisors.mpr ⟨by rw [←heq j hj]; exact dvd_mul_right _ _,hn.ne'⟩
  · intro a ha b hb hab
    have h := (heq a ha).trans (heq b hb).symm
    change a.1=b.1 at hab
    rw [←hab] at h
    exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left (hS _ (mem_filter.mp ha).1).1 h)

private theorem reflected_sixth (n : ℕ) :
    (∑ m ∈ Ioo 0 n,(tau (n-m))^6) ≤ (n:ℝ)*(harmonic n:ℝ)^63 := by
  let f := fun m : ℕ => n-m
  have hs : (Ioo 0 n).image f ⊆ Ioc 0 n := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    exact mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (mem_Ioo.mp hm).2,Nat.sub_le _ _⟩
  have hi : Set.InjOn f (Ioo 0 n : Set ℕ) := by
    intro a ha b hb h
    have haN := (mem_Ioo.mp ha).2
    have hbN := (mem_Ioo.mp hb).2
    unfold f at h
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun m => (tau m)^6) hs
    (fun m _ _ => pow_nonneg (tau_nonneg m) _)
  rw [sum_image hi] at h
  exact h.trans (sum_divisor_sixth_power_le n)

theorem pair_moment (n : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ j ∈ S,valid n j) :
    (∑ j ∈ S,(tau (remainder n j)*tau j.2)^2) ≤ (n:ℝ)*(harmonic n:ℝ)^63 := by
  let I := Ioo 0 n
  have hm (j : ℕ × ℕ) (hj : j ∈ S) : remainder n j ∈ I := by
    obtain ⟨hq,hb,h⟩ := hS j hj
    exact mem_Ioo.mpr ⟨Nat.sub_pos_of_lt h,Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) h)
      (Nat.mul_pos hq hb)⟩
  have hI : (∑ m ∈ I,(tau m)^6) ≤ (n:ℝ)*(harmonic n:ℝ)^63 := by
    exact (sum_le_sum_of_subset_of_nonneg (Ioo_subset_Ioc_self : I ⊆ Ioc 0 n)
      (fun m _ _ => pow_nonneg (tau_nonneg m) _)).trans (sum_divisor_sixth_power_le n)
  rw [←sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ m ∈ I,(tau m)^2*(tau (n-m))^3 := by
      apply sum_le_sum
      intro m hmI
      let F := S.filter (fun j => remainder n j=m)
      change (∑ j ∈ F,(tau (remainder n j)*tau j.2)^2) ≤ _
      have hm₀ := Nat.sub_pos_of_lt (mem_Ioo.mp hmI).2
      calc
        _ ≤ ∑ _j ∈ F,(tau m*tau (n-m))^2 := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hjS,he⟩ := mem_filter.mp hj
          have h : j.1*j.2=n-m := by
            have hb := (hS j hjS).2.2
            unfold remainder at he
            omega
          rw [he]
          apply pow_le_pow_left₀ (mul_nonneg (tau_nonneg _) (tau_nonneg _)) _ 2
          apply mul_le_mul_of_nonneg_left _ (tau_nonneg _)
          exact tau_mono_dvd hm₀ (h ▸ dvd_mul_left j.2 j.1)
        _ ≤ tau (n-m)*(tau m*tau (n-m))^2 := by
          rw [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          unfold tau F
          exact_mod_cast fiber_bound S hS hmI
        _ = _ := by ring
    _ ≤ ∑ m ∈ I,((tau m)^6+(tau (n-m))^6)/2 := by
      apply sum_le_sum
      intro m hmI
      have hτ := one_le_tau (mem_Ioo.mp hmI).1
      have h23 : (tau m)^2 ≤ (tau m)^3 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (sq_nonneg _) hτ
      refine (mul_le_mul_of_nonneg_right h23 (pow_nonneg (tau_nonneg (n-m)) 3)).trans ?_
      nlinarith only [sq_nonneg ((tau m)^3-(tau (n-m))^3)]
    _ ≤ _ := by
      rw [←sum_div,sum_add_distrib]
      linarith only [hI,reflected_sixth n]

def absoluteMass (n : ℕ) (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ j ∈ S, vonMangoldt j.1*tau j.2*
    (∑ p ∈ (remainder n j).divisors,vonMangoldt p*tau (remainder n j/p))

theorem mass_le (n : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ j ∈ S,valid n j) :
    absoluteMass n S ≤ (L n)^2*Real.sqrt ((S.card:ℝ)*((n:ℝ)*(harmonic n:ℝ)^63)) := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hbound (t : ℕ) (ht : 0 < t) (htn : t ≤ n) : Real.log t ≤ L n :=
    (Real.log_le_log (by exact_mod_cast ht : (0:ℝ)<t) (by exact_mod_cast htn : (t:ℝ)≤n)).trans
      (by unfold L; linarith)
  have hh : (∑ j ∈ S,tau (remainder n j)*tau j.2) ≤
      Real.sqrt ((S.card:ℝ)*((n:ℝ)*(harmonic n:ℝ)^63)) := by
    apply (sq_le_sq₀ (sum_nonneg (fun _ _ => mul_nonneg (tau_nonneg _) (tau_nonneg _)))
      (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (pow_nonneg (real_harmonic_nonneg _) _)))]
    exact (sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => tau (remainder n j)*tau j.2)).trans
      (mul_le_mul_of_nonneg_left (pair_moment n S hS) (by positivity))
  unfold absoluteMass
  calc
    _ ≤ ∑ j ∈ S,(L n)^2*(tau (remainder n j)*tau j.2) := by
      apply sum_le_sum
      intro j hj
      let m := remainder n j
      obtain ⟨hq,hb,hqn⟩ := hS j hj
      have hm : 0 < m := Nat.sub_pos_of_lt hqn
      have hqN : j.1 ≤ n := (Nat.le_mul_of_pos_right j.1 hb).trans hqn.le
      have hΛ : vonMangoldt j.1 ≤ L n := vonMangoldt_le_log.trans (hbound _ hq hqN)
      have H : (∑ p ∈ m.divisors,vonMangoldt p*tau (m/p)) ≤ L n*tau m := calc
        _ ≤ ∑ p ∈ m.divisors,vonMangoldt p*tau m := by
          apply sum_le_sum
          intro p hp
          exact mul_le_mul_of_nonneg_left
            (tau_mono_dvd hm (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hp))) vonMangoldt_nonneg
        _ = Real.log m*tau m := by rw [←sum_mul,vonMangoldt_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hbound _ hm (Nat.sub_le _ _)) (tau_nonneg _)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hΛ (tau_nonneg _)) H
        (sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg (tau_nonneg _)))
        (mul_nonneg hL (tau_nonneg _))).trans_eq (by dsimp only [m]; ring)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

end
end B33MovingBoundaryMass

end

section

namespace B33RankinGeometryCount

open Finset B33MovingBoundaryMass
open scoped Classical
noncomputable section

def progression (n q s : ℕ) : Finset ℕ :=
  (Ioc 0 (n/q)).filter (fun b => (q:ℤ)*(b:ℤ) ≡ (n:ℤ) [ZMOD (s:ℤ)])

theorem progression_count (n q s : ℕ) (hq : 0 < q) (hs : 0 < s)
    (hqs : q.Coprime s) :
    ((progression n q s).card:ℝ) ≤ (n:ℝ)/q/s+1 := by
  have hc : (progression n q s).card ≤
      B33LatticeCount.linearCount q s n 0 ((n/q:ℕ):ℤ) := by
    apply card_le_card_of_injOn (fun b : ℕ => (b:ℤ))
    · intro b hb
      obtain ⟨hb,hmod⟩ := mem_filter.mp hb
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨?_,?_⟩,hmod⟩
      · change (0:ℤ) < (b:ℤ)
        exact_mod_cast (mem_Ioc.mp hb).1
      · change (b:ℤ) ≤ ((n/q:ℕ):ℤ)
        exact_mod_cast (mem_Ioc.mp hb).2
    · intro b _ c _ h
      change (b:ℤ) = (c:ℤ) at h
      exact_mod_cast h
  have h := (abs_le.mp (B33LatticeCount.linearCount_bound q s n 0 ((n/q:ℕ):ℤ) hs)).2
  rw [hqs.gcd_eq_one] at h
  simp only [one_dvd,if_true,Int.cast_zero,Int.cast_natCast,sub_zero,
    max_eq_left (Nat.cast_nonneg (n/q)),Nat.cast_one,mul_one] at h
  have hd : ((n/q:ℕ):ℝ)/s ≤ (n:ℝ)/q/s :=
    div_le_div_of_nonneg_right (Nat.cast_div_le (m:=n) (n:=q)) (Nat.cast_nonneg s)
  have hcR : ((progression n q s).card:ℝ) ≤
      (B33LatticeCount.linearCount q s n 0 ((n/q:ℕ):ℤ):ℝ) := by exact_mod_cast hc
  linarith only [hcR,h,hd]

theorem bad_pair_count (n : ℕ) (Q D : Finset ℕ) (S : Finset (ℕ×ℕ))
    (hq : ∀ q ∈ Q,0 < q) (hd : ∀ s ∈ D,0 < s)
    (hcop : ∀ q ∈ Q,∀ s ∈ D,q.Coprime s)
    (hS : ∀ j ∈ S,j.1 ∈ Q ∧ valid n j ∧ ∃ s ∈ D,s ∣ remainder n j) :
    (S.card:ℝ) ≤ (n:ℝ)*(∑ q ∈ Q,1/(q:ℝ))*(∑ s ∈ D,1/(s:ℝ))+
      (Q.card:ℝ)*(D.card:ℝ) := by
  let cover := Q.biUnion (fun q => D.biUnion (fun s =>
    (progression n q s).image (fun b => (q,b))))
  have hsub : S ⊆ cover := by
    intro j hj
    obtain ⟨hjQ,hvalid,s,hs,hsdiv⟩ := hS j hj
    apply mem_biUnion.mpr
    refine ⟨j.1,hjQ,mem_biUnion.mpr ⟨s,hs,?_⟩⟩
    apply mem_image.mpr
    refine ⟨j.2,mem_filter.mpr ⟨?_,?_⟩,Prod.eta j⟩
    · exact mem_Ioc.mpr ⟨hvalid.2.1,
        (Nat.le_div_iff_mul_le (hq _ hjQ)).mpr (by simpa [mul_comm] using hvalid.2.2.le)⟩
    · apply Int.modEq_iff_dvd.mpr
      have hcast : (s:ℤ) ∣ ((n-j.1*j.2:ℕ):ℤ) := by exact_mod_cast hsdiv
      simpa only [Nat.cast_sub hvalid.2.2.le,Nat.cast_mul] using hcast
  have hcard : S.card ≤ ∑ q ∈ Q,∑ s ∈ D,(progression n q s).card := calc
    _ ≤ cover.card := card_le_card hsub
    _ ≤ ∑ q ∈ Q,(D.biUnion (fun s => (progression n q s).image (fun b => (q,b)))).card :=
      card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro q _
      exact card_biUnion_le.trans (sum_le_sum (fun s _ => card_image_le))
  calc
    _ ≤ ∑ q ∈ Q,∑ s ∈ D,((progression n q s).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ q ∈ Q,∑ s ∈ D,((n:ℝ)/q/s+1) := by
      apply sum_le_sum
      intro q hqQ
      exact sum_le_sum (fun s hsD => progression_count n q s (hq q hqQ) (hd s hsD)
        (hcop q hqQ s hsD))
    _ = _ := by
      simp only [div_eq_mul_inv,one_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
        ←mul_sum,←sum_mul]
      ring

theorem bad_absolute_mass (n : ℕ) (Q D : Finset ℕ) (S : Finset (ℕ×ℕ))
    (hq : ∀ q ∈ Q,0 < q) (hd : ∀ s ∈ D,0 < s)
    (hcop : ∀ q ∈ Q,∀ s ∈ D,q.Coprime s)
    (hS : ∀ j ∈ S,j.1 ∈ Q ∧ valid n j ∧ ∃ s ∈ D,s ∣ remainder n j) :
    absoluteMass n S ≤ (B33RHKernelMain.L n)^2 * Real.sqrt
      (((n:ℝ)*(∑ q ∈ Q,1/(q:ℝ))*(∑ s ∈ D,1/(s:ℝ))+
        (Q.card:ℝ)*(D.card:ℝ))*((n:ℝ)*(harmonic n:ℝ)^63)) := by
  exact (mass_le n S (fun j hj => (hS j hj).2.1)).trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (bad_pair_count n Q D S hq hd hcop hS)
        (mul_nonneg (Nat.cast_nonneg n)
          (pow_nonneg (B33DivisorMoment.real_harmonic_nonneg n) 63)))) (sq_nonneg _))

end
end B33RankinGeometryCount

end

section

namespace B33BoxCount
open Finset B33LatticeCount
noncomputable section

def loIndex (n p q d : ℕ) (lo₁ hi₂ : ℤ) : ℤ :=
  max (lo₁/(d:ℤ)) (((n:ℤ)-(q:ℤ)*hi₂-1)/((p*d:ℕ):ℤ))

def hiIndex (n p q d : ℕ) (hi₁ lo₂ : ℤ) : ℤ :=
  min (hi₁/(d:ℤ)) (((n:ℤ)-(q:ℤ)*lo₂-1)/((p*d:ℕ):ℤ))

def box (n p q d e : ℕ) (lo₁ hi₁ lo₂ hi₂ : ℤ) : Finset (ℤ×ℤ) :=
  ((Ioc lo₁ hi₁).product (Ioc lo₂ hi₂)).filter (fun ab =>
    (p:ℤ)*ab.1+(q:ℤ)*ab.2=n ∧ (d:ℤ) ∣ ab.1 ∧ (e:ℤ) ∣ ab.2)

theorem index_iff (n p q d : ℕ) (lo₁ hi₁ lo₂ hi₂ x : ℤ)
    (hp : 0 < p) (hd : 0 < d) :
    (loIndex n p q d lo₁ hi₂ < x ∧ x ≤ hiIndex n p q d hi₁ lo₂) ↔
      (lo₁ < (d:ℤ)*x ∧ (d:ℤ)*x ≤ hi₁ ∧
       (q:ℤ)*lo₂ < (n:ℤ)-(p:ℤ)*((d:ℤ)*x) ∧
       (n:ℤ)-(p:ℤ)*((d:ℤ)*x) ≤ (q:ℤ)*hi₂) := by
  have hdZ : (0:ℤ) < d := by exact_mod_cast hd
  have hpdZ : (0:ℤ) < ((p*d:ℕ):ℤ) := by exact_mod_cast Nat.mul_pos hp hd
  simp only [loIndex,hiIndex,max_lt_iff,le_min_iff,
    Int.ediv_lt_iff_lt_mul hdZ,Int.le_ediv_iff_mul_le hdZ,
    Int.ediv_lt_iff_lt_mul hpdZ,Int.le_ediv_iff_mul_le hpdZ]
  have he : x*((p*d:ℕ):ℤ)=(p:ℤ)*((d:ℤ)*x) := by push_cast; ring
  rw [he,mul_comm x (d:ℤ)]
  omega

theorem box_card_eq (n p q d e : ℕ) (lo₁ hi₁ lo₂ hi₂ : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    (box n p q d e lo₁ hi₁ lo₂ hi₂).card=
      linearCount (p*d) (q*e) n
        (loIndex n p q d lo₁ hi₂) (hiIndex n p q d hi₁ lo₂) := by
  classical
  symm
  unfold linearCount
  let S := (Ioc (loIndex n p q d lo₁ hi₂) (hiIndex n p q d hi₁ lo₂)).filter
    (fun x : ℤ => ((p*d:ℕ):ℤ)*x ≡ (n:ℤ) [ZMOD ((q*e:ℕ):ℤ)])
  change S.card=_
  have hdZ : (0:ℤ) < d := by exact_mod_cast hd
  have hqZ : (0:ℤ) < q := by exact_mod_cast hq
  apply card_bij (fun x _ => ((d:ℤ)*x,((n:ℤ)-((p*d:ℕ):ℤ)*x)/(q:ℤ)))
  · intro x hx
    obtain ⟨hxi,hcon⟩ := mem_filter.mp hx
    obtain ⟨ha₁,ha₂,hb₁,hb₂⟩ :=
      (index_iff n p q d lo₁ hi₁ lo₂ hi₂ x hp hd).mp (mem_Ioc.mp hxi)
    have hdiv := Int.modEq_iff_dvd.mp hcon
    have hdivq : (q:ℤ) ∣ (n:ℤ)-((p*d:ℕ):ℤ)*x := by
      apply (show (q:ℤ) ∣ ((q*e:ℕ):ℤ) by exact_mod_cast Nat.dvd_mul_right q e).trans
      exact hdiv
    have hy : (q:ℤ)*(((n:ℤ)-((p*d:ℕ):ℤ)*x)/(q:ℤ))=
        (n:ℤ)-((p*d:ℕ):ℤ)*x := Int.mul_ediv_cancel' hdivq
    have hpdx : ((p*d:ℕ):ℤ)*x=(p:ℤ)*((d:ℤ)*x) := by push_cast; ring
    have hyE : (e:ℤ) ∣ ((n:ℤ)-((p*d:ℕ):ℤ)*x)/(q:ℤ) := by
      obtain ⟨k,hk⟩ := hdiv
      refine ⟨k,?_⟩
      apply (mul_left_cancel₀ hqZ.ne')
      rw [hy,hk]
      push_cast
      ring
    have hby : ((n:ℤ)-((p*d:ℕ):ℤ)*x)/(q:ℤ) ∈ Ioc lo₂ hi₂ := by
      apply mem_Ioc.mpr
      constructor
      · rw [← hpdx] at hb₁
        nlinarith
      · rw [← hpdx] at hb₂
        nlinarith
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨ha₁,ha₂⟩,hby⟩,?_,dvd_mul_right _ _,hyE⟩
    rw [hy,hpdx]
    ring
  · intro x hx y hy hxy
    have hh := congrArg Prod.fst hxy
    exact mul_left_cancel₀ hdZ.ne' hh
  · intro ab hab
    obtain ⟨a,b⟩ := ab
    have hab' := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab'.1
    obtain ⟨hline,hda,heb⟩ := hab'.2
    let x : ℤ := a/(d:ℤ)
    have hdx : (d:ℤ)*x=a := Int.mul_ediv_cancel' hda
    have hpdx : ((p*d:ℕ):ℤ)*x=(p:ℤ)*a := by
      rw [Nat.cast_mul,mul_assoc,hdx]
    have hcon : ((p*d:ℕ):ℤ)*x ≡ (n:ℤ) [ZMOD ((q*e:ℕ):ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨k,hk⟩ := heb
      change b=(e:ℤ)*k at hk
      refine ⟨k,?_⟩
      rw [hpdx,show (n:ℤ)-(p:ℤ)*a=(q:ℤ)*b by linarith,hk]
      push_cast
      ring
    have hxi : x∈Ioc (loIndex n p q d lo₁ hi₂) (hiIndex n p q d hi₁ lo₂) := by
      apply mem_Ioc.mpr
      apply (index_iff n p q d lo₁ hi₁ lo₂ hi₂ x hp hd).mpr
      rw [hdx]
      obtain ⟨ha₁,ha₂⟩ := mem_Ioc.mp ha
      obtain ⟨hb₁,hb₂⟩ := mem_Ioc.mp hb
      refine ⟨ha₁,ha₂,?_,?_⟩ <;> nlinarith
    refine ⟨x,mem_filter.mpr ⟨hxi,hcon⟩,?_⟩
    apply Prod.ext hdx
    dsimp only
    rw [hpdx,show (n:ℤ)-(p:ℤ)*a=(q:ℤ)*b by linarith]
    exact Int.mul_ediv_cancel_left b hqZ.ne'

end
end B33BoxCount

end

section

namespace B33BoxDensity
open Finset B33BoxCount B33LatticeCount
noncomputable section

def lower (n p q d : ℕ) (lo₁ hi₂ : ℤ) : ℝ :=
  max ((lo₁ : ℝ) / d) (((n : ℝ) - q * hi₂) / (p * d))

def upper (n p q d : ℕ) (hi₁ lo₂ : ℤ) : ℝ :=
  min ((hi₁ : ℝ) / d) (((n : ℝ) - q * lo₂) / (p * d))

private theorem floor_band (k : ℤ) (s : ℕ) (hs : 0 < s) (x : ℝ)
    (h₀ : (k : ℝ) ≤ x) (h₁ : x ≤ (k : ℝ) + 1) :
    ((k / s : ℤ) : ℝ) ≤ x / s ∧ x / s ≤ ((k / s : ℤ) : ℝ) + 1 := by
  have hsz : (0 : ℤ) < s := by exact_mod_cast hs
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have ha : k / (s : ℤ) * s ≤ k := (Int.le_ediv_iff_mul_le hsz).mp le_rfl
  have hb : k < (k / (s : ℤ) + 1) * s :=
    (Int.ediv_lt_iff_lt_mul hsz).mp (by omega)
  have hc : k + 1 ≤ (k / (s : ℤ) + 1) * s := by omega
  constructor
  · apply (le_div_iff₀ hsr).mpr
    exact le_trans (by exact_mod_cast ha) h₀
  · apply (div_le_iff₀ hsr).mpr
    exact le_trans h₁ (by exact_mod_cast hc)

private theorem cut_band (n p q d : ℕ) (z : ℤ) (hp : 0 < p) (hd : 0 < d) :
    let k := ((n : ℤ) - (q : ℤ) * z - 1)
    let v := ((n : ℝ) - (q : ℝ) * z) / (p * d)
    ((k / (p*d : ℕ) : ℤ) : ℝ) ≤ v ∧ v ≤ ((k / (p*d : ℕ) : ℤ) : ℝ) + 1 := by
  dsimp only
  have hh := floor_band ((n : ℤ) - q*z - 1) (p*d) (Nat.mul_pos hp hd)
    ((n : ℝ) - q*z) (by push_cast; linarith) (by push_cast; linarith)
  simpa only [Nat.cast_mul] using hh

theorem lower_band (n p q d : ℕ) (lo₁ hi₂ : ℤ) (hp : 0 < p) (hd : 0 < d) :
    (loIndex n p q d lo₁ hi₂ : ℝ) ≤ lower n p q d lo₁ hi₂ ∧
    lower n p q d lo₁ hi₂ ≤ (loIndex n p q d lo₁ hi₂ : ℝ)+1 := by
  obtain ⟨ha,hb⟩ := floor_band lo₁ d hd lo₁ le_rfl (by linarith)
  obtain ⟨hc,hh⟩ := cut_band n p q d hi₂ hp hd
  unfold loIndex lower
  rw [Int.cast_max, ← max_add_add_right]
  exact ⟨max_le_max ha hc,max_le_max hb hh⟩

theorem upper_band (n p q d : ℕ) (hi₁ lo₂ : ℤ) (hp : 0 < p) (hd : 0 < d) :
    (hiIndex n p q d hi₁ lo₂ : ℝ) ≤ upper n p q d hi₁ lo₂ ∧
    upper n p q d hi₁ lo₂ ≤ (hiIndex n p q d hi₁ lo₂ : ℝ)+1 := by
  obtain ⟨ha,hb⟩ := floor_band hi₁ d hd hi₁ le_rfl (by linarith)
  obtain ⟨hc,hh⟩ := cut_band n p q d lo₂ hp hd
  unfold hiIndex upper
  rw [Int.cast_min, ← min_add_add_right]
  exact ⟨min_le_min ha hc,min_le_min hb hh⟩

def offset (v : ℝ) (k r : ℤ) (s : ℕ) : ℝ :=
  (v-r)/s - (((k-r)/(s:ℤ) : ℤ):ℝ)

theorem offset_band {v : ℝ} {k : ℤ} (r : ℤ) (s : ℕ) (hs : 0 < s)
    (hv : (k : ℝ) ≤ v ∧ v ≤ (k : ℝ)+1) :
    0 ≤ offset v k r s ∧ offset v k r s ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := hv
  obtain ⟨ha,hb⟩ := floor_band (k-r) s hs (v-r)
    (by push_cast; linarith) (by push_cast; linarith)
  unfold offset
  exact ⟨by linarith,by linarith⟩

theorem apCount_eq (l h r : ℤ) (s : ℕ) (hs : 0 < s) :
    (apCount l h r s : ℝ) =
      max ((((h-r)/(s:ℤ) : ℤ):ℝ) - (((l-r)/(s:ℤ) : ℤ):ℝ)) 0 := by
  have hsz : (0 : ℤ) < s := by exact_mod_cast hs
  have hc : (apCount l h r s : ℤ) =
      max ((h-r)/(s:ℤ) - (l-r)/(s:ℤ)) 0 := by
    unfold apCount
    convert Int.Ioc_filter_modEq_card l h hsz r using 1 <;>
      simp only [← Int.cast_sub,Int.cast_natCast,Rat.floor_intCast_div_natCast]
  exact_mod_cast hc

theorem apCount_endpoints (l h r : ℤ) (s : ℕ) (hs : 0 < s) (u v : ℝ) :
    (apCount l h r s : ℝ) =
    max ((v-u)/s + offset u l r s - offset v h r s) 0 := by
  rw [apCount_eq l h r s hs]
  congr 1
  unfold offset
  ring

theorem apCount_signed {l h r : ℤ} {s : ℕ} (hs : 0 < s) {u v : ℝ}
    (hu : (l:ℝ) ≤ u ∧ u ≤ (l:ℝ)+1) (hv : (h:ℝ) ≤ v ∧ v ≤ (h:ℝ)+1)
    (huv : u < v) :
    (apCount l h r s : ℝ) - (v-u)/s = offset u l r s - offset v h r s := by
  obtain ⟨h₀,h₁⟩ := offset_band r s hs hu
  obtain ⟨h₂,h₃⟩ := offset_band r s hs hv
  have hd : 0 < (v-u)/(s:ℝ) := div_pos (sub_pos.mpr huv) (by exact_mod_cast hs)
  have he : ((((h-r)/(s:ℤ) : ℤ):ℝ) - (((l-r)/(s:ℤ) : ℤ):ℝ)) =
       (v-u)/s + offset u l r s - offset v h r s := by unfold offset; ring
  have hi : (l-r)/(s:ℤ) ≤ (h-r)/(s:ℤ) := by
    by_contra! hh
    have bad : (h-r)/(s:ℤ)+1 ≤ (l-r)/(s:ℤ) := by omega
    have bad' : ((((h-r)/(s:ℤ) : ℤ):ℝ)+1) ≤ (((l-r)/(s:ℤ) : ℤ):ℝ) := by exact_mod_cast bad
    linarith
  rw [apCount_eq l h r s hs,max_eq_left (sub_nonneg.mpr (by exact_mod_cast hi)),he]
  ring

theorem apCount_sharp {l h r : ℤ} {s : ℕ} (hs : 0 < s) {u v : ℝ}
    (hu : (l:ℝ) ≤ u ∧ u ≤ (l:ℝ)+1) (hv : (h:ℝ) ≤ v ∧ v ≤ (h:ℝ)+1) :
    |(apCount l h r s : ℝ) - max ((v-u)/s) 0| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := offset_band r s hs hu
  obtain ⟨h₂,h₃⟩ := offset_band r s hs hv
  rw [apCount_endpoints l h r s hs u v]
  apply abs_le.mpr
  constructor
  · have := le_max_left ((v-u)/s + offset u l r s - offset v h r s) (0:ℝ)
    have := le_max_right ((v-u)/s + offset u l r s - offset v h r s) (0:ℝ)
    rcases le_total ((v-u)/s) 0 with hh|hh
    · rw [max_eq_right hh]
      linarith
    · rw [max_eq_left hh]
      linarith
  · have ha := le_max_left ((v-u)/s) (0:ℝ)
    have hb := le_max_right ((v-u)/s) (0:ℝ)
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith) (by linarith)

def period (a b : ℕ) := b / a.gcd b

def representative (a b n : ℕ) : ℤ := Nat.gcdA a b * ((n / a.gcd b : ℕ) : ℤ)

theorem linear_eq_ap (a b n : ℕ) (l h : ℤ) (hb : 0 < b) (hn : a.gcd b ∣ n) :
    linearCount a b n l h = apCount l h (representative a b n) (period a b) := by
  obtain ⟨r,hr⟩ := linear_class hb hn
  have h₀ : (a:ℤ) * representative a b n ≡ (n:ℤ) [ZMOD (b:ℤ)] := by
    have hh := (Int.gcd_a_modEq a b).mul_right ((n/a.gcd b:ℕ):ℤ)
    convert hh using 1
    · unfold representative
      ring
    · exact_mod_cast (Nat.mul_div_cancel' hn).symm
  have hc := (hr _).mp h₀
  unfold linearCount apCount
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨hm,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,((hr x).mp hh).trans hc.symm⟩
  · intro hx
    obtain ⟨hm,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,(hr x).mpr (Int.ModEq.trans hh hc)⟩

theorem period_pos (a b : ℕ) (hb : 0 < b) : 0 < period a b :=
  Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) (Nat.gcd_pos_of_pos_right a hb)

theorem box_signed (n p q d e : ℕ) (l₁ h₁ l₂ h₂ : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (he : 0 < e)
    (hn : (p*d).gcd (q*e) ∣ n) (huv : lower n p q d l₁ h₂ < upper n p q d h₁ l₂) :
    let r := representative (p*d) (q*e) n
    let s := period (p*d) (q*e)
    ((box n p q d e l₁ h₁ l₂ h₂).card : ℝ) -
      (upper n p q d h₁ l₂ - lower n p q d l₁ h₂)/s =
      offset (lower n p q d l₁ h₂) (loIndex n p q d l₁ h₂) r s -
      offset (upper n p q d h₁ l₂) (hiIndex n p q d h₁ l₂) r s := by
  dsimp only
  rw [box_card_eq n p q d e l₁ h₁ l₂ h₂ hp hq hd,linear_eq_ap _ _ _ _ _ (Nat.mul_pos hq he) hn]
  exact apCount_signed (period_pos _ _ (Nat.mul_pos hq he))
    (lower_band _ _ _ _ _ _ hp hd) (upper_band _ _ _ _ _ _ hp hd) huv

def span (n p q : ℕ) (l₁ h₁ l₂ h₂ : ℤ) : ℝ :=
  max (min (h₁:ℝ) (((n:ℝ)-q*l₂)/p) - max (l₁:ℝ) (((n:ℝ)-q*h₂)/p)) 0

theorem box_density_sharp (n p q d e : ℕ) (l₁ h₁ l₂ h₂ : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) :
    |((box n p q d e l₁ h₁ l₂ h₂).card : ℝ) -
      (if (p*d).gcd (q*e) ∣ n then
        span n p q l₁ h₁ l₂ h₂ * ((p*d).gcd (q*e):ℕ) / ((d:ℝ)*q*e) else 0)| ≤ 1 := by
  rw [box_card_eq n p q d e l₁ h₁ l₂ h₂ hp hq hd]
  have hb := Nat.mul_pos hq he
  by_cases hn : (p*d).gcd (q*e) ∣ n
  · rw [if_pos hn,linear_eq_ap _ _ _ _ _ hb hn]
    have hs := period_pos (p*d) (q*e) hb
    have hh := apCount_sharp (r := representative (p*d) (q*e) n) hs
      (lower_band n p q d l₁ h₂ hp hd) (upper_band n p q d h₁ l₂ hp hd)
    have hgr : (0 : ℝ) < ((p*d).gcd (q*e):ℕ) := by exact_mod_cast Nat.gcd_pos_of_pos_right (p*d) hb
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    have hsr : (0 : ℝ) ≤ (period (p*d) (q*e) : ℝ) := Nat.cast_nonneg _
    have hqer : ((period (p*d) (q*e):ℕ):ℝ) = ((q:ℝ)*e)/((p*d).gcd (q*e):ℕ) := by
      unfold period
      rw [Nat.cast_div (Nat.gcd_dvd_right _ _) hgr.ne',Nat.cast_mul]
    have hscale : max ((upper n p q d h₁ l₂ - lower n p q d l₁ h₂) /
        (period (p*d) (q*e):ℝ)) 0 = span n p q l₁ h₁ l₂ h₂ / d / (period (p*d) (q*e):ℝ) := by
      unfold upper lower span
      simp only [← div_div, min_div_div_right hdr.le, max_div_div_right hdr.le, ← sub_div]
      rw [← max_div_div_right hdr.le, ← max_div_div_right hsr]
      simp
    rw [hscale,hqer] at hh
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div] at hh
    simpa only [mul_assoc] using hh
  · have hh := linearCount_bound (p*d) (q*e) n (loIndex n p q d l₁ h₂) (hiIndex n p q d h₁ l₂) hb
    simpa only [if_neg hn] using hh

end
end B33BoxDensity

end

section

namespace B33CoprimeProgressionCount

open Finset ArithmeticFunction B33BoxDensity B33LatticeCount
open scoped ArithmeticFunction.zeta Classical
noncomputable section

def count (l h : ℤ) (r c : ℕ) : ℕ :=
  ((Ioc l h).filter (fun u => (r:ℤ) ∣ u ∧ u.natAbs.Coprime c)).card

private theorem indicator {c : ℕ} (hc : 0 < c) (m : ℕ) :
    (∑ d ∈ c.divisors,if d ∣ m then (moebius d:ℝ) else 0) =
      if m.Coprime c then 1 else 0 := by
  have hg : m.gcd c ≠ 0 := Nat.gcd_ne_zero_right hc.ne'
  rw [←sum_filter,show c.divisors.filter (fun d => d ∣ m) = (m.gcd c).divisors by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hc.ne',hg,and_comm]]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (m.gcd c))
    (coe_moebius_mul_coe_zeta (R := ℝ))
  rw [coe_mul_zeta_apply] at h
  simp only [intCoe_apply] at h
  rw [h,ArithmeticFunction.one_apply]

private theorem dvd_cast_iff {d : ℕ} {u : ℤ} :
    d ∣ u.natAbs ↔ (d:ℤ) ∣ u := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

theorem expansion (l h : ℤ) {r c : ℕ} (hc : 0 < c) (hrc : r.Coprime c) :
    (count l h r c:ℝ) = ∑ d ∈ c.divisors,(moebius d:ℝ)*(apCount l h 0 (r*d):ℝ) := by
  let I := Ioc l h
  calc
    _ = ∑ u ∈ I,if (r:ℤ) ∣ u then (if u.natAbs.Coprime c then (1:ℝ) else 0) else 0 := by
      unfold count
      rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
      push_cast
      apply sum_congr rfl
      intro u _
      by_cases h₁ : (r:ℤ) ∣ u <;> by_cases h₂ : u.natAbs.Coprime c <;> simp [h₁,h₂]
    _ = ∑ d ∈ c.divisors,∑ u ∈ I,if (r:ℤ) ∣ u then
        (if (d:ℤ) ∣ u then (moebius d:ℝ) else 0) else 0 := by
      simp_rw [←indicator hc,dvd_cast_iff]
      have hchoose (u : ℤ) : (if (r:ℤ) ∣ u then ∑ d ∈ c.divisors,
          (if (d:ℤ) ∣ u then (moebius d:ℝ) else 0) else 0) =
          ∑ d ∈ c.divisors,if (r:ℤ) ∣ u then
            (if (d:ℤ) ∣ u then (moebius d:ℝ) else 0) else 0 := by
        split_ifs <;> simp_all
      simp_rw [hchoose]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hcop := hrc.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      have hdiv (u : ℤ) :
          ((r:ℤ) ∣ u ∧ (d:ℤ) ∣ u) ↔ ((r*d:ℕ):ℤ) ∣ u := by
        simp only [←dvd_cast_iff]
        exact ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,fun h =>
          ⟨(dvd_mul_right r d).trans h,(dvd_mul_left d r).trans h⟩⟩
      have ht (u : ℤ) : (if (r:ℤ) ∣ u then (if (d:ℤ) ∣ u then (moebius d:ℝ) else 0) else 0) =
          if ((r*d:ℕ):ℤ) ∣ u then (moebius d:ℝ) else 0 := by
        simp only [←hdiv]
        by_cases h₁ : (r:ℤ) ∣ u <;> by_cases h₂ : (d:ℤ) ∣ u <;> simp [h₁,h₂]
      simp_rw [ht,←sum_filter]
      unfold apCount
      simp [I,Int.modEq_zero_iff_dvd,mul_comm]

private theorem totient_as_count {c : ℕ} (hc : 0 < c) :
    count 0 (c:ℤ) 1 c=c.totient := by
  rw [Nat.totient_eq_card_coprime]
  let A := (Ioc (0:ℤ) (c:ℤ)).filter (fun u => ((1:ℕ):ℤ) ∣ u ∧ u.natAbs.Coprime c)
  let B := (range c).filter (fun y => c.Coprime y)
  change A.card=B.card
  let f (u : ℤ) := if u.natAbs=c then 0 else u.natAbs
  have hu (u : ℤ) (hu : u ∈ A) : 0 < u ∧ u.natAbs≤c ∧ u.natAbs.Coprime c := by
    obtain ⟨h,_,hcop⟩ := mem_filter.mp hu
    obtain ⟨hl,hh⟩ := mem_Ioc.mp h
    have h := Int.natCast_natAbs
    have ha : (u.natAbs:ℤ)=u := by rw [h,abs_of_pos hl]
    have hh' : (u.natAbs:ℤ) ≤ c := by rwa [ha]
    exact ⟨hl,by exact_mod_cast hh',hcop⟩
  apply card_bij (fun u _ => f u)
  · intro u hu'
    obtain ⟨_,hh,hcop⟩ := hu u hu'
    by_cases he : u.natAbs=c
    · dsimp [f]
      rw [ite_eq_left he]
      have hc₁ : c=1 := by simpa [he,Nat.coprime_self] using hcop
      exact mem_filter.mpr ⟨mem_range.mpr hc,by simp [hc₁]⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; rw [ite_eq_right he]; exact lt_of_le_of_ne hh he),
        by dsimp [f]; rw [ite_eq_right he]; exact hcop.symm⟩
  · intro u hu' v hv' he
    have hu₀ := (hu u hu').1
    have hv₀ := (hu v hv').1
    have huN : u.natAbs ≠ 0 := (Int.natAbs_pos.mpr hu₀.ne').ne'
    have hvN : v.natAbs ≠ 0 := (Int.natAbs_pos.mpr hv₀.ne').ne'
    have hAbs : u.natAbs=v.natAbs := by
      dsimp only [f] at he
      by_cases h₁ : u.natAbs=c <;> by_cases h₂ : v.natAbs=c <;> simp_all
    have hZ := congrArg (fun a : ℕ => (a:ℤ)) hAbs
    simpa only [Int.natCast_natAbs,abs_of_pos hu₀,abs_of_pos hv₀] using hZ
  · intro y hy
    obtain ⟨hyn,hcop⟩ := mem_filter.mp hy
    have hyc := mem_range.mp hyn
    by_cases hy₀ : y=0
    · subst y
      have hc₁ : c=1 := by simpa using hcop
      refine ⟨(c:ℤ),mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast hc,le_rfl⟩,by simp [hc₁]⟩,?_⟩
      simp [f]
    · have hy' : 0 < y := Nat.pos_of_ne_zero hy₀
      exact ⟨(y:ℤ),mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast hy',by exact_mod_cast hyc.le⟩,
        by simpa using hcop.symm⟩,by simp [f,hyc.ne]⟩

theorem moebius_density {c : ℕ} (hc : 0 < c) :
    (∑ d ∈ c.divisors,(moebius d:ℝ)/(d:ℝ)) = (c.totient:ℝ)/(c:ℝ) := by
  have hh := expansion 0 (c:ℤ) hc (Nat.coprime_one_left c)
  rw [totient_as_count hc] at hh
  simp only [one_mul] at hh
  have hAP (d : ℕ) (hd : d ∈ c.divisors) : (apCount 0 (c:ℤ) 0 d:ℝ) = (c:ℝ)/d := by
    have hd₀ := Nat.pos_of_mem_divisors hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have hcd : (0:ℤ) ≤ ((c:ℤ)/(d:ℤ)) := Int.ediv_nonneg (by positivity) (by positivity)
    rw [apCount_eq _ _ _ _ hd₀]
    simp only [sub_zero,Int.zero_ediv,Int.cast_zero,max_eq_left (by exact_mod_cast hcd : (0:ℝ)≤(((c:ℤ)/(d:ℤ)):ℤ))]
    apply (eq_div_iff (by exact_mod_cast hd₀.ne')).2
    have hh : ((c:ℤ)/(d:ℤ))*(d:ℤ)=c :=
      Int.ediv_mul_cancel (show (d:ℤ) ∣ (c:ℤ) by exact_mod_cast hd')
    exact_mod_cast hh
  have hcR : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  apply (eq_div_iff hcR).2
  rw [sum_mul,hh]
  exact sum_congr rfl (fun d hd => by rw [hAP d hd]; ring)

def span (l h : ℤ) : ℝ := max ((h:ℝ)-(l:ℝ)) 0

set_option maxHeartbeats 800000 in
theorem count_error (l h : ℤ) {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (hrc : r.Coprime c) :
    |(count l h r c:ℝ)-span l h*(c.totient:ℝ)/((r:ℝ)*c)| ≤ c.divisors.card := by
  have he :
      (∑ d ∈ c.divisors,(moebius d:ℝ)*(span l h/((r*d:ℕ):ℝ))) =
        span l h*(c.totient:ℝ)/((r:ℝ)*c) := by
    calc
      _ = (span l h/(r:ℝ))*(∑ d ∈ c.divisors,(moebius d:ℝ)/(d:ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl (fun d _ => by push_cast; ring)
      _ = _ := by rw [moebius_density hc]; ring
  rw [expansion l h hc hrc,←he,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ c.divisors,(1:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hs := Nat.mul_pos hr (Nat.pos_of_mem_divisors hd)
      have hb := apCount_sharp (l := l) (h := h) (r := 0) (u := (l:ℝ)) (v := (h:ℝ))
        hs (by constructor <;> linarith) (by constructor <;> linarith)
      have hmax : max (((h:ℝ)-(l:ℝ))/((r*d:ℕ):ℝ)) 0 = span l h/((r*d:ℕ):ℝ) := by
        unfold span
        rw [←max_div_div_right (by positivity : 0 ≤ ((r*d:ℕ):ℝ)),zero_div]
      rw [hmax] at hb
      rw [←mul_sub,abs_mul]
      simpa using mul_le_mul (B33Kernel.moebius_abs_le d) hb (abs_nonneg _) zero_le_one
    _ = _ := by simp

theorem moebius_unit_indicator {c : ℕ} (hc : 0 < c) (m : ℕ) :
    (∑ d ∈ c.divisors,if d ∣ m then (moebius d:ℝ) else 0) =
      if m.Coprime c then 1 else 0 :=
  indicator hc m

end
end B33CoprimeProgressionCount

end

section

namespace B33UnbalancedCharacters
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def wave {c : ℕ} [NeZero c] (A : Finset (ZMod c)) (x : ZMod c → ℂ)
    (χ : DirichletCharacter ℂ c) := ∑ a ∈ A,x a*χ a

def convolution {c : ℕ} [NeZero c] (A P : Finset (ZMod c))
    (x y : ZMod c → ℂ) (r : ZMod c) :=
  ∑ a ∈ A,∑ p ∈ P, if a*p=r then x a*y p else 0

theorem expansion {c : ℕ} [NeZero c] (A P : Finset (ZMod c)) (x y : ZMod c → ℂ)
    (r : ZMod c) (hr : IsUnit r) :
    (c.totient:ℂ)*convolution A P x y r =
      ∑ χ : DirichletCharacter ℂ c,χ r⁻¹*wave A x χ*wave P y χ := by
  unfold convolution wave
  have hs :
      (∑ χ : DirichletCharacter ℂ c,χ r⁻¹*(∑ a ∈ A,x a*χ a)*(∑ p ∈ P,y p*χ p)) =
      ∑ χ : DirichletCharacter ℂ c,∑ a ∈ A,∑ p ∈ P,χ r⁻¹*(x a*χ a)*(y p*χ p) := by
    apply sum_congr rfl
    intro χ hχ
    rw [show χ r⁻¹*(∑ a ∈ A,x a*χ a) = ∑ a ∈ A,χ r⁻¹*(x a*χ a) from mul_sum _ _ _,sum_mul]
    simp_rw [mul_sum]
  rw [hs]
  conv_rhs => rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a ha
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  calc
    _ = (x a*y p)*(if r=a*p then (c.totient:ℂ) else 0) := by
      by_cases he : a*p=r
      · simp [he,mul_comm]
      · simp [he,Ne.symm he]
    _ = _ := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr, mul_sum]
      exact sum_congr rfl fun χ _ => by rw [map_mul]; ring

theorem energy {c : ℕ} [NeZero c] (A : Finset (ZMod c)) (x : ZMod c → ℂ)
    (hA : ∀ a ∈ A,IsUnit a) :
    (∑ χ : DirichletCharacter ℂ c,‖wave A x χ‖^2) =
      (c.totient:ℝ)*∑ a ∈ A,‖x a‖^2 := by
  have hp (χ : DirichletCharacter ℂ c) (a b : ZMod c) :
      (x a*χ a)*conj (x b*χ b) = (x a*conj (x b))*(χ⁻¹ b*χ a) := by
    rw [map_mul (starRingEnd ℂ)]
    change (x a*χ a)*(conj (x b)*star (χ b)) = _
    rw [MulChar.star_apply']
    ring
  have hc : (∑ χ : DirichletCharacter ℂ c,wave A x χ*conj (wave A x χ)) =
      (c.totient:ℂ)*∑ a ∈ A,x a*conj (x a) := by
    unfold wave
    simp_rw [map_sum,sum_mul_sum,hp]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    calc
      _ = ∑ b ∈ A,(x a*conj (x b))*(if b=a then (c.totient:ℂ) else 0) := by
        apply sum_congr rfl
        intro b hb
        have hInv : Ring.inverse b = b⁻¹ := by
          apply (hA b hb).mul_right_cancel
          rw [Ring.inverse_mul_cancel _ (hA b hb),ZMod.inv_mul_of_unit _ (hA b hb)]
        simp_rw [MulChar.inv_apply, hInv]
        rw [← mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hA b hb)]
      _ = _ := by
        rw [sum_eq_single a]
        · simp; ring
        · intro b hb hb'
          simp [hb']
        · intro h
          exact (h ha).elim
  simpa only [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_sum,←Complex.ofReal_natCast,
    ←Complex.ofReal_mul,Complex.ofReal_inj] using hc

theorem nonprincipal_bound {c : ℕ} [NeZero c] (A P : Finset (ZMod c)) (x y : ZMod c → ℂ)
    (r : ZMod c) (hr : IsUnit r) (hA : ∀ a ∈ A,IsUnit a) (E : ℝ) (hE : 0 ≤ E)
    (hP : ∀ χ : DirichletCharacter ℂ c,χ ≠ 1 → ‖wave P y χ‖ ≤ E) :
    ‖convolution A P x y r - wave A x 1*wave P y 1/(c.totient:ℂ)‖ ≤
      E*Real.sqrt (∑ a ∈ A,‖x a‖^2) := by
  let C := (univ : Finset (DirichletCharacter ℂ c)).erase 1
  let t (χ : DirichletCharacter ℂ c) := χ r⁻¹*wave A x χ*wave P y χ
  have hφ : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
  have hc : (c.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos c)).ne'
  have ht : t 1=wave A x 1*wave P y 1 := by
    have : IsUnit r⁻¹ :=
      ⟨⟨r⁻¹,r,ZMod.inv_mul_of_unit r hr,ZMod.mul_inv_of_unit r hr⟩,rfl⟩
    simp [t,MulChar.one_apply,this]
  have hm : convolution A P x y r - wave A x 1*wave P y 1/(c.totient:ℂ) =
      (∑ χ ∈ C,t χ)/(c.totient:ℂ) := by
    have hh := expansion A P x y r hr
    change (c.totient:ℂ)*convolution A P x y r = ∑ χ,t χ at hh
    rw [← add_sum_erase _ _ (mem_univ (1:DirichletCharacter ℂ c)),ht] at hh
    change _ = _ + ∑ χ ∈ C,t χ at hh
    field_simp
    linear_combination hh
  have hcard : (univ : Finset (DirichletCharacter ℂ c)).card = c.totient := by
    rw [card_univ,← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ c
  have hs : (∑ χ : DirichletCharacter ℂ c,‖wave A x χ‖) ≤
      (c.totient:ℝ)*Real.sqrt (∑ a ∈ A,‖x a‖^2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have h := sq_sum_le_card_mul_sum_sq (s:= (univ : Finset (DirichletCharacter ℂ c)))
      (f:=fun χ => ‖wave A x χ‖)
    rw [hcard,energy A x hA] at h
    exact h.trans_eq (by ring)
  rw [hm,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hφ).mpr
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ χ ∈ C,E*‖wave A x χ‖ := by
      apply sum_le_sum
      intro χ hχ
      rw [norm_mul,norm_mul]
      have hq := mul_le_mul (mul_le_mul_of_nonneg_right (χ.norm_le_one r⁻¹) (norm_nonneg _))
        (hP χ (mem_erase.mp hχ).1) (norm_nonneg _) (by positivity : 0 ≤ 1*‖wave A x χ‖)
      simpa only [t,norm_mul,one_mul,mul_one,mul_comm] using hq
    _ ≤ _ := by
      rw [← mul_sum]
      have hsub := sum_le_sum_of_subset_of_nonneg (erase_subset (1:DirichletCharacter ℂ c) univ)
        (f:=fun χ => ‖wave A x χ‖) (fun _ _ _ => norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hsub.trans hs) hE).trans_eq (by ring)

theorem subset_bound_sq {c : ℕ} [NeZero c] (A P : Finset (ZMod c)) (x y : ZMod c → ℂ)
    (r : ZMod c) (hA : ∀ a ∈ A,IsUnit a) (S : Finset (DirichletCharacter ℂ c)) (E : ℝ)
    (hE : 0 ≤ E) (hP : ∀ χ ∈ S,‖wave P y χ‖ ≤ E) :
    ‖(∑ χ ∈ S,χ r⁻¹*wave A x χ*wave P y χ)/(c.totient:ℂ)‖^2 ≤
      E^2*((S.card:ℝ)/c.totient)*(∑ a ∈ A,‖x a‖^2) := by
  have hc : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
  let s : ℝ := ∑ a ∈ A,‖x a‖^2
  let t : DirichletCharacter ℂ c → ℂ := fun χ => χ r⁻¹*wave A x χ*wave P y χ
  have hsum : ‖∑ χ ∈ S,t χ‖ ≤ E*∑ χ ∈ S,‖wave A x χ‖ := by
    rw [mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro χ hχ
    dsimp only [t]
    rw [norm_mul,norm_mul]
    have h := mul_le_mul (mul_le_mul_of_nonneg_right (χ.norm_le_one r⁻¹) (norm_nonneg _))
      (hP χ hχ) (norm_nonneg _) (by positivity : 0 ≤ 1*‖wave A x χ‖)
    simpa only [one_mul,mul_one,mul_comm] using h
  have hs : (∑ χ ∈ S,‖wave A x χ‖^2) ≤ (c.totient:ℝ)*s := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans_eq
    exact energy A x hA
  change ‖(∑ χ ∈ S,t χ)/(c.totient:ℂ)‖^2 ≤ E^2*((S.card:ℝ)/c.totient)*s
  rw [norm_div,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (pow_pos hc _)).mpr
  calc
    _ ≤ (E * ∑ χ ∈ S,‖wave A x χ‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hsum _
    _ ≤ E^2*((S.card:ℝ)*((c.totient:ℝ)*s)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun χ => ‖wave A x χ‖)).trans
        (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
    _ = _ := by field_simp <;> ring

end
end B33UnbalancedCharacters

end

section

namespace B33CharacterFibers
open Finset B33UnbalancedCharacters
open scoped Classical
noncomputable section

def push {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (w : α → ℂ) (b : β) : ℂ :=
  ∑ a ∈ S.filter (fun a => f a=b),w a

theorem energy_push {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (w : α → ℂ) (K : ℕ)
    (hK : ∀ b ∈ S.image f,(S.filter (fun a => f a=b)).card ≤ K) :
    ∑ b ∈ S.image f,‖push S f w b‖^2 ≤ (K:ℝ)*∑ a ∈ S,‖w a‖^2 := by
  have hm (a : α) (ha : a ∈ S) : f a ∈ S.image f := mem_image_of_mem _ ha
  calc
    _ ≤ ∑ b ∈ S.image f,(K:ℝ)*∑ a ∈ S.filter (fun a => f a=b),‖w a‖^2 := by
      apply sum_le_sum
      intro b hb
      let T := S.filter (fun a => f a=b)
      have h := norm_sum_le T w
      apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      apply (sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun a => ‖w a‖)).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK b hb) (by positivity)
    _ = _ := by rw [← mul_sum,sum_fiberwise_of_maps_to hm]

theorem wave_push {α : Type*} {c : ℕ} [NeZero c] (S : Finset α) (f : α → ZMod c)
    (w : α → ℂ) (χ : DirichletCharacter ℂ c) :
    wave (S.image f) (push S f w) χ = ∑ a ∈ S,w a*χ (f a) := by
  have hm (a : α) (ha : a ∈ S) : f a ∈ S.image f := mem_image_of_mem _ ha
  rw [← sum_fiberwise_of_maps_to hm (fun a => w a*χ (f a))]
  unfold wave
  apply sum_congr rfl
  intro b hb
  unfold push
  rw [sum_mul]
  refine sum_congr (by ext a; simp only [mem_filter]) fun a ha => ?_
  rw [(mem_filter.mp ha).2]

theorem interval_fibers {c : ℕ} [NeZero c] {l h : ℕ} (S : Finset ℕ) (hS : S ⊆ Ioc l h)
    (b : ZMod c) :
    (S.filter (fun a : ℕ => (a:ZMod c)=b)).card ≤ 1+(h-l)/c := by
  let T := S.filter (fun a : ℕ => (a:ZMod c)=b)
  let f := fun a : ℕ => (a-l)/c
  have hpos := NeZero.pos c
  have hinj : Set.InjOn f (T : Set ℕ) := by
    intro a ha d hd he
    obtain ⟨ha',haB⟩ := mem_filter.mp ha
    obtain ⟨hd',hdB⟩ := mem_filter.mp hd
    have hl₁ := (mem_Ioc.mp (hS ha')).1.le
    have hl₂ := (mem_Ioc.mp (hS hd')).1.le
    have hcast : ((a-l:ℕ):ZMod c)=((d-l:ℕ):ZMod c) := by
      rw [Nat.cast_sub hl₁,Nat.cast_sub hl₂,haB,hdB]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    have hc : a-l=d-l := by
      calc
        a-l = (a-l) % c+c*((a-l)/c) := (Nat.mod_add_div _ _).symm
        _ = (d-l) % c+c*((d-l)/c) := by rw [hmod,show (a-l)/c=(d-l)/c from he]
        _ = d-l := Nat.mod_add_div _ _
    omega
  have hsub : T.image f ⊆ range (1+(h-l)/c) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hh := (mem_Ioc.mp (hS (mem_filter.mp ha).1)).2
    exact mem_range.mpr (by
      dsimp only [f]
      have hm := Nat.div_le_div_right (c:=c) (Nat.sub_le_sub_right hh l)
      omega)
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans_eq (card_range _)

end
end B33CharacterFibers

end

section

namespace B33UnbalancedRectangle
open Finset B33UnbalancedCharacters B33CharacterFibers
open scoped Classical
noncomputable section

theorem convolution_push {α β : Type*} {c : ℕ} [NeZero c] (A : Finset α) (P : Finset β)
    (a : α → ZMod c) (p : β → ZMod c) (x : α → ℂ) (y : β → ℂ) (r : ZMod c) :
    B33UnbalancedCharacters.convolution (A.image a) (P.image p) (push A a x) (push P p y) r =
      ∑ i ∈ A,∑ j ∈ P,if a i*p j=r then x i*y j else 0 := by
  have ha (i : α) (hi : i ∈ A) : a i ∈ A.image a := mem_image_of_mem _ hi
  have hp (j : β) (hj : j ∈ P) : p j ∈ P.image p := mem_image_of_mem _ hj
  unfold B33UnbalancedCharacters.convolution
  rw [← sum_fiberwise_of_maps_to ha (fun i => ∑ j ∈ P,if a i*p j=r then x i*y j else 0)]
  apply sum_congr rfl
  intro v hv
  conv_rhs => rw [sum_comm]
  rw [← sum_fiberwise_of_maps_to hp
    (fun j => ∑ i ∈ A.filter (fun i => a i=v), if a i*p j=r then x i*y j else 0)]
  apply sum_congr rfl
  intro w hw
  by_cases h : v*w=r
  · rw [if_pos h]
    unfold push
    rw [sum_mul_sum,sum_comm]
    apply sum_congr rfl
    intro j hj
    exact sum_congr (by ext i; simp only [mem_filter]) (fun i hi => by
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_pos h])
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro i hi
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_neg h]

theorem energy_bound {c : ℕ} [NeZero c] {l h : ℕ} (A P : Finset ℕ) (hA : A ⊆ Ioc l h)
    (x y : ℕ → ℂ) (r : ZMod c) (hr : IsUnit r) (ha : ∀ a ∈ A,IsUnit (a:ZMod c))
    (E : ℝ) (hE : 0 ≤ E)
    (hP : ∀ χ : DirichletCharacter ℂ c, χ ≠ 1 → ‖∑ p ∈ P,y p*χ (p:ZMod c)‖ ≤ E) :
    ‖(∑ a ∈ A,∑ p ∈ P,if (a:ZMod c)*(p:ZMod c)=r then x a*y p else 0) -
      (∑ a ∈ A,x a)*(∑ p ∈ P,y p*(1:DirichletCharacter ℂ c) (p:ZMod c))/(c.totient:ℂ)‖ ≤
      E*Real.sqrt (((1+(h-l)/c:ℕ):ℝ)*(∑ a ∈ A,‖x a‖^2)) := by
  let f := fun a : ℕ => (a:ZMod c)
  have hA' (b) (hb : b ∈ A.image f) : IsUnit b := by
    obtain ⟨a,haa,rfl⟩ := mem_image.mp hb
    exact ha a haa
  have hP' (χ : DirichletCharacter ℂ c) (hχ : χ ≠ 1) : ‖wave (P.image f) (push P f y) χ‖ ≤ E := by
    rw [wave_push]
    exact hP χ hχ
  have H := nonprincipal_bound (A.image f) (P.image f) (push A f x) (push P f y) r hr hA' E hE hP'
  rw [convolution_push,wave_push,wave_push] at H
  have h1 : (∑ a ∈ A,x a*(1:DirichletCharacter ℂ c) (f a)) = ∑ a ∈ A,x a := by
    apply sum_congr rfl
    intro a haa
    simp [MulChar.one_apply,f,ha a haa]
  rw [h1] at H
  apply H.trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (energy_push A f x (1+(h-l)/c) (fun b hb => by simpa only [f] using interval_fibers A hA b))) hE

end
end B33UnbalancedRectangle

end

section

namespace B33WeightedMain
open Finset Filter Real ArithmeticFunction B33Kernel B33RHKernelMain
open scoped Topology
noncomputable section

theorem prime_mass_bound {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ) (hS : S ⊆ Icc 1 n) :
    ∑ p ∈ S,vonMangoldt p/(p:ℝ) ≤ (L n)^2 := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsum : ∑ p ∈ S,vonMangoldt p/(p:ℝ) ≤
      Real.log n*(∑ p ∈ S,1/(p:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp1 := (mem_Icc.mp (hS hp)).1
    have hpn := (mem_Icc.mp (hS hp)).2
    have hlogp : Real.log p ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hp1 : (0:ℝ)<p) (by exact_mod_cast hpn)
    have hlog : vonMangoldt p ≤ Real.log n := vonMangoldt_le_log.trans hlogp
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hlog (Nat.cast_nonneg p)
  have hh : ∑ p ∈ S,1/(p:ℝ) ≤ L n := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity))
    have hh := harmonic_le_one_add_log n
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div,L] using hh
  have hm := mul_le_mul_of_nonneg_left hh hl
  have hL : 0 ≤ L n := by unfold L; linarith
  have hLL : Real.log n*L n ≤ (L n)^2 := by unfold L; nlinarith
  exact hsum.trans (hm.trans hLL)

def weight (S T : Finset ℕ) (H : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ S,∑ q ∈ T,vonMangoldt p*vonMangoldt q*H p q

theorem weight_bounds {n : ℕ} (hn : 1 ≤ n) (S T : Finset ℕ)
    (hS : S ⊆ Icc 1 n) (hT : T ⊆ Icc 1 n) (H : ℕ → ℕ → ℝ)
    (hH : ∀ p ∈ S,∀ q ∈ T,0 ≤ H p q ∧ H p q ≤ (n:ℝ)/((p:ℝ)*q)) :
    0 ≤ weight S T H ∧ weight S T H ≤ (n:ℝ)*(L n)^4 := by
  have hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
  have hnonneg : 0 ≤ weight S T H := by
    apply sum_nonneg
    intro p hp
    apply sum_nonneg
    intro q hq
    exact mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (hH p hp q hq).1
  refine ⟨hnonneg,?_⟩
  have hsum : weight S T H ≤ (n:ℝ)*
      (∑ p ∈ S,vonMangoldt p/(p:ℝ))*(∑ q ∈ T,vonMangoldt q/(q:ℝ)) := by
    rw [mul_assoc,Finset.sum_mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have ht := mul_le_mul_of_nonneg_left (hH p hp q hq).2
      (mul_nonneg (vonMangoldt_nonneg (n:=p)) (vonMangoldt_nonneg (n:=q)))
    have hp0 : (p:ℝ) ≠ 0 := by
      have hp1 := (mem_Icc.mp (hS hp)).1
      exact_mod_cast (show p ≠ 0 by omega)
    have hq0 : (q:ℝ) ≠ 0 := by
      have hq1 := (mem_Icc.mp (hT hq)).1
      exact_mod_cast (show q ≠ 0 by omega)
    convert ht using 1 <;> field_simp <;> ring
  have hS0 : 0 ≤ ∑ p ∈ S,vonMangoldt p/(p:ℝ) := sum_nonneg (by intros; positivity)
  have hT0 : 0 ≤ ∑ q ∈ T,vonMangoldt q/(q:ℝ) := sum_nonneg (by intros; positivity)
  have hm := mul_le_mul (prime_mass_bound hn S hS) (prime_mass_bound hn T hT) hT0 (sq_nonneg (L n))
  have hm' := mul_le_mul_of_nonneg_left hm hn0
  calc
    _ ≤ (n:ℝ)*((∑ p ∈ S,vonMangoldt p/(p:ℝ))*(∑ q ∈ T,vonMangoldt q/(q:ℝ))) := by
      simpa only [mul_assoc] using hsum
    _ ≤ (n:ℝ)*((L n)^2*(L n)^2) := hm'
    _ = _ := by ring

theorem main_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ S T : Finset ℕ,S ⊆ Icc 1 n → T ⊆ Icc 1 n →
      ∀ H : ℕ → ℕ → ℝ,
        (∀ p ∈ S,∀ q ∈ T,0 ≤ H p q ∧ H p q ≤ (n:ℝ)/((p:ℝ)*q)) →
        |quadratic muWeight (U n) n*weight S T H| ≤ (n:ℝ)/(L n)^A := by
  filter_upwards [kernel_all_log_rates hRH (A+4),eventually_ge_atTop 1] with n hk hn
  intro S T hS hT H hH
  obtain ⟨hw0,hw⟩ := weight_bounds hn S T hS hT H hH
  have hL : 0 < L n := by
    have hh := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ)≤n)
    unfold L
    linarith
  rw [abs_mul,abs_of_nonneg hw0]
  calc
    _ ≤ (1/(L n)^(A+4))*((n:ℝ)*(L n)^4) :=
      mul_le_mul hk hw hw0 (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp

end
end B33WeightedMain

end

section

namespace B33PrimeRowKernel
open Finset ArithmeticFunction B33Kernel
noncomputable section

theorem coprime_below {U p d : ℕ} (hp : p.Prime) (hpU : U < p)
    (hd : 0 < d) (hdU : d ≤ U) : p.Coprime d := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have := Nat.le_of_dvd hd h
  omega

theorem gcd_large_primes {U p q d e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpU : U < p) (hqU : U < q)
    (hd : d ∈ Icc 1 U) (he : e ∈ Icc 1 U) :
    Nat.gcd (d*p) (e*q) = Nat.gcd d e := by
  have hpe := coprime_below hp hpU (mem_Icc.mp he).1 (mem_Icc.mp he).2
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq
  have hpeq : p.Coprime (e*q) := hpe.mul_right hpq'
  have hqd := coprime_below hq hqU (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  rw [Nat.gcd_mul_left_left_of_gcd_eq_one hpeq,
    Nat.gcd_mul_left_right_of_gcd_eq_one hqd.symm]

def rowKernel (U n p q : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U,∑ e ∈ Icc 1 U,
    if Nat.gcd (d*p) (e*q) ∣ n then
      ((moebius d:ℝ)*(moebius e:ℝ)*(Nat.gcd (d*p) (e*q):ℝ))/((d:ℝ)*e)
    else 0

theorem rowKernel_eq {U n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpU : U < p) (hqU : U < q) :
    rowKernel U n p q = quadratic muWeight U n := by
  rw [moebius_quadratic_expansion]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  rw [gcd_large_primes hp hq hpq hpU hqU hd he]

end
end B33PrimeRowKernel

end

section

namespace B33GeometricMain
open Finset Filter ArithmeticFunction B33Kernel B33RHKernelMain B33PrimeRowKernel B33WeightedMain
open scoped Topology
noncomputable section

def actualMain (n : ℕ) (S T : Finset ℕ) (H : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ S,∑ q ∈ T,if p ≠ q then
    vonMangoldt p*vonMangoldt q*H p q*rowKernel (U n) n p q else 0

theorem actualMain_eq (n : ℕ) (S T : Finset ℕ) (H : ℕ → ℕ → ℝ)
    (hS : ∀ p ∈ S,p.Prime ∧ U n < p)
    (hT : ∀ q ∈ T,q.Prime ∧ U n < q) :
    actualMain n S T H = quadratic muWeight (U n) n*
      weight S T (fun p q => if p ≠ q then H p q else 0) := by
  unfold actualMain weight
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  by_cases hpq : p ≠ q
  · dsimp only
    rw [if_pos hpq,if_pos hpq,rowKernel_eq (hS p hp).1 (hT q hq).1 hpq (hS p hp).2 (hT q hq).2]
    ring
  · simp [hpq]

theorem actualMain_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ S T : Finset ℕ,
      S ⊆ Icc 1 n → T ⊆ Icc 1 n →
      (∀ p ∈ S,p.Prime ∧ U n < p) → (∀ q ∈ T,q.Prime ∧ U n < q) →
      ∀ H : ℕ → ℕ → ℝ,
        (∀ p ∈ S,∀ q ∈ T,0 ≤ H p q ∧ H p q ≤ (n:ℝ)/((p:ℝ)*q)) →
        |actualMain n S T H| ≤ (n:ℝ)/(L n)^A := by
  filter_upwards [main_all_log_rates hRH A] with n hn
  intro S T hS hT hPS hPT H hH
  rw [actualMain_eq n S T H hPS hPT]
  apply hn S T hS hT
  intro p hp q hq
  by_cases hpq : p ≠ q
  · simpa only [if_pos hpq] using hH p hp q hq
  · simp only [if_neg hpq]
    exact ⟨le_rfl,by positivity⟩

end
end B33GeometricMain

end

section

namespace B33IntervalMain
open Finset Filter B33GeometricMain B33RHKernelMain
open scoped Topology
noncomputable section

def width (n lo hi p q : ℕ) : ℝ :=
  max 0 (min (hi:ℝ) (((n:ℝ)-(q:ℝ)*lo)/p)-
    max (lo:ℝ) (((n:ℝ)-(q:ℝ)*hi)/p))

def densityLength (n lo hi p q : ℕ) : ℝ := width n lo hi p q/q

theorem densityLength_bounds (n lo hi p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ densityLength n lo hi p q ∧
      densityLength n lo hi p q  ≤  (n:ℝ)/((p:ℝ)*q) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hlo : (0:ℝ) ≤ max (lo:ℝ) (((n:ℝ)-(q:ℝ)*hi)/p) :=
    (Nat.cast_nonneg lo).trans (le_max_left _ _)
  have hupper : min (hi:ℝ) (((n:ℝ)-(q:ℝ)*lo)/p) ≤ (n:ℝ)/p := by
    apply (min_le_right _ _).trans
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hp0.le
  have hw : width n lo hi p q ≤ (n:ℝ)/p := by
    unfold width
    exact max_le (by positivity) (by linarith)
  refine ⟨by unfold densityLength width; positivity,?_⟩
  unfold densityLength
  simpa only [div_div] using div_le_div_of_nonneg_right hw hq0.le

theorem intervalMain_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ lo hi : ℕ,∀ S T : Finset ℕ,
      S⊆Icc 1 n → T⊆Icc 1 n →
      (∀ p∈S,p.Prime ∧ U n < p) → (∀ q∈T,q.Prime ∧ U n < q) →
      |actualMain n S T (densityLength n lo hi)| ≤ (n:ℝ)/(L n)^A := by
  filter_upwards [actualMain_all_log_rates hRH A] with n hn
  intro lo hi S T hS hT hPS hPT
  apply hn S T hS hT hPS hPT
  intro p hp q hq
  exact densityLength_bounds n lo hi p q (hPS p hp).1.pos (hPT q hq).1.pos

end
end B33IntervalMain

end

section

namespace B33BoxRows
open Finset ArithmeticFunction B33BoxCount B33BoxDensity
open B33PrimeRowKernel B33IntervalMain B33GeometricMain
noncomputable section

def row (n lo hi U p q : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U, (moebius d:ℝ) * (moebius e:ℝ) *
    ((box n p q d e lo hi lo hi).card:ℝ)

theorem row_bound (n lo hi U p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    |row n lo hi U p q - densityLength n lo hi p q * rowKernel U n p q| ≤ (U:ℝ)^2 := by
  have hwidth : span n p q lo hi lo hi = width n lo hi p q := by
    unfold span width
    push_cast
    apply max_comm
  unfold row rowKernel
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U, (1:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [mul_sum, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro e he
      have hh := box_density_sharp n p q d e lo hi lo hi hp hq
        (mem_Icc.mp hd).1 (mem_Icc.mp he).1
      have hmu : |(moebius d:ℝ)*(moebius e:ℝ)| ≤ 1 := by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul (B33Kernel.moebius_abs_le d)
          (B33Kernel.moebius_abs_le e) (abs_nonneg _) zero_le_one
      have hw := mul_le_mul hmu hh (abs_nonneg _) zero_le_one
      rw [← abs_mul,one_mul] at hw
      have hg : (d*p).gcd (e*q) = (p*d).gcd (q*e) := by rw [Nat.mul_comm d p,Nat.mul_comm e q]
      rw [hg]
      rw [hwidth] at hw
      unfold densityLength
      convert hw using 2
      split <;> ring
    _ = _ := by simp [Nat.card_Icc, sq]

def total (n lo hi U : ℕ) (S T : Finset ℕ) : ℝ :=
  ∑ p ∈ S, ∑ q ∈ T, if p ≠ q then
    vonMangoldt p * vonMangoldt q * row n lo hi U p q else 0

theorem mass_bound (P : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 P) :
    ∑ p ∈ S, vonMangoldt p ≤ (Real.log 4+4)*P := by
  apply (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => vonMangoldt_nonneg)).trans
  have hh := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg P : 0 ≤ (P:ℝ))
  simpa [Chebyshev.psi, ← Icc_add_one_left_eq_Ioc] using hh

theorem total_error (n lo hi P Q : ℕ) (S T : Finset ℕ)
    (hS : S ⊆ Icc 1 P) (hT : T ⊆ Icc 1 Q) :
    |total n lo hi (B33RHKernelMain.U n) S T -
      actualMain n S T (densityLength n lo hi)| ≤
      (Real.log 4 + 4)^2 * (B33RHKernelMain.U n:ℝ)^2 * P * Q := by
  let U := B33RHKernelMain.U n
  change |total n lo hi U S T - _| ≤ _ * (U:ℝ)^2 * P * Q
  unfold total actualMain
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ T, vonMangoldt p * vonMangoldt q * (U:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro q hq
      change |(if p ≠ q then vonMangoldt p * vonMangoldt q * row n lo hi U p q else 0) -
        (if p ≠ q then vonMangoldt p * vonMangoldt q * densityLength n lo hi p q *
          rowKernel U n p q else 0)| ≤ vonMangoldt p * vonMangoldt q * (U:ℝ)^2
      have hw := mul_nonneg (vonMangoldt_nonneg (n:=p)) (vonMangoldt_nonneg (n:=q))
      by_cases hpq : p ≠ q
      · simp only [if_pos hpq]
        have hh := mul_le_mul_of_nonneg_left (row_bound n lo hi U p q
          (mem_Icc.mp (hS hp)).1 (mem_Icc.mp (hT hq)).1) hw
        rw [mul_assoc (vonMangoldt p * vonMangoldt q) (densityLength n lo hi p q),
          ← mul_sub,abs_mul,abs_of_nonneg hw]
        exact hh
      · simp only [if_neg hpq,sub_zero,abs_zero]
        exact mul_nonneg hw (sq_nonneg _)
    _ = (∑ p ∈ S, vonMangoldt p) * (∑ q ∈ T, vonMangoldt q) * (U:ℝ)^2 := by
      rw [sum_mul_sum, sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [sum_mul]
    _ ≤ ((Real.log 4+4)*P)*((Real.log 4+4)*Q)*(U:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (mass_bound P S hS) (mass_bound Q T hT)
        (sum_nonneg fun _ _ => vonMangoldt_nonneg)
        ((sum_nonneg fun _ _ => vonMangoldt_nonneg).trans (mass_bound P S hS))
    _ = _ := by ring

end
end B33BoxRows

end

section

namespace B33BoxSymmetry
open Finset B33BoxCount B33BoxDensity
noncomputable section

theorem count_swap (n p q d e : ℕ) (l₁ h₁ l₂ h₂ : ℤ) :
    (box n p q d e l₁ h₁ l₂ h₂).card = (box n q p e d l₂ h₂ l₁ h₁).card := by
  classical
  have swap_mem (v w i j : ℕ) (a b c f : ℤ) (x : ℤ × ℤ)
      (hx : x ∈ box n v w i j a b c f) : x.swap ∈ box n w v j i c f a b := by
    obtain ⟨hbox,heq,hd,he⟩ := mem_filter.mp hx
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp hbox
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx₂,hx₁⟩,by simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using heq,he,hd⟩
  apply card_bij (fun x _ => x.swap)
  · exact fun x hx => swap_mem _ _ _ _ _ _ _ _ x hx
  · intro x hx y hy h
    simpa using congrArg Prod.swap h
  · exact fun y hy => ⟨y.swap,swap_mem _ _ _ _ _ _ _ _ y hy,Prod.swap_swap _⟩

def lengthMass (n p q : ℕ) (l₁ h₁ l₂ h₂ : ℤ) : ℝ :=
  max (min (p*(h₁:ℝ)) (n-q*(l₂:ℝ)) - max (p*(l₁:ℝ)) (n-q*(h₂:ℝ))) 0

theorem span_to_mass (n p q : ℕ) (l₁ h₁ l₂ h₂ : ℤ) (hp : 0 < p) :
    span n p q l₁ h₁ l₂ h₂ = lengthMass n p q l₁ h₁ l₂ h₂ / p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  unfold span lengthMass
  simp only [← max_div_div_right hp'.le, sub_div, ← min_div_div_right hp'.le,
    zero_div, mul_div_cancel_left₀ _ hp'.ne']

theorem lengthMass_swap (n p q : ℕ) (l₁ h₁ l₂ h₂ : ℤ) :
    lengthMass n p q l₁ h₁ l₂ h₂ = lengthMass n q p l₂ h₂ l₁ h₁ := by
  unfold lengthMass
  congr 1
  simp only [min_def,max_def]
  split_ifs <;> linarith

def density (n p q d e : ℕ) (l₁ h₁ l₂ h₂ : ℤ) : ℝ :=
  if (p*d).gcd (q*e) ∣ n then
    lengthMass n p q l₁ h₁ l₂ h₂ * ((p*d).gcd (q*e):ℕ) / ((p:ℝ)*d*q*e)
  else 0

def discrepancy (n p q d e : ℕ) (l₁ h₁ l₂ h₂ : ℤ) : ℝ :=
  ((box n p q d e l₁ h₁ l₂ h₂).card : ℝ) - density n p q d e l₁ h₁ l₂ h₂

theorem discrepancy_swap (n p q d e : ℕ) (l₁ h₁ l₂ h₂ : ℤ) :
    discrepancy n p q d e l₁ h₁ l₂ h₂ = discrepancy n q p e d l₂ h₂ l₁ h₁ := by
  unfold discrepancy density
  rw [count_swap n p q d e,lengthMass_swap n p q,Nat.gcd_comm (p*d) (q*e),
    show (p:ℝ)*d*q*e=q*e*p*d by ring]

theorem sparse_count (n p q d e : ℕ) (l₁ h₁ l₂ h₂ : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (he : 0 < e)
    (h : density n p q d e l₁ h₁ l₂ h₂ < 1) :
    (box n p q d e l₁ h₁ l₂ h₂).card ≤ 1 := by
  have hh := box_density_sharp n p q d e l₁ h₁ l₂ h₂ hp hq hd he
  rw [span_to_mass _ _ _ _ _ _ _ hp] at hh
  unfold density at h
  have hsame (v g : ℝ) : v / p * g / ((d:ℝ)*q*e) = v*g/((p:ℝ)*d*q*e) := by ring
  rw [hsame] at hh
  have hi := (abs_le.mp hh).2
  have hc : ((box n p q d e l₁ h₁ l₂ h₂).card:ℝ) < 2 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hc)

end
end B33BoxSymmetry

end

section

namespace B33SignedSquare
open Finset ArithmeticFunction B33BoxCount B33BoxDensity B33BoxSymmetry
noncomputable section
abbrev Pair := ℕ × ℕ

def grid (U : ℕ) := (Ioc 0 U).product (Ioc 0 U)
def distinctGrid (U : ℕ) := (grid U).filter fun i => i.1 ≠ i.2
def repeatedGrid (U : ℕ) := (grid U).filter fun i => i.1 = i.2

def neighbors (U : ℕ) (i : Pair) : Finset Pair :=
  (({i.1} : Finset ℕ).product (Ioc 0 U) ∪ ({i.2} : Finset ℕ).product (Ioc 0 U)) ∪
  ((Ioc 0 U).product {i.1} ∪ (Ioc 0 U).product {i.2})

theorem repeated_card (U : ℕ) : (repeatedGrid U).card ≤ U := by
  have h : repeatedGrid U ⊆ (Ioc 0 U).image fun k => (k,k) := by
    intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨i.1,(mem_product.mp hm).1,Prod.ext rfl he⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

theorem neighbors_card (U : ℕ) (i : Pair) : (neighbors U i).card ≤ 4*U := by
  unfold neighbors
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans
  simp
  omega

def off (U : ℕ) (x : Pair → ℝ) :=
  ∑ i ∈ distinctGrid U, ∑ j ∈ distinctGrid U \ neighbors U i, x i * x j

theorem square_split (U : ℕ) (x : Pair → ℝ) (hx : ∀ i ∈ grid U, |x i| ≤ 1) :
    |(∑ i ∈ grid U, x i)^2 - off U x| ≤
      6*(U:ℝ)*(∑ i ∈ grid U, |x i|) := by
  classical
  let H := ∑ i ∈ grid U, |x i|
  let B := ∑ i ∈ grid U, x i
  let C := ∑ i ∈ distinctGrid U, x i
  have hsub : distinctGrid U ⊆ grid U := filter_subset _ _
  have hmass : ∑ i ∈ distinctGrid U, |x i| ≤ H :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hB : |B| ≤ H := abs_sum_le_sum_abs _ _
  have hC : |C| ≤ H := (abs_sum_le_sum_abs _ _).trans hmass
  have hdiff : |B-C| ≤ U := by
    have hid : B-C = ∑ i ∈ repeatedGrid U, x i := by
      have hh := sum_filter_add_sum_filter_not (grid U) (fun i => i.1 = i.2) x
      change (∑ i ∈ repeatedGrid U,x i) + C = B at hh
      linarith
    rw [hid]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ repeatedGrid U,(1:ℝ) :=
        sum_le_sum (fun i hi => hx i (mem_filter.mp hi).1)
      _ ≤ _ := by simpa using (show ((repeatedGrid U).card:ℝ) ≤ U by exact_mod_cast repeated_card U)
  have hdiag : |B^2-C^2| ≤ (U:ℝ)*(2*H) := by
    rw [sq_sub_sq,abs_mul]
    have hh : |B+C| ≤ 2*H := (abs_add_le _ _).trans (by linarith)
    first
    | exact mul_le_mul hdiff hh (abs_nonneg _) (Nat.cast_nonneg U)
    | rw [mul_comm, add_comm B C]; exact mul_le_mul hdiff hh (abs_nonneg _) (Nat.cast_nonneg U)
    | rw [mul_comm]; exact mul_le_mul hdiff hh (abs_nonneg _) (Nat.cast_nonneg U)
  have hnear : |C^2-off U x| ≤ (∑ i ∈ distinctGrid U, |x i|)*(4*U) := by
    dsimp [C,off]
    rw [sq, sum_mul_sum, ← sum_sub_distrib, sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    let A := distinctGrid U
    let J := A ∩ neighbors U i
    have hJ : J ⊆ A := inter_subset_left
    have hid : A \ J = A \ neighbors U i := by ext j; simp [J]
    have hh := sum_sdiff hJ (f := fun j => x i*x j)
    rw [hid] at hh
    change |(∑ j ∈ A,x i*x j)-(∑ j ∈ A \ neighbors U i,x i*x j)| ≤ _
    rw [show (∑ j ∈ A,x i*x j)-(∑ j ∈ A \ neighbors U i,x i*x j) =
      ∑ j ∈ J,x i*x j by linarith, ← mul_sum,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ J, (1:ℝ) := sum_le_sum fun j hj => hx j (hsub (hJ hj))
      _ ≤ _ := by
        have hcard := (card_le_card (inter_subset_right : J ⊆ neighbors U i)).trans (neighbors_card U i)
        simpa using (show (J.card:ℝ) ≤ 4*U by exact_mod_cast hcard)
  change |B^2-off U x| ≤ 6*(U:ℝ)*H
  have hh := (abs_sub_le (B^2) (C^2) (off U x)).trans (add_le_add hdiag hnear)
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg U)])

def term (n lo hi : ℕ) (pq i : Pair) : ℝ :=
  (moebius i.1:ℝ)*(moebius i.2:ℝ)* discrepancy n pq.1 pq.2 i.1 i.2 lo hi lo hi

theorem term_le_one (n lo hi U : ℕ) (pq i : Pair) (hp : 0 < pq.1) (hq : 0 < pq.2)
    (hi' : i ∈ grid U) : |term n lo hi pq i| ≤ 1 := by
  obtain ⟨hd,he⟩ := mem_product.mp hi'
  have hh := box_density_sharp n pq.1 pq.2 i.1 i.2 lo hi lo hi hp hq
    (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1
  rw [span_to_mass _ _ _ _ _ _ _ hp] at hh
  have heq (v g : ℝ) : v / pq.1 * g / ((i.1:ℝ)*pq.2*i.2) =
      v*g/((pq.1:ℝ)*i.1*pq.2*i.2) := by ring
  rw [heq] at hh
  change |discrepancy n pq.1 pq.2 i.1 i.2 lo hi lo hi| ≤ 1 at hh
  unfold term
  rw [abs_mul,abs_mul]
  have hm := mul_le_mul (B33Kernel.moebius_abs_le i.1) (B33Kernel.moebius_abs_le i.2)
    (abs_nonneg _) zero_le_one
  simpa using mul_le_mul hm hh (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1*1)

def primeWeight (pq : Pair) := vonMangoldt pq.1 * vonMangoldt pq.2

theorem signed_square (n lo hi U : ℕ) (S : Finset Pair)
    (hS : ∀ j ∈ S, 0 < j.1 ∧ 0 < j.2) :
    let X := term n lo hi
    (∑ j ∈ S, primeWeight j * (∑ i ∈ grid U, X j i))^2 ≤
      (∑ j ∈ S,primeWeight j) *
      ((∑ j ∈ S,primeWeight j * off U (X j)) +
        6*(U:ℝ)*(∑ j ∈ S,primeWeight j * (∑ i ∈ grid U, |X j i|))) := by
  dsimp only
  let B := fun j => ∑ i ∈ grid U, term n lo hi j i
  have hw (j) : 0 ≤ primeWeight j := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul S (f := primeWeight)
    (g := fun j => primeWeight j * (B j)^2) (fun j _ => hw j)
    (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (fun j _ => by dsimp [B]; exact le_of_eq (by ring))).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun j _ => hw j))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hh := square_split U (term n lo hi j)
    (fun i hi' => term_le_one n lo hi U j i (hS j hj).1 (hS j hj).2 hi')
  have hu := (abs_le.mp hh).2
  have hm := mul_le_mul_of_nonneg_left hu (hw j)
  dsimp [B]
  linarith only [hm]

end
end B33SignedSquare

end

section

namespace B33RowMass
open Finset ArithmeticFunction B33BoxCount B33BoxDensity B33BoxSymmetry B33SignedSquare
open scoped Classical
noncomputable section

def harmonicSum (U : ℕ) : ℝ := ∑ k ∈ Ioc 0 U, (1:ℝ)/k

private def parts (i : Pair) : ℕ × (ℕ × ℕ) :=
  let g := i.1.gcd i.2
  (g,(i.1/g,i.2/g))

theorem gcd_mass (U : ℕ) :
    (∑ i ∈ grid U, (i.1.gcd i.2:ℝ) / ((i.1:ℝ)*i.2)) ≤ (harmonicSum U)^3 := by
  let V := (Ioc 0 U).product (grid U)
  let f := fun j : ℕ × (ℕ × ℕ) => ((1:ℝ)/j.1)*((1:ℝ)/j.2.1)*((1:ℝ)/j.2.2)
  have hsub : (grid U).image parts ⊆ V := by
    intro j hj
    obtain ⟨⟨d,e⟩,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hd,he⟩ := mem_product.mp hi
    obtain ⟨hd₀,hdU⟩ := mem_Ioc.mp hd
    obtain ⟨he₀,heU⟩ := mem_Ioc.mp he
    have hg := Nat.gcd_pos_of_pos_left e hd₀
    have hgd := Nat.le_of_dvd hd₀ (Nat.gcd_dvd_left d e)
    have hge := Nat.le_of_dvd he₀ (Nat.gcd_dvd_right d e)
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hg,hgd.trans hdU⟩,mem_product.mpr
      ⟨mem_Ioc.mpr ⟨Nat.div_pos hgd hg,(Nat.div_le_self _ _).trans hdU⟩,
        mem_Ioc.mpr ⟨Nat.div_pos hge hg,(Nat.div_le_self _ _).trans heU⟩⟩⟩
  have hinj : Function.Injective parts := by
    let recover := fun j : ℕ × (ℕ × ℕ) => (j.1*j.2.1,j.1*j.2.2)
    have h (i : Pair) : recover (parts i)=i := by
      dsimp [recover,parts]
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact Function.LeftInverse.injective h
  calc
    _ = ∑ i ∈ grid U, f (parts i) := by
      apply sum_congr rfl
      rintro ⟨d,e⟩ hi
      obtain ⟨hd,he⟩ := mem_product.mp hi
      have hgr : (0:ℝ) < (d.gcd e:ℕ) := by exact_mod_cast Nat.gcd_pos_of_pos_left e (mem_Ioc.mp hd).1
      dsimp [f,parts]
      rw [Nat.cast_div (Nat.gcd_dvd_left _ _) hgr.ne',Nat.cast_div (Nat.gcd_dvd_right _ _) hgr.ne']
      field_simp
    _ = ∑ j ∈ (grid U).image parts, f j := (sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ j ∈ V, f j := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [f]; positivity)
    _ = _ := by
      rw [show (∑ j ∈ V, f j) = ∑ a ∈ Ioc 0 U, ∑ bc ∈ grid U, f (a,bc) from
        Finset.sum_product _ _ f]
      simp_rw [show ∀ a, (∑ bc ∈ grid U, f (a,bc)) =
        ∑ b ∈ Ioc 0 U, ∑ c ∈ Ioc 0 U, f (a,(b,c)) from
        fun a => Finset.sum_product _ _ (fun bc => f (a,bc))]
      dsimp [f]
      simp only [← mul_sum, ← sum_mul, mul_assoc, harmonicSum]
      ring

private def valid (i : Pair) (ab : ℤ × ℤ) : Prop := (i.1:ℤ) ∣ ab.1 ∧ (i.2:ℤ) ∣ ab.2

private theorem refine_box (n p q lo hi : ℕ) (i : Pair) :
    box n p q i.1 i.2 lo hi lo hi =
      (box n p q 1 1 lo hi lo hi).filter (valid i) := by
  classical
  ext ab
  simp [B33BoxCount.box,valid,and_assoc]

theorem count_mass (n p q lo hi U T : ℕ)
    (hT : ∀ k : ℕ, 0 < k → k ≤ hi → k.divisors.card ≤ T) :
    ∑ i ∈ grid U, (box n p q i.1 i.2 lo hi lo hi).card ≤
      (box n p q 1 1 lo hi lo hi).card*T^2 := by
  classical
  let S := box n p q 1 1 lo hi lo hi
  calc
    _ = ∑ ab ∈ S, ((grid U).filter (fun i => valid i ab)).card := by
      simp_rw [refine_box n p q lo hi, card_filter]
      rw [sum_comm]
    _ ≤ ∑ ab ∈ S,T^2 := by
      apply sum_le_sum
      intro ab hab
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hab).1
      obtain ⟨ha₀,ha₁⟩ := mem_Ioc.mp ha
      obtain ⟨hb₀,hb₁⟩ := mem_Ioc.mp hb
      have ha' : 0 < ab.1 := lt_of_le_of_lt (Int.natCast_nonneg lo) ha₀
      have hb' : 0 < ab.2 := lt_of_le_of_lt (Int.natCast_nonneg lo) hb₀
      let a := ab.1.toNat
      let b := ab.2.toNat
      have haZ : (a:ℤ) = ab.1 := Int.toNat_of_nonneg ha'.le
      have hbZ : (b:ℤ) = ab.2 := Int.toNat_of_nonneg hb'.le
      rw [← haZ] at ha' ha₁
      rw [← hbZ] at hb' hb₁
      have haN : 0 < a := by exact_mod_cast ha'
      have hbN : 0 < b := by exact_mod_cast hb'
      have sub : (grid U).filter (fun i => valid i ab) ⊆ a.divisors.product b.divisors := by
        intro i hi'
        obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi').2
        rw [← haZ] at h₁
        rw [← hbZ] at h₂
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨by exact_mod_cast h₁,haN.ne'⟩,
          Nat.mem_divisors.mpr ⟨by exact_mod_cast h₂,hbN.ne'⟩⟩
      apply (card_le_card sub).trans
      exact (Finset.card_product a.divisors b.divisors).le.trans (by
        rw [sq]
        exact Nat.mul_le_mul (hT a haN (by exact_mod_cast ha₁)) (hT b hbN (by exact_mod_cast hb₁)))
    _ = _ := by simp [S]

private theorem density_row (n p q lo hi U : ℕ) (i : Pair) (hi' : i ∈ grid U)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpU : U < p) (hqU : U < q) :
    0 ≤ density n p q i.1 i.2 lo hi lo hi ∧
      density n p q i.1 i.2 lo hi lo hi ≤
        (n:ℝ)/(p*q)*((i.1.gcd i.2:ℝ)/((i.1:ℝ)*i.2)) := by
  obtain ⟨hd,he⟩ := mem_product.mp hi'
  have hg := B33PrimeRowKernel.gcd_large_primes hp hq hpq hpU hqU
    (mem_Icc.mpr (mem_Ioc.mp hd)) (mem_Icc.mpr (mem_Ioc.mp he))
  rw [Nat.mul_comm i.1 p,Nat.mul_comm i.2 q] at hg
  have hs : span n p q lo hi lo hi = B33IntervalMain.width n lo hi p q := by
    unfold span B33IntervalMain.width
    push_cast
    apply max_comm
  rw [span_to_mass _ _ _ _ _ _ _ hp.pos] at hs
  have hden : B33IntervalMain.densityLength n lo hi p q =
      lengthMass n p q lo hi lo hi / p / q := by
    unfold B33IntervalMain.densityLength
    rw [hs]
  have hh := B33IntervalMain.densityLength_bounds n lo hi p q hp.pos hq.pos
  unfold density
  rw [hg]
  split_ifs
  · have hr : lengthMass n p q lo hi lo hi * (i.1.gcd i.2:ℝ) /
          ((p:ℝ)*i.1*q*i.2) = B33IntervalMain.densityLength n lo hi p q *
            ((i.1.gcd i.2:ℝ)/((i.1:ℝ)*i.2)) := by rw [hden]; ring
    rw [hr]
    exact ⟨mul_nonneg hh.1 (by positivity),mul_le_mul_of_nonneg_right hh.2 (by positivity)⟩
  · exact ⟨le_rfl,by positivity⟩

theorem mass_bound (n p q lo hi U T : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpU : U < p) (hqU : U < q) (hT : ∀ k : ℕ, 0 < k → k ≤ hi → k.divisors.card ≤ T) :
    ∑ i ∈ grid U, |term n lo hi (p,q) i| ≤
      (1+(n:ℝ)/(p*q))*(T:ℝ)^2 + (n:ℝ)/(p*q)*(harmonicSum U)^3 := by
  let base := box n p q 1 1 lo hi lo hi
  have hc : (base.card:ℝ) ≤ 1+(n:ℝ)/(p*q) := by
    have hh := box_density_sharp n p q 1 1 lo hi lo hi hp.pos hq.pos Nat.zero_lt_one Nat.zero_lt_one
    have hg := (Nat.coprime_primes hp hq).mpr hpq
    have hs : span n p q lo hi lo hi = B33IntervalMain.width n lo hi p q := by
      unfold span B33IntervalMain.width
      push_cast
      apply max_comm
    simp only [mul_one, hg.gcd_eq_one, one_dvd, if_true, Nat.cast_one,one_mul,hs] at hh
    have hw := (B33IntervalMain.densityLength_bounds n lo hi p q hp.pos hq.pos).2
    unfold B33IntervalMain.densityLength at hw
    dsimp [base]
    linarith [(abs_le.mp hh).2]
  calc
    _ ≤ ∑ i ∈ grid U, (((box n p q i.1 i.2 lo hi lo hi).card:ℝ) +
        (n:ℝ)/(p*q)*((i.1.gcd i.2:ℝ)/((i.1:ℝ)*i.2))) := by
      apply sum_le_sum
      intro i hi'
      obtain ⟨hden,hle⟩ := density_row n p q lo hi U i hi' hp hq hpq hpU hqU
      have hμ : |(moebius i.1:ℝ)*(moebius i.2:ℝ)| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (B33Kernel.moebius_abs_le i.1) (B33Kernel.moebius_abs_le i.2)
          (abs_nonneg _) zero_le_one
      unfold term
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans
      rw [one_mul]
      unfold discrepancy
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ ((box n p q i.1 i.2 lo hi lo hi).card:ℝ)),
        abs_of_nonneg hden]
      linarith only [hle]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      apply add_le_add _ (mul_le_mul_of_nonneg_left (gcd_mass U) (by positivity))
      have hh := count_mass n p q lo hi U T hT
      have hh' : (∑ i ∈ grid U, ((box n p q i.1 i.2 lo hi lo hi).card:ℝ)) ≤
          (base.card:ℝ)*(T:ℝ)^2 := by exact_mod_cast hh
      exact hh'.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end
end B33RowMass

end
