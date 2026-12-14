import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part026
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part024
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part025
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part004

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part028.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzRosserMainRecurrence
open HinzRosserPruning HinzRosserFirstBreach
variable {M : Type*} [Monoid M]

noncomputable def exactMass (w : M→ℝ) (L : List M) : ℝ :=
  (L.map (fun p=>1-w p)).prod

noncomputable def prunedMass (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) : List M→ℝ
  | [] => 1
  | p::rest => prunedMass w stop even d rest -
    if even || !(stop (d*p) p) then w p*prunedMass w stop (!even) (d*p) rest else 0

noncomputable def signedMass (w : M→ℝ) (P : List M) : ℝ :=
  (-1)^P.length*(P.map w).prod

noncomputable def breachMass (w : M→ℝ) (P : List M × List M) : ℝ :=
  signedMass w P.1 * exactMass w P.2

private theorem signedMass_cons (w : M→ℝ) (p : M) (L : List M) :
    signedMass w (p::L) = -(w p)*signedMass w L := by
  simp [signedMass,pow_succ]
  ring

private theorem sum_mul_left {α : Type*} (a : ℝ) (f : α→ℝ) (L : List α) :
    (L.map (fun x => a*f x)).sum = a*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,mul_add]

theorem prunedMass_paths (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M) :
    prunedMass w stop even d L = ((retainedPaths stop even d L).map (signedMass w)).sum := by
  induction L generalizing even d with
  | nil => simp [prunedMass,retainedPaths,signedMass]
  | cons p L ih =>
    simp only [prunedMass,retainedPaths,List.map_append,List.sum_append]
    cases h : even || !(stop (d*p) p)
    · simp [h,ih]
    · simp only [h,if_pos rfl,if_true,List.map_map,Function.comp_def,signedMass_cons,←neg_mul,sum_mul_left,←ih]
      ring

theorem mass_first_breach_identity (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M) :
    exactMass w L-prunedMass w stop even d L =
      ((firstBreaches stop even d L).map (breachMass w)).sum := by
  induction L generalizing even d with
  | nil => simp [exactMass,prunedMass,firstBreaches]
  | cons p L ih =>
    simp only [prunedMass,firstBreaches,List.map_append,List.sum_append]
    have he : exactMass w (p::L)=(1-w p)*exactMass w L := by simp [exactMass]
    rw [he]
    cases h : even || !(stop (d*p) p)
    · simp [h,←ih,breachMass,signedMass] <;> ring
    · simp only [h,if_pos rfl,if_true,List.map_map,Function.comp_def,←ih,breachMass,signedMass_cons]
      have hmaps :
          ((firstBreaches stop (!even) (d*p) L).map
            (fun s => -(w p) * signedMass w s.1 * exactMass w s.2)).sum =
            -(w p)*(exactMass w L-prunedMass w stop (!even) (d*p) L) := by
        simp_rw [mul_assoc]
        rw [sum_mul_left,ih (!even) (d*p)]
        rfl
      rw [hmaps]
      ring

end Zsqrt3Chen.HinzRosserMainRecurrence

end

section
namespace Zsqrt3Chen.HinzSieveTailMass
open HinzSieveDimensionOne HinzRosserMainRecurrence
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


noncomputable def primeTailMass {α : Type*} (w : α→ℝ) : List α→ℝ
  | [] => 0
  | p::L => w p*exactMass w L + primeTailMass w L

theorem primeTailMass_telescope {α : Type*} (w : α→ℝ) (L : List α) :
    primeTailMass w L = 1-exactMass w L := by
  induction L with
  | nil => simp [primeTailMass,exactMass]
  | cons p L ih =>
    simp only [primeTailMass,ih,exactMass,List.map_cons,List.prod_cons]
    ring


noncomputable def primeWindowMass {α : Type*} (w : α→ℝ) (B : List α) : List α→ℝ
  | [] => 0
  | p::A => w p*exactMass w (A++B) + primeWindowMass w B A

theorem exactMass_append {α : Type*} (w : α→ℝ) (A B : List α) :
    exactMass w (A++B)=exactMass w A*exactMass w B := by
  simp [exactMass,List.prod_append]

theorem primeWindowMass_telescope {α : Type*} (w : α→ℝ) (A B : List α) :
    primeWindowMass w B A=exactMass w B-exactMass w (A++B) := by
  induction A with
  | nil => simp [primeWindowMass]
  | cons p A ih =>
    simp only [primeWindowMass,ih,List.cons_append,exactMass,List.map_cons,List.prod_cons]
    ring

noncomputable def directDensity (p : Id) : ℝ := (GoldenDirectSieve.sieveN p-1)⁻¹

theorem directDensity_sub_pos {p : Id} (hp : Prime p) : 0<1-directDensity p := by
  have hh := GoldenDirectSieve.sieveN_ge p
  unfold directDensity
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))

theorem positive_exactMass (L : List Id) (hP : ∀ p∈L,Prime p) :
    0< exactMass directDensity L := by
  unfold exactMass
  apply List.prod_pos
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  exact directDensity_sub_pos (hP p hp)

theorem reciprocal_mass_of_list (L : List Id) (hL : L.Nodup) :
    (exactMass directDensity L)⁻¹=∏ p∈L.toFinset,localRatio p := by
  rw [List.prod_toFinset _ hL]
  induction L with
  | nil => simp [exactMass]
  | cons p L ih =>
    change (exactMass directDensity (p::L))⁻¹ = (localRatio p)*((L.map localRatio).prod)
    rw [←ih (List.nodup_cons.mp hL).2]
    simp [exactMass,localRatio,directDensity,mul_inv_rev,mul_comm]


theorem primeWindow_normalized_upper {r s y x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hy : 2< y) (hyx : y≤ x) (A B : List Id) (hA : A.Nodup)
    (hP : ∀ p∈A++B,Prime p)
    (hR : ∀ p∈A,y≤ normI p ∧ normI p≤ x) :
    primeWindowMass directDensity B A / exactMass directDensity (A++B) ≤
      (Real.log x/Real.log y)*(1+sieveDensityConstant r s/Real.log y)-1 := by
  have hposB := positive_exactMass B (fun p hp=> hP p (List.mem_append.mpr (Or.inr hp)))
  have hposA := positive_exactMass A (fun p hp=> hP p (List.mem_append.mpr (Or.inl hp)))
  have hpos := positive_exactMass (A++B) hP
  have he : primeWindowMass directDensity B A / exactMass directDensity (A++B) =
      (exactMass directDensity A)⁻¹-1 := by
    rw [primeWindowMass_telescope,exactMass_append]
    field_simp [hposA.ne',hposB.ne'] <;> ring
  rw [he,reciprocal_mass_of_list A hA]
  exact sub_le_sub_right (sieve_dimension_ratio_inclusive ht hn hr hy hyx A.toFinset
    (fun p hp=>⟨hP p (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hp))),
      hR p (List.mem_toFinset.mp hp)⟩)) 1

end Zsqrt3Chen.HinzSieveTailMass

end

section
namespace Zsqrt3Chen.HinzRosserBreachSupport
open HinzRosserPruning HinzRosserFirstBreach
variable {M : Type*} [Monoid M]

theorem breach_nonempty_of_mem {stop : M→M→Bool} {even : Bool} {d : M}
    {L P T : List M} (h : (P,T)∈firstBreaches stop even d L) : P≠[] := by
  induction L generalizing even d P T with
  | nil => simp [firstBreaches] at h
  | cons p L ih =>
    simp only [firstBreaches,List.mem_append] at h
    rcases h with hs | hb
    · exact ih hs
    split at hb
    · obtain ⟨Q,_,he⟩ := List.mem_map.mp hb
      have hh := congrArg Prod.fst he
      simp only at hh
      rw [←hh]
      simp
    · have he : (P,T)=([p],L) := by simpa using hb
      have hh := congrArg Prod.fst he
      simp only at hh
      rw [hh]
      simp

theorem breach_prefix_properties {stop : M→M→Bool} {even : Bool} {d : M}
    {L P T : List M} (h : (P,T)∈firstBreaches stop even d L) :
    P.Sublist L ∧ T.Sublist L ∧
      (if even then P.length % 2=0 else P.length % 2=1) := by
  induction L generalizing even d P T with
  | nil => simp [firstBreaches] at h
  | cons p L ih =>
    simp only [firstBreaches,List.mem_append] at h
    rcases h with hskip | hb
    · obtain ⟨hp,ht,hpar⟩ := ih hskip
      exact ⟨hp.cons _,ht.cons _,hpar⟩
    split at hb
    · obtain ⟨⟨Q,V⟩,hQV,he⟩ := List.mem_map.mp hb
      cases he
      obtain ⟨hqs,hvs,hpar⟩ := ih hQV
      refine ⟨hqs.cons_cons _,hvs.cons _,?_⟩
      cases even <;> simp at hpar ⊢ <;> omega
    · rename_i hb'
      have he : (P,T)=([p],L) := by simpa using hb
      cases he
      refine ⟨(List.nil_sublist _).cons_cons _,(List.Sublist.refl _).cons _,?_⟩
      cases he : even
      · simp
      · simp [he] at hb'

theorem norm_breach_last (size : M→*ℝ) (D : ℝ) {even : Bool} {d : M}
    {L P T : List M} (h : (P,T)∈firstBreaches (normStop size D) even d L) :
    ∃ p∈P,D< size (d*P.prod)*(size p)^2 := by
  induction L generalizing even d P T with
  | nil => simp [firstBreaches] at h
  | cons p L ih =>
    simp only [firstBreaches,List.mem_append] at h
    rcases h with hskip | hb
    · exact ih hskip
    split at hb
    · obtain ⟨⟨Q,V⟩,hQV,he⟩ := List.mem_map.mp hb
      cases he
      obtain ⟨q,hq,hle⟩ := ih hQV
      exact ⟨q,List.mem_cons_of_mem _ hq,by simpa only [List.prod_cons,←mul_assoc] using hle⟩
    · rename_i hb'
      have he : (P,T)=([p],L) := by simpa using hb
      cases he
      refine ⟨p,by simp,?_⟩
      cases he : even
      · simpa [he,normStop] using hb'
      · simp [he] at hb'

theorem lower_breach_length_ge_two (size : M→*ℝ) (D : ℝ) {L P T : List M}
    (h : (P,T)∈firstBreaches (normStop size D) true 1 L) : 2≤ P.length := by
  have hne := breach_nonempty_of_mem h
  have hpar := (breach_prefix_properties h).2.2
  have hp : 0< P.length := List.length_pos_iff.mpr hne
  simp only [ite_true] at hpar
  omega

private theorem prod_norm_le {size : M→*ℝ} (hs : ∀ d,0≤ size d)
    {Z : ℝ} (hZ : 0≤ Z) {P : List M} (hp : ∀ p∈P,size p≤ Z) :
    size P.prod≤ Z^P.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.prod_cons,map_mul,List.length_cons,pow_succ]
    rw [mul_comm (Z^P.length)]
    exact mul_le_mul (hp p (by simp)) (ih (fun q h=> hp q (by simp [h]))) (hs _) hZ


theorem lower_no_breach_of_level (size : M→*ℝ) (hs : ∀ d,0≤ size d) {D Z : ℝ}
    (hZ : 0≤ Z) {L P T : List M} (hL : ∀ d∈L,size d≤ Z)
    (hD : Z^(P.length+2)≤ D) :
    (P,T)∉firstBreaches (normStop size D) true 1 L := by
  intro hb
  obtain ⟨p,hp,hd⟩ := norm_breach_last size D hb
  have hsub := (breach_prefix_properties hb).1
  have hP : ∀ q∈P,size q≤ Z := fun q hq=> hL q (hsub.subset hq)
  have hprod := prod_norm_le hs hZ hP
  have hq : (size p)^2≤ Z^2 := by
    rw [pow_two,pow_two]
    exact mul_le_mul (hP p hp) (hP p hp) (hs p) hZ
  have hle := mul_le_mul hprod hq (sq_nonneg _) (pow_nonneg hZ _)
  rw [one_mul] at hd
  rw [←pow_add] at hle
  exact (not_lt_of_ge (hle.trans hD)) hd

end Zsqrt3Chen.HinzRosserBreachSupport

end

section
namespace Zsqrt3Chen.HinzRosserPositiveLoss
open HinzRosserPruning HinzRosserFirstBreach HinzRosserMainRecurrence HinzRosserBreachSupport
variable {M : Type*} [Monoid M]

theorem lower_breach_sign {stop : M→M→Bool} {d : M} {L P T : List M}
    (h : (P,T)∈firstBreaches stop true d L) :
    (-1:ℝ)^P.length=1 := by
  have hp := (breach_prefix_properties h).2.2
  simp only [ite_true] at hp
  exact (Nat.even_iff.mpr hp).neg_one_pow

noncomputable def positiveLoss (w : M→ℝ) (row : List M×List M) : ℝ :=
  (row.1.map w).prod*exactMass w row.2


theorem lower_main_exact_subtract (w : M→ℝ) (stop : M→M→Bool) (L : List M) :
    prunedMass w stop true 1 L =
      exactMass w L - ((firstBreaches stop true 1 L).map (positiveLoss w)).sum := by
  have h := mass_first_breach_identity w stop true (1:M) L
  have he : (firstBreaches stop true (1:M) L).map (breachMass w) =
      (firstBreaches stop true (1:M) L).map (positiveLoss w) := by
    apply List.map_congr_left
    intro row hr
    rcases row with ⟨P,T⟩
    unfold breachMass positiveLoss signedMass
    rw [lower_breach_sign hr,one_mul]
  rw [he] at h
  rw [←h]; abel

private theorem list_prod_nonneg {L : List ℝ} (h : ∀ a∈L,0≤ a) : 0≤ L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.prod_cons]
    exact mul_nonneg (h a (by simp)) (ih (fun b hb=> h b (by simp [hb])))

theorem positiveLoss_nonnegative {w : M→ℝ} {stop : M→M→Bool} {L : List M}
    (hw : ∀ p∈L,0≤ w p ∧ w p≤1) {row : List M×List M}
    (hr : row∈firstBreaches stop true (1:M) L) : 0≤ positiveLoss w row := by
  rcases row with ⟨P,T⟩
  obtain ⟨hP,hT,_⟩ := breach_prefix_properties hr
  unfold positiveLoss exactMass
  apply mul_nonneg
  · apply list_prod_nonneg
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact (hw p (hP.subset hp)).1
  · apply list_prod_nonneg
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact sub_nonneg.mpr (hw p (hT.subset hp)).2

end Zsqrt3Chen.HinzRosserPositiveLoss

end

section
namespace Zsqrt3Chen.HinzRosserActualMain
open HinzRosserPruning HinzRosserMainRecurrence HinzRosserFirstBreach HinzRosserPositiveLoss
open HinzIdealRosser HinzRosserPrimeBox HinzSieveTailMass
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem directDensity_phi_prod {L : List Id} (hL : L.Nodup) (hP : ∀ p∈L,Prime p)
    (hN2 : ∀ p∈L, normI p ≠ 2) :
    (L.map directDensity).prod=(phi L.prod:ℝ)⁻¹ := by
  obtain ⟨hn,he⟩ := list_prime_product hP
  have hsf : sf L.prod := by unfold sf; rw [he]; simpa using hL
  rw [squarefree_phi_product L.prod hn hsf,he,Nat.cast_prod]
  rw [Finset.prod_coe_sort ((L : Multiset Id).toFinset) (fun p : Id => (↑(Nat.card (GZ ⧸ p)-1):ℝ))]
  have hset : (L : Multiset Id).toFinset=L.toFinset := rfl
  rw [hset,← Finset.prod_inv_distrib,List.prod_toFinset _ hL]
  have hrow (p : Id) (hp : p∈L) :
      directDensity p = (↑(Nat.card (GZ ⧸ p)-1):ℝ)⁻¹ := by
    rw [directDensity,sieveN_eq (hP p hp) (hN2 p hp)]
    unfold normI
    have hN : 1≤ Nat.card (GZ ⧸ p) := by
      have hh := ge_three_norm (hP p hp) (hN2 p hp)
      change (3:ℝ)≤(Nat.card (GZ ⧸ p):ℝ) at hh
      exact_mod_cast (show (1:ℝ)≤(Nat.card (GZ ⧸ p):ℝ) by linarith)
    rw [Nat.cast_sub hN,Nat.cast_one]
  congr 1
  exact List.map_congr_left hrow

theorem coprimeResidue_of_sup {ξ : GZ} {d : Id} (h : prin ξ⊔d=⊤) : coprimeResidue ξ d := by
  have he := (Ideal.isCoprime_iff_exists).mp ((Ideal.isCoprime_iff_sup_eq).mpr h)
  obtain ⟨a,ha,b,hb,hab⟩ := he
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp ha
  have hb' : Ideal.Quotient.mk d b=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
  have ha' : Ideal.Quotient.mk d a=1 := by
    have e := congrArg (Ideal.Quotient.mk d) hab
    simpa [map_add,hb'] using e
  have ht' : Ideal.Quotient.mk d ξ * Ideal.Quotient.mk d t=1 := by
    rw [←map_mul]
    simpa [mul_comm,ht] using ha'
  exact (isUnit_iff_exists_inv).mpr ⟨_,ht'⟩

theorem allowed_prime_sup {ξ : GZ} {p : Id} (hp : Prime p) (hd : ¬p∣prin ξ) :
    prin ξ⊔p=⊤ := by
  letI : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  by_contra hb
  have h : prin ξ⊔p=p := (Ideal.IsMaximal.eq_of_le (I:=p) ‹p.IsMaximal› hb le_sup_right).symm
  exact hd (Ideal.dvd_iff_le.mpr (h ▸ le_sup_left))

theorem allowed_list_coprime {ξ : GZ} {L : List Id}
    (hP : ∀ p∈L,Prime p ∧ ¬p∣prin ξ) : coprimeResidue ξ L.prod := by
  apply coprimeResidue_of_sup
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hP p (by simp)
    rw [List.prod_cons,Ideal.sup_mul_eq_of_coprime_left (allowed_prime_sup hp.1 hp.2)]
    exact ih (fun q hq=> hP q (by simp [hq]))

theorem prunedMass_actual_phi {ξ : GZ} (hParity : (⟨0,1⟩ : GZ) ∣ ξ) {L : List Id} (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p ∧ ¬p∣prin ξ) (D : ℝ) :
    prunedMass directDensity (normStop idealSize D) true 1 L =
      ∑ d∈idealSupport D L,muI d*(if coprimeResidue ξ d then (phi d:ℝ)⁻¹ else 0) := by
  let P := retainedPaths (normStop idealSize D) true (1:Id) L
  have hnd : P.Nodup := nodup_retained _ _ _ hL
  have hprod : Set.InjOn List.prod (P.toFinset : Set (List Id)) := by
    intro X hX Y hY he
    exact prime_product_unique_on_sublists hL (fun p hp=>(hP p hp).1)
      (retained_sublist _ _ _ (List.mem_toFinset.mp hX))
      (retained_sublist _ _ _ (List.mem_toFinset.mp hY)) he
  rw [prunedMass_paths]
  change (P.map (signedMass directDensity)).sum =
    ∑ d∈P.toFinset.image List.prod,muI d*(if coprimeResidue ξ d then (phi d:ℝ)⁻¹ else 0)
  rw [Finset.sum_image hprod,List.sum_toFinset _ hnd]
  congr 1
  apply List.map_congr_left
  intro R hR
  have hsub : R.Sublist L := retained_sublist _ _ _ hR
  have hPrime (p : Id) (hp : p∈R) : Prime p ∧ ¬p∣prin ξ := hP p (hsub.subset hp)
  have hn := hL.sublist hsub
  have hF := list_prime_product (fun p hp=>(hPrime p hp).1)
  unfold signedMass muI
  rw [if_pos (allowed_list_coprime hPrime),hF.2]
  have hh : (R : Multiset Id).Nodup := by simpa using hn
  rw [if_pos hh,directDensity_phi_prod hn (fun p hp=>(hPrime p hp).1)
    (fun p hp => norm_ne_two_of_allowed hParity (hPrime p hp).1 (hPrime p hp).2)]
  rfl

theorem actual_direct_sieve_loss_formula (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) {z D : ℝ} (hz : 0≤ z) :
    let L := rosserPrimes ξ z
    ∑ d∈idealSupport D L,muI d*(if coprimeResidue ξ d then (phi d:ℝ)⁻¹ else 0) =
      exactMass directDensity L -
        ((firstBreaches (normStop idealSize D) true 1 L).map (positiveLoss directDensity)).sum := by
  have hL : (rosserPrimes ξ z).Nodup := (List.mergeSort_perm ((paperSmallPrimes ξ z).toList)
    (fun p q=> decide (normI q≤ normI p))).nodup_iff.mpr (Finset.nodup_toList _)
  have hP (p : Id) (hp : p∈rosserPrimes ξ z) : Prime p ∧ ¬p∣prin ξ := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (mem_rosserPrimes.mp hp)
    exact ⟨((mem_lemma2SmallPrimes hz).mp h1).1,h2⟩
  dsimp only
  rw [←prunedMass_actual_phi hParity hL hP D]
  exact lower_main_exact_subtract _ _ _

end Zsqrt3Chen.HinzRosserActualMain

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


noncomputable def paperPrimorial (ξ : GZ) (z : ℝ) : Id :=
  (paperSmallPrimes ξ z).val.prod


theorem siftCondition_iff_coprime (ξ : GZ) (z : ℝ) (β : GZ) :
    siftCondition ξ z β ↔ IsCoprime (prin (ξ-β)) (paperPrimorial ξ z) := by
  have hpr {p : Id} (hp : p ∈ paperSmallPrimes ξ z) : Prime p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have hV : paperPrimorial ξ z ≠ ⊥ := by
    apply Multiset.prod_ne_zero
    intro hz
    exact (hpr (show (0:Id) ∈ paperSmallPrimes ξ z from hz)).ne_zero rfl
  have hf : UniqueFactorizationMonoid.normalizedFactors (paperPrimorial ξ z) =
      (paperSmallPrimes ξ z).val :=
    UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
      (fun p hp => hpr (show p ∈ paperSmallPrimes ξ z from hp))
  rw [Ideal.isCoprime_iff_sup_eq]
  constructor
  · intro h
    by_contra hbad
    obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hbad
    have hvp : paperPrimorial ξ z ≤ p := le_sup_right.trans hle
    have hm := (Ideal.mem_normalizedFactors_iff hV).mpr ⟨hp.isPrime,hvp⟩
    rw [hf] at hm
    exact h p (show p ∈ paperSmallPrimes ξ z from hm)
      (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))
  · intro h p hp hd
    have hm : p ∈ UniqueFactorizationMonoid.normalizedFactors (paperPrimorial ξ z) := by
      rw [hf]
      exact hp
    obtain ⟨hp',hpV⟩ := (Ideal.mem_normalizedFactors_iff hV).mp hm
    have ht := sup_le (Ideal.dvd_iff_le.mp hd) hpV
    rw [h] at ht
    exact hp'.ne_top (top_le_iff.mp ht)

private theorem prin_mul (a b : GZ) : prin (a*b) = prin a * prin b :=
  (Ideal.span_singleton_mul_span_singleton a b).symm


noncomputable def signedStrictBox (o : Bool) {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {W H : ℝ} (hW : 0< W) (hH : 0< H) : Finset GZ :=
  (oriented_cellPoints o htr hnm 0 0 hW hH).filter (fun β => σ r β < W ∧ axis o s β < H)

theorem mem_signedStrictBox (o : Bool) {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0< W) (hH : 0< H) {β : GZ} :
    β ∈ signedStrictBox o htr hnm hW hH ↔ 0<σ r β ∧ σ r β< W ∧ 0< axis o s β ∧ axis o s β< H := by
  rw [signedStrictBox,Finset.mem_filter,mem_oriented_cellPoints]
  simp only [oriented_inCell,zero_add]
  exact ⟨fun ⟨⟨a,_,c,_⟩,b,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨a,b.le,c,d.le⟩,b,d⟩⟩


theorem signed_small_norm_box_count (o : Bool) {r s W H U : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0< W) (_hH : 0< H) (hU : 0< U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    (S : Finset GZ) (hS : ∀ n ∈ S, 0<σ r n ∧ σ r n≤ W ∧
      0< axis o s n ∧ axis o s n≤ H ∧ σ r n*axis o s n≤ U) :
    S.card ≤ K*(⌊U⌋₊+1) := by
  let L (j : ℕ) := W/(2:ℝ)^(j+1)
  have hL (j) : 0< L j := div_pos hW (by positivity)
  let B (j : ℕ) := S.filter (fun n => L j < σ r n ∧ σ r n≤2*L j)
  have hcover : S ⊆ (Finset.range K).biUnion B := by
    intro n hn
    obtain ⟨a,b,c,d,e⟩ := hS n hn
    have h0 : n≠0 := by rintro rfl; simp [σ] at a
    have hpos : 1≤σ r n*axis o s n := by
      rw [← norm_prin_axis o htr hnm a.le c.le]
      exact HinzDivisorEnergy.normI_ge_one (prin_ne h0)
    have ht : 0 < W/σ r n := div_pos hW a
    obtain ⟨j,hj0,hj1⟩ := exists_mem_Ico_zpow ht (by norm_num : (1:ℝ)<2)
    have hj : 0≤ j := by
      by_contra! hh
      have h := zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤0 by omega)
      rw [zpow_zero] at h
      exact (not_lt_of_ge ((le_div_iff₀ a).mpr (by simpa using b))) (hj1.trans_le h)
    have hjK : j < (K : ℤ) := by
      apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      rw [zpow_natCast]
      apply hj0.trans_lt
      apply (div_lt_iff₀ a).mpr
      have h1 : 1≤σ r n*H := hpos.trans (mul_le_mul_of_nonneg_left d a.le)
      have h2 := mul_lt_mul_of_pos_right hK a
      have h3 := mul_le_mul_of_nonneg_left h1 hW.le
      nlinarith
    have hjn : (j.toNat : ℤ)=j := Int.toNat_of_nonneg hj
    have hleft : L j.toNat < σ r n := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have h := (div_lt_iff₀ a).mp hj1
      have hj' : ((j.toNat+1:ℕ):ℤ) = j+1 := by push_cast; rw [hjn]
      rw [←hj',zpow_natCast] at h
      simpa only [mul_comm] using h
    have hright : σ r n ≤ 2*L j.toNat := by
      have h := (le_div_iff₀ a).mp hj0
      rw [←hjn,zpow_natCast] at h
      have hb' : σ r n ≤ W/(2:ℝ)^j.toNat :=
        (le_div_iff₀ (by positivity : (0:ℝ)<2^j.toNat)).mpr (by simpa only [mul_comm (σ r n)] using h)
      have hh : 2*L j.toNat = W/(2:ℝ)^j.toNat := by dsimp [L]; rw [pow_succ]; ring
      exact hh.symm ▸ hb'
    exact Finset.mem_biUnion.mpr ⟨j.toNat,Finset.mem_range.mpr (by exact_mod_cast (hjn.symm ▸ hjK)),
      Finset.mem_filter.mpr ⟨hn,hleft,hright⟩⟩
  have hc (j : ℕ) : (B j).card ≤ ⌊U⌋₊+1 := by
    have h := oriented_rectangle_pack o (L:=L j) (V:=0) (W:=L j) (H:=U/L j)
      htr hnm (hL j).le (div_pos hU (hL j)) (B j) (fun n hn => by
        obtain ⟨ha,hb,hc⟩ := Finset.mem_filter.mp hn
        obtain ⟨a,b,c,d,e⟩ := hS n ha
        refine ⟨hb.le,by linarith,c.le,?_⟩
        rw [zero_add,le_div_iff₀ (hL j)]
        rw [mul_comm (axis o s n)]
        exact (mul_le_mul_of_nonneg_right hb.le c.le).trans e)
    rwa [show L j*(U/L j)=U by rw [mul_comm,div_mul_cancel₀ _ (hL j).ne']] at h
  calc
    _ ≤ ((Finset.range K).biUnion B).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range K, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.range K, (⌊U⌋₊+1) := Finset.sum_le_sum fun j _ => hc j
    _ = _ := by simp


noncomputable def quotientBox {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {W H : ℝ} (hW : 0< W) (hH : 0< H) (a : GZ) : Finset GZ :=
  if hAr : 0<σ r a then
    if hAs : 0 < |σ s a| then
      signedStrictBox (orient false (σ s a)) htr hnm (div_pos hW hAr) (div_pos hH hAs)
    else ∅
  else ∅

theorem quotientBox_area {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {a : GZ} (hAr : 0<σ r a) (hAs : 0 < |σ s a|) :
    W/σ r a*(H/|σ s a|) = W*H / normI (prin a) := by
  rw [norm_prin_abs htr hnm,abs_of_pos hAr]
  ring

theorem mem_quotientBox {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0< W) (hH : 0< H) {a η : GZ} (hAr : 0<σ r a) (hAs : 0 < |σ s a|) :
    η ∈ quotientBox htr hnm hW hH a ↔ a*η ∈ strictBox htr hnm hW hH := by
  have hr' : r*r=2+6*r := by linear_combination r*htr-hnm
  have hs' : s*s=2+6*s := by linear_combination s*htr-hnm
  rw [quotientBox,dite_eq_left hAr,dite_eq_left hAs,mem_signedStrictBox,mem_strictBox,
    σ_mul hr',σ_mul_orient hs']
  constructor
  · rintro ⟨a₁,a₂,a₃,a₄⟩
    exact ⟨mul_pos hAr a₁,mul_comm (σ r η) _ ▸ (lt_div_iff₀ hAr).mp a₂,
      mul_pos hAs a₃,mul_comm (axis (orient false (σ s a)) s η) _ ▸ (lt_div_iff₀ hAs).mp a₄⟩
  · rintro ⟨a₁,a₂,a₃,a₄⟩
    exact ⟨pos_of_mul_pos_right a₁ hAr.le,(lt_div_iff₀ hAr).mpr (by simpa only [mul_comm] using a₂),
      pos_of_mul_pos_right a₃ hAs.le,(lt_div_iff₀ hAs).mpr (by simpa only [mul_comm] using a₄)⟩

noncomputable def switchedQuotientBox {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (a : GZ) : Finset GZ :=
  (quotientBox htr hnm hr hs a).filter (fun η => siftCondition ξ z (a*η))


theorem switched_row_reindex {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) (m : Pair) (a : GZ)
    (hI : pairIdeal m ≠ ⊥) (ha : prin a = pairIdeal m) (hAr : 0<σ r a) (hAs : 0 < |σ s a|) :
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, rowWeight x m β) =
      ∑ η ∈ switchedQuotientBox htr hnm ξ hr hs z a,
        lambdaI (prin η) / Real.log (x / normI (pairIdeal m)) := by
  let S := switchedSet htr hnm ξ hr hs z
  let U := switchedQuotientBox htr hnm ξ hr hs z a
  let B := S.filter (fun β => pairIdeal m ∣ prin β)
  let f (η : GZ) := a*η
  let F (β : GZ) := lambdaI (quotI (prin β) (pairIdeal m)) / Real.log (x / normI (pairIdeal m))
  have ha0 : a≠0 := by
    intro h
    exact hI (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hbij : U.image f = B := by
    ext β
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨η,hη,rfl⟩
      obtain ⟨hg,hS⟩ := Finset.mem_filter.mp hη
      have hb := (mem_quotientBox htr hnm hr hs hAr hAs).mp hg
      refine ⟨Finset.mem_filter.mpr ⟨hb,hS⟩,⟨prin η,?_⟩⟩
      exact (prin_mul a η).trans (congrArg (· * prin η) ha)
    · rintro ⟨hβ,hd⟩
      obtain ⟨hg,hS⟩ := Finset.mem_filter.mp hβ
      have hmem : β ∈ prin a := by
        rw [ha]
        exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)
      obtain ⟨η,rfl⟩ := Ideal.mem_span_singleton.mp hmem
      exact ⟨η,Finset.mem_filter.mpr ⟨(mem_quotientBox htr hnm hr hs hAr hAs).mpr hg,hS⟩,rfl⟩
  have hfi : Function.Injective f := fun η η' h => mul_left_cancel₀ ha0 h
  calc
    _ = ∑ β ∈ B, F β := (Finset.sum_filter _ _).symm
    _ = ∑ η ∈ U, F (f η) := by rw [←hbij,Finset.sum_image hfi.injOn]
    _ = _ := by
      refine Finset.sum_congr rfl (fun η hη => ?_)
      have hp : prin (a*η) = pairIdeal m * prin η := by rw [prin_mul,ha]
      have hd : pairIdeal m ∣ prin (a*η) := ⟨prin η,hp⟩
      have he : quotI (prin (a*η)) (pairIdeal m) = prin η :=
        mul_left_cancel₀ hI ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans hp)
      exact congrArg (fun P => lambdaI P / Real.log (x/normI (pairIdeal m))) he


theorem switched_sum_reindex {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hx : 1<σ r ξ*σ s ξ)
    (a : Pair → GZ)
    (ha : ∀ m ∈ paperPairs ξ (σ r ξ*σ s ξ), prin (a m)=pairIdeal m ∧ 0<σ r (a m) ∧ 0 < |σ s (a m)|) :
    let x := σ r ξ*σ s ξ
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) =
      ∑ m ∈ paperPairs ξ x, ∑ η ∈ switchedQuotientBox htr hnm ξ hr hs z (a m),
        lambdaI (prin η) / Real.log (x/normI (pairIdeal m)) := by
  dsimp only
  unfold paperA₀
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨hA,hAr,hAs⟩ := ha m hm
  exact switched_row_reindex htr hnm ξ hr hs _ z m (a m) (pair_norm_lt hx hm).1 hA hAr hAs
end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzDirectSquareTail
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI HinzSwitch
open UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem divisible_strictBox_count {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hW : 0< W) (hH : 0< H) {q : Id} (hq : q≠⊥) :
    (((strictBox ht hn hW hH).filter (fun β => q∣prin β)).card:ℝ)≤ W*H/normI q+1 := by
  obtain ⟨a,ha,hAr,hAs,_,_⟩ := balanced_generator ht hn hr q hq
  have ha' : prin a=q := ha
  have ha0 : a≠0 := by rintro rfl; simp [σ] at hAr
  let U := quotientBox ht hn hW hH a
  let V := (strictBox ht hn hW hH).filter (fun β => q∣prin β)
  have he : U.image (fun η => a*η)=V := by
    ext β
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨η,hη,rfl⟩
      refine ⟨(mem_quotientBox ht hn hW hH hAr hAs).mp hη,⟨prin η,?_⟩⟩
      exact (Ideal.span_singleton_mul_span_singleton a η).symm.trans (congrArg (·*prin η) ha)
    · rintro ⟨hβ,hd⟩
      have hmem : β ∈ prin a := by
        rw [ha']
        exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)
      obtain ⟨η,rfl⟩ := Ideal.mem_span_singleton.mp hmem
      exact ⟨η,(mem_quotientBox ht hn hW hH hAr hAs).mpr hβ,rfl⟩
  have hcard := oriented_rectangle_pack (orient false (σ s a)) (L:=0) (V:=0) ht hn (div_pos hW hAr).le (div_pos hH hAs) U (by
    intro η hη
    simp only [U,quotientBox,dite_eq_left hAr,dite_eq_left hAs,mem_signedStrictBox] at hη
    simpa using ⟨hη.1.le,hη.2.1.le,hη.2.2.1.le,hη.2.2.2.le⟩)
  have hU : (U.card:ℝ) ≤ W*H/normI q+1 := by
    have h' : (U.card:ℝ)≤(⌊W/σ r a*(H/|σ s a|)⌋₊:ℝ)+1 := by exact_mod_cast hcard
    refine h'.trans ?_
    rw [←ha',←quotientBox_area ht hn hAr hAs]
    exact add_le_add_left (Nat.floor_le (show 0≤ W/σ r a*(H/|σ s a|) by positivity)) _
  change (V.card:ℝ)≤ W*H/normI q+1
  rw [←he,Finset.card_image_of_injective _ (fun _ _ hh=> mul_left_cancel₀ ha0 hh)]
  exact hU

theorem not_squarefree_has_square {q : Id} (hq : q≠⊥) (h : ¬(normalizedFactors q).Nodup) :
    ∃ p : Id,Prime p ∧ p^2∣q := by
  rw [Multiset.nodup_iff_count_le_one] at h
  push_neg at h
  obtain ⟨p,hp⟩ := h
  have hm : p∈normalizedFactors q := Multiset.count_pos.mp (by omega)
  have hP := prime_of_normalized_factor p hm
  exact ⟨p,hP,(power_dvd_iff_count hq hP 2).mpr (by omega)⟩


theorem direct_squareful_box_bound {r s W H z : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hW : 0< W) (hH : 0< H) (hx : 1≤ W*H) (hz : 0< z) :
    (((strictBox ht hn hW hH).filter (fun β => ¬(normalizedFactors (prin β)).Nodup ∧
        ∀ p : Id,Prime p → p∣prin β → z≤ normI p)).card:ℝ) ≤
      30*(W*H)/Real.sqrt z+3*Real.sqrt (W*H)+1 := by
  let x := W*H
  let B := strictBox ht hn hW hH
  let P := (bounded (Real.sqrt x)).filter (fun p => Prime p ∧ z≤ normI p)
  let R (p : Id) := B.filter (fun β => p^2∣prin β)
  let S := B.filter (fun β => ¬(normalizedFactors (prin β)).Nodup ∧
        ∀ p : Id,Prime p → p∣prin β → z≤ normI p)
  have hsub : S ⊆ P.biUnion R := by
    intro β hβ
    obtain ⟨hb,hnod,hR⟩ := Finset.mem_filter.mp hβ
    obtain ⟨hrβ,hWr,hsβ,hHr⟩ := (mem_strictBox ht hn hW hH).mp hb
    have hb0 : β≠0 := by rintro rfl; simp [σ] at hrβ
    have hq := prin_ne hb0
    obtain ⟨p,hp,hd⟩ := not_squarefree_has_square hq hnod
    have hpn := hR p hp ((dvd_pow_self _ (by norm_num : (2:ℕ)≠0)).trans hd)
    have hN := normI_le_of_dvd hq hd
    have hN' : normI (prin β)≤ x := by
      rw [norm_prin ht hn hrβ.le hsβ.le]
      exact mul_le_mul hWr.le hHr.le hsβ.le hW.le
    rw [pow_two,normI_mul,←pow_two] at hN
    have hP : normI p≤ Real.sqrt x := by
      have hp0 : 0≤ normI p := Nat.cast_nonneg _
      rw [Real.le_sqrt hp0 (zero_le_one.trans hx)]
      exact hN.trans hN'
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨(mem_bounded (Real.sqrt_nonneg x)).mpr ⟨hp.ne_zero,hP⟩,hp,hpn⟩,
        Finset.mem_filter.mpr ⟨hb,hd⟩⟩
  have hP (p : Id) (hp : p∈P) : p≠⊥ ∧ normI p≤ Real.sqrt x :=
    (mem_bounded (Real.sqrt_nonneg x)).mp (Finset.mem_filter.mp hp).1
  have hC : (S.card:ℝ)≤∑ p∈P,((R p).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hR (p : Id) (hp : p∈P) : ((R p).card:ℝ)≤ x/(normI p)^2+1 := by
    have h := divisible_strictBox_count ht hn hr hW hH (pow_ne_zero 2 (hP p hp).1)
    rw [pow_two,normI_mul] at h
    simpa only [R,B,x,pow_two] using h
  have hpCard : (P.card:ℝ)≤3*Real.sqrt x+1 :=
    card_real ht hn hr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hx)) P hP
  have hMass : (∑ p∈P,1/(normI p)^2)≤30/Real.sqrt z := by
    have hSum := HinzIdealConvergence.sum_le_thirty ht hn hr
      (by simpa using Real.sqrt_le_sqrt hx) P hP
    have hrow (p : Id) (hp : p∈P) : 1/(normI p)^2 ≤
        (Real.sqrt z)⁻¹*HinzIdealConvergence.v p := by
      let n := normI p
      have hn₀ : 0< n := zero_lt_one.trans_le (normI_ge_one (hP p hp).1)
      have hh : Real.sqrt z≤ Real.sqrt n := Real.sqrt_le_sqrt (Finset.mem_filter.mp hp).2.2
      have hSn := Real.sqrt_pos.mpr hn₀
      have hSz := Real.sqrt_pos.mpr hz
      unfold HinzIdealConvergence.v HinzTotientCharge.w
      change 1/n^2≤(Real.sqrt z)⁻¹*((Real.sqrt n)⁻¹/n)
      field_simp [hn₀.ne',hSn.ne',hSz.ne']
      calc
        _ ≤ Real.sqrt n*Real.sqrt n := by gcongr
        _ = _ := by nlinarith only [Real.sq_sqrt hn₀.le]
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)
  change (S.card:ℝ)≤30*x/Real.sqrt z+3*Real.sqrt x+1
  refine hC.trans ((Finset.sum_le_sum hR).trans ?_)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [div_eq_mul_inv]
  rw [←Finset.mul_sum]
  simp only [one_div] at hMass
  have hh := mul_le_mul_of_nonneg_left hMass (zero_le_one.trans hx)
  linarith only [hh,hpCard,show x*(30/Real.sqrt z)=30*x*(Real.sqrt z)⁻¹ by ring]

open HinzPrimePsiBridge HinzPrincipalMangoldt HinzPrimeNormArithmetic
open HinzIdealMertens

noncomputable def primeNormShell (z : ℝ) : Finset Id :=
  (bounded z).filter (fun p=> Prime p ∧ normI p=z)

theorem primeNormShell_card {z : ℝ} (hz : 1< z) : (primeNormShell z).card≤2 := by
  classical
  by_cases hE : (primeNormShell z).Nonempty
  · obtain ⟨p,hp⟩ := hE
    have hN := (Finset.mem_filter.mp hp).2.2
    let n := idealNatNorm p
    have hn : (n:ℝ)=z := hN
    have hn₀ : 0< Real.log n := Real.log_pos (hn ▸ hz)
    let T := (bounded (n:ℝ)).filter (fun q=> idealNatNorm q=n)
    have hsub : primeNormShell z ⊆ T := by
      intro q hq
      obtain ⟨hb,hqP,hNq⟩ := Finset.mem_filter.mp hq
      apply Finset.mem_filter.mpr
      refine ⟨hn.symm ▸ hb,?_⟩
      have hQ : (idealNatNorm q:ℝ)=(n:ℝ) := hNq.trans hn.symm
      exact_mod_cast hQ
    have hLambda (q : Id) (hq : q∈primeNormShell z) : lambdaI q=Real.log n := by
      obtain ⟨_,hqP,hQ⟩ := Finset.mem_filter.mp hq
      have hh := lambdaI_power q hqP 0
      rw [Nat.zero_add,pow_one,hQ,←hn] at hh
      exact hh
    have hh : (∑ q∈primeNormShell z,lambdaI q)≤ mangoldtCoeff n := by
      rw [mangoldtCoeff_normFiber n]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro q _ _
        unfold lambdaI
        split_ifs with hh
        · exact Real.log_nonneg (normI_ge_one hh.choose_spec.1.ne_zero)
        · exact le_rfl)
    have hh' : ((primeNormShell z).card:ℝ)*Real.log n≤2*Real.log n := by
      calc
        _ = ∑ q∈primeNormShell z,lambdaI q := by
          rw [Finset.sum_congr rfl hLambda]
          simp
        _ ≤ _ := hh.trans ((mangoldtCoeff_le_two_vonMangoldt n).trans
          (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (by norm_num)))
    exact_mod_cast (le_of_mul_le_mul_right hh' hn₀)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hE]

theorem boundary_norm_box_bound {r s W H z : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hW : 0< W) (hH : 0< H) (hz : 1< z) :
    (((strictBox ht hn hW hH).filter (fun β => ∃ p : Id,Prime p ∧ normI p=z ∧ p∣prin β)).card:ℝ)≤
      2*(W*H/z+1) := by
  let P := primeNormShell z
  let S := strictBox ht hn hW hH
  let B := S.filter (fun β => ∃ p : Id,Prime p ∧ normI p=z ∧ p∣prin β)
  let R (p : Id) := S.filter (fun β=> p∣prin β)
  have hsub : B ⊆ P.biUnion R := by
    intro β hβ
    obtain ⟨hs,p,hp,hN,hd⟩ := Finset.mem_filter.mp hβ
    have hg : p∈P := Finset.mem_filter.mpr ⟨(mem_bounded (zero_lt_one.trans hz).le).mpr
      ⟨hp.ne_zero,hN.le⟩,hp,hN⟩
    exact Finset.mem_biUnion.mpr ⟨p,hg,Finset.mem_filter.mpr ⟨hs,hd⟩⟩
  have hC : (B.card:ℝ)≤∑ p∈P,((R p).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hR (p : Id) (hp : p∈P) : ((R p).card:ℝ)≤ W*H/z+1 := by
    obtain ⟨_,hpP,hN⟩ := Finset.mem_filter.mp hp
    rw [←hN]
    exact divisible_strictBox_count ht hn hr hW hH hpP.ne_zero
  refine hC.trans ((Finset.sum_le_sum hR).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast primeNormShell_card hz) (by positivity)

end Zsqrt3Chen.HinzDirectSquareTail

end

section
namespace Zsqrt3Chen.HinzDirectChenExactWeight
open HinzDirectIdealWeight HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def smallRow (ξ : GZ) (x : ℝ) (q : Id) : Finset Id :=
  (lemma2PaperPrimes ξ x).filter (fun p => p∣q)

noncomputable def tripleRow (ξ : GZ) (x : ℝ) (q : Id) : Finset Pair :=
  (paperPairs ξ x).filter (fun m => ¬m.1∣prin ξ ∧ ¬m.2∣prin ξ ∧ ∃ p : Id, Prime p ∧ q=pairIdeal m*p)

noncomputable def pointWeight (ξ : GZ) (x : ℝ) (q : Id) : ℝ :=
  1-((smallRow ξ x q).card:ℝ)/2-((tripleRow ξ x q).card:ℝ)/2

theorem pointWeight_le_indicator {ξ : GZ} {x : ℝ} (hx : 1< x) {q : Id} (hq : q≠⊥)
    (hbudget : normI q< x) (hsf : (normalizedFactors q).Nodup)
    (hrough : ∀ p : Id, Prime p → p∣q → lemma2PaperZ x< normI p)
    (hcop : ∀ p : Id, Prime p → p∣q → normI p< Real.sqrt x → ¬p∣prin ξ) :
    pointWeight ξ x q ≤ if (normalizedFactors q).card ≤ 2 then 1 else 0 := by
  have h1 : 0≤((smallRow ξ x q).card:ℝ) := Nat.cast_nonneg _
  have h2 : 0≤((tripleRow ξ x q).card:ℝ) := Nat.cast_nonneg _
  by_cases hcard : (normalizedFactors q).card≤2
  · rw [if_pos hcard,pointWeight]; linarith
  rw [if_neg hcard,pointWeight]
  let U := x^(1/3:ℝ)
  have hU : 1≤ U := Real.one_le_rpow hx.le (by norm_num)
  have hUx : U^3=x := by
    rw [show U^3=U^(3:ℝ) by norm_num]
    unfold U
    rw [←Real.rpow_mul (zero_le_one.trans hx.le)]
    norm_num
  have hUS : U≤ Real.sqrt x := by
    unfold U
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hsmall {p : Id} (hp : Prime p) (hd : p∣q) (hN : normI p< U) :
      p∈smallRow ξ x q := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
      (mem_bounded (zero_le_one.trans hU)).mpr ⟨hp.ne_zero,hN.le⟩,
      hp,hrough p hp hd,hN,hcop p hp hd (hN.trans_le hUS)⟩,hd⟩
  rcases actual_ideal_correction hq hsf hU hUx hbudget hrough (lt_of_not_ge hcard) with
    ⟨p,t,hp,ht,hne,hdp,hdt,_,_,hpN,htN⟩ | ⟨p,t,u,hp,ht,hu,hQ,hpz,hpN,htN,_,hb⟩
  · have hh : 2≤(smallRow ξ x q).card := by
      apply Finset.one_lt_card.mpr
      exact ⟨p,hsmall hp hdp hpN,t,hsmall ht hdt htN,hne⟩
    have hh' : (2:ℝ)≤(smallRow ξ x q).card := by exact_mod_cast hh
    linarith
  · have hpQ : p∣q := ⟨t*u,by simpa [mul_assoc] using hQ⟩
    have hpC := hcop p hp hpQ (hpN.trans_le hUS)
    have hS : normI t< Real.sqrt (x/normI p) :=
      (Real.lt_sqrt (zero_le_one.trans (normI_ge_one ht.ne_zero))).mpr hb
    have hsqrt : Real.sqrt (x/normI p)≤ Real.sqrt x := by
      exact Real.sqrt_le_sqrt (div_le_self (zero_le_one.trans hx.le) (normI_ge_one hp.ne_zero))
    have htQ : t∣q := ⟨p*u,by rw [hQ]; ring⟩
    have htC := hcop t ht htQ (hS.trans_le hsqrt)
    have hm : (p,t)∈paperPairs ξ x := (mem_paperPairs hx).mpr ⟨hp,ht,hpz.le,hpN,htN,hS⟩
    have hh : 1≤(tripleRow ξ x q).card := Finset.card_pos.mpr
      ⟨(p,t),Finset.mem_filter.mpr ⟨hm,hpC,htC,u,hu,hQ⟩⟩
    by_cases hs : 1≤(smallRow ξ x q).card
    · have hh' : (1:ℝ)≤(tripleRow ξ x q).card := by exact_mod_cast hh
      have hs' : (1:ℝ)≤(smallRow ξ x q).card := by exact_mod_cast hs
      linarith
    · exact False.elim (hs (Finset.card_pos.mpr ⟨p,hsmall hp hpQ hpN⟩))

theorem avoiding_xi_of_large_omega {ξ β : GZ} {U : ℝ}
    (hω : Prime (prin (ξ-β))) (hU : U≤ normI (prin (ξ-β)))
    {p : Id} (hp : Prime p) (hb : p∣prin β) (hN : normI p< U) : ¬p∣prin ξ := by
  intro hξ
  have hb' : β∈p := (Ideal.dvd_iff_le.mp hb) (Ideal.subset_span (Set.mem_singleton β))
  have hξ' : ξ∈p := (Ideal.dvd_iff_le.mp hξ) (Ideal.subset_span (Set.mem_singleton ξ))
  have hd : p∣prin (ξ-β) :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (by simpa using p.sub_mem hξ' hb'))
  have hr := ((hp.dvd_prime_iff_associated hω).mp hd).dvd_dvd.2
  exact (not_lt_of_ge (hU.trans (normI_le_of_dvd hp.ne_zero hr))) hN


theorem direct_weight_sum_box {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (B : Finset GZ) (hB : B ⊆ strictBox ht hn hr hs)
    (hx : 1<σ r ξ*σ s ξ)
    (hω : ∀ β∈B, Prime (prin (ξ-β)) ∧
      Real.sqrt (σ r ξ*σ s ξ)≤ normI (prin (ξ-β)))
    (hrgh : ∀ β∈B, ∀ p : Id, Prime p → p∣prin β → lemma2PaperZ (σ r ξ*σ s ξ)< normI p)
    (hsf : ∀ β∈B, (normalizedFactors (prin β)).Nodup) :
    (B.card:ℝ) - (∑ β∈B,((smallRow ξ (σ r ξ*σ s ξ) (prin β)).card:ℝ))/2
      - (∑ β∈B,((tripleRow ξ (σ r ξ*σ s ξ) (prin β)).card:ℝ))/2 ≤
      ((B.filter fun β => (normalizedFactors (prin β)).card≤2).card:ℝ) := by
  let x := σ r ξ*σ s ξ
  have hpt (β : GZ) (hβ : β∈B) : pointWeight ξ x (prin β) ≤
      if (normalizedFactors (prin β)).card≤2 then 1 else 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hr hs).mp (hB hβ)
    have hne : β≠0 := by rintro rfl; simp [σ] at h1
    have hN : normI (prin β)< x := by
      rw [norm_prin ht hn h1.le h3.le]
      exact (mul_lt_mul_of_pos_right h2 h3).trans_le (mul_le_mul_of_nonneg_left h4.le hr.le)
    exact pointWeight_le_indicator hx (prin_ne hne) hN (hsf β hβ) (hrgh β hβ)
      (fun p hp hd hN => avoiding_xi_of_large_omega (hω β hβ).1 (hω β hβ).2 hp hd hN)
  have hsum := Finset.sum_le_sum hpt
  simp only [pointWeight,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  rw [← Finset.sum_div,← Finset.sum_div] at hsum
  rw [← Finset.sum_filter] at hsum
  simpa [x] using hsum

end Zsqrt3Chen.HinzDirectChenExactWeight

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenModulus (GMod)
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


theorem exists_quotient_balanced_generator {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0< W) (hH : 0< H) (I : Id) (hI : I ≠ ⊥) :
    ∃ a : GZ, prin a = I ∧ 0<σ r a ∧ 0 < |σ s a| ∧
      W/σ r a*(H/|σ s a|) = W*H/normI I ∧
      W/σ r a + H/|σ s a| ≤ 5*Real.sqrt (W*H/normI I) := by
  obtain ⟨d,hd⟩ := (inferInstance : I.IsPrincipal).principal
  change I = Ideal.span ({d}:Set GZ) at hd
  have hd0 : d ≠ 0 := by
    intro h
    exact hI (hd.trans (Ideal.span_singleton_eq_bot.mpr h))
  obtain ⟨a,ha,hAr,hAs,harea,hR,hS⟩ :=
    balanced_modulus_associate htr hnm hr1 hW hH hd0
  have he : normI I = (Nat.card (GMod d) : ℝ) := by rw [hd]; rfl
  rw [←he] at harea hR hS
  exact ⟨a,ha.trans hd.symm,hAr,hAs,harea,by linarith [Real.sqrt_nonneg (W*H/normI I)]⟩


theorem switched_sum_reindex_quotient_balanced {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    ∃ a : Pair → GZ,
      (∀ m ∈ paperPairs ξ x, prin (a m) = pairIdeal m ∧ 0<σ r (a m) ∧ 0 < |σ s (a m)| ∧
        σ r ξ/σ r (a m)*(σ s ξ/|σ s (a m)|) = x/normI (pairIdeal m) ∧
        σ r ξ/σ r (a m) + σ s ξ/|σ s (a m)| ≤ 5*Real.sqrt (x/normI (pairIdeal m))) ∧
      (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) =
        ∑ m ∈ paperPairs ξ x, ∑ η ∈ switchedQuotientBox htr hnm ξ hr hs z (a m),
          lambdaI (prin η) / Real.log (x/normI (pairIdeal m)) := by
  let x := σ r ξ*σ s ξ
  have H (m : Pair) (hm : m ∈ paperPairs ξ x) :=
    exists_quotient_balanced_generator htr hnm hr1 hr hs (pairIdeal m) (pair_norm_lt hx hm).1
  let a (m : Pair) := if hm : m ∈ paperPairs ξ x then (H m hm).choose else 0
  have ha (m : Pair) (hm : m ∈ paperPairs ξ x) :
      prin (a m) = pairIdeal m ∧ 0<σ r (a m) ∧ 0 < |σ s (a m)| ∧
        σ r ξ/σ r (a m)*(σ s ξ/|σ s (a m)|) = x/normI (pairIdeal m) ∧
        σ r ξ/σ r (a m) + σ s ξ/|σ s (a m)| ≤ 5*Real.sqrt (x/normI (pairIdeal m)) := by
    dsimp only [a]
    rw [dite_eq_left hm]
    exact (H m hm).choose_spec
  refine ⟨a,ha,switched_sum_reindex htr hnm ξ hr hs z hx a ?_⟩
  intro m hm
  exact ⟨(ha m hm).1,(ha m hm).2.1,(ha m hm).2.2.1⟩

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


noncomputable def primeTripleRowsAbove {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (m : Pair) : Finset GZ :=
  (strictBox htr hnm hr hs).filter (fun β =>
    Prime (prin (ξ-β)) ∧ z < normI (prin (ξ-β)) ∧ pairIdeal m ∣ prin β ∧
    Prime (quotI (prin β) (pairIdeal m)))


noncomputable def smallThirdRows {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (x z δ : ℝ) (m : Pair) : Finset GZ :=
  (primeTripleRowsAbove htr hnm ξ hr hs z m).filter (fun β =>
    normI (quotI (prin β) (pairIdeal m)) ≤ (x/normI (pairIdeal m))^(1-δ))

theorem primeTripleRowsAbove_partition {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z δ : ℝ) (m : Pair) :
    (smallThirdRows htr hnm ξ hr hs x z δ m).card +
    (retainedRows htr hnm ξ hr hs x z δ m).card =
    (primeTripleRowsAbove htr hnm ξ hr hs z m).card := by
  have h : (primeTripleRowsAbove htr hnm ξ hr hs z m).filter
      (fun β => ¬ normI (quotI (prin β) (pairIdeal m)) ≤ (x/normI (pairIdeal m))^(1-δ)) =
      retainedRows htr hnm ξ hr hs x z δ m := by
    ext β
    simp only [primeTripleRowsAbove,retainedRows,Finset.mem_filter,not_le,and_assoc]
  unfold smallThirdRows
  rw [←h]
  exact Finset.card_filter_add_card_filter_not _

theorem pair_norm_lt_two_thirds {ξ : GZ} {x : ℝ} (hx : 1 < x) {m : Pair}
    (hm : m ∈ paperPairs ξ x) : normI (pairIdeal m) < x^(2/3:ℝ) := by
  obtain ⟨hp,hq,_,hP,_,hQ⟩ := (mem_paperPairs hx).mp hm
  have hp₀ : 0 < normI m.1 := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
  have hq₀ : 0 < normI m.2 := zero_lt_one.trans_le (normI_ge_one hq.ne_zero)
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hq₂ := pow_lt_pow_left₀ hQ hq₀.le (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (div_nonneg hx₀.le hp₀.le)] at hq₂
  have hQ' := (lt_div_iff₀ hp₀).mp hq₂
  have hQ'' := mul_lt_mul_of_pos_right hQ' hp₀
  have hR : (x^(2/3:ℝ))^2 = x*x^(1/3:ℝ) := by
    calc
      _ = x^((2/3:ℝ)*2) := by rw [Real.rpow_mul hx₀.le,←Real.rpow_natCast]; norm_num
      _ = x^((1:ℝ)+1/3) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hx₀,Real.rpow_one]
  have hh := mul_lt_mul_of_pos_left hP hx₀
  by_contra! hbad
  have hbad₂ := pow_le_pow_left₀ (Real.rpow_nonneg hx₀.le _) hbad 2
  rw [pairIdeal,normI_mul,hR,mul_pow] at hbad₂
  nlinarith only [hQ'', hh, hbad₂]

private theorem pair_third_ratio_gt {ξ : GZ} {x : ℝ} (hx : 1 < x) {m : Pair}
    (hm : m ∈ paperPairs ξ x) : x^(1/3:ℝ) < x/normI (pairIdeal m) := by
  have hx₀ := zero_lt_one.trans hx
  have hN := zero_lt_one.trans_le (normI_ge_one (pair_norm_lt hx hm).1)
  apply (lt_div_iff₀ hN).mpr
  calc
    _ < x^(1/3:ℝ)*x^(2/3:ℝ) :=
      mul_lt_mul_of_pos_left (pair_norm_lt_two_thirds hx hm) (Real.rpow_pos_of_pos hx₀ _)
    _ = _ := by rw [←Real.rpow_add hx₀,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]

private theorem tinyRow_ui {ξ : GZ} {x δ : ℝ} (hx : 1 < x) (hδ : δ ≤ 1) {m : Pair}
    (hm : m ∈ paperPairs ξ x) : 1 ≤ (x/normI (pairIdeal m))^(1-δ) := by
  apply Real.one_le_rpow _ (by linarith)
  exact (Real.one_le_rpow hx.le (by norm_num : (0:ℝ) ≤ 1/3)).trans (pair_third_ratio_gt hx hm).le


theorem smallThirdRows_card {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z δ : ℝ) (hδ : δ≤1)
    (hx : 1<σ r ξ*σ s ξ) (K : ℕ) (hK : σ r ξ*σ s ξ<(2:ℝ)^K)
    (m : Pair) (hm : m ∈ paperPairs ξ (σ r ξ*σ s ξ)) :
    let x := σ r ξ*σ s ξ
    ((smallThirdRows htr hnm ξ hr hs x z δ m).card : ℝ) ≤
      2*(K:ℝ)*(x/normI (pairIdeal m))^(1-δ) := by
  let x := σ r ξ*σ s ξ
  let U := (x/normI (pairIdeal m))^(1-δ)
  let B := smallThirdRows htr hnm ξ hr hs x z δ m
  have hi := (pair_norm_lt hx hm).1
  obtain ⟨a,ha,hAr,hAs,harea,_⟩ := exists_quotient_balanced_generator htr hnm hr1 hr hs (pairIdeal m) hi
  let E := (quotientBox htr hnm hr hs a).filter (fun η => a*η ∈ B)
  have ha₀ : a ≠ 0 := fun hz => hi (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr hz))
  have himg : E.image (fun η => a*η) = B := by
    ext β
    rw [Finset.mem_image]
    constructor
    · rintro ⟨η,hη,rfl⟩
      exact (Finset.mem_filter.mp hη).2
    · intro hβ
      have hdd : pairIdeal m ∣ prin β := (Finset.mem_filter.mp
        (Finset.mem_filter.mp hβ).1).2.2.2.1
      have hmem : β ∈ prin a := by
        rw [ha]
        exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdd)
      obtain ⟨η,rfl⟩ := Ideal.mem_span_singleton.mp hmem
      have hb : a*η ∈ strictBox htr hnm hr hs :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).1
      exact ⟨η,Finset.mem_filter.mpr
        ⟨(mem_quotientBox htr hnm hr hs hAr hAs).mpr hb,hβ⟩,rfl⟩
  have hBC : E.card = B.card := by
    rw [←himg,Finset.card_image_of_injOn (fun η _ γ _ hg => mul_left_cancel₀ ha₀ hg)]
  have hU : 1 ≤ U := tinyRow_ui hx hδ hm
  have hN := normI_ge_one hi
  have hareaK : σ r ξ/σ r a*(σ s ξ/|σ s a|) < (2:ℝ)^K := by
    rw [harea]
    have hle := div_le_self (zero_le_one.trans hx.le) hN
    exact hle.trans_lt hK
  have hEc := signed_small_norm_box_count (orient false (σ s a)) htr hnm (div_pos hr hAr) (div_pos hs hAs)
    (zero_lt_one.trans_le hU) K hareaK E (by
      intro η hη
      obtain ⟨hQ,hηB⟩ := Finset.mem_filter.mp hη
      rw [quotientBox,dite_eq_left hAr,dite_eq_left hAs] at hQ
      obtain ⟨h1,h2,h3,h4⟩ := (mem_signedStrictBox _ htr hnm _ _).mp hQ
      refine ⟨h1,h2.le,h3,h4.le,?_⟩
      have hprod : prin (a*η) = pairIdeal m * prin η := by
        change Ideal.span ({a*η}:Set GZ) = _
        rw [←Ideal.span_singleton_mul_span_singleton,←ha]
        rfl
      have hd : pairIdeal m ∣ prin (a*η) := ⟨_,hprod⟩
      have he : quotI (prin (a*η)) (pairIdeal m) = prin η :=
        mul_left_cancel₀ hi ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans hprod)
      have hNu := (Finset.mem_filter.mp hηB).2
      rw [he,norm_prin_axis (orient false (σ s a)) htr hnm h1.le h3.le] at hNu
      exact hNu)
  have hc' : (B.card:ℝ) ≤ (K:ℝ)*((⌊U⌋₊:ℝ)+1) := by
    rw [←hBC]
    exact_mod_cast hEc
  change (B.card:ℝ) ≤ _
  refine hc'.trans ?_
  have hfloor := Nat.floor_le (zero_le_one.trans hU)
  nlinarith only [mul_le_mul_of_nonneg_left (show (⌊U⌋₊:ℝ)+1 ≤ 2*U by linarith) (Nat.cast_nonneg K)]

private theorem third_ratio_decay {ξ : GZ} {x δ : ℝ} (hx : 1< x) (hδ : 0 ≤ δ)
    {m : Pair} (hm : m ∈ paperPairs ξ x) :
    (x/normI (pairIdeal m))^(1-δ) ≤
      x^(1-δ/3)*((normI m.1)⁻¹*(normI m.2)⁻¹) := by
  have hx₀ := zero_lt_one.trans hx
  have hX : 0 < x^(1/3:ℝ) := Real.rpow_pos_of_pos hx₀ _
  have hy := hX.trans (pair_third_ratio_gt hx hm)
  calc
    _ = (x/normI (pairIdeal m))*(x/normI (pairIdeal m))^(-δ) := by
      rw [sub_eq_add_neg,Real.rpow_add hy,Real.rpow_one]
    _ ≤ (x/normI (pairIdeal m))*(x^(1/3:ℝ))^(-δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX
        (pair_third_ratio_gt hx hm).le (neg_nonpos.mpr hδ)) hy.le
    _ = _ := by
      rw [show 1-δ/3 = 1+(1/3)*(-δ) by ring, Real.rpow_add hx₀, Real.rpow_one,
        ←Real.rpow_mul hx₀.le, pairIdeal,normI_mul,div_eq_mul_inv,mul_inv]
      ring


theorem smallThirdRows_total {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z δ : ℝ) (hδ₀ : 0≤δ) (hδ₁ : δ≤1)
    (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ m ∈ paperPairs ξ x, ((smallThirdRows htr hnm ξ hr hs x z δ m).card:ℝ)) ≤
      128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-δ/3) := by
  let x := σ r ξ*σ s ξ
  let H := (3+1/Real.log 2)*(1+Real.log x)
  let B := bounded x
  let f (m : Pair) : ℝ := (normI m.1)⁻¹*(normI m.2)⁻¹
  have hx₀ := zero_lt_one.trans hx
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hx.le
  have hH : 0≤ H := by dsimp [H]; positivity
  have hB (a : Id) (ha : a ∈ B) : a≠⊥ ∧ normI a≤ x := (mem_bounded hx₀.le).mp ha
  have hnon (a : Id) (ha : a ∈ B) : 0 ≤ (normI a)⁻¹ :=
    inv_nonneg.mpr (zero_le_one.trans (normI_ge_one (hB a ha).1))
  have hsH : (∑ a ∈ B,(normI a)⁻¹) ≤ 8*H := by
    have hs' := harmonic_ideal htr hnm hr1 hx.le B hB
    dsimp [H]
    linarith only [hs']
  have hprod :
      (∑ m ∈ paperPairs ξ x,f m) ≤ (8*H)^2 := by
    calc
      _ ≤ ∑ m ∈ B.product B,f m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro m hm _
        obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
        exact mul_nonneg (hnon _ h1) (hnon _ h2)
      _ = (∑ a ∈ B,(normI a)⁻¹)^2 := by
        have hp := Finset.sum_product B B f
        change (∑ m ∈ B.product B, f m) = _ at hp
        rw [hp,pow_two,Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact (Finset.mul_sum B (fun b => (normI b)⁻¹) (normI a)⁻¹).symm
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg hnon) hsH 2
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx.le
  have hk : (K:ℝ) ≤ H := by
    change (K:ℝ)+1 ≤ H at hK'
    linarith
  let S := paperPairs ξ x
  change (∑ m ∈ S, ((smallThirdRows htr hnm ξ hr hs x z δ m).card:ℝ)) ≤ _
  have hX := Real.rpow_nonneg hx₀.le (1-δ/3)
  calc
    _ ≤ ∑ m ∈ S, (2*(K:ℝ)*x^(1-δ/3))*f m := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      apply (smallThirdRows_card htr hnm hr1 ξ hr hs z δ hδ₁ hx K hK m hm).trans
      have hdecay := mul_le_mul_of_nonneg_left (third_ratio_decay hx hδ₀ hm)
        (show 0≤2*(K:ℝ) by positivity)
      simpa only [f,mul_assoc] using hdecay
    _ = (2*(K:ℝ)*x^(1-δ/3))*(∑ m ∈ S,f m) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2*(K:ℝ)*x^(1-δ/3))*(8*H)^2 :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (2*H*x^(1-δ/3))*(8*H)^2 := by gcongr
    _ = _ := by dsimp only [H]; ring


noncomputable def paperThirdSlack (x : ℝ) : ℝ := (Real.sqrt (Real.log x))⁻¹

theorem paper_third_absorb_logs :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x →
      0 ≤ paperThirdSlack x ∧ paperThirdSlack x ≤ 1/2 ∧
      128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-paperThirdSlack x/3) ≤
        x^(1-paperThirdSlack x/4) := by
  let C : ℝ := 128*(3+1/Real.log 2)^3
  let b : ℝ := 12^7 * (Nat.factorial 7 : ℝ)
  let T : ℝ := max 2 (8*C*b)
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT : (2:ℝ) ≤ T := le_max_left _ _
  let X : ℝ := Real.exp (T^2)
  have hX : 1 < X := by
    apply Real.one_lt_exp_iff.mpr
    exact pow_pos (by linarith) _
  refine ⟨X,hX,?_⟩
  intro x hx
  have hx₀ : 0 < x := (zero_lt_one.trans hX).trans_le hx
  have hlog : T^2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (T^2)) hx
    rwa [Real.log_exp] at h
  let t : ℝ := Real.sqrt (Real.log x)
  have hlog₀ : 0 ≤ Real.log x := (sq_nonneg _).trans hlog
  have htsq : t^2 = Real.log x := Real.sq_sqrt hlog₀
  have hTt : T ≤ t := by
    apply (pow_le_pow_iff_left₀ (show 0≤ T by linarith) (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
    rwa [htsq]
  have ht : 2 ≤ t := hT.trans hTt
  have ht₀ : 0 < t := by linarith
  let δ := paperThirdSlack x
  have hδ : δ=t⁻¹ := rfl
  change 0≤δ ∧ δ≤1/2 ∧ _
  refine ⟨by rw [hδ]; positivity,?_,?_⟩
  · rw [hδ,←one_div,div_le_div_iff₀ ht₀ (by norm_num)]
    norm_num
    linarith
  change C*(1+Real.log x)^3*x^(1-δ/3) ≤ x^(1-δ/4)
  have he : C*(1+Real.log x)^3 ≤ Real.exp (t/12) := by
    have ht2 : 1 ≤ t^2 := by nlinarith only [sq_nonneg (t-2),ht]
    have hfac : 0 < (Nat.factorial 7 : ℝ) := by exact_mod_cast Nat.factorial_pos 7
    have hf := mul_le_mul_of_nonneg_right ((le_max_right 2 (8*C*b)).trans hTt)
      (pow_nonneg ht₀.le 6)
    calc
      _ ≤ C*(2*t^2)^3 := by
        rw [←htsq]
        apply mul_le_mul_of_nonneg_left _ hC
        exact pow_le_pow_left₀ (by positivity) (by linarith only [ht2]) 3
      _ = 8*C*t^6 := by ring
      _ ≤ (t/12)^7/(Nat.factorial 7 : ℝ) := by
        rw [div_pow]
        apply (le_div_iff₀ hfac).mpr
        apply (le_div_iff₀ (by norm_num : 0 < (12:ℝ)^7)).mpr
        calc
          _ = (8*C*b)*t^6 := by dsimp only [b]; ring
          _ ≤ t*t^6 := hf
          _ = t^7 := by ring
      _ ≤ _ := Real.pow_div_factorial_le_exp (t/12) (by positivity) 7
  have htphase : δ/12*Real.log x = t/12 := by
    rw [hδ,←htsq]
    field_simp
  calc
    _ ≤ Real.exp (t/12) * x^(1-δ/3) :=
      mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx₀.le _)
    _ = _ := by
      rw [Real.rpow_def_of_pos hx₀,Real.rpow_def_of_pos hx₀,←Real.exp_add]
      congr 1
      linear_combination -htphase


theorem primeTripleRowsAbove_bound {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z δ : ℝ) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2)
    (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ m ∈ paperPairs ξ x, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)) ≤
      (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
        128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-δ/3) := by
  let x := σ r ξ*σ s ξ
  let B := ∑ m ∈ paperPairs ξ x, ((smallThirdRows htr hnm ξ hr hs x z δ m).card:ℝ)
  let R := ∑ m ∈ paperPairs ξ x, ((retainedRows htr hnm ξ hr hs x z δ m).card:ℝ)
  let M := ∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β
  have hsplit : B+R = ∑ m ∈ paperPairs ξ x, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ) := by
    dsimp only [B,R]
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    exact_mod_cast primeTripleRowsAbove_partition htr hnm ξ hr hs x z δ m
  have hB : B ≤ 128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-δ/3) :=
    smallThirdRows_total htr hnm hr1 ξ hr hs z δ hδ₀ (by linarith) hx
  have hR₀ : 0≤ R := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hdom : (1-δ)*R ≤ M := retainedRows_le_switched htr hnm ξ hr hs z δ hx
  have hcoef : 1≤(1+2*δ)*(1-δ) := by
    nlinarith only [mul_nonneg hδ₀ (show 0≤1-2*δ by linarith)]
  have hR : R≤(1+2*δ)*M := calc
    _ = 1*R := (one_mul _).symm
    _ ≤ ((1+2*δ)*(1-δ))*R := mul_le_mul_of_nonneg_right hcoef hR₀
    _ = (1+2*δ)*((1-δ)*R) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hdom (by positivity)
  change _ ≤ (1+2*δ)*M + _
  rw [←hsplit]
  linarith only [hB,hR]


theorem paper_small_third_eventual {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      (∑ m ∈ paperPairs ξ x, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)) ≤
        (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
          x^(1-δ/4) := by
  obtain ⟨X,hX,habs⟩ := paper_third_absorb_logs
  refine ⟨X,hX,?_⟩
  intro ξ hr hs z hx
  obtain ⟨hδ₀,hδ₁,hA⟩ := habs _ hx
  exact (primeTripleRowsAbove_bound htr hnm hr1 ξ hr hs z _ hδ₀ hδ₁ (hX.trans_le hx)).trans
    (add_le_add_right hA _)


noncomputable def orderedPrimeTripleRowsAbove {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (m : Pair) : Finset GZ :=
  (primeTripleRowsAbove htr hnm ξ hr hs z m).filter (fun β =>
    normI m.2 ≤ normI (quotI (prin β) (pairIdeal m)))

theorem paper_ordered_small_third_eventual {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      (∑ m ∈ paperPairs ξ x, ((orderedPrimeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)) ≤
        (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
          x^(1-δ/4) := by
  obtain ⟨X,hX,hbound⟩ := paper_small_third_eventual htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs z hx
  apply LE.le.trans _ (hbound ξ hr hs z hx)
  refine Finset.sum_le_sum (fun m _ => ?_)
  exact_mod_cast Finset.card_filter_le _ _


noncomputable def paperSigmaOnePairs (ξ : GZ) (x : ℝ) : Finset Pair :=
  (paperPairs ξ x).filter (fun m => ¬ m.1 ∣ prin ξ ∧ ¬ m.2 ∣ prin ξ)

theorem paper_sigma_one_above_bound {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      (∑ m ∈ paperSigmaOnePairs ξ x, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)) ≤
        (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
          x^(1-δ/4) := by
  obtain ⟨X,hX,hbound⟩ := paper_small_third_eventual htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs z hx
  apply LE.le.trans _ (hbound ξ hr hs z hx)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)

end Zsqrt3Chen.HinzSwitch

end
