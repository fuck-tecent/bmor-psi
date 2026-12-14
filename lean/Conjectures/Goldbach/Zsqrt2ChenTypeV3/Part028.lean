import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part027
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Abel
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part026

/-! Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen.Part028
(614d6d9b1, Apache-2.0).

The Rosser main term uses the model weights. Safe targets allow recovery of the
reciprocal totient on all retained paths. -/

section
namespace RootTwoDot.HinzRosserMainRecurrence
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

omit [Monoid M] in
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
    cases even || !(stop (d*p) p)
    · simp [ih]
    · simp only [ite_true,List.map_map,Function.comp_def,signedMass_cons,sum_mul_left,←ih]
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
    cases even || !(stop (d*p) p)
    · simp [←ih,breachMass,signedMass]; ring
    · simp only [ite_true,List.map_map,Function.comp_def,←ih,breachMass,signedMass_cons]
      have hmaps :
          ((firstBreaches stop (!even) (d*p) L).map
            (fun s => -(w p) * signedMass w s.1 * exactMass w s.2)).sum =
            -(w p)*(exactMass w L-prunedMass w stop (!even) (d*p) L) := by
        simp_rw [mul_assoc]
        rw [sum_mul_left,ih (!even) (d*p)]
        rfl
      rw [hmaps]
      ring

end RootTwoDot.HinzRosserMainRecurrence

end

section
namespace RootTwoDot.HinzSieveTailMass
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

/-- Keep the local density strictly below one, even at the prime above two.
On the sieving support of a safe target this is the usual reciprocal totient. -/
noncomputable def directDensity (p : Id) : ℝ := (sieveNorm p-1)⁻¹

theorem directDensity_sub_pos {p : Id} (_hp : Prime p) : 0<1-directDensity p := by
  have hh := three_le_sieveNorm p
  unfold directDensity
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))

theorem positive_exactMass (L : List Id) (hP : ∀ p∈L,Prime p) :
    0<exactMass directDensity L := by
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



theorem primeWindow_normalized_upper {r s y x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hy : 2<y) (hyx : y≤x) (A B : List Id) (hA : A.Nodup)
    (hP : ∀ p∈A++B,Prime p)
    (hR : ∀ p∈A,y≤normI p ∧ normI p≤x) :
    primeWindowMass directDensity B A / exactMass directDensity (A++B) ≤
      (Real.log x/Real.log y)*(1+sieveDensityConstant r s/Real.log y)-1 := by
  have hposB := positive_exactMass B (fun p hp=>hP p (List.mem_append.mpr (Or.inr hp)))
  have hposA := positive_exactMass A (fun p hp=>hP p (List.mem_append.mpr (Or.inl hp)))
  have hpos := positive_exactMass (A++B) hP
  have he : primeWindowMass directDensity B A / exactMass directDensity (A++B) =
      (exactMass directDensity A)⁻¹-1 := by
    rw [primeWindowMass_telescope,exactMass_append]
    field_simp [hposA.ne',hposB.ne']
  rw [he,reciprocal_mass_of_list A hA]
  exact sub_le_sub_right (sieve_dimension_ratio_inclusive ht hn hr hy hyx A.toFinset
    (fun p hp=>⟨hP p (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hp))),
      hR p (List.mem_toFinset.mp hp)⟩)) 1

end RootTwoDot.HinzSieveTailMass

end

section
namespace RootTwoDot.HinzRosserBreachSupport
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
    ∃ p∈P,D<size (d*P.prod)*(size p)^2 := by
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
    (h : (P,T)∈firstBreaches (normStop size D) true 1 L) : 2≤P.length := by
  have hne := breach_nonempty_of_mem h
  have hpar := (breach_prefix_properties h).2.2
  have hp : 0<P.length := List.length_pos_iff.mpr hne
  simp only [ite_true] at hpar
  omega

private theorem prod_norm_le {size : M→*ℝ} (hs : ∀ d,0≤size d)
    {Z : ℝ} (hZ : 0≤Z) {P : List M} (hp : ∀ p∈P,size p≤Z) :
    size P.prod≤Z^P.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.prod_cons,map_mul,List.length_cons,pow_succ]
    rw [mul_comm (Z^P.length)]
    exact mul_le_mul (hp p (by simp)) (ih (fun q h=>hp q (by simp [h]))) (hs _) hZ



theorem lower_no_breach_of_level (size : M→*ℝ) (hs : ∀ d,0≤size d) {D Z : ℝ}
    (hZ : 0≤Z) {L P T : List M} (hL : ∀ d∈L,size d≤Z)
    (hD : Z^(P.length+2)≤D) :
    (P,T)∉firstBreaches (normStop size D) true 1 L := by
  intro hb
  obtain ⟨p,hp,hd⟩ := norm_breach_last size D hb
  have hsub := (breach_prefix_properties hb).1
  have hP : ∀ q∈P,size q≤Z := fun q hq=>hL q (hsub.subset hq)
  have hprod := prod_norm_le hs hZ hP
  have hq : (size p)^2≤Z^2 := by
    rw [pow_two,pow_two]
    exact mul_le_mul (hP p hp) (hP p hp) (hs p) hZ
  have hle := mul_le_mul hprod hq (sq_nonneg _) (pow_nonneg hZ _)
  rw [one_mul] at hd
  rw [←pow_add] at hle
  exact (not_lt_of_ge (hle.trans hD)) hd

end RootTwoDot.HinzRosserBreachSupport

end

section
namespace RootTwoDot.HinzRosserPositiveLoss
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

private theorem list_prod_nonneg {L : List ℝ} (h : ∀ a∈L,0≤a) : 0≤L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.prod_cons]
    exact mul_nonneg (h a (by simp)) (ih (fun b hb=>h b (by simp [hb])))

theorem positiveLoss_nonnegative {w : M→ℝ} {stop : M→M→Bool} {L : List M}
    (hw : ∀ p∈L,0≤w p ∧ w p≤1) {row : List M×List M}
    (hr : row∈firstBreaches stop true (1:M) L) : 0≤positiveLoss w row := by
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

end RootTwoDot.HinzRosserPositiveLoss

end

section
namespace RootTwoDot.HinzRosserActualMain
open HinzRosserPruning HinzRosserMainRecurrence HinzRosserFirstBreach HinzRosserPositiveLoss
open HinzIdealRosser HinzRosserPrimeBox HinzSieveTailMass
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem directDensity_phi_prod {L : List Id} (hL : L.Nodup) (hP : ∀ p∈L,Prime p)
    (h3 : ∀ p∈L, 3 ≤ normI p) :
    (L.map directDensity).prod=(phi L.prod:ℝ)⁻¹ := by
  obtain ⟨hn,he⟩ := list_prime_product hP
  have hsf : sf L.prod := by unfold sf; rw [he]; simpa using hL
  rw [squarefree_phi_product L.prod hn hsf,he,Nat.cast_prod]
  rw [Finset.prod_coe_sort ((L : Multiset Id).toFinset) (fun p : Id => (↑(Nat.card (GZ ⧸ p)-1):ℝ))]
  have hset : (L : Multiset Id).toFinset=L.toFinset := rfl
  rw [hset,← Finset.prod_inv_distrib,List.prod_toFinset _ hL]
  have hrow (p : Id) (hp : p∈L) :
      directDensity p = (↑(Nat.card (GZ ⧸ p)-1):ℝ)⁻¹ := by
    rw [directDensity, sieveNorm_eq_of_three_le (h3 p hp)]
    unfold normI
    have hN : 1≤Nat.card (GZ ⧸ p) := by
      have hh := h3 p hp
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
  let : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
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
    exact ih (fun q hq=>hP q (by simp [hq]))

theorem prunedMass_actual_phi {ξ : GZ} {L : List Id} (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p ∧ ¬p∣prin ξ) (hSafe : Safe ξ) (D : ℝ) :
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
  rw [ite_eq_left (allowed_list_coprime hPrime),hF.2]
  have hh : (R : Multiset Id).Nodup := by simpa using hn
  rw [ite_eq_left hh,directDensity_phi_prod hn (fun p hp=>(hPrime p hp).1)
    (fun p hp=>hSafe.three_le_norm (hPrime p hp).1 (hPrime p hp).2)]
  rfl

theorem actual_direct_sieve_loss_formula (ξ : GZ) (hSafe : Safe ξ) {z D : ℝ} (hz : 0≤z) :
    let L := rosserPrimes ξ z
    ∑ d∈idealSupport D L,muI d*(if coprimeResidue ξ d then (phi d:ℝ)⁻¹ else 0) =
      exactMass directDensity L -
        ((firstBreaches (normStop idealSize D) true 1 L).map (positiveLoss directDensity)).sum := by
  have hL : (rosserPrimes ξ z).Nodup := (List.mergeSort_perm ((paperSmallPrimes ξ z).toList)
    (fun p q=>decide (normI q≤normI p))).nodup_iff.mpr (Finset.nodup_toList _)
  have hP (p : Id) (hp : p∈rosserPrimes ξ z) : Prime p ∧ ¬p∣prin ξ := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (mem_rosserPrimes.mp hp)
    exact ⟨((mem_lemma2SmallPrimes hz).mp h1).1,h2⟩
  dsimp only
  rw [←prunedMass_actual_phi hL hP hSafe D]
  exact lower_main_exact_subtract _ _ _

end RootTwoDot.HinzRosserActualMain

end
