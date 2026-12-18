import Conjectures.Goldbach.FfsumOdd.JetCells
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.CriticalEnergy
import Conjectures.Goldbach.FfsumOdd.CriticalBilinear

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFUnitWindows in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFNonunit

/-!
The loss of allowing nonunits at B is at most one per
omitted member, uniformly in the bounded test. This keeps
the prime intervals independent of the roughness parameter.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [CommGroup G] [Fintype G] {g : Poly} {j : ℕ}

theorem mean_abs_le (f : G → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    |(∑ t : G, f t) / (Nat.card G:ℝ)| ≤ 1 := by
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (Nat.card G) : 0 ≤ (Nat.card G:ℝ))]
  refine (div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mpr ?_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => hf t).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_one,one_mul]

theorem slot_filtered (hg : g.Monic) (q : Hayes g j →* G) (hq : Function.Surjective q)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i)
    (f : G → ℝ) (hf : ∀ t, |f t| ≤ 1) (w : (ι → Poly) → ℝ)
    (hw : ∀ x, ∀ hx : x ∈ slots D, ∀ hc : IsCoprime (slotProduct x) g,
      w x = f (q (mixedRayAt (𝓚) j g ⟨_,(slot_degree hx).1,hc⟩))) :
    |(∑ x ∈ slots D, if IsCoprime (slotProduct x) g then w x else 0) -
      ((slots D).card:ℝ)/(Nat.card G:ℝ) * ∑ t : G, f t| ≤
      slotError g j D * Real.sqrt (Nat.card G:ℝ) +
        ∑ x ∈ slots D, if IsCoprime (slotProduct x) g then 0 else (1:ℝ) := by
  have h : (∑ x ∈ slots D, if IsCoprime (slotProduct x) g then w x else 0) =
      ∑ t : G, ((classSlots D q t).card:ℝ) * f t := by
    apply Complex.ofReal_injective
    push_cast
    rw [slot_class_sum D q (fun t => (f t:ℂ))]
    refine sum_congr rfl fun x hx => ?_
    by_cases hc : IsCoprime (slotProduct x) g
    · simp [hc,hw x hx hc,onRay,(slot_degree hx).1]
    · simp [hc,onRay]
  rw [h]
  let a := ((unitSlots D g).card:ℝ)
  let b := ((slots D).card:ℝ)
  let u := (∑ t : G, f t) / (Nat.card G:ℝ)
  refine le_trans (abs_sub_le _ (a/(Nat.card G:ℝ) * ∑ t : G, f t) _) (add_le_add ?_ ?_)
  · rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (slot_variation hg q hq D hd))
    intro t _
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf t)
  · have he : a + (∑ x ∈ slots D, if IsCoprime (slotProduct x) g then 0 else (1:ℝ)) = b := by
      unfold a b
      rw [unitSlots,← sum_boole,← sum_add_distrib]
      simp [ite_add_ite]
    have hab : a ≤ b := by
      rw [← he]
      exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by split <;> simp))
    rw [← mul_div_right_comm,← mul_div_right_comm,mul_div_assoc,mul_div_assoc]
    change |a*u-b*u| ≤ _
    rw [← sub_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hab)]
    exact (mul_le_of_le_one_right (neg_nonneg.mpr (sub_nonpos.mpr hab))
      (mean_abs_le f hf)).trans_eq (by linarith)

end
end OddGoldbach

end FFNonunit

section FFShared

/-!
A degree h monic fails to be a unit at a rough modulus
only on the union of the prime divisor events. The bound
retains the roughness cutoff in the exponent.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open UniqueFactorizationMonoid

variable {P B Y : Poly} {h y : ℕ} {T : Finset Poly}

theorem repeated_prime_bound (hp : P.Monic) (hy : y ≤ P.natDegree)
    (ht : T ⊆ monics h) : (T.filter (P ∣ ·)).card ≤ 𝓺^(h-y) := by
  by_cases hl : P.natDegree ≤ h
  · have he : ((monics h).filter (P ∣ ·)).card = 𝓺^(h-P.natDegree) := by
      simpa only [AdjoinRoot.mk_eq_zero] using residue_count hp hl 0
    exact (card_le_card (filter_subset_filter _ ht)).trans
      (he.le.trans (Nat.pow_le_pow_right order_pos (by omega)))
  · have hz : T.filter (P ∣ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro F hF
      obtain ⟨hf,hd⟩ := mem_filter.mp hF
      obtain ⟨hm,he⟩ := mem_monics.mp (ht hf)
      exact hl ((natDegree_le_of_dvd hd hm.ne_zero).trans he.le)
    simp [hz]

theorem shared_factor (hb : B.Monic) (he : ¬IsCoprime B Y) :
    ∃ P ∈ factors B, P ∣ Y := by
  by_contra! hh
  apply he
  have hc (s : Multiset Poly) (ht : ∀ P ∈ s, IsCoprime P Y) : IsCoprime s.prod Y := by
    induction s using Multiset.induction_on with
    | empty => rw [Multiset.prod_zero]; exact isCoprime_one_left
    | @cons P s ih =>
      rw [Multiset.prod_cons]
      exact (ht P (Multiset.mem_cons_self _ _)).mul_left
        (ih fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ))
  rw [← monic_factorization hb]
  exact hc _ fun P hp => (irreducible_of_normalized_factor _ hp).coprime_iff_not_dvd.mpr
    (hh P (Multiset.mem_toFinset.mpr hp))

theorem nonunit_bound (hb : B.Monic) (hr : rough y B) (ht : T ⊆ monics h) :
    (T.filter fun Y => ¬IsCoprime B Y).card ≤ B.natDegree * 𝓺^(h-y) := by
  have hs : (T.filter fun Y => ¬IsCoprime B Y) ⊆
      (factors B).biUnion fun P => T.filter (P ∣ ·) := by
    intro Y hY
    obtain ⟨hy,he⟩ := mem_filter.mp hY
    obtain ⟨P,hP,hp⟩ := shared_factor hb he
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨hy,hp⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 𝓺^(h-y)) ?_).trans ?_
  · intro P hp
    obtain ⟨hm,hi,hd⟩ := (mem_factors hb.ne_zero).mp hp
    exact repeated_prime_bound hm (le_of_not_gt (fun hl =>
      hr P (mem_primeSet.mpr ⟨hm,hi,hl.le⟩) hd)) ht
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _
      ((Multiset.toFinset_card_le _).trans (factors_size hb.ne_zero))

def missed (B Y : Poly) : ℝ := if IsCoprime B Y then 0 else 1

theorem missed_bound (hb : B.Monic) (hr : rough y B) (ht : T ⊆ monics h) :
    ∑ Y ∈ T, missed B Y ≤ (B.natDegree:ℝ) * (𝓺:ℝ)^(h-y) := by
  have he : ∑ Y ∈ T, missed B Y = ((T.filter fun Y => ¬IsCoprime B Y).card:ℝ) := by
    rw [← sum_boole]
    simp [missed]
  rw [he]
  exact_mod_cast nonunit_bound hb hr ht

end
end OddGoldbach

end FFShared

section FFCleanShift

/-!
Each nonunit at B can be removed once after the product with
the residual factor. Auxiliary residues remain unrestricted.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

def ifUnit (B Y : Poly) (a : ℝ) : ℝ := if IsCoprime B Y then a else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j d : ℕ} {B I : Poly}
theorem slot_usable [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot I)]
    (hb : B.Monic) (hs : Squarefree B) (hi : I.Monic) (hc : IsCoprime B I)
    (D : ι → ℕ) (hd : ∀ i, I.natDegree < D i) {R : Poly} (hr : R.Monic)
    (w : Obs B I j → ℝ) (hw : ∀ t, |w t| ≤ 1) :
    |(∑ x ∈ slots D, ifUnit B (slotProduct x * R) (w (obs B I j (slotProduct x * R)))) -
      ((slots D).card:ℝ)/(Nat.card (ObsUnit B I j):ℝ) *
        ∑ t : ObsUnit B I j, w (t.1 * focus B j R,t.2.val * AdjoinRoot.mk I R)| ≤
        tableCost B I j D + ∑ x ∈ slots D, missed B (slotProduct x * R) := by
  let f (t : ObsUnit B I j) := w (t.1 * focus B j R,t.2.val * AdjoinRoot.mk I R)
  by_cases h : IsCoprime B R
  · let z (x : ι → Poly) := w (obs B I j (slotProduct x * R))
    have hz (x) (hx : x ∈ slots D) (c : IsCoprime (slotProduct x) (B^2*I)) :
        z x = f (obsQuot B I j (mixedRayAt (𝓚) j (B^2*I) ⟨_,(slot_degree hx).1,c⟩)) := by
      unfold z f
      rw [obs_mul _ (slot_degree hx).1 hr (full_unit.mp c.symm).1 h,obs_value j (slot_degree hx).1 c]
      simp only [residueUnit_val]
    have bound := slot_filtered ((hb.pow 2).mul hi) _ (obs_onto hs hc j)
      D (fun i => Nat.zero_lt_of_lt (hd i)) f (fun _ => hw _) z hz
    have he (x) (hx : x ∈ slots D) : IsCoprime (slotProduct x) (B^2*I) ↔
        IsCoprime B (slotProduct x*R) := by
      rw [isCoprime_comm,full_unit,IsCoprime.mul_right_iff,
        and_iff_left h,and_iff_left (rough_small (slot_rough hd hx) hi le_rfl).symm]
    have ha : (∑ x ∈ slots D, ifUnit B (slotProduct x*R) (z x)) =
        ∑ x ∈ slots D, if IsCoprime (slotProduct x) (B^2*I) then z x else 0 := by
      exact sum_congr rfl fun x hx => by simp only [ifUnit,he x hx]
    have hb' : (∑ x ∈ slots D, missed B (slotProduct x*R)) =
        ∑ x ∈ slots D, if IsCoprime (slotProduct x) (B^2*I) then 0 else (1:ℝ) :=
      sum_congr rfl fun x hx => by simp only [missed,he x hx]
    change |(∑ x ∈ slots D, ifUnit B (slotProduct x*R) (z x)) - _| ≤ _
    rw [ha,hb']
    exact bound
  · have he : 0 ≤ tableCost B I j D := by unfold tableCost slotError; positivity
    simp only [ifUnit,missed,IsCoprime.mul_right_iff,h,and_false,ite_false,sum_const_zero,
      zero_sub,abs_neg,sum_const,nsmul_eq_mul,mul_one]
    rw [← mul_div_right_comm,mul_div_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (mean_abs_le f (fun _ => hw _))).trans
      (le_add_of_nonneg_left he)

theorem average_usable [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot I)]
    (hb : B.Monic) (hs : Squarefree B) (hi : I.Monic) (hc : IsCoprime B I)
    (D : ι → ℕ) (hd : ∀ i, I.natDegree < D i) (hle : I.natDegree ≤ d)
    (w : Obs B I j → ℝ) (hw : ∀ t, |w t| ≤ 1) :
    |(∑ R ∈ monics d, ∑ x ∈ slots D, ifUnit B (slotProduct x*R) (w (obs B I j (slotProduct x * R)))) -
      ((slots D).card:ℝ) * (𝓺:ℝ)^d / (Nat.card (Obs B I j):ℝ) * ∑ t : Obs B I j, w t| ≤
        (𝓺:ℝ)^d * tableCost B I j D + ∑ R ∈ monics d, ∑ x ∈ slots D, missed B (slotProduct x*R) := by
  rw [← residual_constant hb hi hle _ j,mul_assoc,
    ← residual_average hi hle (focus B j) w,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun R hR => slot_usable hb hs hi hc D hd (mem_monics.mp hR).1 w hw)).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_monics,Nat.cast_pow]

end
end OddGoldbach

end FFCleanShift

section FFProfiles

/-!
Integer boxes of pairwise separated prime degrees. For total degree
h use t = h / blockSize m. With t large, all residual degrees are
strictly below all slot degrees. Both t and the number of choices
in each interval grow linearly with h for fixed m.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows

def step {m : ℕ} (i : Fin m) : ℕ := 4*(m+1)+2*i.val

def blockSize (m : ℕ) : ℕ := 2*(m+1)+∑ i : Fin m, step i

def profiles (m t : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i => Ico (step i*t) (step i*t+t)

def rest {m : ℕ} (h : ℕ) (D : Fin m → ℕ) := h-∑ i, D i

def cap (m t : ℕ) := 6*(m+1)*t

structure Fit (m t h : ℕ) : Prop where
  positive : 0 < t
  floor : blockSize m * t ≤ h
  ceil : h ≤ blockSize m * t + t

variable {m t h : ℕ} {D G : Fin m → ℕ}

theorem fit (m h : ℕ) (hh : blockSize m ^ 2 ≤ h) : Fit m (h / blockSize m) h := by
  have hp : 0 < blockSize m := by unfold blockSize; omega
  have he : blockSize m ≤ h / blockSize m := (Nat.le_div_iff_mul_le hp).mpr (by
    rwa [← pow_two])
  exact ⟨by omega,Nat.mul_div_le h _,by
    have hs := Nat.mod_add_div h (blockSize m)
    have ht := Nat.mod_lt h hp
    omega⟩

theorem profiles_card (m t : ℕ) : (profiles m t).card = t^m := by
  simp [profiles,Fintype.card_piFinset,Nat.card_Ico]

theorem mem_profiles : D ∈ profiles m t ↔ ∀ i, step i*t ≤ D i ∧ D i < step i*t+t := by
  simp only [profiles,Fintype.mem_piFinset,mem_Ico]

theorem sep (hd : D ∈ profiles m t) (hg : G ∈ profiles m t)
    {i k : Fin m} (hi : i < k) : D i < G k := by
  have hs : step i+1 ≤ step k := by unfold step; omega
  exact ((mem_profiles.mp hd i).2.trans_le (by
    simpa [add_mul] using Nat.mul_le_mul_right t hs : step i*t+t ≤ step k*t)).trans_le
    (mem_profiles.mp hg k).1

theorem separate (hd : D ∈ profiles m t) (hg : G ∈ profiles m t)
    {i k : Fin m} (hi : D i = G k) : i = k := by
  rcases lt_trichotomy i k with h|h|h
  · exact False.elim ((sep hd hg h).ne hi)
  · exact h
  · exact False.elim ((sep hg hd h).ne hi.symm)

theorem slot_lengths (hd : D ∈ profiles m t) (i : Fin m) :
    4*(m+1)*t ≤ D i ∧ D i ≤ cap m t := by
  obtain ⟨hl,hu⟩ := mem_profiles.mp hd i
  refine ⟨(Nat.mul_le_mul_right t (Nat.le_add_right _ _)).trans hl,hu.le.trans ?_⟩
  rw [cap,← Nat.succ_mul]
  exact Nat.mul_le_mul_right t (by unfold step; omega)

theorem remainder (hh : Fit m t h) (hd : D ∈ profiles m t) :
    t ≤ rest h D ∧ rest h D ≤ 3*(m+1)*t ∧ (∑ i, D i)+rest h D = h := by
  have lo : ∑ i : Fin m, step i*t ≤ ∑ i, D i :=
    sum_le_sum (fun i _ => (mem_profiles.mp hd i).1)
  have hi : ∑ i, D i ≤ ∑ i : Fin m, (step i*t+t) :=
    sum_le_sum (fun i _ => (mem_profiles.mp hd i).2.le)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hi
  have hb (k : ℕ) : k*(m+1)*t = k*(m*t)+k*t := by ring
  have he : blockSize m*t = 2*(m*t)+2*t+∑ i : Fin m, step i*t := by
    rw [blockSize,add_mul,hb,← sum_mul]
  obtain ⟨_,hf,hc⟩ := hh
  rw [hb]
  unfold rest
  omega

theorem rest_lt (hh : Fit m t h) (hd : D ∈ profiles m t) (hg : G ∈ profiles m t)
    (i : Fin m) : rest h D < G i := by
  refine (remainder hh hd).2.1.trans_lt (lt_of_lt_of_le ?_ (slot_lengths hg i).1)
  exact Nat.mul_lt_mul_of_pos_right (by omega) hh.positive

end Windows

end
end OddGoldbach

end FFProfiles

section FFUniqueProfile

/-!
Unique recovery of a slot tuple and its profile, including
the unspecified residual factor. This also gives squarefreeness
when the residual factor is irreducible.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows

variable {m t h : ℕ} {D G : Fin m → ℕ} {x y : Fin m → Poly} {R T : Poly}

theorem slot_coprime_rest (hh : Fit m t h) (hd : D ∈ profiles m t) (hg : G ∈ profiles m t)
    (hx : x ∈ slots D) (ht : monicAt (rest h G) T) (i : Fin m) : IsCoprime (x i) T := by
  obtain ⟨_,hi,he⟩ := mem_slots.mp hx i
  exact hi.coprime_iff_not_dvd.mpr fun h' => (rest_lt hh hg hd i).not_ge (by
    simpa only [he,ht.2] using natDegree_le_of_dvd h' ht.1.ne_zero)

theorem slot_unique (hh : Fit m t h) (hd : D ∈ profiles m t) (hg : G ∈ profiles m t)
    (hx : x ∈ slots D) (hy : y ∈ slots G) (ht : monicAt (rest h G) T)
    (he : slotProduct x * R = slotProduct y * T) : x = y ∧ D = G ∧ R = T := by
  have heq : x = y := by
    funext i
    obtain ⟨hp,hi,hdx⟩ := mem_slots.mp hx i
    by_contra hn
    have hq : IsCoprime (x i) (slotProduct y) := by
      apply IsCoprime.prod_right
      intro k _
      obtain ⟨hm,hk,hdy⟩ := mem_slots.mp hy k
      refine hi.coprime_iff_not_dvd.mpr fun h => ?_
      have pe := eq_of_monic_of_associated hp hm (hi.associated_of_dvd hk h)
      have ie := separate hd hg (hdx.symm.trans ((congrArg natDegree pe).trans hdy))
      exact hn (ie ▸ pe)
    have hn' := hi.coprime_iff_not_dvd.mp (hq.mul_right (slot_coprime_rest hh hd hg hx ht i))
    rw [← he] at hn'
    exact hn' (dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ i)) R)
  subst y
  exact ⟨rfl,funext fun i => (mem_slots.mp hx i).2.2.symm.trans (mem_slots.mp hy i).2.2,
    mul_left_cancel₀ (slot_degree hx).1.ne_zero he⟩

theorem square_slots (hd : D ∈ profiles m t) (hx : x ∈ slots D) (S : Finset (Fin m)) :
    Squarefree (∏ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    obtain ⟨hp,hi,he⟩ := mem_slots.mp hx i
    have hc : IsCoprime (x i) (∏ k ∈ S, x k) := by
      refine IsCoprime.prod_right fun k hk => hi.coprime_iff_not_dvd.mpr fun h => ?_
      obtain ⟨hm,hki,hd'⟩ := mem_slots.mp hx k
      have pe := eq_of_monic_of_associated hp hm (hi.associated_of_dvd hki h)
      have ie := separate hd hd (he.symm.trans ((congrArg natDegree pe).trans hd'))
      exact hn (ie ▸ hk)
    rw [prod_insert hn,squarefree_mul_iff]
    exact ⟨hc.isRelPrime,hi.squarefree,ih⟩

theorem square_product (hh : Fit m t h) (hd : D ∈ profiles m t) (hx : x ∈ slots D)
    (ht : monicAt (rest h D) R) (hr : Irreducible R) : Squarefree (slotProduct x * R) := by
  have hc : IsCoprime (slotProduct x) R :=
    IsCoprime.prod_left fun i _ => slot_coprime_rest hh hd hd hx ht i
  exact squarefree_mul_iff.mpr ⟨hc.isRelPrime,square_slots hd hx _,hr.squarefree⟩

end Windows

end
end OddGoldbach

end FFUniqueProfile

section FFSample

/-!
Unweighted multiplication samples. All degree choices are
independently varied. Monicity and the fixed degree suffice
for exact disjointness, with no condition of irreducibility
on the residual factors in the right sample.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows

def residualPool (L : ℕ → Finset Poly) : Prop := ∀ d, L d ⊆ monics d

theorem residual_primes : residualPool primes := fun _ => filter_subset _ _
theorem residual_monics : residualPool monics := fun _ => Subset.rfl

def package {m : ℕ} (h : ℕ) (L : ℕ → Finset Poly) (D : Fin m → ℕ) :=
  (L (rest h D) ×ˢ slots D).image (fun p => slotProduct p.2 * p.1)

def sample (m t h : ℕ) (L : ℕ → Finset Poly) :=
  (profiles m t).biUnion (package h L)

variable {m t h : ℕ} {D : Fin m → ℕ} {L : ℕ → Finset Poly} {Y : Poly}

theorem mem_sample :
    Y ∈ sample m t h L ↔ ∃ D ∈ profiles m t, ∃ R ∈ L (rest h D),
      ∃ x ∈ slots D, slotProduct x * R = Y := by
  simp only [sample,mem_biUnion,package,mem_image,mem_product,Prod.exists]
  grind

theorem sample_disjoint (hh : Fit m t h) (hl : residualPool L) :
    (profiles m t : Set (Fin m → ℕ)).PairwiseDisjoint (package h L) := by
  intro D hd G hg hne
  rw [Function.onFun,disjoint_left]
  intro Y hy hz
  obtain ⟨⟨R,x⟩,hr,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨T,y⟩,ht,he⟩ := mem_image.mp hz
  obtain ⟨hT,hy⟩ := mem_product.mp ht
  exact hne (slot_unique hh hd hg (mem_product.mp hr).2 hy
    (mem_monics.mp (hl _ hT)) he.symm).2.1

theorem package_inj (hh : Fit m t h) (hl : residualPool L) (hd : D ∈ profiles m t) :
    Set.InjOn (fun p : Poly × (Fin m → Poly) => slotProduct p.2 * p.1)
      ↑(L (rest h D) ×ˢ slots D) := by
  rintro ⟨R,x⟩ hr ⟨T,y⟩ ht he
  obtain ⟨hT,hy⟩ := mem_product.mp ht
  obtain ⟨rfl,_,rfl⟩ := slot_unique hh hd hd (mem_product.mp hr).2 hy
    (mem_monics.mp (hl _ hT)) he
  rfl

theorem sample_card (hh : Fit m t h) (hl : residualPool L) :
    (sample m t h L).card =
      ∑ D ∈ profiles m t, (L (rest h D)).card * (slots D).card := by
  rw [sample,card_biUnion (sample_disjoint hh hl)]
  refine sum_congr rfl fun D hd => ?_
  rw [package,card_image_of_injOn (package_inj hh hl hd),card_product]

theorem sample_sum (hh : Fit m t h) (hl : residualPool L) (w : Poly → ℝ) :
    ∑ Y ∈ sample m t h L, w Y =
      ∑ D ∈ profiles m t, ∑ R ∈ L (rest h D), ∑ x ∈ slots D, w (slotProduct x * R) := by
  rw [sample,sum_biUnion (sample_disjoint hh hl)]
  refine sum_congr rfl fun D hd => ?_
  rw [package,sum_image (package_inj hh hl hd),sum_product]

theorem sample_property (hh : Fit m t h) (hl : residualPool L) (hy : Y ∈ sample m t h L) :
    monicAt h Y ∧ smoothAt (cap m t) Y := by
  obtain ⟨D,hd,R,hr,x,hx,rfl⟩ := mem_sample.mp hy
  have hs := mem_monics.mp (hl _ hr)
  have hp := slot_degree hx
  have hf : R.natDegree ≤ cap m t :=
    hs.2.le.trans ((remainder hh hd).2.1.trans (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨⟨hp.1.mul hs.1,?_⟩,
    (slot_smooth hx (fun i => (slot_lengths hd i).2)).mul (smoothAt.small hs.1 hf)⟩
  rw [natDegree_mul hp.1.ne_zero hs.1.ne_zero,hp.2,hs.2,(remainder hh hd).2.2]

theorem sample_sub (hh : Fit m t h) (hl : residualPool L) : sample m t h L ⊆ monics h :=
  fun _ hy => mem_monics.mpr (sample_property hh hl hy).1

end Windows

end
end OddGoldbach

end FFSample

section FFSlotFloor

/-!
A finite lower estimate for each degree box. A loss by a
fixed factor of three per slot will suffice.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section


theorem primes_floor (d : ℕ) (hp : 0 < d) :
    𝓺^d ≤ 3 * d * (primes d).card := by
  have h := (prime_formula d hp).2
  have he : 𝓺^(d/2) * 3 ≤ 𝓺^d := by
    refine (Nat.mul_le_mul_left _ order_ge).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right order_pos (by omega)
  rw [mul_assoc]
  omega

namespace Windows

def price (m : ℕ) := 18*(m+1)

variable {m t h : ℕ} {D : Fin m → ℕ}

theorem per_slot (hd : D ∈ profiles m t) (ht : 0 < t) (i : Fin m) :
    𝓺^(D i) ≤ (price m * t) * (primes (D i)).card := by
  obtain ⟨hl,hu⟩ := slot_lengths hd i
  refine (primes_floor _ (lt_of_lt_of_le (by positivity) hl)).trans ?_
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 3 hu).trans_eq ?_)
  unfold cap price
  ring

theorem all_slots (hd : D ∈ profiles m t) (ht : 0 < t) :
    𝓺^(∑ i, D i) ≤ (price m*t)^m * (slots D).card := by
  have he := Finset.prod_le_prod (s := univ) (fun i _ => per_slot hd ht i)
  rw [prod_pow_eq_pow_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
  rw [slots,Fintype.card_piFinset]
  exact he

theorem per_right (hh : Fit m t h) (hd : D ∈ profiles m t) :
    𝓺^h ≤ (price m * t)^m * ((monics (rest h D)).card * (slots D).card) := by
  have he := (remainder hh hd).2.2
  calc
    _ = 𝓺^(∑ i, D i) * 𝓺^(rest h D) := by rw [← pow_add,he]
    _ ≤ (price m*t)^m * (slots D).card * 𝓺^(rest h D) :=
      Nat.mul_le_mul_right _ (all_slots hd hh.positive)
    _ = _ := by rw [card_monics]; ring

theorem per_left (hh : Fit m t h) (hd : D ∈ profiles m t) :
    𝓺^h ≤ (price m * t)^(m+1) * ((primes (rest h D)).card * (slots D).card) := by
  obtain ⟨hl,hu,he⟩ := remainder hh hd
  have hr : 𝓺^(rest h D) ≤ (price m * t) * (primes (rest h D)).card := by
    refine (primes_floor _ (hh.positive.trans_le hl)).trans (Nat.mul_le_mul_right _ ?_)
    refine (Nat.mul_le_mul_left 3 hu).trans ?_
    unfold price
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ = 𝓺^(∑ i, D i) * 𝓺^(rest h D) := by rw [← pow_add,he]
    _ ≤ (price m*t)^m * (slots D).card * ((price m * t) * (primes (rest h D)).card) :=
      Nat.mul_le_mul (all_slots hd hh.positive) hr
    _ = _ := by rw [pow_succ]; ring

end Windows

end
end OddGoldbach

end FFSlotFloor

section FFDensity

/-!
The number of distinct profiles cancels the complete degree
loss of the right sample and all but one degree on the left.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows

variable {m t h : ℕ} {Y B M : Poly}

theorem density (hh : Fit m t h) :
    𝓺^h ≤ price m ^ m * (sample m t h monics).card := by
  have ht : 0 < t := hh.positive
  have he := sum_le_sum (s := profiles m t) (fun _ hd => per_right hh hd)
  rw [sum_const,profiles_card,smul_eq_mul,← mul_sum,← sample_card hh residual_monics,
    mul_pow] at he
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^m)
  convert he using 1
  ring

theorem left_density (hh : Fit m t h) :
    𝓺^h ≤ price m ^ (m+1) * t * (sample m t h primes).card := by
  have ht : 0 < t := hh.positive
  have he := sum_le_sum (s := profiles m t) (fun _ hd => per_left hh hd)
  rw [sum_const,profiles_card,smul_eq_mul,← mul_sum,← sample_card hh residual_primes,
    mul_pow,pow_succ t] at he
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^m)
  convert he using 1
  ring

theorem right_pos (hh : Fit m t h) : 0 < (sample m t h monics).card :=
  Nat.pos_of_ne_zero fun hz => by
    have he := density hh
    rw [hz,mul_zero] at he
    exact (by positivity : 0 < 𝓺^h).not_ge he

theorem sample_squarefree (hh : Fit m t h) (hy : Y ∈ sample m t h primes) :
    Squarefree Y := by
  obtain ⟨D,hd,R,hr,x,hx,rfl⟩ := mem_sample.mp hy
  exact square_product hh hd hx (mem_monics.mp (residual_primes _ hr)) (mem_primes.mp hr).2.1

theorem sample_rough (hh : Fit m t h) (hy : Y ∈ sample m t h primes) {a : ℕ} (ha : a < t) :
    rough a Y := by
  obtain ⟨D,hd,R,hr,x,hx,rfl⟩ := mem_sample.mp hy
  have hl := ha.trans_le (remainder hh hd).1
  refine (slot_rough (fun i => hl.trans (rest_lt hh hd hd i)) hx).mul ?_
  intro P hp h
  obtain ⟨hm,hi,hd'⟩ := mem_primeSet.mp hp
  obtain ⟨hm',hi',he⟩ := mem_primes.mp hr
  have ep := eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' h)
  exact hl.not_ge (he ▸ ep ▸ hd')

def rightScale (m t h : ℕ) : ℝ := (𝓺:ℝ)^h / ((sample m t h monics).card:ℝ)

def rightWeight (m t h : ℕ) (Y : Poly) : ℝ :=
  if Y ∈ sample m t h monics then rightScale m t h else 0

theorem scale_nonneg (m t h : ℕ) : 0 ≤ rightScale m t h := by
  unfold rightScale
  positivity

theorem scale_le (hh : Fit m t h) : rightScale m t h ≤ (price m:ℝ)^m := by
  refine (div_le_iff₀ (by exact_mod_cast right_pos hh :
    0 < ((sample m t h monics).card:ℝ))).mpr ?_
  exact_mod_cast density hh

theorem weight_mem (hy : rightWeight m t h Y ≠ 0) : Y ∈ sample m t h monics :=
  by by_contra hn; exact hy (by simp [rightWeight,hn])

theorem weight_bounds (hh : Fit m t h) (Y : Poly) :
    0 ≤ rightWeight m t h Y ∧ rightWeight m t h Y ≤ (price m:ℝ)^m := by
  unfold rightWeight
  split
  · exact ⟨scale_nonneg _ _ _,scale_le hh⟩
  · exact ⟨le_rfl,by positivity⟩

end Windows

end
end OddGoldbach

end FFDensity

section FFWindowSpread

/-!
Average the ray bound over the degree box. Its cost is the
number of integer profiles times the worst individual error.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows
open Critical FqMonicThree.Jet OddGoldbach.Crt

variable {B I : Poly} {j m t h : ℕ} {E : ℝ}

theorem sample_uniform [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot I)]
    (hb : B.Monic) (hs : Squarefree B) (hi : I.Monic) (ht : I.natDegree ≤ t)
    (hr : rough (cap m t) B) (hh : Fit m t h)
    (he : ∀ D ∈ profiles m t, (𝓺:ℝ)^(rest h D) * tableCost B I j D ≤ E)
    (w : Obs B I j → ℝ) (hw : ∀ v, |w v| ≤ 1) :
    |(∑ Y ∈ sample m t h monics, w (obs B I j Y)) -
      ((sample m t h monics).card:ℝ) / (Nat.card (Obs B I j):ℝ) * ∑ v, w v| ≤
        (t:ℝ)^m * E := by
  have hc : IsCoprime B I :=
    rough_small hr hi (ht.trans (by unfold cap; exact Nat.le_mul_of_pos_left _ (by omega)))
  rw [sample_sum hh residual_monics (fun Y => w (obs B I j Y)),sample_card hh residual_monics,
    Nat.cast_sum,sum_div,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => E) ?_).trans ?_)
  · intro D hd
    obtain ⟨hl,hu,_⟩ := remainder hh hd
    have hp (i : Fin m) := rest_lt hh hd hd i
    have hx (x : Fin m → Poly) (hx : x ∈ slots D) : IsCoprime (B^2*I) (slotProduct x) :=
      slot_coprime hr hi (fun i => (ht.trans hl).trans_lt (hp i))
        (fun i => (slot_lengths hd i).2) hx
    have hR (R : Poly) (hR : R ∈ monics (rest h D)) : IsCoprime B R := by
      obtain ⟨hm,ha⟩ := mem_monics.mp hR
      exact rough_small hr hm (ha.le.trans (hu.trans
        (Nat.mul_le_mul_right t (by omega) : 3*(m+1)*t ≤ 6*(m+1)*t)))
    rw [Nat.cast_mul,card_monics,Nat.cast_pow,mul_comm ((𝓺:ℝ)^(rest h D))]
    exact (sample_average hb hs hi hc D (fun i => Nat.zero_lt_of_lt (hp i))
      hx (ht.trans hl) hR w hw).trans (he D hd)
  · rw [sum_const,profiles_card,nsmul_eq_mul,Nat.cast_pow]

theorem sample_normalized (hh : Fit m t h) (w : Poly → ℝ) :
    (∑ Y ∈ monics h, rightWeight m t h Y * w Y) =
      rightScale m t h * ∑ Y ∈ sample m t h monics, w Y := by
  have he : ((monics h).filter (fun Y => Y ∈ sample m t h monics)) =
      sample m t h monics := by
    ext Y
    rw [mem_filter]
    exact ⟨And.right,fun hy => ⟨sample_sub hh residual_monics hy,hy⟩⟩
  rw [← he] -- adjust only the support in the sum
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  simp [rightWeight,ite_mul,mul_ite]

theorem sample_spread (hb : B.Monic) (hs : Squarefree B) (hi : I.Monic)
    (ht : I.natDegree ≤ t) (hr : rough (cap m t) B) (hh : Fit m t h)
    (hj : B.natDegree+j+I.natDegree ≤ h)
    (he : ∀ D ∈ profiles m t, (𝓺:ℝ)^(rest h D) * tableCost B I j D ≤ E) :
    Spread B I j h (rightWeight m t h) ((price m:ℝ)^m * ((t:ℝ)^m * E)) := by
  have finB : Finite (AdjoinRoot B) := (Nat.card_pos_iff.mp (by rw [rc hb]; positivity)).2
  have finI : Finite (AdjoinRoot I) := (Nat.card_pos_iff.mp (by rw [rc hi]; positivity)).2
  let _ : Fintype (AdjoinRoot B) := Fintype.ofFinite (AdjoinRoot B)
  let _ : Fintype (AdjoinRoot I) := Fintype.ofFinite (AdjoinRoot I)
  refine spread_of_average hb hi hj ?_
  intro w hw
  have hq : rightScale m t h * ((sample m t h monics).card:ℝ) = (𝓺:ℝ)^h := by
    exact div_mul_cancel₀ _ (by exact_mod_cast (right_pos hh).ne')
  rw [sample_normalized hh (fun Y => w (obs B I j Y)),← hq,mul_div_assoc,
    mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (scale_nonneg _ _ _)]
  exact mul_le_mul (scale_le hh) (sample_uniform hb hs hi ht hr hh he w hw)
    (abs_nonneg _) (by positivity)

end Windows

end
end OddGoldbach

end FFWindowSpread

section FFTableEstimate

/-!
The cost of a complete Hayes table. The square root gain
is booked only after including the number of observations.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section


variable {B I : Poly} {m j d H P : ℕ}

theorem obsUnit_le (hb : B.Monic) (hi : I.Monic) (j : ℕ) :
    (Nat.card (ObsUnit B I j):ℝ) ≤ (𝓺:ℝ)^(B.natDegree+I.natDegree+j) := by
  suffices Nat.card (ObsUnit B I j) ≤ 𝓺^(B.natDegree+I.natDegree+j) by exact_mod_cast this
  rw [obsUnit_card hb,pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (phi_le hi))

theorem table_numeric {a b d h : ℕ} {c : ℝ} (hc : 0 ≤ c) (hb : c ≤ (𝓺:ℝ)^b)
    (he : 2*d+a+b ≤ 2*h) :
    (𝓺:ℝ)^d * (Real.sqrt ((𝓺:ℝ)^a) * Real.sqrt c) ≤ (𝓺:ℝ)^h := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hc,← pow_mul,← pow_mul]
  calc
    _ ≤ (𝓺:ℝ)^(d*2) * ((𝓺:ℝ)^a * (𝓺:ℝ)^b) := by gcongr
    _ = (𝓺:ℝ)^(d*2+(a+b)) := by rw [pow_add,pow_add]
    _ ≤ _ := pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem table_cost_bound (hb : B.Monic) (hi : I.Monic) (D : Fin m → ℕ)
    (he : 2*d+(∑ i, D i)+(B.natDegree+I.natDegree+j) ≤ 2*H)
    (hp : (2*B.natDegree+I.natDegree+j+2)^m ≤ P) :
    (𝓺:ℝ)^d * tableCost B I j D ≤ (P:ℝ) * (𝓺:ℝ)^H := by
  rw [tableCost,slotError,natDegree_mul (pow_ne_zero 2 hb.ne_zero) hi.ne_zero,
    natDegree_pow,Fintype.card_fin]
  have h₁ : ((↑(2*B.natDegree+I.natDegree:ℕ):ℝ)+j+2)^m ≤ P := by exact_mod_cast hp
  have h₂ := table_numeric (Nat.cast_nonneg _) (obsUnit_le hb hi j) he
  refine le_trans ?_ (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  exact le_of_eq (by ring)

end
end OddGoldbach

end FFTableEstimate

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFUnitWindows in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalProducts

/-!
# 固定临界类中的乘积分解

对每个通过满射判据的左因子，右因子参数化为一个低次核的仿射平移。
这里 n 是扣掉模数及高位后的右窗口长度，故 a 也要在扣除后计算。
最后的计数保留实际整数取整，允许模数为常数且没有高位限制。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B u v I M K f y : Poly} {n h e z w a : ℕ}

/-- 固定 f 时能产生指定临界类且满足右格条件的全部首一右因子。 -/
def rightClass (B v I K f : Poly) (h n : ℕ) : Finset Poly :=
  (monics h).filter fun g => jet B v g ∧
    Digits I (f.natDegree+n) (f*g-K) ∧ cartier (polar B*(f*g)) = 0

/-- 从乘积首一性恢复商的首一性与次数。 -/
theorem monic_right (hf : f.Monic) (hy : monicAt (f.natDegree+h) (f*y)) :
    monicAt h y := by
  have hy₀ : y ≠ 0 := by
    intro he
    exact hy.1.ne_zero (by rw [he,mul_zero])
  have hl := hy.1
  have hd := hy.2
  unfold Monic at hl
  rw [leadingCoeff_mul,hf.leadingCoeff,one_mul] at hl
  rw [natDegree_mul hf.ne_zero hy₀] at hd
  exact ⟨hl,Nat.add_left_cancel hd⟩

/-- 顶端已固定时，不必另行验证右因子首一。 -/
theorem mem_rightClass (hf : f.Monic) (hk : monicAt (f.natDegree+h) K)
    (hn : I.natDegree+n ≤ h) :
    y ∈ rightClass B v I K f h n ↔ jet B v y ∧
      Digits I (f.natDegree+n) (f*y-K) ∧ cartier (polar B*(f*y)) = 0 := by
  rw [rightClass,mem_filter,mem_monics]
  exact and_iff_right_of_imp fun hy =>
    monic_right hf (monic_of_digits hk (by omega) hy.2.1)

/-- 右因子沿短向量平移时，三个条件依次化为格条件、窗口条件、零输出。 -/
theorem right_param (hf : f.Monic) (hk : monicAt (f.natDegree+h) K)
    (hn : (M^𝓹).natDegree+n ≤ h) (hM : M ≠ 0)
    (hc : IsCoprime M f) (hbm : IsCoprime B M)
    (hy : jet B v y) (hD : Digits (M^𝓹) (f.natDegree+n) (f*y-K))
    (hC : cartier (polar B*(f*y)) = 0) (g : Poly) :
    y + M^𝓹*g ∈ rightClass B v (M^𝓹) K f h n ↔
    g ∈ jetBox B v n ∧ cartier (polar B*(f*g)) = B*0 := by
  have hd : Digits (M^𝓹) (f.natDegree+n) (f*(y+M^𝓹*g)-K) ↔ g ∈ vectors n := by
    rw [show f*(y+M^𝓹*g)-K = f*(M^𝓹*g) + (f*y-K) by ring]
    have hm : Digits (M^𝓹) (f.natDegree+n) (f*(M^𝓹*g)) ↔ g ∈ vectors n := by
      rw [digits_mul hf.ne_zero hc.pow_left,Digits,vector_mul (pow_ne_zero _ hM),
        and_iff_right (dvd_mul_right _ _)]
    refine ⟨fun ha => hm.mp ?_, fun hg => (hm.mpr hg).add hD⟩
    simpa only [add_sub_cancel_right] using ha.sub hD
  rw [mem_rightClass hf hk hn,jet_shift_iff hbm hy,hd,
    show f*(y+M^𝓹*g) = f*y + M^𝓹*(f*g) by ring,cartier_shift,hC,
    zero_add,mul_eq_zero,or_iff_left hM,mul_zero,mem_jetBox]
  exact ⟨fun ⟨hj,hg,he⟩ => ⟨⟨hg,hj⟩,he⟩,fun ⟨⟨hg,hj⟩,he⟩ => ⟨hj,hg,he⟩⟩

/-- 固定的一阶同余类中，通过满射判据即可得到 𝓺^(z−a) 个右因子。 -/
theorem right_class_size (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (he : e ≤ z) (hbm : IsCoprime B M)
    (hM : M ≠ 0) (hf : f.Monic) (hc : IsCoprime M f) (hj : jet B u f)
    (hk : monicAt (f.natDegree+h) K) (hK : cartier (polar B*K) = 0)
    (hn : (M^𝓹).natDegree+(B.natDegree+z) ≤ h)
    (ha : f.natDegree+(B.natDegree+z) ≤ 2*B.natDegree + 𝓹*a + (𝓹-1))
    (hu : Covers B v f (B.natDegree+z) a) :
    (rightClass B v (M^𝓹) K f h (B.natDegree+z)).card = 𝓺^(z-a) := by
  obtain ⟨y,hy,hD,hC⟩ := critical_origin hm hs hd hb he hbm hM hf.ne_zero hc hj hK ha hu
  have ht : (0 : Poly).degree < a := by simp
  refine Eq.trans ?_ (covers_fiber hm hs hd hb he hj ha hu ht)
  symm
  have hp := right_param hf hk hn hM hc hbm hy hD hC
  apply card_bij (fun g _ => y+M^𝓹*g)
  · intro g hg
    exact (hp g).mpr (mem_filter.mp hg)
  · intro x _ t _ hxt
    exact mul_left_cancel₀ (pow_ne_zero _ hM) (add_left_cancel hxt)
  · intro g hg
    have hDg := ((mem_rightClass hf hk hn).mp hg).2.1
    have hdiff := hDg.sub hD
    rw [show f*g-K-(f*y-K) = f*(g-y) by ring,digits_mul hf.ne_zero hc.pow_left] at hdiff
    obtain ⟨t,_,ht⟩ := (digits_iff (pow_ne_zero _ hM)).mp hdiff
    have heq : y+M^𝓹*t = g := by rw [← ht,add_sub_cancel]
    exact ⟨t,mem_filter.mpr ((hp t).mp (heq.symm ▸ hg)),heq⟩

/-- 在一整个平衡类里，同时控制失败者和成功纤维的精确大小。 -/
theorem right_exception_count (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (he : e ≤ z) (hz : z ≤ w) (hbm : IsCoprime B M)
    (hM : M ≠ 0) (hk : monicAt ((B.natDegree+w)+h) K) (hK : cartier (polar B*K) = 0)
    (hn : (M^𝓹).natDegree+(B.natDegree+z) ≤ h)
    (T : Finset Poly) (hT : ∀ f ∈ T, jet B u f ∧ monicAt (B.natDegree+w) f ∧
      Squarefree f ∧ IsCoprime M f) :
    (T.filter fun f => (rightClass B v (M^𝓹) K f h (B.natDegree+z)).card ≠
      𝓺^(z-(w+z)/𝓹)).card * 𝓺^z ≤ 𝓺^(w+(w+z)/𝓹+2*e+2*𝓹+2) := by
  apply balanced_bad_count hm hs hd hb he hz
  intro f hF
  obtain ⟨ht,hbad⟩ := mem_filter.mp hF
  obtain ⟨hj,hf,hsf,hc⟩ := hT f ht
  refine ⟨hj,hf,hsf,fun hu => hbad ?_⟩
  exact right_class_size hm hs hd hb he hbm hM hf.1 hc hj
    (by rw [hf.2]; exact hk) hK hn (by rw [hf.2]; have := char_div (w+z); omega) hu

end
end OddGoldbach.Critical

end CriticalProducts

section CriticalMask

/-!
# 固定乘积余数及高位对权重的影响

先固定左因子的短数据块。块内的乘积测试只取决于右因子，
故可附加到右权重上。测试右投影时将原模数 D 换成 DM，
高位长度取原长度与指定长度中较大的一个，即可保持投影误差。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B u v M K A f g I : Poly} {w z j n l r : ℕ} {W : Poly → ℝ} {E C : ℝ}

/-- 两个中心之差属于差分窗口时，任意给定平移的测试结果相同。 -/
theorem Digits.shift_iff (hd : Digits I l (f-g)) (K : Poly) :
    Digits I l (f-K) ↔ Digits I l (g-K) := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [show g-K = (f-K)-(f-g) by ring]
    exact h.sub hd
  · rw [show f-K = (f-g)+(g-K) by ring]
    exact hd.add h

/-- 固定模 M 的特征次幂 和 j 个高位后，乘积的剩余差分长度。 -/
def productWidth (B M : Poly) (w z j : ℕ) :=
  B.natDegree+w+(B.natDegree+(z-j-𝓹*M.natDegree))

/-- 左乘数固定时附加右权重上的指示函数。 -/
def masked (B M K A : Poly) (w z j : ℕ) (W : Poly → ℝ) (g : Poly) :=
  if Digits (M^𝓹) (productWidth B M w z j) (A*g-K) then W g else 0

/-- 实际右参数类上的总误差。 -/
def classError (B v M K : Poly) (z j : ℕ) (W : Poly → ℝ) (f : Poly) : ℝ :=
  ∑ g ∈ rightClass B v (M^𝓹) K f (B.natDegree+z) (B.natDegree+(z-j-𝓹*M.natDegree)), W g

/-- 同一左因子块内的两个代表给出相同的乘积测试。 -/
theorem cell_mask (hf : f ∈ jetCell B u M A w j) (hg : g ∈ monicJet B v z)
    (hw : j ≤ w) (hz : j+𝓹*M.natDegree ≤ z) (K : Poly) :
    Digits (M^𝓹) (productWidth B M w z j) (f*g-K) ↔
    Digits (M^𝓹) (productWidth B M w z j) (A*g-K) := by
  apply Digits.shift_iff
  obtain ⟨_,hd,ht⟩ := mem_filter.mp hf
  obtain ⟨⟨hgm,hgn⟩,_⟩ := mem_monicJet.mp hg
  rw [← sub_mul]
  refine ⟨dvd_mul_of_dvd_left hd _,?_⟩
  rw [mul_comm,show (M^𝓹).natDegree+productWidth B M w z j =
    g.natDegree+(B.natDegree+w-j) by
      unfold productWidth
      rw [natDegree_pow]
      omega,vector_mul hgm.ne_zero]
  exact ht

/-- 在同一块内，带全部限制的行恰为无额外限制的加权行。 -/
theorem class_error_row (hf : f ∈ jetCell B u M A w j)
    (hw : j ≤ w) (hz : j+𝓹*M.natDegree ≤ z) (K : Poly) (v : Poly) (W : Poly → ℝ) :
    classError B v M K z j W f =
    polyRow B (monicJet B v z) (masked B M K A w z j W) f := by
  have hdeg := (mem_monicJet.mp (mem_filter.mp hf).1).1.2
  have he : rightClass B v (M^𝓹) K f (B.natDegree+z) (B.natDegree+(z-j-𝓹*M.natDegree)) =
      (monicJet B v z).filter fun g =>
        Digits (M^𝓹) (productWidth B M w z j) (f*g-K) ∧ cartier (polar B*(f*g)) = 0 := by
    ext g
    rw [rightClass,monicJet,mem_filter,mem_filter,mem_filter,hdeg,productWidth]
    exact and_assoc.symm
  rw [classError,he,sum_filter,polyRow]
  refine sum_congr rfl fun g hg => ?_
  have ht := cell_mask hf hg hw hz K
  unfold masked
  by_cases hc : cartier (polar B*(f*g)) = 0 <;> simp [hc,ht]

/-- 叠加乘积测试不增大权重的统一界。 -/
theorem masked_le (hW : |W g| ≤ C) (B M K A : Poly) (w z j : ℕ) :
    |masked B M K A w z j W g| ≤ C := by
  unfold masked
  split
  · exact hW
  · rw [abs_zero]; exact (abs_nonneg _).trans hW

/-- 投影测试时把根模数 D 改为 DM。原始权重只多需要 deg M 位模数。 -/
theorem projected_masked (ha : monicAt (B.natDegree+w) A) (hm : M.Monic)
    (hz : j+𝓹*M.natDegree ≤ z) (hn : n+j ≤ B.natDegree+z)
    (hp : PolyProjected (monicJet B v z) W n (r+M.natDegree) E) (K : Poly) :
    PolyProjected (monicJet B v z) (masked B M K A w z j W) n r E := by
  intro D hD hr P hP
  let Q := fun g => Digits (M^𝓹) (productWidth B M w z j) (A*g-K)
  have hQ (Y Z : Poly) (hd : M^𝓹 ∣ Y-Z) (ht : Y-Z ∈ vectors n) : Q Y ↔ Q Z := by
    apply Digits.shift_iff
    rw [← mul_sub]
    refine ⟨dvd_mul_of_dvd_right hd _,?_⟩
    rw [show (M^𝓹).natDegree+productWidth B M w z j =
        A.natDegree+(B.natDegree+z-j) by
          unfold productWidth
          rw [natDegree_pow,ha.2]
          omega,vector_mul ha.1.ne_zero]
    exact mem_vectors.mpr ((mem_vectors.mp ht).trans_le
      (by exact_mod_cast (show n ≤ B.natDegree+z-j by omega)))
  have hr' : (D*M).natDegree < r+M.natDegree := by
    rw [natDegree_mul hD.ne_zero hm.ne_zero]
    omega
  have hcond (Y) (hY : Y ∈ monicJet B v z) (Z) (hZ : Z ∈ monicJet B v z)
      (hd : (D*M)^𝓹 ∣ Y-Z) (ht : Y-Z ∈ vectors n) :
      P Y ∧ Q Y ↔ P Z ∧ Q Z := by
    rw [mul_pow] at hd
    exact and_congr (hP Y hY Z hZ ((dvd_mul_right _ _).trans hd) ht)
      (hQ Y Z ((dvd_mul_left _ _).trans hd) ht)
  have h := hp (D*M) (hD.mul hm) hr' (fun g => P g ∧ Q g) hcond
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun Y _ => ?_
  unfold Q
  by_cases hx : P Y <;> simp [hx,masked]

end
end OddGoldbach.Critical

end CriticalMask

section CriticalCombined

/-!
# 带固定首端和同余条件的双线性总误差

把左因子分成模 M 的特征次幂 和前 j 位固定的块。在每块调用三元平方估计，
再对所有格内中心双计数。每个左因子被计入同样多次，去掉重数后
只付出 (𝓺:ℝ)^(𝓹 deg M+j) 的因子。最后一个柯西不等式给出混合加权误差。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B u v M : Poly} {S : Finset Poly} {W : Poly → ℝ}
  {e w z j n r k : ℕ} {C E : ℝ}

/-- 乘积测试带来的有限块数以及三元平方界的乘积。 -/
def classBound (w z j e k r d : ℕ) (M : Poly) (C E : ℝ) :=
  (𝓺:ℝ)^(j+𝓹*M.natDegree) *
    ((((w+e)/𝓹+1:ℕ):ℝ) * errorBound ((w+e)/𝓹) k r d (𝓺^z) C E)

/-- 固定同余和高位的加权行平方和。 -/
theorem class_square (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hS : ∀ f ∈ S, f ∈ monicJet B u w ∧ Squarefree f)
    (hM : M.Monic) (hB : IsCoprime B M)
    (hw : j+𝓹*M.natDegree+e ≤ w) (hz : j+𝓹*M.natDegree+e ≤ z)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : Transfer B.natDegree w e n k r) (hn' : n+j ≤ B.natDegree+z)
    (hk : z+e < 𝓹*k) (hl : k ≤ (w-e)/𝓹+1)
    (ht : PolyProjected (monicJet B v z) W n (r+M.natDegree) E) (he : 0 ≤ E)
    (hW : ∀ f ∈ monicJet B v z, |W f| ≤ C) (K : Poly) (d : ℕ) :
    (∑ f ∈ S, classError B v M K z j W f ^ 2) ≤ classBound w z j e k r d M C E := by
  have hC : 0 ≤ C := by
    have hnz : (monicJet B v z).Nonempty := by
      rw [← card_pos,monic_jet_size hm hs hd.symm hu (by omega)]
      positivity
    obtain ⟨g,hg⟩ := hnz
    exact (abs_nonneg _).trans (hW g hg)
  let L := (((w+e)/𝓹+1:ℕ):ℝ) * errorBound ((w+e)/𝓹) k r d (𝓺^z) C E
  let F := fun f => if f ∈ S then classError B v M K z j W f ^ 2 else 0
  -- 逐个固定块处理，以该块的一个格内中心 A 作为左测试代表。
  have hA (A) (ha : A ∈ monicJet B u w) :
      (∑ f ∈ jetCell B u M A w j, F f) ≤ L := by
    let X := (jetCell B u M A w j).filter fun f => f ∈ S
    have hX (f) (hf : f ∈ X) : monicAt (B.natDegree+w) f ∧ Squarefree f ∧ jet B u f := by
      obtain ⟨hf,hq⟩ := hS f (mem_filter.mp hf).2
      exact ⟨(mem_monicJet.mp hf).1,hq,(mem_monicJet.mp hf).2⟩
    have hp := projected_masked (mem_monicJet.mp ha).1 hM
      (by omega : j+𝓹*M.natDegree ≤ z) hn' ht K
    have h := poly_square hm hs hd hu hv hX
      (fun _ hg => mem_monicJet.mp hg) hc hn (by omega : B.natDegree+z+e < B.natDegree+𝓹*k)
      hl hp he hC (fun g hg => masked_le (hW g hg) _ _ _ _ _ _ _) d
    rw [monic_jet_size hm hs hd.symm hu (by omega : e ≤ z)] at h
    unfold F
    rw [← sum_filter]
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun f hf => ?_
    rw [class_error_row (mem_filter.mp hf).1 (by omega : j ≤ w)
      (by omega : j+𝓹*M.natDegree ≤ z)]
  have hsum := sum_le_sum hA
  rw [sum_cells hm hs hd.symm hv hB hM hw,sum_const,
    monic_jet_size hm hs hd hv (by omega : e ≤ w),nsmul_eq_mul] at hsum
  have hF : (∑ f ∈ monicJet B u w, F f) = ∑ f ∈ S, classError B v M K z j W f ^ 2 := by
    unfold F
    rw [← sum_filter]
    have hsub : (monicJet B u w).filter (fun f => f ∈ S) = S := by
      ext f
      rw [mem_filter]
      exact and_iff_right_of_imp fun hf => (hS f hf).1
    rw [hsub]
  rw [hF,Nat.cast_pow] at hsum
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < (𝓺:ℝ)^(w-j-𝓹*M.natDegree))).mp
  refine hsum.trans (le_of_eq ?_)
  change (𝓺:ℝ)^w * L = (𝓺:ℝ)^(w-j-𝓹*M.natDegree) * ((𝓺:ℝ)^(j+𝓹*M.natDegree) * L)
  rw [← mul_assoc ((𝓺:ℝ)^(w-j-𝓹*M.natDegree)) _ L,← pow_add,show w-j-𝓹*M.natDegree+(j+𝓹*M.natDegree) = w by omega]

/-- 实际乘积约束下的双线性总误差。 -/
theorem class_bilinear (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hS : ∀ f ∈ S, f ∈ monicJet B u w ∧ Squarefree f)
    (hM : M.Monic) (hB : IsCoprime B M)
    (hw : j+𝓹*M.natDegree+e ≤ w) (hz : j+𝓹*M.natDegree+e ≤ z)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : Transfer B.natDegree w e n k r) (hn' : n+j ≤ B.natDegree+z)
    (hk : z+e < 𝓹*k) (hl : k ≤ (w-e)/𝓹+1)
    (ht : PolyProjected (monicJet B v z) W n (r+M.natDegree) E) (he : 0 ≤ E)
    (hW : ∀ f ∈ monicJet B v z, |W f| ≤ C) (K : Poly) (d : ℕ) :
    (∑ f ∈ S, classError B v M K z j W f)^2 ≤
      S.card * classBound w z j e k r d M C E := by
  exact (sq_sum_le_card_mul_sum_sq (s := S) (f := classError B v M K z j W)).trans
    (mul_le_mul_of_nonneg_left
      (class_square hm hs hd hu hv hS hM hB hw hz hc hn hn' hk hl ht he hW K d)
      (Nat.cast_nonneg _))

end
end OddGoldbach.Critical

end CriticalCombined

section CriticalLower

/-!
# 固定一阶同余类中的乘积分解下界

右侧实际权重写成 1+W。常数部分由非例外左因子的精确纤维数给出，
W 部分由平方估计控制。这里把所有自由长度作为整数参数保留，
在指定的首位、模数和投影长度下都能直接计算下界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 给定乘积类与坐标窗口的数值条件。w,z 分别为两边超过分母次数的长度，
j 为给定首端长度，n 是普通投影允许变化的低位长度。 -/
structure Plan (B M K : Poly) (w z j e n r k : ℕ) (W : Poly → ℝ) (C E : ℝ) : Prop where
  monic : B.Monic
  sqfree : Squarefree B
  modulus : M.Monic
  cop : IsCoprime B M
  center : monicAt (B.natDegree+w+(B.natDegree+z)) K
  critical : cartier (polar B*K) = 0
  widthLeft : j+𝓹*M.natDegree+e ≤ w
  widthRight : j+𝓹*M.natDegree+e ≤ z
  shorter : z-j-𝓹*M.natDegree ≤ w
  rough : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B
  transfer : Transfer B.natDegree w e n k r
  head : n+j ≤ B.natDegree+z
  box : z+e < 𝓹*k
  order : k ≤ (w-e)/𝓹+1
  positive : 0 ≤ E
  absBound : ∀ g : Poly, monicAt (B.natDegree+z) g → |W g| ≤ C

/-- 扣除同余及高位之后，右格中每个满射纤维的点数。 -/
def fiberMain (w z j : ℕ) (M : Poly) : ℕ :=
  𝓺^((z-j-𝓹*M.natDegree)-(w+(z-j-𝓹*M.natDegree))/𝓹)

/-- 纤维数目可能偏离主项的左因子数量上界。 -/
def fiberLoss (w z j e : ℕ) (M : Poly) : ℕ :=
  𝓺^(w+(w+(z-j-𝓹*M.natDegree))/𝓹+2*e+2*𝓹+2-(z-j-𝓹*M.natDegree))

/-- 右侧通过所有乘积条件的集合，采用超过分母次数的参数。 -/
def rightChoices (B v M K : Poly) (z j : ℕ) (f : Poly) :=
  rightClass B v (M^𝓹) K f (B.natDegree+z) (B.natDegree+(z-j-𝓹*M.natDegree))

/-- 给定左因子集的总权重。 -/
def weightedPairs (B v M K : Poly) (z j : ℕ) (W : Poly → ℝ) (S : Finset Poly) : ℝ :=
  ∑ f ∈ S, ∑ g ∈ rightChoices B v M K z j f, (1+W g)

/-- 左因子在给定同余类中，并满足满射坏点计数所要求的两个数论条件。 -/
def Admissible (B u M : Poly) (w : ℕ) (S : Finset Poly) : Prop :=
  ∀ f ∈ S, f ∈ monicJet B u w ∧ Squarefree f ∧ IsCoprime M f

variable {B M K u v : Poly} {w z j e n r k : ℕ} {S : Finset Poly}
  {W : Poly → ℝ} {C E : ℝ}

/-- 将三次方坏点界取整到三的幂。 -/
theorem Plan.fiber_loss (p : Plan B M K w z j e n r k W C E)
    (hd : dual B u v) (hu : Balanced B u e) (hS : Admissible B u M w S) :
    (S.filter fun f => (rightChoices B v M K z j f).card ≠ fiberMain w z j M).card ≤
      fiberLoss w z j e M := by
  let a := z-j-𝓹*M.natDegree
  have hz := p.widthRight
  have h₀ := right_exception_count p.monic p.sqfree hd hu
    (by unfold a; omega : e ≤ a) p.shorter p.cop p.modulus.ne_zero p.center p.critical
    (by rw [natDegree_pow]; unfold a; omega) S
    (fun f hf => ⟨(mem_monicJet.mp (hS f hf).1).2,(mem_monicJet.mp (hS f hf).1).1,
      (hS f hf).2⟩)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 𝓺^a)
  refine h₀.trans ?_
  rw [fiberLoss,← pow_add]
  exact Nat.pow_le_pow_right order_pos (by unfold a; omega)

/-- 非例外纤维按主项计数，其余仅使用非负性。 -/
theorem Plan.unweighted (p : Plan B M K w z j e n r k W C E)
    (hd : dual B u v) (hu : Balanced B u e) (hS : Admissible B u M w S) :
    ((S.card:ℝ)-fiberLoss w z j e M) * fiberMain w z j M ≤
    ∑ f ∈ S, ((rightChoices B v M K z j f).card:ℝ) := by
  let T := S.filter fun f => (rightChoices B v M K z j f).card ≠ fiberMain w z j M
  have hT : T.card ≤ fiberLoss w z j e M := p.fiber_loss hd hu hS
  have ht : T ⊆ S := filter_subset _ _
  have hcard : (S.card:ℝ)-fiberLoss w z j e M ≤ (S \ T).card := by
    rw [card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]
    exact sub_le_sub_left (Nat.cast_le.mpr hT) _
  have hh : (∑ f ∈ S \ T, ((rightChoices B v M K z j f).card:ℝ)) =
      ((S \ T).card:ℝ) * fiberMain w z j M := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
    exact congrArg (Nat.cast : ℕ → ℝ) (Classical.byContradiction fun hne => hn (mem_filter.mpr ⟨hf,hne⟩))
  exact (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)).trans
    (hh.symm.le.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => Nat.cast_nonneg _)))

/-- 平方界在每个平衡左类中的统一平方根代价。 -/
def rowLoss (w z j e k r d : ℕ) (M : Poly) (C E : ℝ) :=
  Real.sqrt ((𝓺:ℝ)^w * classBound w z j e k r d M C E)

/-- 在一个合格对偶类中，实际加权计数至少为主项减去两类显式误差。 -/
theorem Plan.weighted (p : Plan B M K w z j e n r k W C E)
    (hd : dual B u v) (hu : Balanced B u e) (hv : Balanced B v e)
    (hS : Admissible B u M w S)
    (ht : PolyProjected (monicJet B v z) W n (r+M.natDegree) E) (d : ℕ) :
    ((S.card:ℝ)-fiberLoss w z j e M) * fiberMain w z j M - rowLoss w z j e k r d M C E ≤
      weightedPairs B v M K z j W S := by
  have hsub : S ⊆ monicJet B u w := fun f hf => (hS f hf).1
  have hcard := card_le_card hsub
  have hw := p.widthLeft
  rw [monic_jet_size p.monic p.sqfree hd hv (by omega : e ≤ w)] at hcard
  have herr := class_bilinear (S := S) p.monic p.sqfree hd hu hv
    (fun f hf => ⟨(hS f hf).1,(hS f hf).2.1⟩)
    p.modulus p.cop p.widthLeft p.widthRight p.rough p.transfer p.head p.box p.order
    ht p.positive (fun g hg => p.absBound g (mem_monicJet.mp hg).1) K d
  have hpos : 0 ≤ classBound w z j e k r d M C E := by
    have hC : 0 ≤ C := (abs_nonneg _).trans (p.absBound (X^(B.natDegree+z))
      ⟨monic_X_pow _,natDegree_X_pow _⟩)
    have hE := p.positive
    unfold classBound
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (errorBound_nonneg _ _ _ _ _ hC hE))
  have hleft : -rowLoss w z j e k r d M C E ≤ ∑ f ∈ S, classError B v M K z j W f :=
    (abs_le.mp (Real.abs_le_sqrt (herr.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard) hpos)))).1
  unfold weightedPairs
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [sub_eq_add_neg]
  exact add_le_add (p.unweighted hd hu hS) hleft

end
end OddGoldbach.Critical

end CriticalLower

section CriticalAllClasses

/-!
# 一组乘积次数下的全类合并

S 是选出的平方自由左因子集合。每个因子都与分母、指定模数互素。
只需控制投影失败参数的数量 J，即可下界所有保留分解的总权重。
下界由 S 的数目、两个例外计数和一次均方误差组成，没有渐近记号。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 固定次数层的全部保留权重。 -/
def totalWeight (B t M K : Poly) (z j e n r : ℕ) (W : Poly → ℝ) (E : ℝ)
    (S : Finset Poly) : ℝ :=
  ∑ u ∈ retained B t z e n (r+M.natDegree) W E,
    weightedPairs B (t-u) M K z j W (leftSlice B u S)

/-- 次数层的统一下界。N 是左因子总数，J 是投影失败类数上界。 -/
def massFloor (B M : Poly) (w z j e k r d N J : ℕ) (C E : ℝ) : ℝ :=
  ((N:ℝ) - excluded B e w J) * fiberMain w z j M -
    (𝓺:ℝ)^B.natDegree * ((fiberLoss w z j e M:ℝ)*fiberMain w z j M +
      rowLoss w z j e k r d M C E)

/-- 所有左因子应满足的代数条件。 -/
def LeftFactors (B M : Poly) (w : ℕ) (S : Finset Poly) : Prop :=
  ∀ f ∈ S, monicAt (B.natDegree+w) f ∧ Squarefree f ∧ IsCoprime B f ∧ IsCoprime M f

variable {B M K t : Poly} {w z j e n r k J : ℕ} {S : Finset Poly}
  {W : Poly → ℝ} {C E : ℝ}

/-- 限制一个左参数后得到单格估计所需的输入。 -/
theorem LeftFactors.admissible (hS : LeftFactors B M w S) (u : Poly) :
    Admissible B u M w (leftSlice B u S) := by
  intro f hf
  obtain ⟨hf,hj⟩ := mem_filter.mp hf
  obtain ⟨hl,hs,_,hc⟩ := hS f hf
  exact ⟨mem_monicJet.mpr ⟨hl,hj⟩,hs,hc⟩

/-- 每个独立对偶类只扣除一次统一误差。 -/
theorem Plan.total (p : Plan B M K w z j e n r k W C E)
    (ht : t ∈ vectors B.natDegree) (hd : dual B 0 t)
    (hS : LeftFactors B M w S)
    (hJ : (rejected B t z e n (r+M.natDegree) W E).card ≤ J) (d : ℕ) :
    massFloor B M w z j e k r d S.card J C E ≤ totalWeight B t M K z j e n r W E S := by
  let G := retained B t z e n (r+M.natDegree) W E
  let F : ℝ := fiberMain w z j M
  let L : ℝ := (fiberLoss w z j e M:ℝ)*F + rowLoss w z j e k r d M C E
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hF) (Real.sqrt_nonneg _)
  have hlevel (u) (hu : u ∈ G) :
      ((leftSlice B u S).card:ℝ)*F - L ≤ weightedPairs B (t-u) M K z j W (leftSlice B u S) := by
    obtain ⟨_,⟨ha,hb⟩,hp⟩ := mem_filter.mp hu
    have hh := p.weighted (hd.partner u) ha hb (hS.admissible u) hp d
    rw [sub_mul,sub_sub] at hh
    exact hh
  have hcover : (S.card:ℝ) - excluded B e w J ≤ ∑ u ∈ G, ((leftSlice B u S).card:ℝ) := by
    have he := p.widthLeft
    have h := retained_count (T := S) p.monic p.sqfree ht hd (by omega : e ≤ w)
      (fun f hf => ⟨(hS f hf).1,(hS f hf).2.2.1⟩) hJ
    apply sub_le_iff_le_add'.mpr
    exact_mod_cast h
  have hcount : (G.card:ℝ) ≤ (𝓺:ℝ)^B.natDegree := by
    have h : G.card ≤ 𝓺^B.natDegree := (card_filter_le _ _).trans_eq (card_vectors _)
    exact_mod_cast h
  refine le_trans ?_ (sum_le_sum hlevel)
  rw [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_right hcover hF) (mul_le_mul_of_nonneg_right hcount hL)

/-- 可直接用所有右参数中投影失败者的个数，免去对偶换元。 -/
theorem Plan.total_right (p : Plan B M K w z j e n r k W C E)
    (ht : t ∈ vectors B.natDegree) (hd : dual B 0 t)
    (hS : LeftFactors B M w S)
    (hJ : ((vectors B.natDegree).filter fun v =>
      ¬PolyProjected (monicJet B v z) W n (r+M.natDegree) E).card ≤ J) (d : ℕ) :
    massFloor B M w z j e k r d S.card J C E ≤ totalWeight B t M K z j e n r W E S :=
  p.total ht hd hS ((rejected_le ht).trans hJ) d

end
end OddGoldbach.Critical

end CriticalAllClasses

section FFWindowPower

/-!
A usable bound for discarding classes. U is a loss parameter
for the polynomial factors and s is the desired saving per class.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows
open Critical

def tablePrice (m t b j r : ℕ) := price m^m * t^m * (2*b+𝓹*r+j+2)^m

structure Room (m t b z j r U s : ℕ) : Prop where
  bottom : 𝓹*r ≤ t
  space : j+𝓹*r+4*s+2*U+cap m t ≤ z
  price : tablePrice m t b j r ≤ 𝓺^U

variable {B D v : Poly} {j m t z r U s e : ℕ}

theorem weight_prime (hh : Fit m t (B.natDegree+z)) (hr : rough (cap m t) B)
    (Y : Poly) (hy : rightWeight m t (B.natDegree+z) Y ≠ 0) : IsCoprime B Y := by
  obtain ⟨hm,hs⟩ := sample_property hh residual_monics (weight_mem hy)
  exact hs.coprime hm.1 hr

theorem projected_sample (hb : B.Monic) (hs : Squarefree B)
    (hr : rough (cap m t) B) (hh : Fit m t (B.natDegree+z))
    (hu : Room m t B.natDegree z j r U s) (hd : D ∈ smallMonics r) :
    Spread B (D^𝓹) j (B.natDegree+z) (rightWeight m t (B.natDegree+z))
      ((𝓺:ℝ)^(B.natDegree+z-2*s)) := by
  obtain ⟨hm,hlt⟩ := mem_smallMonics.mp hd
  obtain ⟨ht,he,hp⟩ := hu
  have h₀ : (D^𝓹).natDegree ≤ 𝓹*r := by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ hlt.le
  let H := B.natDegree+z-2*s-U
  let P := (2*B.natDegree+𝓹*r+j+2)^m
  have hm' := hm.pow 𝓹
  have hc (G : Fin m → ℕ) (hg : G ∈ profiles m t) :
      (𝓺:ℝ)^(rest (B.natDegree+z) G) * tableCost B (D^𝓹) j G ≤ (P:ℝ)*(𝓺:ℝ)^H := by
    obtain ⟨_,hl,ha⟩ := remainder hh hg
    have h₁ : 3*(m+1)*t ≤ cap m t := Nat.mul_le_mul_right _ (by omega)
    exact table_cost_bound hb hm' G (by unfold H; omega) (Nat.pow_le_pow_left (by omega) _)
  have hf := sample_spread hb hs hm' (h₀.trans ht) hr hh (by omega : B.natDegree+j+
    (D^𝓹).natDegree ≤ B.natDegree+z) hc
  intro T
  refine (hf T).trans ?_
  have h₁ : ((price m:ℝ)^m * (t:ℝ)^m * (P:ℝ)) ≤ (𝓺:ℝ)^U := by exact_mod_cast hp
  rw [← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (𝓺:ℝ)^H)).trans_eq ?_
  rw [← pow_add,show U+H=B.natDegree+z-2*s by unfold H; omega]

def omitted (B v : Poly) (m t z j r e s : ℕ) :=
  (rejected B v z e (B.natDegree+z-j) r
    (fun Y => rightWeight m t (B.natDegree+z) Y - 1) ((𝓺:ℝ)^(z-s))).card

theorem omitted_bound (hb : B.Monic) (hs : Squarefree B) (hd : dual B 0 v)
    (hr : rough (cap m t) B) (hh : Fit m t (B.natDegree+z))
    (hu : Room m t B.natDegree z j r U s)
    (hl : j+𝓹*r+e ≤ z) (hle : r ≤ s) :
    omitted B v m t z j r e s * 𝓺^(s-r) ≤ 𝓺^B.natDegree := by
  have hcap : t ≤ cap m t := Nat.le_mul_of_pos_left _ (by omega)
  have h₀ := hu.bottom
  have h₁ := hu.space
  have hle' := Nat.le_mul_of_pos_left r char_pos
  have hc (D : Poly) (hm : D.Monic) (hD : D.natDegree < r) : IsCoprime B D :=
    rough_small hr hm (by omega)
  have ht := sum_rejected hb hs hd hl (fun Y _ => weight_prime hh hr Y) hc
    (fun _ h => projected_sample hb hs hr hh hu h) (by positivity) ((𝓺:ℝ)^(z-s))
  have he : omitted B v m t z j r e s * 𝓺^(z-s) ≤ 𝓺^r * 𝓺^(B.natDegree+z-2*s) :=
    by unfold omitted; exact_mod_cast ht
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 𝓺^(z-2*s+r))
  rw [mul_assoc,← pow_add,← pow_add,show s-r+(z-2*s+r)=z-s by omega]
  rw [← pow_add,show r+(B.natDegree+z-2*s)=B.natDegree+(z-2*s+r) by omega] at he
  exact he

end Windows

end
end OddGoldbach

end FFWindowPower

section FFUnitWindows

/-!
Removing nonunits after sampling separates the interval width
from the smallest prime degree at B. Thus the density constants
can be chosen before the outer sieve parameter.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows
open Critical FqMonicThree.Jet OddGoldbach.Crt

variable {B I : Poly} {j m t h y : ℕ} {E : ℝ}

def rightUnit (B : Poly) (m t h : ℕ) (Y : Poly) : ℝ :=
  ifUnit B Y (rightWeight m t h Y)

theorem right_unit_mem {Y : Poly} (hy : rightUnit B m t h Y ≠ 0) :
    Y ∈ sample m t h monics ∧ IsCoprime B Y := by
  unfold rightUnit ifUnit at hy
  split at hy
  · exact ⟨weight_mem hy,by assumption⟩
  · contradiction

theorem right_unit_bounds (hh : Fit m t h) (Y : Poly) :
    0 ≤ rightUnit B m t h Y ∧ rightUnit B m t h Y ≤ (price m:ℝ)^m := by
  unfold rightUnit ifUnit
  split
  · exact weight_bounds hh Y
  · exact ⟨le_rfl,by positivity⟩

theorem good_sample [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot I)]
    (hb : B.Monic) (hs : Squarefree B) (hi : I.Monic) (ht : I.natDegree ≤ t)
    (hc : IsCoprime B I) (hr : rough y B) (hh : Fit m t h)
    (he : ∀ D ∈ profiles m t, (𝓺:ℝ)^(rest h D) * tableCost B I j D ≤ E)
    (w : Obs B I j → ℝ) (hw : ∀ v, |w v| ≤ 1) :
    |(∑ Y ∈ sample m t h monics, ifUnit B Y (w (obs B I j Y))) -
      ((sample m t h monics).card:ℝ) / (Nat.card (Obs B I j):ℝ) * ∑ v, w v| ≤
        (t:ℝ)^m * E + B.natDegree * (𝓺:ℝ)^(h-y) := by
  refine le_trans ?_ (add_le_add le_rfl (missed_bound hb hr (sample_sub hh residual_monics)))
  rw [sample_sum hh residual_monics (fun Y => ifUnit B Y (w (obs B I j Y))),
    sample_sum hh residual_monics (missed B),sample_card hh residual_monics,Nat.cast_sum,
    sum_div,sum_mul,← sum_sub_distrib]
  let loss (D : Fin m → ℕ) := ∑ R ∈ monics (rest h D), ∑ x ∈ slots D, missed B (slotProduct x * R)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun D => E + loss D) ?_).trans ?_)
  · intro D hd
    have hl := ht.trans (remainder hh hd).1
    rw [Nat.cast_mul,card_monics,Nat.cast_pow,mul_comm ((𝓺:ℝ)^(rest h D))]
    exact (average_usable hb hs hi hc D (fun i => hl.trans_lt (rest_lt hh hd hd i))
      hl w hw).trans (add_le_add (he D hd) le_rfl)
  · rw [sum_add_distrib,sum_const,profiles_card,nsmul_eq_mul,Nat.cast_pow]

theorem good_spread (hb : B.Monic) (hs : Squarefree B) (hi : I.Monic)
    (ht : I.natDegree ≤ t) (hc : IsCoprime B I) (hr : rough y B) (hh : Fit m t h)
    (hj : B.natDegree+j+I.natDegree ≤ h)
    (he : ∀ D ∈ profiles m t, (𝓺:ℝ)^(rest h D) * tableCost B I j D ≤ E) :
    Spread B I j h (rightUnit B m t h)
      ((price m:ℝ)^m * ((t:ℝ)^m * E + B.natDegree * (𝓺:ℝ)^(h-y))) := by
  have finB : Finite (AdjoinRoot B) := (Nat.card_pos_iff.mp (by rw [rc hb]; positivity)).2
  have finI : Finite (AdjoinRoot I) := (Nat.card_pos_iff.mp (by rw [rc hi]; positivity)).2
  let _ : Fintype (AdjoinRoot B) := Fintype.ofFinite (AdjoinRoot B)
  let _ : Fintype (AdjoinRoot I) := Fintype.ofFinite (AdjoinRoot I)
  refine spread_of_average hb hi hj ?_
  intro w hw
  have hq : rightScale m t h * ((sample m t h monics).card:ℝ) = (𝓺:ℝ)^h :=
    div_mul_cancel₀ _ (by exact_mod_cast (right_pos hh).ne')
  have eq (Y : Poly) : rightUnit B m t h Y * w (obs B I j Y) =
      rightWeight m t h Y * ifUnit B Y (w (obs B I j Y)) := by
    simp [rightUnit,ifUnit,ite_mul,mul_ite]
  simp_rw [eq]
  rw [sample_normalized hh (fun Y => ifUnit B Y (w (obs B I j Y))),← hq,mul_div_assoc,
    mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (scale_nonneg _ _ _)]
  exact mul_le_mul (scale_le hh) (good_sample hb hs hi ht hc hr hh he w hw)
    (abs_nonneg _) (by positivity)

end Windows

end
end OddGoldbach

end FFUnitWindows

end
