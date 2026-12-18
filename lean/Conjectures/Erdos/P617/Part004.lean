import Mathlib
import Conjectures.Erdos.P617.Part003
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
namespace Advanced
open Certificate
variable {D : Window} {R : V → Entry} {p n u w k m b e T U : ℕ}
variable {g : Grid} {c : Chart}
variable {B : ℕ} {l : Rows} {charts : List Chart}
open Certificate (eBudget Grid Chart)
def dtightSix : Window := ⟨16,6,3,2,12,7,63,6⟩
def gtightSix : Grid := ⟨8,5,5,4⟩
def ctightSix_0 : Chart := ⟨⟨12,6,7,2⟩, 0x380cf000c52d09d2908f1f87b1b0610000000000000000000000122000003fc00000e0334ba2eca82649620c781a46015c480f0360881e06c000000000000000fd398d5358c72e0ab278952087b1d065178571203b0cc2106c1900000000000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb2a099258831e069180550ec370d0000000000000000000000000000000d631cb82ac9e254821e47217c54140380d4320681906400000000000000000000000000000000000000000000000000000e0320c01a060180040100400000003f400000d4000002849a000801e47000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340c83006018060010040100000000000000000000000000000000000000521404e0d0320c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010040000000000000000000000000000000000000000000000000000060180600100401⟩
def ctightSix_1 : Chart := ⟨⟨11,9,11,3⟩, 0x2c0000009622c001cc62000471043d00000000000000000000000000000000000000b00000021c000005e000000fc00000290a429000000000000000000000000000000000000000000000000000000000000000000001505415000000000000000000000000000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178000003f000000a4000000000000000000000000000000000000000000000000000000000000000000000000000150540000000000000000000000000000000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def ctightSix_2 : Chart := ⟨⟨7,1,3,1⟩, 0xb40000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec00000000000004400000000000000000000000000000000000000000000000000000000000000000110000d00000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0d03400004010000000000000000000000000000000000000000000000740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100400000000000000000000000000000000000000000000000000000340d0340100401⟩
def ctightSix_3 : Chart := ⟨⟨2,4,2,1⟩, 0x2800000070000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def ctightSix_4 : Chart := ⟨⟨5,5,2,1⟩, 0x134000000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def tightSixPrices : List Chart := [ctightSix_0, ctightSix_1, ctightSix_2, ctightSix_3, ctightSix_4]

theorem tightSixCheck : tightSixPrices.all (checkChart dtightSix gtightSix) = true := by decide +kernel

theorem tightSixRows : allProfiles dtightSix gtightSix tightSixPrices (eBudget dtightSix) = true := by decide +kernel

theorem tightSixElim (H : Hard dtightSix I R B p) : False :=
  automatic (by decide) tightSixCheck tightSixRows H

def dtightExtra : Window := ⟨16,6,3,3,12,7,63,6⟩
def gtightExtra : Grid := ⟨6,4,5,3⟩
def ctightExtra_0 : Chart := ⟨⟨11,6,7,1⟩, 0x2fcb128c962708f208781a864180590fc3d0ec3900000000000000000000000d3308b22c4a627c9620c7e1e47316057154530e4380d8350741d0741d000000000000000000000000000000000000000000000000000e4380d8350701a0601601403004013600000000294a00000020c7e1e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0370d8350641805c16008010040100000000000000000000000000000015855150530e0370d835000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401004010000000000000000000000000000000000000000000000000005c16058160040100401⟩
def ctightExtra_1 : Chart := ⟨⟨1,1,1,0⟩, 0x380000000000000000000000000070000000000000000000005c00000000440000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def tightExtraPrices : List Chart := [ctightExtra_0, ctightExtra_1]

theorem tightExtraCheck : tightExtraPrices.all (checkChart dtightExtra gtightExtra) = true := by decide +kernel

theorem tightExtraRows : allProfiles dtightExtra gtightExtra tightExtraPrices 3 = true := by decide +kernel

theorem tightExtraElim (H : Hard dtightExtra I R B p) (es : (∑ i ∈ I, (R i).e) ≤ 3) : False :=
  eliminate tightExtraCheck tightExtraRows H es
end Advanced


end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

variable {e w v m : ℕ} {F : V → V} {D : Window}

lemma all_missing (Q : V → ℕ) (h : ∀ x ∈ U, ∀ y ∈ U, Gᶜ.Adj x y → w ≤ Q x + Q y) :
    mass Gᶜ U * w ≤ 2*((U.card-1)*∑ x ∈ U, Q x) := by
  have each (x : V) (hx : x ∈ U) :
      deg Gᶜ U x * w + Q x ≤ (U.card-1)*Q x + (∑ y ∈ U, Q y) := by
    let M := nbrs Gᶜ U x
    have sub : M ⊆ U.erase x := fun y hy =>
      mem_erase.mpr ⟨(nbrs_adj hy).ne.symm,nbrs_sub _ _ _ hy⟩
    have b := sum_le_sum (s:=M) (fun y hy => h x hx y (nbrs_sub _ _ _ hy) (nbrs_adj hy))
    have l := b.trans (sum_le_sum_of_subset (f:=fun y => Q x + Q y) sub)
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hx] at l
    rw [← sum_erase_add U Q hx,← add_assoc]
    exact Nat.add_le_add_right l _
  have q := sum_le_sum each
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at q
  have t : U.card * (∑ x ∈ U, Q x) ≤ (U.card-1)*(∑ x ∈ U, Q x) + ∑ x ∈ U, Q x := by
    rw [← add_one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold mass cnt
  omega

lemma Strip.invoices (S : Strip G X A Y r d t w b e) (few : Few G X r 4)
    (cap : IndepCap G X 6) (sub : U ⊆ Y) (lim : cnt Gᶜ U A ≤ m) :
    prefixOK r b U.card m ∧ gapFee r (w-b) b U.card m ≤ ∑ x ∈ Y, billWeight G X A d e x := by
  let W := billWeight G X A d e
  have dis := S.dis.mono_right sub
  have l : 2*quota r b U.card ≤ mass Gᶜ U + 2*cnt Gᶜ U A := by
    have p := S.pal.small_mass (A ∪ U)
    have z : mass Gᶜ A = 0 := indep_mass (by simpa using S.complete)
    rw [card_union_of_disjoint dis,mass_union _ dis,z] at p
    have sz : A.card+(b+1)=r := by have := S.deficit_eq; have := S.pal.hr; omega
    unfold quota
    rw [show ∀ i j : ℕ, 2*max i j = max (2*i) (2*j) from fun _ _ => by omega]
    refine max_le ?_ ?_
    · split
      · rename_i q
        have f := few (A ∪ U) (union_subset S.sa (sub.trans S.sy)) (by
          rw [card_union_of_disjoint dis]; omega)
        rw [mass_union _ dis,z] at f
        omega
      simp
    by_cases j : U.card ≤ b+1
    · simp [Nat.sub_eq_zero_of_le j]
    linarith only [p,congrArg (fun s => s*(r-1)) sz,congrArg (fun s => s*(r-1))
      (Nat.sub_add_cancel (show b+1 ≤ U.card by omega))]
  constructor
  · have c := floor_mass (cap.mono (sub.trans S.sy)) 1
    have q := mass_compl G U
    unfold prefixOK
    omega
  have q := all_missing (U:=U) (w:=w-b) (G:=G) (fun x => W x + deg Gᶜ A x)
    (fun _ hx _ hy o => by
      have h := S.both (sub hx) (sub hy) o
      unfold W; omega)
  rw [sum_add_distrib] at q
  have c : (∑ x ∈ U, W x) ≤ ∑ x ∈ Y, W x := sum_le_sum_of_subset sub
  change mass Gᶜ U * (w-b) ≤ 2*((U.card-1)*((∑ x ∈ U, W x)+cnt Gᶜ U A)) at q
  have bnd : (quota r b U.card-m)*(w-b) ≤ (U.card-1)*((∑ x ∈ Y, W x)+m) := by
    linarith only [q,Nat.mul_le_mul_right (w-b) (show 2*(quota r b U.card-m) ≤ mass Gᶜ U by omega),
      Nat.mul_le_mul_left (U.card-1) (add_le_add c lim)]
  unfold gapFee
  by_cases small : U.card ≤ 1
  · simp [Nat.sub_eq_zero_of_le small]
  apply Nat.sub_le_iff_le_add.mpr
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul,mul_comm _ (U.card-1)]
  unfold W at bnd
  omega


lemma visit_arith {q f M : ℕ} (lo : 1 ≤ a) (hi : a ≤ f) (lim : f ≤ t)
    (p : (q-v-f)*f ≤ M) : visitFee q M a t ≤ v := by
  by_contra! high
  obtain ⟨x,y⟩ := lt_min_iff.mp high
  have l : M < (q-v-a)*a := by
    rw [← Nat.div_lt_iff_lt_mul (by omega : 0<a)]
    omega
  have h : M < (q-v-t)*t := by
    rw [← Nat.div_lt_iff_lt_mul (by omega : 0<t)]
    omega
  have tv : t < q-v := by
    rw [Nat.lt_sub_iff_add_lt,add_comm,← Nat.lt_sub_iff_add_lt]
    exact lt_of_lt_of_le y (Nat.sub_le ..)
  have f0 : q-v-f+f = q-v := by omega
  rcases le_total (a+f) (q-v) with z|z
  · linarith only [l,p,Nat.mul_le_mul_left (f-a) z,
      congrArg (fun u => u*(q-v)) (Nat.sub_add_cancel hi),
      congrArg (fun u => u*(a+f)) (Nat.sub_add_cancel hi),congrArg (fun u => u*a)
        (show q-v-a+a=q-v by omega),congrArg (fun u => u*f) f0]
  linarith only [h,p,Nat.mul_le_mul_left (t-f) (show q-v ≤ t+f by omega),
    congrArg (fun u => u*(q-v)) (Nat.sub_add_cancel lim),
    congrArg (fun u => u*(t+f)) (Nat.sub_add_cancel lim),congrArg (fun u => u*t)
      (show q-v-t+t=q-v by omega),congrArg (fun u => u*f) f0]

lemma Strip.visitor (S : Strip G X A Y r d t w b e)
    (hx : x ∈ Y) (lo : 1 ≤ a) (hi : a ≤ deg Gᶜ A x) (lim : deg Gᶜ A x ≤ v) :
    visitFee (w-b-e) (∑ y ∈ A, billWeight G X A d e y) a v ≤ billWeight G X A d e x := by
  let L := nbrs Gᶜ A x
  let W := billWeight G X A d e
  have sa : L ⊆ A := nbrs_sub ..
  have l (y : V) (hy : y ∈ L) : w-b-e-W x-deg Gᶜ A x ≤ W y := by
    have h := S.missed hx (sa hy) ((compl_adj ..).mp (nbrs_adj hy)).2
    unfold W; omega
  have p := (sum_le_sum l).trans (sum_le_sum_of_subset (f:=W) sa)
  rw [sum_const,smul_eq_mul,mul_comm] at p
  exact visit_arith lo hi lim p

lemma Strip.hit_sum (S : Strip G X A Y r d t w b e)
    (T Z : ℕ) (lo : 1 ≤ T) (all : ∀ x ∈ Y, deg Gᶜ A x ≤ Z) :
    (entryOf G A Y e b T).hit w T Z (∑ y ∈ A, billWeight G X A d e y) ≤
      ∑ x ∈ Y, billWeight G X A d e x := by
  let W := billWeight G X A d e
  let C := visitFee (w-b-e) (∑ y ∈ A, W y)
  have cost (a v : ℕ) {U : Finset V} (su : U ⊆ Y) (sub : tier G A Y a ⊆ U)
      (ub : ∀ x ∈ U, deg Gᶜ A x ≤ v) :
      (U.card - (tier G A Y a).card) * C (a+1) v + (∑ y ∈ tier G A Y a, W y) ≤
        ∑ x ∈ U, W x := by
    have l := sum_le_sum (s:=U \ tier G A Y a) (fun x hx => by
      obtain ⟨s,o⟩ := mem_sdiff.mp hx
      exact S.visitor (su s) (show 1≤a+1 by omega)
        (Nat.lt_of_not_ge (fun f => o (mem_filter.mpr ⟨su s,f⟩))) (ub x s))
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at l
    exact (Nat.add_le_add_right l _).trans (sum_sdiff sub).le
  have p (t : ℕ) : ∀ x ∈ tier G A Y t, deg Gᶜ A x ≤ t := fun _ h => (mem_filter.mp h).2
  have h := cost 0 1 (filter_subset ..) (tier_le _ _ _ (by decide)) (p 1)
  have m := cost 1 T (filter_subset ..) (tier_le _ _ _ lo) (p T)
  have k := cost T Z Subset.rfl (filter_subset ..) all
  change ((tier G A Y 1).card-(tier G A Y 0).card)*C 1 1+
    ((tier G A Y T).card-(tier G A Y 1).card)*C 2 T+
    (Y.card-(tier G A Y T).card)*C (T+1) Z ≤ ∑ x ∈ Y, W x
  simp only [tier,Nat.reduceAdd] at h m k ⊢
  omega

lemma Strip.charge (S : Strip G X A Y D.r d t D.w b e)
    (few : Few G X D.r 4) (cap : IndepCap G X 6)
    (T L : ℕ) (lo : 1 ≤ T) (zero : b=0 → T ≤ 2)
    (all : ∀ x ∈ Y, deg Gᶜ A x ≤ L)
    (ban : D.s=3 → b=1 → T=1 → (tier G A Y 0).card=0) :
    (entryOf G A Y e b T).exactFit D T L ∧
      (entryOf G A Y e b T).fee D T L ≤ billCost G X A Y d e := by
  let Z := tier G A Y 0
  let H := tier G A Y 1
  let M := tier G A Y T
  have zh : Z ⊆ H := tier_le _ _ _ (by decide)
  have hm : H ⊆ M := tier_le _ _ _ lo
  have my : M ⊆ Y := filter_subset ..
  have z : cnt Gᶜ Z A ≤ 0 := by
    simpa using cnt_ub Gᶜ Z A 0 (fun _ hx => (mem_filter.mp hx).2)
  have h : cnt Gᶜ H A ≤ H.card-Z.card := by
    have a := tier_cnt G A H zh (t:=1) (fun _ hx => (mem_filter.mp hx).2)
    omega
  have m : cnt Gᶜ M A ≤ H.card-Z.card+(M.card-H.card)*T :=
    (tier_cnt G A M hm (t:=T) (fun _ hx => (mem_filter.mp hx).2)).trans
      (Nat.add_le_add_right h _)
  have y := (tier_cnt G A Y my all).trans (Nat.add_le_add_right m _)
  have u₀ := S.invoices few cap (zh.trans (hm.trans my)) z
  have u₁ := S.invoices few cap (hm.trans my) h
  have u₂ := S.invoices few cap my m
  have u₃ := S.invoices few cap Subset.rfl y
  refine ⟨⟨S.legal T L lo zero all,ban,u₀.1,u₁.1,u₂.1,u₃.1⟩,?_⟩
  let W := billWeight G X A d e
  let v := entryOf G A Y e b T
  have a : v.gap D.r D.w T L ≤ ∑ x ∈ Y, W x :=
    max_le (max_le u₀.2 u₁.2) (max_le u₂.2 u₃.2)
  have g : v.hit D.w T L (∑ x ∈ A, W x) ≤ ∑ x ∈ Y, W x := S.hit_sum T L lo all
  unfold Entry.fee
  refine max_le (S.lower T L lo all) ?_
  rw [billCost,sum_union S.dis]
  rcases lt_or_ge (∑ x ∈ A, W x) 16 with j|j
  · exact (cheapest_le j).trans (Nat.add_le_add_left (max_le a g) _)
  exact cheapest_cap.trans (add_le_add j a)

lemma Realizes.hard (H : Realizes D G X I F d t) (few : Few G X D.r 4)
    (cap : IndepCap G X 6)
    (ban : D.s=3 → totalDef G X I D.r=1 → ∀ i ∈ I, deficit G X I D.r i=1 →
      (tier G (row G X I i) (allot G X I F i) 0).card=0)
    (pos : D.h+1=D.s → 0 < totalDef G X I D.r) :
    let R := tabulate G X I F D.r d
    let B := totalDef G X I D.r
    let p := posDef G X I D.r
    Hard D I R B p := by
  intro R B p
  have ev (i : V) (hi : i ∈ I) :=
    (H.strip hi).charge (D:=D) few cap (threshold G X I D.r i) (third D.r B)
      (two_limit_one ..) (fun zero => by rw [threshold,zero]; exact zero_threshold ..)
      (fun _ hx => H.sel.sharp hx) (by
        intro eq e one
        apply ban eq _ i hi e
        have l := single_le_sum (f:=deficit G X I D.r) (fun _ _ => Nat.zero_le _) hi
        rw [threshold,e,twoLimit] at one
        unfold totalDef at *
        split at one
        · omega
        rename_i g
        have q : 1 ≤ Nat.sqrt (1+1*((∑ u ∈ I, deficit G X I D.r u) - 1 -
            (posDef G X I D.r-2))) := by rw [Nat.le_sqrt']; omega
        omega)
  refine ⟨H.feasible,(fun i hi => (ev i hi).1),?_,pos⟩
  let s := sur G X d
  have each (i : V) (hi : i ∈ I) :
      prepaid D (R i).b (R i).e + (R i).price D B p ≤
        (∑ x ∈ row G X I i, s x) + ∑ x ∈ allot G X I F i, s x := by
    have h := H.strip hi
    have low := (ev i hi).2
    have c : prepaid D (R i).b (R i).e = (row G X I i).card*s i := by
      change (D.r-1-deficit G X I D.r i)*s i = _
      rw [← h.deficit_eq,Nat.add_sub_cancel]
    rw [c]
    exact (Nat.add_le_add_left low _).trans ((add_comm ..).le.trans h.cost.le)
  have a := sum_le_sum each
  rw [sum_add_distrib (f := fun i => ∑ x ∈ row G X I i, s x)] at a
  have l := H.sel.base.row_partition s
  have u := H.sel.pick.spending s
  have h : (∑ x ∈ X, s x) + d * X.card = mass G X := sur_sum H.ec.low
  have := H.cost
  omega


end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

open Davis617
variable {J L W : Finset V}

lemma cnt_join (G : SimpleGraph V) (A : Finset V) (d : Disjoint B J) :
    cnt G A (B ∪ J) = cnt G A B + cnt G A J := by
  unfold cnt
  simp_rw [deg_union G d]
  rw [sum_add_distrib]

lemma fifteen_cross (C : Palette G 16) (f : Few G X 16 4)
    (cap : IndepCap G Y 3) (sy : Y ⊆ X)
    (sa : A ⊆ Y) (sb : B ⊆ Y) (sc : J ⊆ Y)
    (ab : Disjoint A B) (ac : Disjoint A J) (bc : Disjoint B J)
    (a : A.card=15) (b : B.card=15) (c : J.card=15)
    (ca : G.IsClique (A:Set V)) (cb : G.IsClique (B:Set V)) (cj : G.IsClique (J:Set V))
    (hx : x ∈ Y) (out : x ∉ A ∪ B ∪ J) :
    794 ≤ mass G (A ∪ B ∪ J) + 4 * deg G (A ∪ B ∪ J) x := by
  have l (U : Finset V) (sub : U ⊆ Y) (size : U.card=15) (cl : G.IsClique (U:Set V))
      (big : x ∉ U) : 4 ≤ deg Gᶜ U x := by
    have y := f (insert x U) (insert_subset_iff.mpr ⟨sy hx,sub.trans sy⟩)
      (by rw [card_insert_of_notMem big,size])
    rw [mass_insert _ big,show mass Gᶜ U=0 from indep_mass (by simpa)] at y
    omega
  simp only [mem_union,not_or] at out
  obtain ⟨⟨xa,xb⟩,xc⟩ := out
  have tri := tri_cap cap hx sa sb sc ab ac bc
    (pair_cross (a:=0) (b:=0) C ab ca cb xa xb a b rfl)
    (pair_cross (a:=0) (b:=0) C ac ca cj xa xc a c rfl)
    (pair_cross (a:=0) (b:=0) C bc cb cj xb xc b c rfl)
  have cr := tri.cross (l A sa a ca xa) (l B sb b cb xb) (l J sc c cj xc)
  have d : Disjoint (A ∪ B) J := disjoint_union_left.mpr ⟨ac,bc⟩
  rw [mass_union _ d,mass_union _ ab,cnt_join _ _ ab,deg_union _ d,deg_union _ ab,
    symm_cnt G J A,symm_cnt G J B,symm_cnt G B A]
  have p := clique_mass ca
  have q := clique_mass cb
  have r := clique_mass cj
  rw [a] at p
  rw [b] at q
  rw [c] at r
  have i := deg_compl G xa
  have j := deg_compl G xb
  have k := deg_compl G xc
  omega

lemma no_trio (C : Palette G 16) (f : Few G X 16 4)
    (cap : IndepCap G X 3) (n : X.card=47) (cost : mass G X ≤ 782)
    (sa : A ⊆ X) (sb : B ⊆ X) (sc : J ⊆ X)
    (ab : Disjoint A B) (ac : Disjoint A J) (bc : Disjoint B J)
    (a : A.card=15) (b : B.card=15) (c : J.card=15)
    (ca : G.IsClique (A:Set V)) (cb : G.IsClique (B:Set V)) (cj : G.IsClique (J:Set V)) :
    False := by
  let L := A ∪ B ∪ J
  have sl : L ⊆ X := union_subset (union_subset sa sb) sc
  have sz : (X \ L).card=2 := by
    rw [card_sdiff_of_subset sl]
    unfold L
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),
      card_union_of_disjoint ab,n,a,b,c]
  have h := sum_le_sum (s:=X \ L) (fun x hx =>
    fifteen_cross C f cap Subset.rfl sa sb sc ab ac bc a b c ca cb cj
      (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  change (∑ _ ∈ X \ L, 794) ≤ ∑ x ∈ X \ L, (mass G L+4*deg G L x) at h
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,sz,← mul_sum] at h
  change 2*794 ≤ 2*mass G L + 4*cnt G (X \ L) L at h
  have e := mass_union G (show Disjoint L (X \ L) from
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁))
  rw [union_sdiff_of_subset sl] at e
  omega


lemma Base.full_rows (H : Base G X I) (cl : CliqueCap G X 15)
    (z : totalDef G X I 16=0) (hi : i ∈ I) :
    (row G X I i).card=15 := by
  have l := single_le_sum (f:=deficit G X I 16) (fun _ _ => Nat.zero_le _) hi
  have h := deficit_eq (r:=16) cl H hi
  unfold totalDef at z
  omega

lemma Base.three_cost (H : Base G X I) (C : Palette G 16) (f : Few G X 16 4)
    (cl : CliqueCap G X 15) (n : X.card=47) (cost : mass G X ≤ 782) (sz : I.card=3) :
    0 < totalDef G X I 16 := by
  by_contra! h
  have b {i : V} (hi : i ∈ I) := H.full_rows cl (Nat.eq_zero_of_le_zero h) hi
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp sz
  have li : i ∈ I := by rw [eq]; simp
  have lj : j ∈ I := by rw [eq]; simp
  have lk : k ∈ I := by rw [eq]; simp
  have cap := H.cap
  rw [sz] at cap
  exact no_trio C f cap n cost (row_sub ..) (row_sub ..) (row_sub ..)
    (row_disjoint _ _ _ ij) (row_disjoint _ _ _ ik) (row_disjoint _ _ _ jk)
    (b li) (b lj) (b lk) (H.row_cl li) (H.row_cl lj) (H.row_cl lk)

lemma Base.three_ban (H : Base G X I) (C : Palette G 16) (f : Few G X 16 4)
    (cl : CliqueCap G X 15) (n : X.card=47) (cost : mass G X ≤ 782) (sz : I.card=3)
    (one : totalDef G X I 16=1) (hi : i ∈ I) (h : deficit G X I 16 i=1)
    (F : V → V) : (tier G (row G X I i) (allot G X I F i) 0).card=0 := by
  by_contra! nz
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
  obtain ⟨ha,miss⟩ := mem_filter.mp hx
  have u : x ∈ exterior G X I := (mem_filter.mp ha).1
  have out (j : V) : x ∉ row G X I j := disjoint_right.mp (outside_disj ..) u
  have l : (I.erase i).card = 2 := by rw [card_erase_of_mem hi,sz]
  obtain ⟨j,k,jk,eq⟩ := card_eq_two.mp l
  have lj : j ∈ I.erase i := by rw [eq]; simp
  have lk : k ∈ I.erase i := by rw [eq]; simp
  have oj := mem_erase.mp lj
  have ok := mem_erase.mp lk
  have a := deficit_eq (r:=16) cl H hi
  have b := deficit_eq (r:=16) cl H oj.2
  have c := deficit_eq (r:=16) cl H ok.2
  have t := sum_erase_add I (deficit G X I 16) hi
  rw [eq,sum_pair jk] at t
  unfold totalDef at one
  have cap := H.cap
  rw [sz] at cap
  have cx : G.IsClique (↑(insert x (row G X I i) : Finset V):Set V) := by
    rw [coe_insert]
    apply (H.row_cl hi).insert
    intro y hy ne
    by_contra v
    have := deg_le_of_mem (G:=Gᶜ) (show Gᶜ.Adj x y from ⟨ne,v⟩)
      (show y ∈ row G X I i from hy)
    omega
  exact no_trio C f cap n cost
    (insert_subset_iff.mpr ⟨outside_sub _ _ _ u,row_sub ..⟩) (row_sub ..) (row_sub ..)
    (disjoint_insert_left.mpr ⟨out j,row_disjoint _ _ _ oj.1.symm⟩)
    (disjoint_insert_left.mpr ⟨out k,row_disjoint _ _ _ ok.1.symm⟩)
    (row_disjoint _ _ _ jk)
    (by rw [card_insert_of_notMem (out i)]; omega) (by omega) (by omega)
    cx (H.row_cl oj.2) (H.row_cl ok.2)


lemma mass_in (G : SimpleGraph V) (sub : A ⊆ W) :
    mass G A = ∑ x ∈ W, if x ∈ A then deg G A x else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]; rfl

lemma mass_lattice (G : SimpleGraph V) (sa : A ⊆ W) (sb : B ⊆ W) :
    mass G A + mass G B ≤ mass G W + mass G (A ∩ B) := by
  rw [mass_in G sa,mass_in G sb,mass_in G (inter_subset_left.trans sa : A ∩ B ⊆ W),
    mass,cnt,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum (fun x _ => ?_)
  simp only [mem_inter]
  split_ifs with u v
  · have a : deg G (A ∪ B) x + deg G (A ∩ B) x = deg G A x + deg G B x := by
      unfold deg
      rw [filter_union,show (A ∩ B).filter (G.Adj x) = A.filter (G.Adj x) ∩ B.filter (G.Adj x)
        from by ext v; simp; tauto]
      exact card_union_add_card_inter ..
    rw [← a]
    exact Nat.add_le_add_right (deg_mono _ (union_subset sa sb) _) _
  all_goals have := deg_mono G sa x; have := deg_mono G sb x; first | omega | tauto

def region (G : SimpleGraph V) (X I : Finset V) (x : V) :=
  (Davis617.support G I x).biUnion (row G X I)

lemma region_sub (G : SimpleGraph V) (X I : Finset V) (x : V) :
    region G X I x ⊆ X \ exterior G X I := by
  intro y hy
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
  exact mem_sdiff.mpr ⟨row_sub _ _ _ _ h,disjoint_left.mp (outside_disj ..) h⟩

lemma Base.tri_region (H : Base G X I) (C : Palette G 16) (f : Few G X 16 4)
    (cl : CliqueCap G X 15) (q : totalDef G X I 16=0) (hx : x ∈ exterior G X I)
    (tri : (Davis617.support G I x).card=3) :
    (region G X I x).card = 45 ∧ 794 ≤ mass G (region G X I x)+4*deg G (X \ exterior G X I) x := by
  let Y := restrictRows G X I (Davis617.support G I x)
  have sub : Davis617.support G I x ⊆ I := filter_subset ..
  have cap : IndepCap G Y 3 := by have b := H.induced sub; rwa [tri] at b
  have h (i : V) (hi : i ∈ Davis617.support G I x) : row G X I i ⊆ Y := by
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨a,b.subset.trans (singleton_subset_iff.mpr hi)⟩
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp tri
  have li : i ∈ Davis617.support G I x := by rw [eq]; simp
  have lj : j ∈ Davis617.support G I x := by rw [eq]; simp
  have lk : k ∈ Davis617.support G I x := by rw [eq]; simp
  have ci := H.full_rows cl q (sub li)
  have cj := H.full_rows cl q (sub lj)
  have ck := H.full_rows cl q (sub lk)
  have e : region G X I x = row G X I i ∪ row G X I j ∪ row G X I k := by
    rw [region,eq,biUnion_insert,biUnion_insert,singleton_biUnion,union_assoc]
  have d := region_sub G X I x
  rw [e] at d ⊢
  constructor
  · rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨row_disjoint G X I ik,row_disjoint G X I jk⟩),card_union_of_disjoint
      (row_disjoint _ _ _ ij),ci,cj,ck]
  have u := fifteen_cross C f cap (filter_subset ..) (h _ li) (h _ lj) (h _ lk)
    (row_disjoint _ _ _ ij) (row_disjoint _ _ _ ik) (row_disjoint _ _ _ jk)
    ci cj ck (H.row_cl (sub li)) (H.row_cl (sub lj)) (H.row_cl (sub lk))
    (mem_filter.mpr ⟨outside_sub _ _ _ hx,Subset.rfl⟩) (fun e => (mem_sdiff.mp (d e)).2 hx)
  exact u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (deg_mono G d x)) _)


lemma Base.regions_cover (H : Base G X I) (cl : CliqueCap G X 15)
    (low : ∀ v ∈ X, 16 ≤ deg G X v)
    (size : (exterior G X I).card=3)
    (hx : x ∈ exterior G X I) (hy : y ∈ exterior G X I) (xy : x ≠ y) :
    region G X I x ∪ region G X I y = X \ exterior G X I := by
  refine Subset.antisymm (union_subset (region_sub ..) (region_sub ..)) ?_
  intro v hv
  obtain ⟨vx,ov⟩ := mem_sdiff.mp hv
  have z := H.nbr vx
  have small : (Davis617.support G I v).card < 2 :=
    Nat.lt_of_not_ge fun h => ov (mem_filter.mpr ⟨vx,h⟩)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (Davis617.support G I v).card=1 by omega)
  have mem : v ∈ row G X I j := mem_filter.mpr ⟨vx,hj⟩
  have hj' : j ∈ I :=
    (show Davis617.support G I v ⊆ I from filter_subset ..) (by rw [hj]; simp)
  by_cases a : j ∈ Davis617.support G I x
  · exact mem_union_left _ (mem_biUnion.mpr ⟨_,a,mem⟩)
  by_cases b : j ∈ Davis617.support G I y
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,b,mem⟩)
  have m : labels G X I j ⊆ ((exterior G X I).erase x).erase y := by
    intro p hp
    obtain ⟨e,u⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun r => b (r ▸ u),mem_erase.mpr ⟨fun r => a (r ▸ u),e⟩⟩
  have q := card_le_card m
  rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩),card_erase_of_mem hx,size] at q
  have p := label_bound H hj'
  have u := cl _ (row_sub ..) (H.row_cl hj')
  have w := low _ (H.sub hj')
  omega

lemma Base.quad_pair (H : Base G X I) (C : Palette G 16) (f : Few G X 16 4)
    (cl : CliqueCap G X 15) (low : ∀ v ∈ X, 16 ≤ deg G X v)
    (n : X.card=63) (cost : mass G X ≤ 1057)
    (q : totalDef G X I 16=0)
    (hx : x ∈ exterior G X I) (hy : y ∈ exterior G X I) (xy : x ≠ y)
    (tx : (Davis617.support G I x).card=3) (ty : (Davis617.support G I y).card=3)
    (size : (exterior G X I).card=3) :
    23 ≤ sur G X 16 x + sur G X 16 y := by
  let T := exterior G X I
  let W := X \ T
  have st : T ⊆ X := outside_sub ..
  have m : W.card=60 := by rw [show W=X \ T from rfl,card_sdiff_of_subset st,n]; unfold T; omega
  obtain ⟨a,u⟩ := H.tri_region C f cl q hx tx
  obtain ⟨b,v⟩ := H.tri_region C f cl q hy ty
  have k := card_union_add_card_inter (region G X I x) (region G X I y)
  rw [H.regions_cover cl low size hx hy xy, m,a,b] at k
  have h := C.pay (region G X I x ∩ region G X I y) 1
  rw [show (region G X I x ∩ region G X I y).card = 30 by omega] at h
  have l := mass_lattice G (region_sub G X I x) (region_sub G X I y)
  have r : X = W ∪ T := (sdiff_union_of_subset st).symm
  have c := mass_union G (show Disjoint W T from
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 h₂))
  rw [← r] at c
  have lo (z : V) (hz : z ∈ T) : 14 ≤ deg G W z := by
    have sub := deg_split G st z
    have g := low _ (st hz)
    have e := deg_self_compl G hz
    unfold W
    change T.card=3 at size
    omega
  have sub : ({x,y}:Finset V) ⊆ T :=
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have e := cnt_sdiff (G:=G) sub W
  have y1 := cnt_sum G (T \ {x,y}) W 14 (fun _ hz => lo _ (mem_sdiff.mp hz).1)
  rw [card_sdiff_of_subset sub,show ({x,y}:Finset V).card=2 by simp [xy],
    show T.card=3 from size] at y1
  rw [show cnt G {x,y} W = deg G W x + deg G W y from sum_pair xy] at e
  have x' := deg_mono G (show W ⊆ X from sdiff_subset) x
  have y' := deg_mono G (show W ⊆ X from sdiff_subset) y
  unfold sur W T at *
  omega


def qWindow : Window := ⟨16,4,2,2,14,3,49,4⟩

lemma Feasible.quad {R : V → Entry} {p : ℕ} (H : Feasible qWindow I R 0 p) :
    (∑ i ∈ I, (R i).e) ≤ 2 := by
  have zero (i : V) (hi : i ∈ I) : (R i).b=0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp H.total i hi
  have m (i : V) (hi : i ∈ I) : (R i).m=0 := (H.valid i hi).2.2.2.1 (zero i hi)
  have k (i : V) (hi : i ∈ I) (pos : 1 ≤ (R i).k) : 6 ≤ (R i).need qWindow 0 p := by
    have e : (R i).e ≤ 2 := H.rangeE i hi
    unfold Entry.need Entry.floor
    refine le_trans ?_ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [m i hi,zero i hi,show twoLimit 0 0 p=1 from rfl]
    rw [show threeLimit qWindow.r 0=6 by decide +kernel]
    change 6 ≤ bandPrice 14 (R i).e 2 6 ((R i).k-0)
    have l : 6 ≤ 14-(R i).e-6 := by omega
    unfold bandPrice
    have a := Nat.mul_le_mul pos l
    rw [Nat.sub_zero]
    omega
  have cc := H.cost
  rw [sum_add_distrib,sum_congr (s₁:=I) rfl (fun i hi =>
    show prepaid qWindow (R i).b (R i).e = 15*(R i).e by rw [zero i hi]; rfl), ← mul_sum] at cc
  change _ ≤ 49 at cc
  by_contra! high
  have u : (∑ i ∈ I, (R i).k)=0 := by
    apply sum_eq_zero
    intro i hi
    by_contra! bad
    have b := k i hi (by omega)
    have l := single_le_sum (f:=fun i => (R i).need qWindow 0 p) (fun _ _ => Nat.zero_le _) hi
    omega
  have l := H.counts.2.2.2.1
  rw [sum_eq_zero m,u] at l
  unfold incident at l
  rw [sum_add_distrib,sum_add_distrib,H.total,sum_const,smul_eq_mul,H.size] at l
  change 4*(3+0) ≤ 0+0+(4*2+0+_) at l
  omega


lemma Realizes.qpos {F : V → V} (H : Realizes qWindow G X I F 16 t)
    (f : Few G X 16 4) : 0 < totalDef G X I 16 := by
  by_contra! bad
  have zero : totalDef G X I 16 = 0 := Nat.eq_zero_of_le_zero bad
  have eq : qWindow.r=16 := rfl
  have n : X.card=63 := H.size
  have size := H.ext_size
  rw [eq,zero] at size
  change (exterior G X I).card=3 at size
  have cost : mass G X ≤ 16*X.card+49 := H.cost
  have cl : CliqueCap G X 15 := H.sel.cl
  let P := sur G X 16
  let E := ∑ i ∈ I, P i
  have cap : E ≤ 2 := by
    have e := H.feasible
    rw [eq,zero] at e
    exact Feasible.quad e
  have z (i : V) (hi : i ∈ I) : deficit G X I 16 i=0 := by
    have a := H.sel.base.full_rows cl zero hi
    have b := deficit_eq (r:=16) cl H.sel.base hi
    omega
  have deg (x : V) (hx : x ∈ exterior G X I) : 3 ≤ (Davis617.support G I x).card := by
    have u := (H.sel.point hx).2.1
    rw [eq,zeroHits,sum_congr (s₁:=Davis617.support G I x) rfl
      (fun i hi => ite_eq_left (z i (mem_filter.mp hi).1)),sum_const,smul_eq_mul,mul_one] at u
    omega
  have incid : (∑ x ∈ exterior G X I, (Davis617.support G I x).card) = 8+E := by
    have m : (∑ i ∈ I, (labels G X I i).card) =
        ∑ x ∈ exterior G X I, (Davis617.support G I x).card := by
      simpa using labels_incidence G X I (fun _ => 1)
    rw [← m,sum_congr (s₁:=I) rfl (fun i hi =>
      show (labels G X I i).card=2+P i by
        have b := H.label_size hi
        rw [eq,z i hi] at b
        exact b),sum_add_distrib,sum_const,smul_eq_mul,H.cap]
    rfl
  have bill : 15*E + (∑ x ∈ exterior G X I, P x) ≤ 49 := by
    have a := H.sel.base.row_partition P
    have p := sum_le_sum (s:=I) (fun i hi => show 15*P i ≤ ∑ x ∈ row G X I i, P x by
      have m := sum_le_sum (H.ec.best i hi)
      rw [sum_const,smul_eq_mul,H.sel.base.full_rows cl zero hi] at m
      exact m)
    rw [← mul_sum] at p
    have e : (∑ v ∈ X, P v)+16*X.card = mass G X := sur_sum H.ec.low
    unfold E
    omega
  obtain ⟨x,y,z,xy,xz,yz,ext⟩ := card_eq_three.mp size
  have hx : x ∈ exterior G X I := by rw [ext]; simp
  have hy : y ∈ exterior G X I := by rw [ext]; simp
  have hz : z ∈ exterior G X I := by rw [ext]; simp
  have pair {x y : V} (a : x ∈ exterior G X I) (b : y ∈ exterior G X I) (ne : x ≠ y) :
      (Davis617.support G I x).card=3 → (Davis617.support G I y).card=3 → 23 ≤ P x+P y :=
    fun l r => H.sel.base.quad_pair H.sel.pal f cl H.ec.low n (by omega)
      zero a b ne l r size
  have tx := deg _ hx
  have ty := deg _ hy
  have tz := deg _ hz
  have p := pair hx hy xy
  have q := pair hx hz xz
  have u := pair hy hz yz
  rw [ext,sum_insert (by simp [xy,xz]),sum_pair yz] at bill incid
  omega


end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}
open Davis617

lemma economic_total {u : ℕ} (low : ∀ x ∈ X, d ≤ deg G X x) (c : IndepCap G X s)
    (ok : ∃ I ⊆ X, G.IsIndepSet (I:Set V) ∧ I.card = s ∧ (∑ i ∈ I, sur G X d i) ≤ u) :
    ∃ I : Finset V, I.card = s ∧ Economy G X I d u ∧ (∑ i ∈ I, sur G X d i) ≤ u := by
  let z := sur G X d
  let S := X.powerset.filter fun (I : Finset V) => G.IsIndepSet (I:Set V) ∧ I.card = s ∧ (∑ i ∈ I, z i) ≤ u
  have ne : S.Nonempty := by
    obtain ⟨I,hI,e⟩ := ok
    exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr hI,e⟩⟩
  obtain ⟨I,hi,best⟩ := S.exists_min_image (fun I => ∑ i ∈ I, z i) ne
  obtain ⟨sub,ind,n,t⟩ := mem_filter.mp hi
  have sb := mem_powerset.mp sub
  refine ⟨I,n,⟨⟨sb,ind,by rwa [n]⟩,low,?_,?_⟩,t⟩
  · exact fun _ hi => (single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) hi).trans t
  intro i hi x hx
  change z i ≤ z x
  by_contra! cheaper
  obtain ⟨hX,sup⟩ := mem_filter.mp hx
  have out : x ∉ I := by
    intro h
    have eq := (support_pivot ind h).symm.trans sup
    obtain rfl := singleton_inj.mp eq
    exact lt_irrefl _ cheaper
  have m : x ∉ I.erase i := fun h => out (mem_of_mem_erase h)
  have h : insert x (I.erase i) ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
      ⟨hX,(erase_subset ..).trans sb⟩),indep_insert
        (fun _ hy _ hw => ind (mem_of_mem_erase hy) (mem_of_mem_erase hw)) ?_,?_,?_⟩
    · intro y hy e
      have f : y ∈ Davis617.support G I x :=
        mem_filter.mpr ⟨mem_of_mem_erase hy,.inr e.symm⟩
      rw [sup] at f
      exact (mem_erase.mp hy).1 (mem_singleton.mp f)
    · rw [card_insert_of_notMem m,card_erase_add_one hi,n]
    · rw [sum_insert m]
      exact le_trans (Nat.add_le_add_right cheaper.le _) (by rw [add_sum_erase _ _ hi]; exact t)
  have b := best _ h
  simp only [sum_insert m] at b
  have e := sum_erase_add I z hi
  omega


lemma strong_remove (C : Palette G r) (sub : A ⊆ X) (hi : ∀ x ∈ X \ A, d ≤ deg G X x) :
    mass G A + (2*d+1)*(X \ A).card + 2*(r-1)*(X \ A).card ≤
      mass G X + (X \ A).card^2 + 2*(r-1)*r := by
  have m := C.small_mass (X \ A)
  have z := mass_compl G (X \ A)
  have a := part_cnt G (show X \ A ⊆ X from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self sub] at a
  have c := cnt_sum G (X \ A) X d hi
  linarith only [m,z,a,c]

lemma cheap_or_total (M : Core G 16 X 6) (low : ∀ x ∈ X, 17 ≤ deg G X x)
    (base : At G 16 X 5 80 105 0) :
    (∃ I : Finset V, I.card=6 ∧ Economy G X I 17 2) ∨
    (∃ I : Finset V, I.card=6 ∧ Economy G X I 17 3 ∧ (∑ i ∈ I, sur G X 17 i) ≤ 3) := by
  let S := sur G X 17
  let T := X.filter fun x => deg G X x ≤ 19
  by_cases y : IndepCap G T 5
  · right
    have n : X.card=97 := M.n
    have cost := M.pay
    have u : (∑ x ∈ X, S x) ≤ 63 := by
      have b := sur_sum low
      unfold S; omega
    have high (x : V) (hx : x ∈ X \ T) : 20 ≤ deg G X x := by
      obtain ⟨s,w⟩ := mem_sdiff.mp hx
      have : ¬ deg G X x ≤ 19 := fun h => w (mem_filter.mpr ⟨s,h⟩)
      omega
    have st : T ⊆ X := filter_subset ..
    have a := M.strict (b:=5) (by decide) T st y
    have t := card_sdiff_add_card_eq_card st
    have h : 19 ≤ (X \ T).card := by
      have v := strong_remove M.pal st high
      by_contra! e
      rcases (show (X \ T).card=17 ∨ (X \ T).card=18 by omega) with eq|eq
      · have j := base _ st (by omega) y
        rw [eq] at v
        omega
      have j := short5_again M.pal (by decide) M.cl _ st (by omega) y
      rw [eq] at v
      omega
    let L := X.filter fun x => S x = 0
    let W := X.filter fun x => S x ≤ 3
    have l : L ⊆ X := filter_subset ..
    have w : W ⊆ X := filter_subset ..
    have left : 72 ≤ L.card := by
      have e : ∀ v ∈ X, (if v ∈ X \ L then 1 else 0) + (if v ∈ X \ T then 2 else 0) ≤ S v := by
        intro v hv
        simp only [L,T,S,sur,mem_sdiff,mem_filter,hv,true_and]
        split_ifs <;> omega
      have q := sum_le_sum e
      rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
        inter_eq_right.mpr sdiff_subset,inter_eq_right.mpr sdiff_subset,
        sum_const,sum_const,smul_eq_mul,smul_eq_mul] at q
      have z := card_sdiff_add_card_eq_card l
      omega
    have right : 91 ≤ W.card := by
      have e : ∀ v ∈ X, (if v ∈ X \ W then 1 else 0) + (if v ∈ X \ T then 3 else 0) ≤ S v := by
        intro v hv
        simp only [W,T,S,sur,mem_sdiff,mem_filter,hv,true_and]
        split_ifs <;> omega
      have q := sum_le_sum e
      rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
        inter_eq_right.mpr sdiff_subset,inter_eq_right.mpr sdiff_subset,
        sum_const,sum_const,smul_eq_mul,smul_eq_mul] at q
      have z := card_sdiff_add_card_eq_card w
      omega
    apply economic_total low M.cap
    have more : ¬IndepCap G L 4 := by
      intro e
      have b := M.strict (b:=4) (by decide) _ l e
      omega
    unfold IndepCap at more
    push Not at more
    obtain ⟨I,si,ind,sz⟩ := more
    have le : I.card ≤ 5 := y _ (si.trans (fun v hv =>
      mem_filter.mpr ⟨l hv,by have a := (mem_filter.mp hv).2; unfold S sur at a; omega⟩)) ind
    have sz' : I.card=5 := by omega
    have sw : I ⊆ W := si.trans (fun v hv =>
      mem_filter.mpr ⟨l hv,(mem_filter.mp hv).2.le.trans (by decide)⟩)
    have lo : ∀ i ∈ I, S i = 0 := fun _ hi => (mem_filter.mp (si hi)).2
    have v : ∃ x ∈ W \ I, ∀ i ∈ I, ¬G.Adj x i := by
      by_contra! no
      have q : (W \ I).card * 1 ≤ cnt G (W \ I) I :=
        cnt_sum G _ _ _ (fun x hx => by obtain ⟨i,hi,adj⟩ := no x hx; exact deg_le_of_mem adj hi)
      rw [symm_cnt,card_sdiff_of_subset sw] at q
      have z := cnt_mono G (Subset.rfl : I ⊆ I) (show W \ I ⊆ X from sdiff_subset.trans w)
      have v := cnt_ub G I X 17 (fun i hi => by have p := lo i hi; unfold S sur at p; omega)
      omega
    obtain ⟨x,hx,o⟩ := v
    obtain ⟨xw,out⟩ := mem_sdiff.mp hx
    refine ⟨insert x I,insert_subset_iff.mpr ⟨w xw,si.trans l⟩,indep_insert ind o,?_,?_⟩
    · rw [card_insert_of_notMem out,sz']
    rw [sum_insert out,sum_eq_zero lo,Nat.add_zero]
    exact (mem_filter.mp xw).2
  exact .inl (econ_exists low M.cap y)


end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

open Advanced

lemma Few.weaker (f : Few G X r 4) : Few G X r 3 :=
  fun A ha sz => (show 2*3 ≤ 2*4 by decide).trans (f A ha sz)

lemma realize_pick (D : Window) (C : Palette G D.r) (k : CliqueCap G X (D.r-1))
    (f : Few G X D.r 4) (hr : 4 ≤ D.r) (pair : PairBound G X t)
    (size : X.card = D.s*(D.r-1)+D.h) (cost : mass G X ≤ d*X.card+D.S)
    (degeq : d+2 = D.r+D.c) (joint : D.w+t+2*(d+1) ≤ X.card+(D.r-1))
    (small : 2*(d+D.u+1)+2 < 3*D.r) (low : D.s ≤ D.low)
    (sz : I.card=D.s) (ec : Economy G X I d D.u) :
    ∃ F : V → V, Realizes D G X I F d t := by
  obtain ⟨F,pick⟩ := pick_rows ec.toBase
  exact ⟨F,⟨ec.toBase,pick,C,k,f.weaker,hr⟩,ec,pair,degeq,joint,small,sz,
    (minCount_simple ..).trans (sz.le.trans low),size,cost⟩

lemma six_mono (c : IndepCap G X s) (h : s ≤ 6) : IndepCap G X 6 :=
  fun I hi i => (c I hi i).trans h

lemma cap3_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 4) : Limit G X 3 46 := by
  intro Y sy i
  by_contra! big
  have bound := three_short_limit C (by decide) k Y sy i
  have n : Y.card=47 := by omega
  have m := C.pay Y 2
  rw [n] at m
  have cost : mass G Y ≤ 782 := by omega
  have L : Limit G X 2 30 := limit_two_few C (by decide) k f.weaker
  have lo := lower_from_cap (d:=16) i L sy (by omega)
  have p : PairBound G Y 15 := i.pair_bound (fun A ha h => k _ (ha.trans sy) h.one_clique)
  obtain ⟨I,sz,ec⟩ := econ_exists lo i (layers_avail (u:=1) lo (L.mono sy) (by omega))
  obtain ⟨F,h⟩ := realize_pick dtightThree C (k.mono sy) (f.mono sy) (by decide) p
    n (show mass G Y ≤ 16*Y.card+30 by omega) (by decide) (by simp [dtightThree,n])
    (by decide) (by decide) sz ec
  refine tightThreeElim (h.hard (f.mono sy) (six_mono i (by decide)) ?_ ?_)
  · intro _ one j hj e
    exact ec.toBase.three_ban C (f.mono sy) (k.mono sy) n cost sz one hj e F
  exact fun _ => ec.toBase.three_cost C (f.mono sy) (k.mono sy) n cost sz

lemma cap4_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 4) : At G 16 X 4 64 90 0 ∧ At G 16 X 4 63 50 0 := by
  have L : Limit G X 2 30 := limit_two_few C (by decide) k f.weaker
  have T := cap3_16 C k f
  constructor
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=17) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    obtain ⟨I,sz,ec⟩ := econ_exists lo i (layers_avail (u:=1) lo (T.mono sy) (by omega))
    obtain ⟨F,h⟩ := realize_pick dtightFour C (k.mono sy) (f.mono sy) (by decide) p
      n (show mass G Y ≤ 17*Y.card+25 by omega) (by decide) (by simp [dtightFour,n])
      (by decide) (by decide) sz ec
    exact tightFourElim (h.hard (f.mono sy) (six_mono i (by decide))
      (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))
  · intro Y sy n i
    by_contra! cheap
    have lo := lower_from_cap (d:=16) i T sy (by omega)
    have p := i.pair_bound (L.mono sy)
    obtain ⟨I,sz,ec⟩ := econ_exists lo i (layers_avail (u:=2) lo (T.mono sy) (by omega))
    obtain ⟨F,h⟩ := realize_pick dtightOff C (k.mono sy) (f.mono sy) (by decide) p
      n (show mass G Y ≤ 16*Y.card+49 by omega) (by decide) (by simp [dtightOff,n])
      (by decide) (by decide) sz ec
    exact tightOffElim (h.hard (f.mono sy) (six_mono i (by decide))
      (by intro e; exact absurd e (by decide)) (fun _ => Realizes.qpos h (f.mono sy)))

lemma cap5_16 (C : Palette G 16) (k : CliqueCap G X 15)
    (f : Few G X 16 4) : At G 16 X 5 80 105 0 := by
  obtain ⟨base,off⟩ := cap4_16 C k f
  intro Y sy n i
  by_contra! cheap
  have l : Limit G X 4 64 := C.limit_four (by decide) X
  have r : Limit G X 3 47 := three_short_limit C (by decide) k
  have p : PairBound G Y 47 := i.pair_bound (r.mono sy)
  have lo (x : V) (hx : x ∈ Y) : 17 ≤ deg G Y x := by
    obtain ⟨v,hv,low⟩ := Y.exists_min_image (deg G Y) (card_pos.mp (by omega))
    have a := block_subset G hv
    have sub := (sdiff_subset (t:=block G Y v)).trans sy
    have m := card_sdiff_add_card_eq_card a
    have b := block_card G Y v
    have c := i.delete_block hv
    have g := lower_from_cap (d:=15) i l sy (by omega) v hv
    have y := low _ hx
    by_contra! small
    rcases (show deg G Y v=15 ∨ deg G Y v=16 by omega) with e|e
    · have cost := two_cost (r:=16) (k.mono sy) (by decide) p a (by omega)
        (fun v' hv' => by have := low _ (a hv'); omega)
      have t := base _ sub (by omega) c
      omega
    have cost := four_cost C (by decide) (k.mono sy) p a (by omega)
      (fun v' hv' => by have := low _ (a hv'); omega)
    have t := off _ sub (by omega) c
    omega
  obtain ⟨I,sz,ec⟩ := econ_exists lo i (layers_avail (u:=1) lo (l.mono sy) (by omega))
  obtain ⟨F,h⟩ := realize_pick dtightFive C (k.mono sy) (f.mono sy) (by decide) p
    n (show mass G Y ≤ 17*Y.card+24 by omega) (by decide) (by simp [dtightFive,n])
    (by decide) (by decide) sz ec
  exact tightFiveElim (h.hard (f.mono sy) (six_mono i (by decide))
    (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))

lemma no_core_16 (M : Core G 16 X a) : False := by
  have eq := M.six_16
  subst a
  have n : X.card=97 := M.n
  have f := M.four_missing (by decide)
  have base := cap5_16 M.pal M.cl f
  have pay := M.pay
  have p : PairBound G X 64 := M.cap.pair_bound (M.strict (b:=4) (by decide))
  have lo (x : V) (hx : x ∈ X) : 17 ≤ deg G X x := by
    by_contra! small
    have g := M.mindeg hx
    have b := block_subset G hx
    have m := card_sdiff_add_card_eq_card b
    have k := block_card G X x
    have c := M.cap.delete_block hx
    have cost := four_cost M.pal (by decide) M.cl p b (by omega)
      (fun _ hv => M.mindeg (b hv))
    have t := base _ sdiff_subset (by omega) c
    omega
  rcases cheap_or_total M lo base with ⟨I,sz,ec⟩|⟨I,sz,ec,sum⟩
  · obtain ⟨F,h⟩ := realize_pick dtightSix M.pal M.cl f (by decide) p
      n (show mass G X ≤ 17*X.card+63 by omega) (by decide) (by simp [dtightSix,n])
      (by decide) (by decide) sz ec
    exact tightSixElim (h.hard f M.cap
      (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))
  obtain ⟨F,h⟩ := realize_pick dtightExtra M.pal M.cl f (by decide) p
    n (show mass G X ≤ 17*X.card+63 by omega) (by decide) (by simp [dtightExtra,n])
    (by decide) (by decide) sz ec
  exact tightExtraElim (h.hard f M.cap
    (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide))) sum

theorem through_sixteen (r : ℕ) (hr : 3 ≤ r) (le : r ≤ 16) {W : Type} [Fintype W]
    (hn : Fintype.card W = r^2+1) (coloring : Sym2 W → Fin r) :
    ∃ (S : Finset W) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  by_cases six : r ≤ 15
  · exact through_fifteen r hr six hn coloring
  change Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨_,_,_,M⟩ := get_core (by omega) hn _ no
  have eq : r=16 := by omega
  subst r
  exact no_core_16 M


end
end Local617

end Bounty
