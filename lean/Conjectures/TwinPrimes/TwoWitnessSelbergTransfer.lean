import Conjectures.TwinPrimes.SelbergSquareLabelSubsets
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/- This proof uses the verified SelbergSquareLabelSubsets theorem,
submission sub_29d924bc63fe879c2c212de847835f82, and the task formulation
of the two-witness expansion. The error term uses a separate injection
into pairs of subsets and the set of two-element witness labels.
Reference for the finite model: GoldbachCircleToolkit.FiniteSelbergKernelKit
by Trisolar-ian, commit c75b16fc38f0453610fcbb72b6fec955534b89b3.
No toolkit source fragments are included. -/
open Finset
noncomputable section
namespace TW
abbrev Pair := ℕ × ℕ
def good (D : Finset ℕ) : Prop :=
  D.Nonempty ∧ ∀ d ∈ D, 0 < d ∧ Squarefree d ∧ ∀ k : ℕ, k ∣ d → k ∈ D
def tot (D : Finset ℕ) := ∑ d ∈ D, 1 / (Nat.totient d : ℝ)
def coef (D : Finset ℕ) (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * d *
  (∑ h ∈ D, if d*h ∈ D then 1 / (Nat.totient h : ℝ) else 0) / ((Nat.totient d : ℝ)*tot D)
def joinN (t u : Pair) := Nat.lcm (t.1*t.2) (Nat.lcm u.1 u.2)
def pairOK (t : Pair) := t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2
def tag (t : Pair) : Finset ℕ := {t.1,t.2}
def allPr (D : Finset ℕ) := D.biUnion Nat.primeFactors
def wt (P A : Finset ℕ) : ℝ := ∏ p ∈ P, if p ∈ A then 1/(p:ℝ) else 1-1/(p:ℝ)
def wtSum (D A : Finset ℕ) : ℝ := ∑ d ∈ D, if d.primeFactors ⊆ A then coef D d else 0

lemma one_mem {D : Finset ℕ} (h : good D) : 1 ∈ D := by
  obtain ⟨d,hd⟩ := h.1
  exact (h.2 d hd).2.2 _ (one_dvd _)

lemma tot_pos {D : Finset ℕ} (h : good D) : 0 < tot D := by
  apply sum_pos _ h.1
  intro i hi
  exact one_div_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (h.2 i hi).1)

lemma tag_sub {t : Pair} {D : Finset ℕ} (h : pairOK t) (a : t.1 ∈ D) (b : t.2 ∈ D) :
    tag t ⊆ allPr D := by
  simp only [tag,insert_subset_iff,singleton_subset_iff,allPr]
  exact ⟨mem_biUnion.mpr ⟨_,a,by rw [h.1.primeFactors];simp⟩,
    mem_biUnion.mpr ⟨_,b,by rw [h.2.1.primeFactors];simp⟩⟩

lemma pf_sub {d : ℕ} {D : Finset ℕ} (hd : d ∈ D) : d.primeFactors ⊆ allPr D :=
  fun _ hp => mem_biUnion.mpr ⟨d,hd,hp⟩

lemma tag_mul {t : Pair} (h : pairOK t) : (∏ p ∈ tag t, p) = t.1*t.2 := by
  simp [tag,h.2.2.ne]

lemma prime_tag {t : Pair} (h : pairOK t) :
    (t.1*t.2).primeFactors = tag t := by
  rw [Nat.primeFactors_mul h.1.ne_zero h.2.1.ne_zero, h.1.primeFactors, h.2.1.primeFactors]
  simp [tag]

lemma jpos {t u : Pair} (h : pairOK t) (ha : 0 < u.1) (hb : 0 < u.2) :
    joinN t u ≠ 0 :=
  (Nat.lcm_pos (Nat.mul_pos h.1.pos h.2.1.pos) (Nat.lcm_pos ha hb)).ne'

lemma tag_factors {t u : Pair} (h : pairOK t) (hn : joinN t u ≠ 0) :
    tag t ⊆ (joinN t u).primeFactors ∧ u.1.primeFactors ⊆ (joinN t u).primeFactors ∧
    u.2.primeFactors ⊆ (joinN t u).primeFactors := by
  rw [← prime_tag h]
  exact ⟨Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) hn,
    Nat.primeFactors_mono (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) hn,
    Nat.primeFactors_mono (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) hn⟩
end TW
end

open Finset
noncomputable section
namespace TW

lemma count_bound (r : ℕ) :
    r.choose 2 * (2^r * 2^r) ≤ 2 * 6^r := by
  suffices (r.choose 2 * 4^r ≤ 2 * 6^r) by
    rw [← mul_pow]; exact this
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases h : r < 5
    · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
    have cmp : (r+1).choose 2 * 4 ≤ r.choose 2 * 6 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_two_right]
      have hh := Nat.mul_le_mul_left r (show 4 ≤ r-1 by omega)
      rw [Nat.mul_comm r 4] at hh
      omega
    rw [pow_succ,pow_succ]
    calc
      _ = ((r+1).choose 2 * 4)*4^r := by ring
      _ ≤ (r.choose 2 * 6)*4^r := Nat.mul_le_mul_right _ cmp
      _ = (r.choose 2 * 4^r)*6 := by ring
      _ ≤ (2*6^r)*6 := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

lemma tag_inj {t v : Pair} (ht : pairOK t) (hv : pairOK v) (eq : tag t = tag v) : t = v := by
  have a : t.1 ∈ tag v := eq ▸ (show t.1 ∈ tag t by simp [tag])
  have b : t.2 ∈ tag v := eq ▸ (show t.2 ∈ tag t by simp [tag])
  simp only [tag,mem_insert,mem_singleton] at a b
  have h₁:=ht.2.2
  have h₂:=hv.2.2
  exact Prod.ext (by omega) (by omega)

lemma pf_inj {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (hp : d.primeFactors = e.primeFactors) : d = e := by
  calc d = _ := (Nat.prod_primeFactors_of_squarefree hd).symm
       _ = _ := by rw [hp]
       _ = e := Nat.prod_primeFactors_of_squarefree he

def stamp (z : Pair × Pair) := joinN z.1 z.2
lemma fibers {D : Finset ℕ} (hd : good D) {I : Finset Pair}
    (hi : ∀ t ∈ I, pairOK t) (n : ℕ) :
    (((I ×ˢ (D ×ˢ D)).filter (fun z => stamp z = n)).card : ℝ) ≤ 2 * (6:ℝ)^n.primeFactors.card := by
  let T := n.primeFactors
  let B := T.powersetCard 2 ×ˢ (T.powerset ×ˢ T.powerset)
  let e := fun z : Pair × Pair => (tag z.1,z.2.1.primeFactors,z.2.2.primeFactors)
  have le : ((I ×ˢ (D ×ˢ D)).filter (fun z => stamp z = n)).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn e
    · intro z hz
      obtain ⟨hm,rfl⟩ := mem_filter.mp hz
      obtain ⟨a,bc⟩ := mem_product.mp hm
      obtain ⟨b,c⟩ := mem_product.mp bc
      have hn : joinN z.1 z.2 ≠ 0 := jpos (hi _ a) (hd.2 _ b).1 (hd.2 _ c).1
      obtain ⟨h₁,h₂,h₃⟩ := tag_factors (hi _ a) hn
      change (tag z.1,z.2.1.primeFactors,z.2.2.primeFactors) ∈ B
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨h₁,by simp [tag,(hi _ a).2.2.ne]⟩,
        mem_product.mpr ⟨mem_powerset.mpr h₂,mem_powerset.mpr h₃⟩⟩
    · intro z hz v hv h
      obtain ⟨a,b,c⟩ := (show z.1 ∈ I ∧ z.2.1 ∈ D ∧ z.2.2 ∈ D by
        simpa only [mem_product] using (mem_filter.mp hz).1)
      obtain ⟨d,f,g⟩ := (show v.1 ∈ I ∧ v.2.1 ∈ D ∧ v.2.2 ∈ D by
        simpa only [mem_product] using (mem_filter.mp hv).1)
      simp only [e,Prod.mk.injEq] at h
      exact Prod.ext (tag_inj (hi _ a) (hi _ d) h.1) (Prod.ext
        (pf_inj (hd.2 _ b).2.1 (hd.2 _ f).2.1 h.2.1)
        (pf_inj (hd.2 _ c).2.1 (hd.2 _ g).2.1 h.2.2))
  simp only [B,T,card_product,card_powerset,card_powersetCard] at le
  exact_mod_cast le.trans (count_bound n.primeFactors.card)

end TW
end

open Finset
noncomputable section
namespace TW

lemma phiDiv {d a : ℕ} (hs : Squarefree d) (ha : a ∣ d) :
    (1 : ℝ) / (a.totient : ℝ) = ((d/a).totient : ℝ) / d.totient := by
  have hn : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  have hg : Nat.Coprime (d/a) a :=
    Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel ha).symm ▸ hs : Squarefree (d/a*a))
  have hh : (d.totient : ℝ) = ((d/a).totient : ℝ) * a.totient := by
    exact_mod_cast (show d.totient = (d/a).totient*a.totient from
      (congrArg Nat.totient (Nat.div_mul_cancel ha).symm).trans (Nat.totient_mul hg))
  have hp : (0:ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hq : (0:ℝ) < (a.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos ha hn)
  apply (div_eq_div_iff hq.ne' hp.ne').mpr
  rw [one_mul,hh]

lemma phi_sum {d : ℕ} (hs : Squarefree d) :
    (∑ a ∈ d.divisors, 1 / (a.totient : ℝ)) = (d:ℝ) / d.totient := by
  rw [sum_congr rfl (fun a ha => phiDiv hs (Nat.mem_divisors.mp ha).1)]
  rw [← sum_div,Nat.sum_div_divisors d (fun x => (x.totient:ℝ))]
  simp only [← Nat.cast_sum,Nat.sum_totient]

lemma coef_bound {D : Finset ℕ} (hd : good D) {d : ℕ} (a : d ∈ D) :
    |coef D d| ≤ 1 := by
  let f := fun i : ℕ => 1 / (i.totient : ℝ)
  let H := D.filter fun b => d*b ∈ D
  have hs := (hd.2 _ a).2.1
  have hc (b : ℕ) (hb : b ∈ H) : d.Coprime b :=
    Nat.coprime_of_squarefree_mul (hd.2 _ (mem_filter.mp hb).2).2.1
  have sub : ((d.divisors.sum f) * H.sum f) ≤ tot D := by
    unfold tot
    rw [sum_mul_sum, ← sum_product']
    apply sum_le_sum_of_injOn (fun z : ℕ × ℕ => z.1*z.2)
    · rintro ⟨i,b⟩ hp ⟨j,c⟩ hq e
      obtain ⟨hi,hb⟩ := mem_product.mp hp
      obtain ⟨hj,hc'⟩ := mem_product.mp hq
      have idv := (Nat.mem_divisors.mp hi).1
      have jdv := (Nat.mem_divisors.mp hj).1
      change i*b=j*c at e
      have ij : i ∣ j := (Nat.Coprime.coprime_dvd_left idv (hc _ hc')).dvd_of_dvd_mul_right
        (e ▸ (dvd_mul_right i b))
      have ji : j ∣ i := (Nat.Coprime.coprime_dvd_left jdv (hc _ hb)).dvd_of_dvd_mul_right
        (e.symm ▸ (dvd_mul_right j c))
      obtain rfl := Nat.dvd_antisymm ij ji
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos idv (hd.2 _ a).1) e)
    · intro z hz
      obtain ⟨⟨i,b⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hi,hb⟩ := mem_product.mp hp
      exact (hd.2 _ (mem_filter.mp hb).2).2.2 _ (mul_dvd_mul (Nat.mem_divisors.mp hi).1 (dvd_refl b))
    · rintro ⟨i,b⟩ hp
      obtain ⟨hi,hb⟩ := mem_product.mp hp
      have h := Nat.Coprime.coprime_dvd_left (Nat.mem_divisors.mp hi).1 (hc _ hb)
      simp only [Nat.totient_mul h,Nat.cast_mul,one_div,mul_inv_rev]
      exact le_of_eq (mul_comm _ _)
    · intro n _ _; positivity
  have hab : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    rw [← Int.cast_abs,ArithmeticFunction.abs_moebius,ite_eq_left hs,Int.cast_one]
  have hH : 0 ≤ H.sum f := sum_nonneg (by intro x _;positivity)
  have hg := tot_pos hd
  have hp : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (hd.2 _ a).1
  have ident : coef D d =
      ((ArithmeticFunction.moebius d : ℝ) * (d.divisors.sum f * H.sum f)) / tot D := by
    unfold coef
    rw [show d.divisors.sum f = (d:ℝ)/d.totient from phi_sum hs]
    simp only [H,f,sum_filter]
    field_simp
  rw [ident,abs_div,abs_mul,hab,one_mul,abs_of_pos hg,abs_of_nonneg (mul_nonneg
    (sum_nonneg (by intro x _;positivity)) hH),div_le_iff₀ hg,one_mul]
  exact sub

end TW
end

open Finset
noncomputable section
namespace TW

lemma event (P S : Finset ℕ) (hs : S ⊆ P) :
    (∑ A ∈ P.powerset, if S ⊆ A then wt P A else 0) =
    1 / ((∏ p ∈ S, p : ℕ):ℝ) := by
  let f := fun p : ℕ => 1 / (p:ℝ)
  let g := fun p : ℕ => if p ∈ S then 0 else 1 - f p
  have key (A : Finset ℕ) (ha : A ∈ P.powerset) :
      (if S ⊆ A then wt P A else 0) =
      (∏ p ∈ A, f p) * ∏ p ∈ P \ A, g p := by
    have h := mem_powerset.mp ha
    by_cases hsa : S ⊆ A
    · rw [ite_eq_left hsa]
      unfold wt
      rw [← prod_sdiff h,mul_comm (∏ p ∈ P \ A, _)]
      congr 1
      · exact prod_congr rfl fun p hp => by rw [ite_eq_left hp]
      · apply prod_congr rfl
        intro p hp
        have np := (mem_sdiff.mp hp).2
        simp only [g,ite_eq_right np,ite_eq_right (mt (@hsa p) np),f]
    · rw [ite_eq_right hsa]
      obtain ⟨p,hps,hpa⟩ := Finset.not_subset.mp hsa
      rw [prod_eq_zero (mem_sdiff.mpr ⟨hs hps,hpa⟩) (show g p = 0 by simp [g,hps]),mul_zero]
  rw [sum_congr rfl key, ← prod_add, ← prod_sdiff hs]
  have one : (∏ p ∈ P \ S, (f p+g p)) = 1 := by
    apply prod_eq_one
    intro p hp
    simp [g,(mem_sdiff.mp hp).2]
  rw [one,one_mul]
  rw [show (∏ p ∈ S, (f p+g p)) = ∏ p ∈ S, f p by
    exact prod_congr rfl fun p hp => by simp [g,hp]]
  simp [f,one_div]

lemma join_prod {t u : Pair} (ht : pairOK t) (ha : Squarefree u.1) (hb : Squarefree u.2) :
    (∏ p ∈ tag t ∪ (u.1.primeFactors ∪ u.2.primeFactors), p) = joinN t u := by
  let J := tag t ∪ (u.1.primeFactors ∪ u.2.primeFactors)
  have nz := jpos ht (Nat.pos_of_ne_zero ha.ne_zero) (Nat.pos_of_ne_zero hb.ne_zero)
  obtain ⟨x,y,z⟩ := tag_factors ht nz
  have sub : J ⊆ (joinN t u).primeFactors := union_subset x (union_subset y z)
  apply Nat.dvd_antisymm
  · exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd _)
  · have aux (A : Finset ℕ) (h : A ⊆ J) : (∏ p ∈ A, p) ∣ ∏ p ∈ J, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ h
    apply Nat.lcm_dvd
    · rw [← tag_mul ht]; exact aux _ subset_union_left
    · apply Nat.lcm_dvd
      · have k := aux u.1.primeFactors (Subset.trans subset_union_left subset_union_right)
        rw [Nat.prod_primeFactors_of_squarefree ha] at k
        exact k
      · have k := aux u.2.primeFactors (Subset.trans subset_union_right subset_union_right)
        rw [Nat.prod_primeFactors_of_squarefree hb] at k
        exact k

lemma expand (D : Finset ℕ) (A T : Finset ℕ) :
    (if T ⊆ A then wt (allPr D) A * (wtSum D A)^2 else 0) =
    ∑ u ∈ D ×ˢ D, (coef D u.1 * coef D u.2) *
      (if T ∪ (u.1.primeFactors ∪ u.2.primeFactors) ⊆ A then wt (allPr D) A else 0) := by
  unfold wtSum
  rw [sq,sum_mul_sum,Finset.sum_product,Finset.mul_sum]
  by_cases ht : T ⊆ A
  · rw [ite_eq_left ht]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hi : i.primeFactors ⊆ A <;> by_cases hj : j.primeFactors ⊆ A <;>
      simp [Finset.union_subset_iff,hi,hj,ht]
    ring
  · simp [Finset.union_subset_iff,ht]

lemma average {D : Finset ℕ} (hd : good D) {t : Pair} (ht : pairOK t)
    (a : t.1 ∈ D) (b : t.2 ∈ D) :
    (∑ A ∈ (allPr D).powerset, if tag t ⊆ A then wt (allPr D) A * (wtSum D A)^2 else 0) =
      ∑ u ∈ D ×ˢ D, coef D u.1 * coef D u.2 / (joinN t u : ℝ) := by
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  obtain ⟨hu₁,hu₂⟩ := mem_product.mp hu
  have h := union_subset (tag_sub ht a b) (union_subset (pf_sub hu₁) (pf_sub hu₂))
  rw [← mul_sum,event _ _ h,join_prod ht (hd.2 _ hu₁).2.1 (hd.2 _ hu₂).2.1,mul_one_div]

end TW
end

open Finset
noncomputable section
namespace TW

def fval (D : Finset ℕ) (m : ℕ) := ∑ d ∈ D, if d ∣ m then coef D d else 0
def tval (I : Finset Pair) (F : ℕ → ℕ → ℝ) (m : ℕ) :=
  ∑ t ∈ I, if t.1*t.2 ∣ m then F t.1 t.2 else 0
def err (ν : ℕ → ℝ) (C : ℝ) (A : Finset ℕ) (n : ℕ) :=
  (∑ m ∈ A, if n ∣ m then ν m else 0) - C/n
def weight (D : Finset ℕ) (F : ℕ → ℕ → ℝ) (z : Pair × Pair) :=
  F z.1.1 z.1.2 * (coef D z.2.1 * coef D z.2.2)
lemma real_sum (D : Finset ℕ) (I : Finset Pair) (F : ℕ → ℕ → ℝ)
    (m : ℕ) (v : ℝ) :
    v * (fval D m)^2 * tval I F m =
      ∑ z ∈ I ×ˢ (D ×ˢ D), weight D F z * (if stamp z ∣ m then v else 0) := by
  unfold fval tval
  rw [mul_sum,sum_product]
  apply sum_congr rfl
  intro t _
  rw [sq,sum_mul_sum,sum_product,Finset.mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [weight,stamp,joinN,Nat.lcm_dvd_iff]
  split_ifs <;> first | ring1 | tauto

lemma transfer (D : Finset ℕ) (I : Finset Pair) (F : ℕ → ℕ → ℝ)
    (ν : ℕ → ℝ) (A : Finset ℕ) (C : ℝ) (J : ℕ → ℕ → ℝ)
    (hj : ∀ t ∈ I, J t.1 t.2 = ∑ u ∈ D ×ˢ D, coef D u.1*coef D u.2/(joinN t u:ℝ)) :
    (∑ m ∈ A, ν m * (fval D m)^2 * tval I F m) - C*(∑ t ∈ I, F t.1 t.2 * J t.1 t.2) =
      ∑ z ∈ I ×ˢ (D ×ˢ D), weight D F z * err ν C A (stamp z) := by
  simp_rw [real_sum]
  rw [sum_comm]
  simp only [err,mul_sub,sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
  · rw [mul_sum,sum_product]
    apply sum_congr rfl
    intro t h
    rw [hj t h,mul_sum,mul_sum]
    apply sum_congr rfl
    intro w _
    dsimp [weight,stamp]
    ring

lemma estimate {D : Finset ℕ} (hd : good D) {I : Finset Pair} (hi : ∀ t ∈ I, pairOK t)
    {F : ℕ → ℕ → ℝ} (hf : ∀ t ∈ I, |F t.1 t.2| ≤ 1) (E : ℕ → ℝ) :
    |∑ z ∈ I ×ˢ (D ×ˢ D), weight D F z * E (stamp z)| ≤
    2 * ∑ n ∈ (I ×ˢ (D ×ˢ D)).image stamp, (6:ℝ)^n.primeFactors.card * |E n| := by
  let U := I ×ˢ (D ×ˢ D)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hm (z : Pair × Pair) (hz : z ∈ U) : stamp z ∈ U.image stamp := mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro n _
  let V := U.filter fun z => stamp z = n
  calc
    _ ≤ ∑ _z ∈ V, |E n| := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hu,hn⟩ := mem_filter.mp hz
      obtain ⟨ht,hw⟩ := mem_product.mp hu
      obtain ⟨ha,hb⟩ := mem_product.mp hw
      rw [abs_mul,hn]
      apply mul_le_of_le_one_left (abs_nonneg _)
      simp only [weight,abs_mul]
      apply (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf _ ht)).trans
      exact (mul_le_of_le_one_left (abs_nonneg _) (coef_bound hd ha)).trans (coef_bound hd hb)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fibers hd hi n) (abs_nonneg _)

end TW
end

open Finset
noncomputable section
namespace TW

def large (y : ℝ) (n : ℕ) := ∀ p ∈ n.primeFactors, y < (p:ℝ)
open scoped Classical in
def pool (y Z : ℝ) := (Icc 1 ⌊Z⌋₊).filter fun k => Squarefree k ∧ large y k

lemma pool_mem {y Z : ℝ} (hz : 0 ≤ Z) (k : ℕ) :
    k ∈ pool y Z ↔ 1 ≤ k ∧ (k:ℝ) ≤ Z ∧ Squarefree k ∧ large y k := by
  simp only [pool, mem_filter,mem_Icc,Nat.le_floor_iff hz,and_assoc]

lemma pool_good {y Z : ℝ} (hy : 1 ≤ y) (hz : y < Z) : good (pool y Z) := by
  have zn : 0 ≤ Z := by linarith
  constructor
  · exact ⟨1,(pool_mem zn _).mpr ⟨le_rfl,by simpa using hy.trans hz.le,squarefree_one,
      by simp [large]⟩⟩
  intro d hd
  obtain ⟨a,b,c,e⟩ := (pool_mem zn _).mp hd
  refine ⟨a,c,?_⟩
  intro k hk
  have h : k ≤ d := Nat.le_of_dvd a hk
  exact (pool_mem zn _).mpr ⟨Nat.pos_of_dvd_of_pos hk a,le_trans (by exact_mod_cast h) b,
    c.squarefree_of_dvd hk,fun p hp => e p (Nat.primeFactors_mono hk (by omega) hp)⟩

lemma mem_product_iff {y Z : ℝ} (hz : 0 ≤ Z) {d e : ℕ} (hd : d ∈ pool y Z)
    (he : e ∈ pool y Z) (hc : d.Coprime e) :
    d * e ∈ pool y Z ↔ (d:ℝ)*e ≤ Z := by
  obtain ⟨a,_,c,g⟩ := (pool_mem hz _).mp hd
  obtain ⟨b,_,f,i⟩ := (pool_mem hz _).mp he
  rw [pool_mem hz,Nat.cast_mul]
  refine ⟨fun h => h.2.1,fun h => ⟨Nat.mul_pos a b,h,(Nat.squarefree_mul hc).mpr ⟨c,f⟩,?_⟩⟩
  intro p hp
  rw [Nat.primeFactors_mul (by omega) (by omega),mem_union] at hp
  exact hp.elim (g p) (i p)

def kernel (D : Finset ℕ) (Z : ℝ) (p q : ℕ) :=
  (∑ k ∈ D, if k.Coprime (p*q) ∧ (Z < (k:ℝ)*p ∨ (Z < (k:ℝ)*p*q ∧ (k:ℝ)*q ≤ Z))
     then 1/(Nat.totient k:ℝ) else 0)/((p:ℝ)*q*tot D^2)

lemma target {y Z : ℝ} (hy : 1 ≤ y) (hz : y < Z) {t : Pair} (ht : pairOK t)
    (hp : t.1 ∈ pool y Z) (hq : t.2 ∈ pool y Z) :
    kernel (pool y Z) Z t.1 t.2 =
    ∑ u ∈ (pool y Z) ×ˢ (pool y Z), coef (pool y Z) u.1*coef (pool y Z) u.2/(joinN t u:ℝ) := by
  classical
  let D := pool y Z
  have hd := pool_good hy hz
  have hn : 0 ≤ Z := by linarith
  have hsub := tag_sub ht hp hq
  have parts := Conjectures.TwinPrimes.SelbergSquareLabelSubsets D hd.1 hd.2
  have avg := parts.1 (tag t) hsub
  rw [← average hd ht hp hq]
  unfold kernel
  dsimp only at avg
  rw [tag_mul ht,Nat.cast_mul] at avg
  refine Eq.trans ?_ avg.symm
  congr 1
  apply sum_congr rfl
  intro k hk
  have h1 : t.1 ∈ allPr D := hsub (by simp [tag])
  have h2 : t.2 ∈ allPr D := hsub (by simp [tag])
  by_cases h : k.Coprime (t.1*t.2)
  · have aux := parts.2 t.1 h1 t.2 h2 ht.2.2.ne k hk h
    dsimp only at aux
    rw [ite_eq_left h,aux]
    have cp := (Nat.coprime_mul_iff_right.mp h).1
    have cq := (Nat.coprime_mul_iff_right.mp h).2
    have pq := (Nat.coprime_primes ht.1 ht.2.1).mpr ht.2.2.ne
    have hm := mem_product_iff hn hk hp cp
    have hl := mem_product_iff hn hk hq cq
    have le : (k:ℝ)*t.1 ≤ (k:ℝ)*t.2 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2.2.le) (by positivity)
    by_cases kp : k*t.1 ∈ pool y Z
    · have mp := mem_product_iff hn kp hq (Nat.coprime_mul_iff_left.mpr ⟨cq,pq⟩)
      rw [Nat.cast_mul] at mp
      have a := hm.mp kp
      by_cases b : (k:ℝ)*t.2 ≤ Z <;> by_cases c : (k:ℝ)*t.1*t.2 ≤ Z <;>
        simp only [D,hm,hl,mp,a,b,c,← not_le] <;> simp [h]
    · have a := lt_of_not_ge (mt hm.mpr kp)
      have b := mt hl.mp (not_le.mpr (a.trans_le le))
      simp [D,h,kp,b,a]
  · simp [h]

end TW
end

open Finset TW
theorem Conjectures.TwinPrimes.TwoWitnessSelbergTransfer : (by
  classical
  exact
    let mu := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
    let big := fun (y : ℝ) (n : ℕ) => ∀ p ∈ n.primeFactors, y < (p : ℝ)
    ∀ (y Z C : ℝ) (F : ℕ → ℕ → ℝ) (ν : ℕ → ℝ) (A : Finset ℕ), 1 ≤ y → y < Z → 0 ∉ A →
    let D := (Finset.Icc 1 ⌊Z⌋₊).filter fun k => Squarefree k ∧ big y k
    let G := ∑ d ∈ D, 1 / (Nat.totient d : ℝ)
    let c := fun d : ℕ => mu d * d * (∑ h ∈ D, if d*h ∈ D then 1 / (Nat.totient h : ℝ) else 0) / ((Nat.totient d : ℝ)*G)
    let P := D.filter Nat.Prime
    let I := (P ×ˢ P).filter fun t => t.1 < t.2 ∧ F t.1 t.2 ≠ 0
    (∀ t ∈ I, |F t.1 t.2| ≤ 1) →
    let f := fun m : ℕ => ∑ d ∈ D, if d ∣ m then c d else 0
    let T := fun m : ℕ => ∑ t ∈ I, if t.1*t.2 ∣ m then F t.1 t.2 else 0
    let E := fun n : ℕ => (∑ m ∈ A, if n ∣ m then ν m else 0) - C/n
    let J := fun p q : ℕ =>
     (∑ k ∈ D, if k.Coprime (p*q) ∧ (Z < (k:ℝ)*p ∨ (Z < (k:ℝ)*p*q ∧ (k:ℝ)*q ≤ Z))
     then 1/(Nat.totient k:ℝ) else 0)/((p:ℝ)*q*G^2)
    let l := fun t u : ℕ × ℕ => Nat.lcm (t.1*t.2) (Nat.lcm u.1 u.2)
    let U := D ×ˢ D
    let N := (I ×ˢ U).image fun z => l z.1 z.2
    (∀ t ∈ I, J t.1 t.2 = ∑ u ∈ U, c u.1*c u.2/l t u) ∧
    |(∑ m ∈ A, ν m * (f m)^2 * T m) - C*(∑ t ∈ I, F t.1 t.2 * J t.1 t.2)| ≤
    2 * ∑ n ∈ N, (6:ℝ)^n.primeFactors.card * |E n|) := by
  classical
  intro mu big y Z C F ν A hy hz hA D G c P I hf f T E J l U N
  have de : D = pool y Z := by
    ext k
    unfold D pool
    rw [Finset.mem_filter,Finset.mem_filter]
    rfl
  have hd : good D := de.symm ▸ pool_good hy hz
  have facts (t : Pair) (ht : t ∈ I) : pairOK t ∧ t.1 ∈ D ∧ t.2 ∈ D := by
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨s,r⟩ := mem_product.mp a
    obtain ⟨i,j⟩ := mem_filter.mp s
    obtain ⟨k,m⟩ := mem_filter.mp r
    exact ⟨⟨j,m,b.1⟩,i,k⟩
  have hj : ∀ t ∈ I, J t.1 t.2 = ∑ u ∈ U, c u.1*c u.2/l t u := by
    intro t ht
    obtain ⟨a,b,e⟩ := facts t ht
    change kernel D Z t.1 t.2 = ∑ u ∈ D ×ˢ D, coef D u.1*coef D u.2/(joinN t u:ℝ)
    rw [de] at b e ⊢
    exact TW.target hy hz a b e
  refine ⟨hj,?_⟩
  change |(∑ m ∈ A, ν m * (fval D m)^2 * tval I F m) - C*(∑ t ∈ I, F t.1 t.2 * J t.1 t.2)| ≤ _
  rw [transfer D I F ν A C J hj]
  exact estimate hd (I := I) (fun t ht => (facts t ht).1) hf E
