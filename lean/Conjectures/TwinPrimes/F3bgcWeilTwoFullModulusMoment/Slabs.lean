import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Representation
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BandOp

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section
variable {I : Type} {G : BiPoly} {D : RingT} {a b : ℕ}

abbrev Site (I : Type) (G : BiPoly) (D : RingT) := StdCore I G.natDegree D

def entry (G : BiPoly) (D : RingT) (a b : ℕ) (z : Site I G D) (i : I) (x t : ℕ) : K :=
  if z.1.1.1.1 = i then ((term G D a b z).coeff x).coeff t else 0

def Expansion (G : BiPoly) (D : RingT) (a b : ℕ) (s : Finset (Site I G D))
    (f : Site I G D → K) (p : I → BiPoly) :=
  (∀ z ∈ s, ready a b z) ∧ (∀ z, z ∉ s → f z = 0) ∧
  ∀ i x t, ((p i).coeff x).coeff t = ∑ z ∈ s, f z * entry G D a b z i x t

variable {f : Site I G D → K} {p : I → BiPoly} {s : Finset (Site I G D)}

lemma Expansion.enlarge (h : Expansion G D a b s f p)
    {r : Finset (Site I G D)} (hr : s ⊆ r) (i : I) (x t : ℕ) :
    ((p i).coeff x).coeff t = ∑ z ∈ r, f z * entry G D a b z i x t := by
  rw [h.2.2]
  exact sum_subset hr (fun z _ hz => by rw [h.2.1 z hz,zero_mul])

lemma Rep.expansion (h : Rep G D a b f p) : ∃ s, Expansion G D a b s f p := by
  induction h with
  | zero => exact ⟨∅, by simp [Expansion]⟩
  | atom z hz =>
    refine ⟨{z},by simpa,fun w hw => ?_,fun i x t => ?_⟩
    · simp only [mem_singleton] at hw
      simp [hw]
    · by_cases hh : z.1.1.1.1 = i
      · subst i; simp [entry]
      · simp [entry,hh,Ne.symm hh]
  | @add f g p q hf hg ih ik =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨r,hr⟩ := ik
    refine ⟨s ∪ r,fun z hz => (mem_union.mp hz).elim (hs.1 z) (hr.1 z),fun z hz => ?_,fun i x t => ?_⟩
    · rw [Pi.add_apply,hs.2.1 z (fun h => hz (mem_union_left _ h)),
        hr.2.1 z (fun h => hz (mem_union_right _ h)),add_zero]
    · simp only [Pi.add_apply,coeff_add,add_mul,sum_add_distrib]
      rw [hs.enlarge subset_union_left,hr.enlarge subset_union_right]
  | @smul c f p hf ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s,hs.1,fun z hz => ?_,fun i x t => ?_⟩
    · rw [Pi.smul_apply,hs.2.1 z hz,smul_zero]
    · simp only [Pi.smul_apply,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
        hs.2.2,mul_sum,mul_assoc]

lemma rep_finite (s : Finset (Site I G D)) (f : Site I G D → K)
    (hs : ∀ z ∈ s, ready a b z) (hf : ∀ z, z ∉ s → f z = 0) :
    ∃ p, Rep G D a b f p := by
  have h : f = ∑ z ∈ s, f z • Pi.single z (1:K) := by
    funext z
    rw [Finset.sum_apply,Finset.sum_eq_single z]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · intro hz
      simp [hf z hz]
  refine ⟨∑ z ∈ s, f z • Pi.single z.1.1.1.1 (term G D a b z),?_⟩
  nth_rw 1 [h]
  exact Rep.sum s _ _ fun z hz => (Rep.atom z (hs z hz)).smul (f z)

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section
variable {I : Type} {G : BiPoly} {D : RingT} {a b c : ℕ}

def rx {e : ℕ} (a : ℕ) (z : StdCore I e D) := z.1.1.1.2.val + (z.1.1.2+(a:ℤ)).toNat * e
def rt {e : ℕ} (b : ℕ) (z : StdCore I e D) := z.1.2.val + (z.2+(b:ℤ)).toNat * D.natDegree

lemma degree_term (hm : G.Monic) (hd : Mono D) (a b : ℕ) (z : Site I G D) :
    (term G D a b z).natDegree = rx a z ∧
    (term G D a b z).coeff (rx a z) = X^z.1.2.val * D^(z.2+(b:ℤ)).toNat := by
  let Q := (X^z.1.1.1.2.val * G^(z.1.1.2+(a:ℤ)).toNat : BiPoly)
  have hq : Q.Monic := (monic_X_pow _).mul (hm.pow _)
  have hdeg : Q.natDegree = rx a z := by
    unfold Q
    rw [(monic_X_pow _).natDegree_mul (hm.pow _),
      natDegree_X_pow,natDegree_pow]
    rfl
  have hn := ((monic_X_pow (R:=K) z.1.2.val).mul (hd.monic.pow (z.2+(b:ℤ)).toNat)).ne_zero
  rw [term,mul_assoc]
  change (C _ * Q).natDegree = _ ∧ (C _ * Q).coeff _ = _
  rw [natDegree_C_mul hn,coeff_C_mul,← hdeg,hq.coeff_natDegree,mul_one]
  exact ⟨rfl,rfl⟩

lemma leading_term (hm : G.Monic) (hd : Mono D) (a b : ℕ) (z : Site I G D) :
    entry G D a b z z.1.1.1.1 (rx a z) (rt b z) = 1 := by
  rw [entry,ite_eq_left rfl,(degree_term hm hd a b z).2]
  have h := ((monic_X_pow (R:=K) z.1.2.val).mul (hd.monic.pow (z.2+(b:ℤ)).toNat)).coeff_natDegree
  rw [(monic_X_pow _).natDegree_mul (hd.monic.pow _),natDegree_X_pow,natDegree_pow] at h
  exact h

lemma term_good (hG : GoodPoly c (c*G.natDegree) G) (hd : Mono D)
    (a b : ℕ) (z : Site I G D) : GoodPoly c (rt b z + c*rx a z) (term G D a b z) := by
  have hD : GoodPoly c D.natDegree (C D) := by
    constructor
    · intro i j
      rw [coeff_C]
      split
      · exact hd.norm j
      · simp
    · intro i j h
      rw [coeff_C] at h
      split at h
      · rename_i hi
        simp only [hi,mul_zero,add_zero]
        exact le_natDegree_of_ne_zero h
      · simp at h
  rw [term,map_mul C,map_pow C D]
  let s := (z.2+(b:ℤ)).toNat
  let l := (z.1.1.2+(a:ℤ)).toNat
  have hh := (((GoodPoly.tpow c z.1.2.val).mul (hD.pow s)).mul
    (GoodPoly.xpow c z.1.1.1.2.val)).mul (hG.pow l)
  convert hh using 1
  unfold rx rt s l
  ring

lemma fin_unique {n : ℕ} (r s : Fin n) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : r.val + x.toNat*n = s.val + y.toNat*n) : r = s ∧ x = y := by
  have hr : (r.val+x.toNat*n) % n = r.val := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt r.isLt]
  have hs : (s.val+y.toNat*n) % n = s.val := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt s.isLt]
  rw [h,hs] at hr
  have he : x.toNat = y.toNat := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (by omega)
  exact ⟨Fin.ext hr.symm,by omega⟩

lemma peak_inj {e : ℕ} {w z : StdCore I e D} (hw : ready a b w) (hz : ready a b z)
    (hi : w.1.1.1.1 = z.1.1.1.1) (hx : rx a w = rx a z) (ht : rt b w = rt b z) : w = z := by
  obtain ⟨rflx,hl⟩ := fin_unique w.1.1.1.2 z.1.1.1.2 _ _ hw.1 hz.1 hx
  obtain ⟨rflt,hm⟩ := fin_unique w.1.2 z.1.2 _ _ hw.2 hz.2 ht
  exact Prod.ext (Prod.ext (Prod.ext (Prod.ext hi rflx) (add_right_cancel hl)) rflt) (add_right_cancel hm)

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section
variable {I : Type} {G : BiPoly} {D : RingT} {a b c : ℕ}
variable {f : Site I G D → K} {p : I → BiPoly}

lemma entry_data (hm : G.Monic) (hd : Mono D) (hG : GoodPoly c (c*G.natDegree) G)
    {i : I} {x t : ℕ} {w : Site I G D} (h : entry G D a b w i x t ≠ 0) :
    w.1.1.1.1 = i ∧ x ≤ rx a w ∧ t+c*x ≤ rt b w+c*rx a w := by
  unfold entry at h
  split at h
  · rename_i hi
    refine ⟨hi,?_,(term_good hG hd a b w).weight x t h⟩
    rw [← (degree_term hm hd a b w).1]
    apply le_natDegree_of_ne_zero
    intro hz
    rw [hz,coeff_zero] at h
    exact h rfl
  · exact (h rfl).elim

lemma entry_small (hd : Mono D) (hG : GoodPoly c (c*G.natDegree) G)
    (a b : ℕ) (w : Site I G D) (i : I) (x t : ℕ) : ‖entry G D a b w i x t‖ ≤ 1 := by
  unfold entry
  split
  · exact (term_good hG hd a b w).norm x t
  · simp

lemma Rep.small (hf : Rep G D a b f p) (hd : Mono D) (hG : GoodPoly c (c*G.natDegree) G)
    {R : ℝ} (hR : 0 ≤ R) (hs : Small R f) (i : I) (x t : ℕ) :
    ‖((p i).coeff x).coeff t‖ ≤ R := by
  obtain ⟨s,hs'⟩ := hf.expansion
  rw [hs'.2.2]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR
  intro z _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (entry_small hd hG _ _ _ _ _ _)).trans (hs z)

lemma Rep.back (hf : Rep G D a b f p) (hm : G.Monic) (hd : Mono D)
    (hG : GoodPoly c (c*G.natDegree) G) (d : I → ℕ) (N : ℕ)
    {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i x t, N ≤ d i + (t+c*x) → ‖((p i).coeff x).coeff t‖ ≤ R) :
    ∀ z, N ≤ d z.1.1.1.1 + (rt b z + c * rx a z) → ‖f z‖ ≤ R := by
  obtain ⟨s,hs⟩ := hf.expansion
  intro u hu
  by_contra! hn
  let A := s.filter (fun z => N ≤ d z.1.1.1.1 + (rt b z + c*rx a z) ∧ R < ‖f z‖)
  have hu' : u ∈ s := by
    by_contra he
    rw [hs.2.1 u he,norm_zero] at hn
    exact (not_lt_of_ge hR) hn
  have hua : u ∈ A := mem_filter.mpr ⟨hu',hu,hn⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image A (rx a) ⟨u,hua⟩
  let B := A.filter (fun z => rx a z = rx a v)
  have hvb : v ∈ B := mem_filter.mpr ⟨hv,rfl⟩
  obtain ⟨z,hzb,hmt⟩ := Finset.exists_max_image B (rt b) ⟨v,hvb⟩
  obtain ⟨hza,hzx⟩ := mem_filter.mp hzb
  obtain ⟨hzs,hzw,hzn⟩ := mem_filter.mp hza
  have hl := h z.1.1.1.1 (rx a z) (rt b z) hzw
  rw [hs.2.2,← add_sum_erase _ _ hzs,leading_term hm hd,mul_one] at hl
  have ht : ‖∑ w ∈ s.erase z, f w * entry G D a b w z.1.1.1.1 (rx a z) (rt b z)‖ ≤ R := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR
    intro w hw
    rcases mem_erase.mp hw with ⟨hwz,hws⟩
    by_cases hh : entry G D a b w z.1.1.1.1 (rx a z) (rt b z) = 0
    · rwa [hh,mul_zero,norm_zero]
    obtain ⟨hi,hx,hwt⟩ := entry_data hm hd hG hh
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (entry_small hd hG _ _ _ _ _ _)).trans ?_
    by_contra! hbad
    have hwa : w ∈ A := mem_filter.mpr ⟨hws,by rw [hi]; omega,hbad⟩
    have hxe := le_antisymm ((hmax w hwa).trans hzx.ge) hx
    have hwb : w ∈ B := mem_filter.mpr ⟨hwa,hxe.trans hzx⟩
    have hte : rt b w = rt b z := le_antisymm (hmt w hwb)
      (by rw [hxe] at hwt; exact Nat.le_of_add_le_add_right hwt)
    exact hwz (peak_inj (hs.1 w hws) (hs.1 z hzs) hi hxe hte)
  have hfin := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hl
    (show ‖-(∑ w ∈ s.erase z, f w * entry G D a b w z.1.1.1.1 (rx a z) (rt b z))‖ ≤ R
      from (norm_neg _).le.trans ht))
  rw [add_neg_cancel_right] at hfin
  exact (not_lt_of_ge hfin) hzn

lemma Rep.recover (hf : Rep G D a b f p) (hm : G.Monic) (hd : Mono D)
    (hG : GoodPoly c (c*G.natDegree) G) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i x t, ‖((p i).coeff x).coeff t‖ ≤ R) : Small R f :=
  fun z => hf.back hm hd hG (fun _ => 0) 0 hR (fun i x t _ => h i x t) z (Nat.zero_le _)

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection Filter
open scoped Classical
noncomputable section
variable {I : Type} {G : BiPoly} {D : RingT} {d : I → ℕ} {a b c n : ℕ}
variable {f : Site I G D → K} {p : I → BiPoly}

lemma finite_tail {J : Type} [Finite J] (h : J → ℕ) : Tendsto h cofinite atTop := by
  rw [tendsto_atTop]
  exact fun _ => eventually_cofinite.mpr (Set.toFinite _)

lemma int_tail : Tendsto Int.natAbs cofinite atTop := by
  rw [tendsto_atTop]
  intro k
  refine eventually_cofinite.mpr ((Set.finite_Icc (-(k:ℤ)) (k:ℤ)).subset ?_)
  intro i hi
  change ¬ k ≤ i.natAbs at hi
  rw [Set.mem_Icc]
  omega

lemma tail_std (h : Tendsto d cofinite atTop) (e : ℕ) (D : RingT) :
    Tendsto (stdDeg d e D) cofinite atTop :=
  deg_prod (deg_prod (deg_prod (deg_prod h (finite_tail (Fin.val (n:=e)))) int_tail)
    (finite_tail (Fin.val (n:=D.natDegree)))) int_tail

lemma Cut.rep (hd : Tendsto d cofinite atTop) (hf : Cut (stdDeg d G.natDegree D) n f) :
    ∃ p, Rep G D n n f p := by
  have ht := tendsto_atTop.mp (tail_std hd G.natDegree D) n
  have hs := eventually_cofinite.mp ht
  refine rep_finite hs.toFinset f (fun z hz => ?_) (fun z hz => ?_)
  · rw [Set.Finite.mem_toFinset] at hz
    change ¬n ≤ stdDeg d G.natDegree D z at hz
    unfold ready
    simp only [stdDeg,uvDeg,frontDeg,outDeg,laurentDeg] at hz
    omega
  · rw [Set.Finite.mem_toFinset] at hz
    exact hf z (not_not.mp hz)

lemma Rep.origin (hf : Rep G D a b f p) {i : I} {x t : ℕ}
    (h : ((p i).coeff x).coeff t ≠ 0) :
    ∃ z : Site I G D, f z ≠ 0 ∧ entry G D a b z i x t ≠ 0 := by
  obtain ⟨s,hs⟩ := hf.expansion
  rw [hs.2.2] at h
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨z,mul_ne_zero_iff.mp hz⟩

lemma Rep.forward (hf : Rep G D a b f p) (hm : G.Monic) (hd : Mono D)
    (hG : GoodPoly c (c*G.natDegree) G) (hc : Cut (stdDeg d G.natDegree D) n f)
    {i : I} {x t : ℕ} (h : ((p i).coeff x).coeff t ≠ 0) :
    d i < n ∧ x ≤ G.natDegree*(n+a+1) ∧
      t ≤ D.natDegree*(n+b+1)+c*(G.natDegree*(n+a+1)) := by
  obtain ⟨z,hz,he⟩ := hf.origin h
  obtain ⟨rfl,hx,ht⟩ := entry_data hm hd hG he
  have hb := lt_of_not_ge (mt (hc z) hz)
  simp only [stdDeg,uvDeg,frontDeg,outDeg,laurentDeg] at hb
  have hu : rx a z ≤ G.natDegree*(n+a+1) := by
    rw [rx,Nat.mul_succ,Nat.mul_comm G.natDegree,add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) z.1.1.1.2.isLt.le
  have hv : rt b z ≤ D.natDegree*(n+b+1) := by
    rw [rt,Nat.mul_succ,Nat.mul_comm D.natDegree,add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) z.1.2.isLt.le
  exact ⟨by omega,hx.trans hu,(Nat.le_add_right _ _).trans
    (ht.trans (Nat.add_le_add hv (Nat.mul_le_mul_left _ hu)))⟩

lemma Rep.extent (hf : Rep G D a b f p) (hm : G.Monic) (hd : Mono D)
    (hG : GoodPoly c (c*G.natDegree) G) (hc : Cut (stdDeg d G.natDegree D) n f)
    (i : I) :
    (n ≤ d i → p i = 0) ∧ (p i).natDegree ≤ G.natDegree*(n+a+1) ∧
      Height (p i) (D.natDegree*(n+b+1)+c*(G.natDegree*(n+a+1))) := by
  have he {x t : ℕ} (h : ((p i).coeff x).coeff t ≠ 0) := hf.forward hm hd hG hc h
  refine ⟨?_,natDegree_le_iff_coeff_eq_zero.mpr ?_,fun x => natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  · intro hi
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro x
    rw [coeff_zero]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [coeff_zero]
    exact Classical.byContradiction fun h => (he h).1.not_ge hi
  · intro x hx
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [coeff_zero]
    exact Classical.byContradiction fun h => hx.not_ge (he h).2.1
  · exact fun t ht => Classical.byContradiction fun h => ht.not_ge (he h).2.2

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {e : ℕ} {G : BiPoly} {D : RingT} {a b : ℕ}

def tSlot (z : StdCore I e D) (r : Fin D.natDegree) (k : ℤ) : StdCore I e D :=
  ((z.1.1,r),z.2+k)

def xSlot (z : StdCore I e D) (r : Fin e) (k : ℤ) : StdCore I e D :=
  ((((z.1.1.1.1,r),z.1.1.2+k),z.1.2),z.2)

lemma ready.t {z : StdCore I e D} (hz : ready a b z) (r : Fin D.natDegree) {k : ℤ} (hk : 0 ≤ k) :
    ready a b (tSlot z r k) := by
  simp only [ready,tSlot] at *
  omega

lemma ready.x {z : StdCore I e D} (hz : ready a b z) (r : Fin e) {k : ℤ} (hk : 0 ≤ k) :
    ready a b (xSlot z r k) := by
  simp only [ready,xSlot] at *
  omega

lemma partT_atom (z : StdCore I e D) (r s : Fin D.natDegree) :
    plainPart D r s (Pi.single z 1) =
      if s = z.1.2 then Pi.single (tSlot z r 0) 1 else 0 := by
  funext w
  by_cases hs : s = z.1.2
  · subst s
    simp [plainPart,Pi.single_apply,tSlot,Prod.ext_iff,ite_and]
    split_ifs <;> grind
  simp [plainPart,Prod.ext_iff,hs]

lemma partX_atom (z : StdCore I e D) (r s : Fin e) :
    stdPartX r s (Pi.single z 1) =
      if s = z.1.1.1.2 then Pi.single (xSlot z r 0) 1 else 0 := by
  funext w
  by_cases hs : s = z.1.1.1.2
  · subst s
    simp [stdPartX,Pi.single_apply,xSlot,Prod.ext_iff,ite_and]
    split_ifs <;> grind
  simp [stdPartX,Prod.ext_iff,hs]

lemma plainShift_atom (z : StdCore I e D) (r : Fin D.natDegree) :
    plainShift D (Pi.single (tSlot z r 0) 1) = Pi.single (tSlot z r 1) 1 := by
  funext w
  simp [plainShift,Pi.single_apply,tSlot,Prod.ext_iff,sub_eq_iff_eq_add]

lemma stdShift_atom (z : StdCore I e D) (r : Fin e) :
    stdShiftG (Pi.single (xSlot z r 0) 1) = Pi.single (xSlot z r 1) 1 := by
  funext w
  simp [stdShiftG,Pi.single_apply,xSlot,Prod.ext_iff,sub_eq_iff_eq_add]

lemma plainMulT_atom (hd : Mono D) (z : StdCore I e D) :
    plainMulT hd (Pi.single z 1) =
    if h : z.1.2.val+1 < D.natDegree then Pi.single (tSlot z ⟨z.1.2.val+1,h⟩ 0) 1
    else Pi.single (tSlot z (firstFin hd) 1) 1 -
      ∑ r : Fin D.natDegree, D.coeff r.val • Pi.single (tSlot z r 0) 1 := by
  rw [plainMulT,sum_eq_single z.1.2]
  · simp only [plainMulPart,partT_atom,ite_true,plainShift_atom]
  · intro r _ hr
    have hz : plainShift D (0 : StdCore I e D → K) = 0 := rfl
    simp [plainMulPart,partT_atom,hr,hz]
  · simp

lemma stdLog_atom (z : StdCore I e D) :
    stdLog (Pi.single z 1) =
      ((z.1.1.2:K)-1/2) • Pi.single (xSlot z z.1.1.1.2 (-1)) 1 := by
  funext w
  simp only [stdLog,Pi.single_apply,xSlot,Pi.smul_apply,smul_eq_mul]
  split_ifs with h h' h'
  · have ht : w.1.1.2+1 = z.1.1.2 := by simp only [Prod.ext_iff] at h; tauto
    rw [← ht,Int.cast_add,Int.cast_one]
    ring
  · exfalso
    apply h'
    simp only [Prod.ext_iff] at *
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    exact ⟨⟨⟨⟨h1,h2⟩,by omega⟩,h4⟩,h5⟩
  · exfalso
    apply h
    simp only [Prod.ext_iff] at *
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h'
    exact ⟨⟨⟨⟨h1,h2⟩,by omega⟩,h4⟩,h5⟩
  · simp

end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {a b a' b' : ℕ}

lemma cc_mul (c : K) (p : BiPoly) : C (C c) * p = c • p := by
  ext x t
  simp [coeff_C_mul]

lemma single_prod (i : I) (A p : BiPoly) :
    (fun j => A * (Pi.single i p : I → BiPoly) j) = Pi.single i (A*p) := by
  funext j
  by_cases h : j = i <;> simp [Pi.single_apply,h]

lemma single_smul (i : I) (c : K) (p : BiPoly) :
    c • (Pi.single i p : I → BiPoly) = Pi.single i (c • p) := by
  funext j
  by_cases h : j = i <;> simp [Pi.single_apply,h]

lemma single_sum {J : Type} (i : I) (s : Finset J) (p : J → BiPoly) :
    (∑ j ∈ s, (Pi.single i (p j) : I → BiPoly)) = Pi.single i (∑ j ∈ s, p j) := by
  funext k
  by_cases h : k = i <;> simp [Pi.single_apply,h,sum_apply]

lemma single_sub (i : I) (p q : BiPoly) :
    (Pi.single i p : I → BiPoly) - (Pi.single i q : I → BiPoly) = Pi.single i (p-q) := by
  funext j
  by_cases h : j = i <;> simp [Pi.single_apply,h]

lemma single_add (i : I) (p q : BiPoly) :
    (Pi.single i p : I → BiPoly) + (Pi.single i q : I → BiPoly) = Pi.single i (p+q) := by
  funext j
  by_cases h : j = i <;> simp [Pi.single_apply,h]

namespace Rep

variable {f : StdCore I G.natDegree D → K} {p : I → BiPoly}

lemma by_atoms (hf : Rep G D a b f p)
    {F : (StdCore I G.natDegree D → K) → StdCore I G.natDegree D → K}
    {w : StdCore I G.natDegree D → ℕ} (hF : BandOp w F)
    (U : BiPoly → BiPoly) (uAdd : ∀ p q, U (p+q) = U p + U q)
    (uSmul : ∀ (c : K) p, U (c • p) = c • U p)
    (uAtom : ∀ z : StdCore I G.natDegree D, ready a b z →
      Rep G D a' b' (F (Pi.single z 1)) (Pi.single z.1.1.1.1 (U (term G D a b z)))) :
    Rep G D a' b' (F f) (fun i => U (p i)) := by
  have hZ : U 0 = 0 := by simpa using uSmul 0 0
  induction hf with
  | zero =>
    have hf0 : F 0 = 0 := by simpa using hF.smul 0 0
    simp only [hf0,Pi.zero_apply,hZ]
    exact .zero
  | atom z hz =>
    have he : (fun i => U ((Pi.single z.1.1.1.1 (term G D a b z) : I → BiPoly) i)) =
        Pi.single z.1.1.1.1 (U (term G D a b z)) := by
      funext i
      by_cases hi : i = z.1.1.1.1 <;> simp [Pi.single_apply,hi,hZ]
    rw [he]
    exact uAtom z hz
  | add _ _ ih1 ih2 =>
    simp only [hF.add,Pi.add_apply,uAdd]
    exact ih1.add ih2
  | smul c _ ih =>
    simp only [hF.smul,Pi.smul_apply,uSmul]
    exact ih.smul c

lemma by_mul (hf : Rep G D a b f p)
    {F : (StdCore I G.natDegree D → K) → StdCore I G.natDegree D → K}
    {w : StdCore I G.natDegree D → ℕ} (hF : BandOp w F) (A : BiPoly)
    (h : ∀ z : StdCore I G.natDegree D, ready a b z →
      Rep G D a b (F (Pi.single z 1)) (Pi.single z.1.1.1.1 (A * term G D a b z))) :
    Rep G D a b (F f) (fun i => A * p i) :=
  hf.by_atoms hF (fun p => A * p) (mul_add A) (fun _ _ => mul_smul_comm ..) h

end Rep
end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {a b : ℕ}

lemma termT_slot (z : StdCore I G.natDegree D) (r : Fin D.natDegree) :
    term G D a b (tSlot z r 0) =
      C (X^r.val * D^(z.2+(b:ℤ)).toNat) * X^z.1.1.1.2.val * G^(z.1.1.2+(a:ℤ)).toNat := by
  simp [term,tSlot]

lemma termT_carry (hd : Mono D) (z : StdCore I G.natDegree D) (hz : ready a b z)
    (hn : ¬ z.1.2.val+1 < D.natDegree) :
    C X * term G D a b z =
    term G D a b (tSlot z (firstFin hd) 1) -
      ∑ r : Fin D.natDegree, D.coeff r.val • term G D a b (tSlot z r 0) := by
  have hs : (z.2+1+(b:ℤ)).toNat = (z.2+(b:ℤ)).toNat+1 := by
    have := hz.2
    omega
  have hp : ((X : RingT) * X^z.1.2.val) =
      D - ∑ r : Fin D.natDegree, C (D.coeff r.val) * X^r.val := by
    rw [← pow_succ',show z.1.2.val+1 = D.natDegree by omega]
    exact eq_sub_of_add_eq ((add_comm _ _).trans (D_monic_expansion hd).symm)
  simp only [term,tSlot,firstFin,add_zero,hs,pow_zero,one_mul]
  rw [← mul_assoc,← mul_assoc,← map_mul,← mul_assoc,hp,sub_mul,Finset.sum_mul,
    map_sub,map_sum,sub_mul,sub_mul,Finset.sum_mul,Finset.sum_mul,pow_succ']
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [map_mul,← cc_mul]
  ring

namespace Rep
variable {f : StdCore I G.natDegree D → K} {p : I → BiPoly}

lemma mulT (hf : Rep G D a b f p) (hd : Mono D) :
    Rep G D a b (plainMulT hd f) (fun i => C X * p i) := by
  refine hf.by_mul (band_plainMulT (outDeg (fun _ : I => 0) G.natDegree) hd) _ (fun z hz => ?_)
  rw [plainMulT_atom]
  split
  · rename_i h
    let r : Fin D.natDegree := ⟨z.1.2.val+1,h⟩
    have ht : C X * term G D a b z = term G D a b (tSlot z r 0) := by
      simp only [term,tSlot,r,add_zero,pow_succ,map_mul]
      ring
    rw [ht]
    exact .atom _ (hz.t r le_rfl)
  rename_i h
  have hs := Rep.sum Finset.univ
    (fun r : Fin D.natDegree => D.coeff r.val • Pi.single (tSlot z r 0) 1)
    (fun r => D.coeff r.val • Pi.single z.1.1.1.1 (term G D a b (tSlot z r 0)))
    (fun r _ => (Rep.atom (tSlot z r 0) (hz.t r le_rfl)).smul _)
  have hu := (Rep.atom (tSlot z (firstFin hd) 1) (hz.t _ (by decide))).sub hs
  simp only [single_smul,single_sum,show (tSlot z (firstFin hd) 1).1.1.1.1 = z.1.1.1.1 from rfl,
    single_sub] at hu
  rw [termT_carry hd z hz h]
  exact hu

lemma mulT_pow (hf : Rep G D a b f p) (hd : Mono D) (n : ℕ) :
    Rep G D a b ((plainMulT hd)^[n] f) (fun i => C (X^n) * p i) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply',pow_succ',map_mul,mul_assoc]
    exact ih.mulT hd

lemma polyT (hf : Rep G D a b f p) (hd : Mono D) (A : RingT) :
    Rep G D a b (plainPoly hd A f) (fun i => C A * p i) := by
  have h := Rep.sum (Finset.range (A.natDegree+1))
    (fun r => A.coeff r • (plainMulT hd)^[r] f)
    (fun r => A.coeff r • (fun i => C (X^r) * p i))
    (fun r _ => (hf.mulT_pow hd r).smul _)
  have ht : (∑ r ∈ Finset.range (A.natDegree+1), A.coeff r • (fun i => C (X^r) * p i)) =
      (fun i => C A * p i) := by
    funext i
    conv_rhs => rw [A.as_sum_range_C_mul_X_pow,map_sum,Finset.sum_mul]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.smul_apply,← cc_mul,map_mul,mul_assoc]
  rw [ht] at h
  exact h

end Rep
end
end FullMoment.Window

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {a b c M : ℕ}

lemma stdMulX_atom (he : 0 < G.natDegree) (hd : Mono D) (z : StdCore I G.natDegree D) :
    stdMulX G he hd (Pi.single z 1) =
    if h : z.1.1.1.2.val+1 < G.natDegree then Pi.single (xSlot z ⟨z.1.1.1.2.val+1,h⟩ 0) 1
    else Pi.single (xSlot z (firstX he) 1) 1 -
      ∑ r : Fin G.natDegree, plainPoly hd (G.coeff r.val) (Pi.single (xSlot z r 0) 1) := by
  rw [stdMulX,sum_eq_single z.1.1.1.2]
  · simp only [stdMulXpart,partX_atom,ite_true,stdShift_atom]
  · intro r _ hr
    have hz : stdShiftG (0 : StdCore I G.natDegree D → K) = 0 := rfl
    have ht (A : RingT) : plainPoly hd A (0 : StdCore I G.natDegree D → K) = 0 := by
      have h := (band_plainMulT (outDeg (fun _ : I => 0) G.natDegree) hd)
      have hh (n : ℕ) : (plainMulT hd)^[n] (0 : StdCore I G.natDegree D → K) = 0 := by
        simpa using (h.iter n).smul 0 0
      simp [plainPoly,hh]
    simp [stdMulXpart,partX_atom,hr,hz,ht]
  · simp

lemma termX_carry (he : 0 < G.natDegree) (hm : G.Monic)
    (z : StdCore I G.natDegree D) (hz : ready a b z)
    (hn : ¬ z.1.1.1.2.val+1 < G.natDegree) :
    X * term G D a b z =
    term G D a b (xSlot z (firstX he) 1) -
      ∑ r : Fin G.natDegree, C (G.coeff r.val) * term G D a b (xSlot z r 0) := by
  have hs : (z.1.1.2+1+(a:ℤ)).toNat = (z.1.1.2+(a:ℤ)).toNat+1 := by
    have := hz.1
    omega
  have hp : ((X : BiPoly) * X^z.1.1.1.2.val) =
      G - ∑ r : Fin G.natDegree, C (G.coeff r.val) * X^r.val := by
    rw [← pow_succ',show z.1.1.1.2.val+1 = G.natDegree by omega]
    exact eq_sub_of_add_eq ((add_comm _ _).trans (P_monic_expansion hm).symm)
  simp only [term,xSlot,firstX,add_zero,hs,pow_zero,mul_one]
  rw [← mul_assoc,mul_left_comm X _ (X^_),hp,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
    pow_succ',← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  ring

namespace Rep

variable {f : StdCore I G.natDegree D → K} {p : I → BiPoly}

lemma mulX (hf : Rep G D a b f p) (he : 0 < G.natDegree) (hd : Mono D)
    (hm : G.Monic) (hG : GoodPoly c M G) :
    Rep G D a b (stdMulX G he hd f) (fun i => X * p i) := by
  refine hf.by_mul (band_stdMulX (fun _ : I => 0) he hd hG) _ (fun z hz => ?_)
  rw [stdMulX_atom]
  split
  · rename_i h
    let r : Fin G.natDegree := ⟨z.1.1.1.2.val+1,h⟩
    have ht : X * term G D a b z = term G D a b (xSlot z r 0) := by
      simp only [term,xSlot,r,add_zero,pow_succ]
      ring
    rw [ht]
    exact .atom _ (hz.x r le_rfl)
  rename_i h
  have hs := Rep.sum Finset.univ
    (fun r : Fin G.natDegree => plainPoly hd (G.coeff r.val) (Pi.single (xSlot z r 0) 1))
    (fun r => fun i => C (G.coeff r.val) *
      (Pi.single z.1.1.1.1 (term G D a b (xSlot z r 0)) : I → BiPoly) i)
    (fun r _ => (Rep.atom (xSlot z r 0) (hz.x r le_rfl)).polyT hd _)
  have hu := (Rep.atom (xSlot z (firstX he) 1) (hz.x _ (by decide))).sub hs
  simp only [single_prod,single_sum,show (xSlot z (firstX he) 1).1.1.1.1 = z.1.1.1.1 from rfl,
    single_sub] at hu
  rw [termX_carry he hm z hz h]
  exact hu

lemma mulX_pow (hf : Rep G D a b f p) (he : 0 < G.natDegree) (hd : Mono D)
    (hm : G.Monic) (hG : GoodPoly c M G) (n : ℕ) :
    Rep G D a b ((stdMulX G he hd)^[n] f) (fun i => X^n * p i) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.mulX he hd hm hG

lemma bi (hf : Rep G D a b f p) (he : 0 < G.natDegree) (hd : Mono D)
    (hm : G.Monic) (hG : GoodPoly c M G) (A : BiPoly) :
    Rep G D a b (stdBiAct G he hd A f) (fun i => A * p i) := by
  have h := Rep.sum (Finset.range (A.natDegree+1))
    (fun r => plainPoly hd (A.coeff r) ((stdMulX G he hd)^[r] f))
    (fun r i => C (A.coeff r) * (X^r * p i))
    (fun r _ => (hf.mulX_pow he hd hm hG r).polyT hd _)
  have ht : (∑ r ∈ Finset.range (A.natDegree+1), fun i => C (A.coeff r) * (X^r * p i)) =
      (fun i => A * p i) := by
    funext i
    conv_rhs => rw [A.as_sum_range_C_mul_X_pow,Finset.sum_mul]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun r _ => (mul_assoc ..).symm
  rw [ht] at h
  exact h

end Rep
end
end FullMoment.Window
