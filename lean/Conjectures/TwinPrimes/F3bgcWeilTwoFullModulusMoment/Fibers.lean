import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Dagger
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
namespace FullMoment.Affine

open Filter Topology
open scoped Classical

variable {I : Type} {d r : I → ℕ} {A : I → I → K}

structure Tri (d r : I → ℕ) (A : I → I → K) : Prop where
  diag : ∀ i, A i i = 1
  norm : ∀ j i, ‖A j i‖ ≤ 1
  weight : ∀ j i, A j i ≠ 0 → d j ≤ d i
  rank : ∀ j i, j ≠ i → A j i ≠ 0 → r j < r i

def triInv (r : I → ℕ) (A : I → I → K) (k i : I) : K :=
  (if k = i then 1 else 0) -
    ∑' j, if _h : r j < r i then triInv r A k j * A j i else 0
termination_by r i

lemma triInv_eq (r : I → ℕ) (A : I → I → K) (k i : I) :
    triInv r A k i =
      (if k = i then 1 else 0) -
        ∑' j, if r j < r i then triInv r A k j * A j i else 0 := by
  rw [triInv]
  simp

lemma vanishingSum {f : I → K} (h : ∀ j, f j = 0) : (∑' j, f j) = 0 := by
  simp [h]

namespace Tri

lemma columns (h : Tri d r A) : Columns d d A :=
  ⟨⟨1,zero_le_one,h.norm⟩,⟨1,by decide,fun j i hij => by
    rw [one_mul]
    exact (h.weight j i hij).trans (Nat.le_succ _)⟩⟩

lemma inv_norm (h : Tri d r A) (k i : I) : ‖triInv r A k i‖ ≤ 1 := by
  induction i using (measure r).wf.induction with
  | h i ih =>
    rw [triInv_eq,sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · split <;> simp
    rw [norm_neg]
    apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one
    intro j
    split
    · rename_i hj
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ih j hj)).trans (h.norm j i)
    simp

lemma inv_rank (_h : Tri d r A) (k i : I) (hki : r i ≤ r k) :
    triInv r A k i = if k = i then 1 else 0 := by
  induction i using (measure r).wf.induction with
  | h i ih =>
    rw [triInv_eq,sub_eq_self]
    apply vanishingSum
    intro j
    split
    · rename_i hj
      have hn : k ≠ j := by intro he; subst j; omega
      rw [ih j hj (by omega),ite_eq_right hn,zero_mul]
    rfl

lemma inv_weight (h : Tri d r A) (k i : I) (hki : d i < d k) : triInv r A k i = 0 := by
  induction i using (measure r).wf.induction with
  | h i ih =>
    have hn : k ≠ i := by intro he; subst i; omega
    rw [triInv_eq,ite_eq_right hn,zero_sub,neg_eq_zero]
    apply vanishingSum
    intro j
    split
    · rename_i hj
      by_cases he : A j i = 0
      · rw [he,mul_zero]
      rw [ih j hj ((h.weight _ _ he).trans_lt hki),zero_mul]
    rfl

lemma inverse (h : Tri d r A) : Tri d r (triInv r A) := by
  refine ⟨fun i => ?_,h.inv_norm,fun j i hji => ?_,fun j i hn hji => ?_⟩
  · rw [h.inv_rank i i le_rfl,ite_eq_left rfl]
  · exact le_of_not_gt fun hgt => hji (h.inv_weight j i hgt)
  by_contra hh
  exact hji ((h.inv_rank j i (le_of_not_gt hh)).trans (ite_eq_right hn))

lemma comp_inv (h : Tri d r A) (hd : Tendsto d cofinite atTop) (k i : I) :
    Columns.comp (triInv r A) A k i = if k = i then 1 else 0 := by
  have hs : Summable (fun j => triInv r A k j * A j i) := by
    apply summable_of_hasFiniteSupport
    refine (eventually_cofinite.mp (tendsto_atTop.mp hd (d i+1))).subset ?_
    intro j hj
    simp only [Function.mem_support,mul_ne_zero_iff] at hj
    change ¬ d i+1 ≤ d j
    have := h.weight j i hj.2
    omega
  have he (j : I) : (if j = i then 0 else triInv r A k j * A j i) =
      if r j < r i then triInv r A k j * A j i else 0 := by
    by_cases hji : j = i
    · simp [hji]
    rw [ite_eq_right hji]
    by_cases ha : A j i = 0
    · simp [ha]
    rw [ite_eq_left (h.rank j i hji ha)]
  unfold Columns.comp
  rw [hs.tsum_eq_add_tsum_ite i,h.diag,mul_one,triInv_eq]
  simp_rw [he]
  rw [sub_add_cancel]

lemma act_left (h : Tri d r A) (hd : Tendsto d cofinite atTop)
    {f : I → K} (hf : OC d f) : act (triInv r A) (act A f) = f := by
  rw [h.columns.act_comp h.inverse.columns hf hd hd]
  funext k
  simp [act,h.comp_inv hd]

lemma act_right (h : Tri d r A) (hd : Tendsto d cofinite atTop)
    {f : I → K} (hf : OC d f) : act A (act (triInv r A) f) = f := by
  have he := h.act_left hd (h.inverse.columns.apply_oc hf)
  calc
    _ = act (triInv r (triInv r A)) (act (triInv r A) (act A (act (triInv r A) f))) :=
      (h.inverse.act_left hd (h.columns.apply_oc (h.inverse.columns.apply_oc hf))).symm
    _ = f := by rw [he,h.inverse.act_left hd hf]

end Tri

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

abbrev BiPoly := Polynomial (Polynomial K)

structure GoodPoly (c M : ℕ) (P : BiPoly) : Prop where
  norm : ∀ x t : ℕ, ‖((P.coeff x).coeff t)‖ ≤ 1
  weight : ∀ x t : ℕ, (P.coeff x).coeff t ≠ 0 → t + c*x ≤ M

namespace GoodPoly

variable {c M N : ℕ} {P Q : BiPoly}

lemma xpow (c n : ℕ) : GoodPoly c (c*n) (X^n) := by
  constructor
  · intro x t
    rw [coeff_X_pow]
    split
    · rw [coeff_one]
      split <;> simp
    simp
  intro x t h
  by_cases hx : x = n
  · by_cases ht : t = 0
    · simp [hx,ht]
    simp [coeff_X_pow,hx,coeff_one,ht] at h
  simp [coeff_X_pow,hx] at h

lemma tpow (c n : ℕ) : GoodPoly c n (C (X^n)) := by
  constructor
  · intro x t
    rw [coeff_C]
    split
    · rw [coeff_X_pow]
      split <;> simp
    simp
  intro x t h
  rw [coeff_C] at h
  by_cases hx : x = 0
  · by_cases ht : t = n
    · simp [hx,ht]
    simp [hx,coeff_X_pow,ht] at h
  simp [hx] at h

lemma mul (hp : GoodPoly c M P) (hq : GoodPoly c N Q) :
    GoodPoly c (M+N) (P*Q) := by
  constructor
  · intro x t
    rw [coeff_mul,finsetSum_coeff]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro u _
    rw [coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro v _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp.norm _ _)).trans (hq.norm _ _)
  intro x t h
  rw [coeff_mul,finsetSum_coeff] at h
  obtain ⟨u,hu,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at hh
  obtain ⟨v,hv,hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  rw [Finset.mem_antidiagonal] at hu hv
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hv'
  rw [← hu,← hv,Nat.mul_add,add_add_add_comm]
  exact Nat.add_le_add (hp.weight _ _ h₁) (hq.weight _ _ h₂)

lemma pow (hp : GoodPoly c M P) (n : ℕ) : GoodPoly c (n*M) (P^n) := by
  induction n with
  | zero => simpa using xpow c 0
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hp

lemma add (hp : GoodPoly c M P) (hq : GoodPoly c M Q) : GoodPoly c M (P+Q) := by
  constructor
  · intro x t
    rw [coeff_add,coeff_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hp.norm x t) (hq.norm x t))
  intro x t h
  by_contra hx
  rw [coeff_add,coeff_add,not_ne_iff.mp (mt (hp.weight x t) hx),
      not_ne_iff.mp (mt (hq.weight x t) hx),add_zero] at h
  exact h rfl

lemma linear (A : Polynomial K) (ha : ∀ n, ‖A.coeff n‖ ≤ 1) (hc : A.natDegree ≤ c) :
    GoodPoly c c (X + C A) := by
  apply add (by simpa using xpow c 1)
  constructor
  · intro x t
    rw [coeff_C]
    split
    · exact ha t
    simp
  intro x t h
  by_cases hx : x = 0
  · rw [hx,mul_zero,add_zero]
    by_contra ht
    simp [coeff_C,hx,coeff_eq_zero_of_natDegree_lt (hc.trans_lt (lt_of_not_ge ht))] at h
  simp [coeff_C,hx] at h

lemma factors {α : Type} (s : Finset α) (A : α → Polynomial K)
    (ha : ∀ i ∈ s, ∀ n, ‖(A i).coeff n‖ ≤ 1)
    (hc : ∀ i ∈ s, (A i).natDegree ≤ c) :
    GoodPoly c (c*s.card) (∏ i ∈ s, (X+C (A i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using xpow c 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one,
      Nat.add_comm _ c]
    exact (linear (A i) (ha i (Finset.mem_insert_self _ _))
      (hc i (Finset.mem_insert_self _ _))).mul
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
        (fun j hj => hc j (Finset.mem_insert_of_mem hj)))

end GoodPoly

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial Filter Topology

def basisX (P : BiPoly) (n : ℕ) : BiPoly :=
  X^(n % P.natDegree) * P^(n/P.natDegree)

def basisT (P : BiPoly) (p : ℕ × ℕ) : BiPoly :=
  C (X^p.1) * basisX P p.2

def basisM (P : BiPoly) (j i : ℕ × ℕ) : K :=
  ((basisT P i).coeff j.2).coeff j.1

def xdeg (c : ℕ) (p : ℕ × ℕ) := p.1 + c * p.2

variable {P : BiPoly} {c : ℕ}

lemma basisX_deg (hp : P.Monic) (n : ℕ) : (basisX P n).natDegree = n := by
  rw [basisX,(monic_X_pow _).natDegree_mul (hp.pow _),
    natDegree_X_pow,natDegree_pow,Nat.mod_add_div']

lemma basisX_monic (hp : P.Monic) (n : ℕ) : (basisX P n).Monic :=
  (monic_X_pow _).mul (hp.pow _)

lemma basisT_good (hg : GoodPoly c (c*P.natDegree) P) (p : ℕ × ℕ) :
    GoodPoly c (xdeg c p) (basisT P p) := by
  have h := (GoodPoly.tpow c p.1).mul
    ((GoodPoly.xpow c (p.2 % P.natDegree)).mul (hg.pow (p.2/P.natDegree)))
  rw [mul_left_comm (p.2/P.natDegree) c,← Nat.mul_add,Nat.mod_add_div'] at h
  exact h

lemma basisM_top (hp : P.Monic) (a b n : ℕ) :
    basisM P (a,n) (b,n) = if a = b then 1 else 0 := by
  have he := (basisX_monic hp n).coeff_natDegree
  rw [basisX_deg hp] at he
  simp only [basisM,basisT,coeff_C_mul,he,mul_one,coeff_X_pow]

lemma basisM_high (hp : P.Monic) (j i : ℕ × ℕ) (hji : i.2 < j.2) : basisM P j i = 0 := by
  have he : (basisX P i.2).natDegree < j.2 := by rwa [basisX_deg hp]
  simp only [basisM,basisT,coeff_C_mul,coeff_eq_zero_of_natDegree_lt he,mul_zero,coeff_zero]

lemma basisM_tri (hp : P.Monic) (hg : GoodPoly c (c*P.natDegree) P) :
    Tri (xdeg c) Prod.snd (basisM P) := by
  refine ⟨?_,fun j i => (basisT_good hg i).norm _ _,fun j i => (basisT_good hg i).weight _ _,?_⟩
  · rintro ⟨b,n⟩
    rw [basisM_top hp,ite_eq_left rfl]
  rintro ⟨a,m⟩ ⟨b,n⟩ hne hn
  change m < n
  by_contra hm
  rcases (le_of_not_gt hm).eq_or_lt with he | he
  · subst n
    have hab : a ≠ b := by rintro rfl; exact hne rfl
    exact hn ((basisM_top hp a b m).trans (ite_eq_right hab))
  exact hn (basisM_high hp _ _ he)

lemma xdeg_large (hc : 0 < c) : Tendsto (xdeg c) cofinite atTop := by
  have ht : Tendsto (id : ℕ → ℕ) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_id
  refine tendsto_atTop_mono (f := fun p : ℕ × ℕ => p.1 + p.2) ?_ (deg_prod ht ht)
  intro p
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hc) _

lemma basisX_next (hd : 0 < P.natDegree) (n : ℕ) :
    basisX P (n + P.natDegree) = P * basisX P n := by
  rw [basisX,basisX,Nat.add_mod_right,Nat.add_div_right _ hd,pow_succ]
  ring

lemma basisT_next (hd : 0 < P.natDegree) (a n : ℕ) :
    basisT P (a,n+P.natDegree) = P * basisT P (a,n) := by
  simp only [basisT,basisX_next hd]
  ring

theorem basisM_left (hc : 0 < c) (hp : P.Monic) (hg : GoodPoly c (c*P.natDegree) P)
    {f : ℕ × ℕ → K} (hf : OC (xdeg c) f) :
    act (triInv Prod.snd (basisM P)) (act (basisM P) f) = f :=
  (basisM_tri hp hg).act_left (xdeg_large hc) hf

theorem basisM_right (hc : 0 < c) (hp : P.Monic) (hg : GoodPoly c (c*P.natDegree) P)
    {f : ℕ × ℕ → K} (hf : OC (xdeg c) f) :
    act (basisM P) (act (triInv Prod.snd (basisM P)) f) = f :=
  (basisM_tri hp hg).act_right (xdeg_large hc) hf

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Filter Topology

variable {I J : Type} {d : I → ℕ} {e r : J → ℕ} {A : J → J → K}

def pairWt (d : I → ℕ) (e : J → ℕ) (z : I × J) := d z.1 + e z.2

def actFib (A : J → J → K) (f : I × J → K) : I × J → K :=
  fun z => act A (fun j => f (z.1,j)) z.2

variable {f : I × J → K}

lemma OC.atFiber (hf : OC (pairWt d e) f) (i : I) : OC e (fun j => f (i,j)) :=
  hf.select (e := e) (fun j => (i,j)) 0 (by simp [pairWt])

lemma Tri.actFib_oc (ha : Tri e r A) (hf : OC (pairWt d e) f) :
    OC (pairWt d e) (actFib A f) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  refine ⟨ρ,C,hρ,hρ1,hC,fun z => ?_⟩
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro j
  by_cases h : A z.2 j = 0
  · rw [h,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ha.norm z.2 j)).trans ((hf _).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.le hρ1.le (Nat.add_le_add_left (ha.weight _ _ h) _)) hC

lemma Tri.fib_left (ha : Tri e r A) (he : Tendsto e cofinite atTop)
    (hf : OC (pairWt d e) f) :
    actFib (triInv r A) (actFib A f) = f := by
  funext z
  exact congrFun (ha.act_left he (hf.atFiber z.1)) z.2

lemma Tri.fib_right (ha : Tri e r A) (he : Tendsto e cofinite atTop)
    (hf : OC (pairWt d e) f) :
    actFib A (actFib (triInv r A) f) = f := by
  funext z
  exact congrFun (ha.act_right he (hf.atFiber z.1)) z.2

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial Filter Topology

abbrev IDX := ℕ × ℕ
abbrev BSeq := IDX → K

def mulBy (P : BiPoly) (f : BSeq) : BSeq := fun z =>
  ∑ x ∈ Finset.antidiagonal z.2, ∑ t ∈ Finset.antidiagonal z.1,
    ((P.coeff x.1).coeff t.1) * f (t.2,x.2)

def shiftX (e : ℕ) (f : BSeq) : BSeq :=
  fun z => if z.2 < e then 0 else f (z.1,z.2-e)

def incX (e : ℕ) (z : IDX) : IDX := (z.1,z.2+e)

lemma incX_inj (e : ℕ) : Function.Injective (incX e) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  simpa [incX] using h

variable {P : BiPoly} {c : ℕ} {f : BSeq}

lemma mulBy_coeff (P Q : BiPoly) (z : IDX) :
    mulBy P (fun i => (Q.coeff i.2).coeff i.1) z = ((P*Q).coeff z.2).coeff z.1 := by
  simp only [mulBy,coeff_mul,finsetSum_coeff]

lemma mulBy_basis (hd : 0 < P.natDegree) (j i : IDX) :
    mulBy P (fun k => basisM P k i) j = basisM P j (incX P.natDegree i) := by
  unfold basisM incX
  rw [mulBy_coeff,basisT_next hd]

lemma act_shift (A : IDX → IDX → K) (e : ℕ) (f : BSeq) (j : IDX) :
    act A (shiftX e f) j = ∑' i, A j (incX e i) * f i := by
  have hs : Function.support (fun i => A j i * shiftX e f i) ⊆ Set.range (incX e) := by
    rintro ⟨a,b⟩ h
    by_cases hb : b < e
    · simp [Function.mem_support,shiftX,hb] at h
    exact ⟨(a,b-e),by simp [incX,Nat.sub_add_cancel (le_of_not_gt hb)]⟩
  unfold act
  rw [← (incX_inj e).tsum_eq hs]
  refine tsum_congr fun i => ?_
  simp [incX,shiftX]

lemma mulBy_act (P : BiPoly) {A : IDX → IDX → K} (ha : Columns (xdeg c) (xdeg c) A)
    (hc : 0 < c) (hf : OC (xdeg c) f) (j : IDX) :
    mulBy P (act A f) j = ∑' i, mulBy P (fun k => A k i) j * f i := by
  have hs (k : IDX) : HasSum (fun i => A k i * f i) (act A f k) :=
    ((ha.row_oc hf k).summable (xdeg_large hc)).hasSum
  symm
  apply HasSum.tsum_eq
  simp only [mulBy,Finset.sum_mul,mul_assoc]
  refine hasSum_sum fun x _ => ?_
  refine hasSum_sum fun t _ => ?_
  exact (hs _).mul_left _

theorem basisM_shift (hc : 0 < c) (hd : 0 < P.natDegree) (hp : P.Monic)
    (hg : GoodPoly c (c*P.natDegree) P) (hf : OC (xdeg c) f) :
    mulBy P (act (basisM P) f) = act (basisM P) (shiftX P.natDegree f) := by
  funext j
  rw [mulBy_act P (basisM_tri hp hg).columns hc hf,act_shift]
  exact tsum_congr fun i => congrArg (fun z => z*f i) (mulBy_basis hd j i)

lemma OC.shiftX (hf : OC (xdeg c) f) (e : ℕ) : OC (xdeg c) (shiftX e f) := by
  refine (hf.select (e := xdeg c) (fun z => (z.1,z.2-e)) (c*e) ?_).zero_if
    (fun z => z.2 < e)
  intro z
  simp only [xdeg,add_assoc]
  rw [← Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left c (by omega)) _

lemma OC.mulBy (hc : 0 < c) (hd : 0 < P.natDegree) (hp : P.Monic)
    (hg : GoodPoly c (c*P.natDegree) P) (hf : OC (xdeg c) f) :
    OC (xdeg c) (mulBy P f) := by
  have ht := basisM_tri hp hg
  have hi := ht.inverse.columns.apply_oc hf
  rw [← basisM_right hc hp hg hf,basisM_shift hc hd hp hg hi]
  exact ht.columns.apply_oc (hi.shiftX _)

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

abbrev Src (I : Type) := (I × ℕ) × IDX
abbrev Core (I : Type) (e : ℕ) := (I × ℕ) × Fin e

variable {I : Type} {d : I → ℕ} {e c : ℕ}

def srcDeg (d : I → ℕ) (c : ℕ) := pairWt (lineDeg d) (xdeg c)

def coreDeg (d : I → ℕ) (e : ℕ) (z : Core I e) := d z.1.1 + z.1.2 + z.2.val

def groupX (he : 0 < e) (z : Src I) : Pair (Core I e) :=
  (((z.1.1,z.2.1),⟨z.2.2 % e,Nat.mod_lt _ he⟩),z.2.2/e,z.1.2)

def ungroupX (z : Pair (Core I e)) : Src I :=
  ((z.1.1.1,z.2.2),z.1.1.2,z.1.2.val + e*z.2.1)

lemma ungroup_group (he : 0 < e) (z : Src I) :
    ungroupX (groupX he z) = z := by
  simp [ungroupX,groupX,Nat.mod_add_div]

lemma group_ungroup (he : 0 < e) (z : Pair (Core I e)) :
    groupX he (ungroupX z) = z := by
  obtain ⟨⟨⟨i,t⟩,a⟩,n,b⟩ := z
  simp [ungroupX,groupX,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,
    Nat.add_mul_div_left _ _ he,Nat.div_eq_of_lt a.isLt]

lemma groupX_le (he : 0 < e) (hc : 0 < c) (d : I → ℕ) (z : Src I) :
    pairDeg (coreDeg d e) (groupX he z) ≤ srcDeg d c z := by
  simp only [srcDeg,coreDeg,pairDeg,groupX,pairWt,lineDeg,xdeg]
  have h := Nat.mod_add_div z.2.2 e
  have h₁ := Nat.le_mul_of_pos_left (z.2.2/e) he
  have h₂ := Nat.le_mul_of_pos_left z.2.2 hc
  omega

lemma ungroupX_le (d : I → ℕ) (c : ℕ) (z : Pair (Core I e)) :
    srcDeg d c (ungroupX z) ≤ (c*(e+1)+1) * pairDeg (coreDeg d e) z := by
  let N := pairDeg (coreDeg d e) z
  have ha : z.1.2.val ≤ N := by unfold N pairDeg coreDeg; omega
  have hb : z.2.1 ≤ N := by unfold N pairDeg; omega
  have hu : d z.1.1.1 + z.2.2 + z.1.1.2 ≤ N := by unfold N pairDeg coreDeg; omega
  have hx : z.1.2.val + e*z.2.1 ≤ (e+1)*N := by
    rw [Nat.add_mul,one_mul,Nat.add_comm _ N]
    exact Nat.add_le_add ha (Nat.mul_le_mul_left e hb)
  have hh := Nat.add_le_add hu (Nat.mul_le_mul_left c hx)
  simp only [srcDeg,pairWt,lineDeg,xdeg,ungroupX]
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  unfold N at hh
  omega

def expandX (he : 0 < e) (f : Row (Core I e)) : Src I → K :=
  fun z => f (groupX he z)

def compressX (e : ℕ) (g : Src I → K) : Row (Core I e) :=
  fun z => g (ungroupX z)

lemma OC.expandX (he : 0 < e) (c : ℕ) {f : Row (Core I e)}
    (hf : OC (pairDeg (coreDeg d e)) f) : OC (srcDeg d c) (expandX he f) := by
  refine hf.dilate (e := srcDeg d c) (groupX he) (M := c*(e+1)+1) (by omega) (fun z => ?_)
  simpa only [ungroup_group] using ungroupX_le d c (groupX he z)

lemma OC.compressX (he : 0 < e) (hc : 0 < c) {g : Src I → K}
    (hg : OC (srcDeg d c) g) : OC (pairDeg (coreDeg d e)) (compressX e g) := by
  refine hg.select (e := pairDeg (coreDeg d e)) ungroupX 0 (fun z => ?_)
  simpa only [group_ungroup,add_zero] using groupX_le he hc d (ungroupX z)

lemma expand_compress (he : 0 < e) (g : Src I → K) : expandX he (compressX e g) = g := by
  funext z
  simp only [expandX,compressX,ungroup_group]

lemma compress_expand (he : 0 < e) (f : Row (Core I e)) : compressX e (expandX he f) = f := by
  funext z
  simp only [expandX,compressX,group_ungroup]

variable {P : BiPoly}

def toOrig (P : BiPoly) (he : 0 < P.natDegree) (f : Row (Core I P.natDegree)) : Src I → K :=
  actFib (basisM P) (expandX he f)

def toPower (P : BiPoly) (g : Src I → K) : Row (Core I P.natDegree) :=
  compressX P.natDegree (actFib (triInv Prod.snd (basisM P)) g)

lemma OC.toOrig (he : 0 < P.natDegree) (hp : P.Monic) (hP : GoodPoly c (c*P.natDegree) P)
    {f : Row (Core I P.natDegree)} (hf : OC (pairDeg (coreDeg d P.natDegree)) f) :
    OC (srcDeg d c) (toOrig P he f) :=
  (basisM_tri hp hP).actFib_oc (hf.expandX he c)

lemma OC.toPower (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) {g : Src I → K} (hg : OC (srcDeg d c) g) :
    OC (pairDeg (coreDeg d P.natDegree)) (toPower P g) :=
  ((basisM_tri hp hP).inverse.actFib_oc hg).compressX he hc

lemma toPower_orig (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) {f : Row (Core I P.natDegree)}
    (hf : OC (pairDeg (coreDeg d P.natDegree)) f) :
    toPower P (toOrig P he f) = f := by
  unfold toPower toOrig
  rw [(basisM_tri hp hP).fib_left (xdeg_large hc) (hf.expandX he c),compress_expand]

lemma toOrig_power (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) {g : Src I → K} (hg : OC (srcDeg d c) g) :
    toOrig P he (toPower P g) = g := by
  unfold toPower toOrig
  rw [expand_compress,(basisM_tri hp hP).fib_right (xdeg_large hc) hg]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

variable {I : Type} {d : I → ℕ} {c : ℕ} {P : BiPoly} {π : K}

def sourceY (π : K) (P : BiPoly) (g : Src I → K) : Src I → K :=
  fun z => ((z.1.2:K) + 1/2)*g z +
    if z.1.2 = 0 then 0 else π * mulBy P (fun j => g ((z.1.1,z.1.2-1),j)) z.2

lemma expandX_y_zero {e : ℕ} (he : 0 < e) (π : K) (f : Row (Core I e))
    (i : I) (j : IDX) :
    expandX he (rawY π f) ((i,0),j) = (0+1/2:K) * expandX he f ((i,0),j) := by
  simp [expandX,groupX,rawY]

lemma expandX_y_succ {e : ℕ} (he : 0 < e) (π : K) (f : Row (Core I e))
    (i : I) (b : ℕ) (j : IDX) :
    expandX he (rawY π f) ((i,b+1),j) =
      (((b+1:ℕ):K)+1/2) * expandX he f ((i,b+1),j) +
        π * shiftX e (fun k => expandX he f ((i,b),k)) j := by
  obtain ⟨t,n⟩ := j
  rcases lt_or_ge n e with hn | hn
  · simp [expandX,groupX,rawY,shiftX,hn,Nat.div_eq_of_lt hn]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [expandX,groupX,rawY,shiftX,Nat.add_mod_right,Nat.add_div_right _ he]

lemma act_const (A : IDX → IDX → K) (a : K) (f : BSeq) (j : IDX) :
    act A (fun k => a*f k) j = a * act A f j := by
  unfold act
  rw [← tsum_mul_left]
  exact tsum_congr fun k => mul_left_comm _ _ _

lemma act_linear {A : IDX → IDX → K} (ha : Columns (xdeg c) (xdeg c) A) (hc : 0 < c)
    {f g : BSeq} (hf : OC (xdeg c) f) (hg : OC (xdeg c) g)
    (a b : K) (j : IDX) :
    act A (fun k => a*f k + b*g k) j = a*act A f j + b*act A g j := by
  have hs := ((ha.row_oc hf j).summable (xdeg_large hc)).mul_left a
  have ht := ((ha.row_oc hg j).summable (xdeg_large hc)).mul_left b
  unfold act
  rw [← tsum_mul_left,← tsum_mul_left,← hs.tsum_add ht]
  exact tsum_congr fun k => by ring

variable {f : Row (Core I P.natDegree)} {g : Src I → K}

theorem sourceY_toOrig (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (π : K)
    (hf : OC (pairDeg (coreDeg d P.natDegree)) f) :
    sourceY π P (toOrig P he f) = toOrig P he (rawY π f) := by
  have h := (hf.expandX he c)
  have ho (i : I) (b : ℕ) : OC (xdeg c) (fun k => expandX he f ((i,b),k)) :=
    h.atFiber (i,b)
  funext z
  obtain ⟨⟨i,b⟩,j⟩ := z
  cases b with
  | zero =>
    simp only [sourceY,toOrig,actFib,ite_true,add_zero,expandX_y_zero]
    rw [act_const]
    simp
  | succ b =>
    simp only [sourceY,toOrig,actFib,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      expandX_y_succ]
    rw [basisM_shift hc he hp hP (ho i b)]
    exact (act_linear (basisM_tri hp hP).columns hc (ho i (b+1))
      ((ho i b).shiftX _) _ _ _).symm

theorem sourceY_power (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hg : OC (srcDeg d c) g) :
    sourceY π P g = toOrig P he (rawY π (toPower P g)) := by
  rw [← sourceY_toOrig hc he hp hP π (hg.toPower hc he hp hP),toOrig_power hc he hp hP hg]

lemma OC.sourceY (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hg : OC (srcDeg d c) g) : OC (srcDeg d c) (sourceY π P g) := by
  rw [sourceY_power hc he hp hP hπ hg]
  exact ((hg.toPower hc he hp hP).rawY hπ).toOrig he hp hP

lemma toPower_sourceY (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hg : OC (srcDeg d c) g) :
    toPower P (sourceY π P g) = rawY π (toPower P g) := by
  rw [sourceY_power hc he hp hP hπ hg,
      toPower_orig hc he hp hP ((hg.toPower hc he hp hP).rawY hπ)]

theorem sourceY_inj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {h : Src I → K} (hg : OC (srcDeg d c) g) (hh : OC (srcDeg d c) h)
    (eq : sourceY π P g = sourceY π P h) : g = h := by
  have heq := congrArg (toPower P) eq
  rw [toPower_sourceY hc he hp hP hπ hg,toPower_sourceY hc he hp hP hπ hh] at heq
  have hs := rawY_inj hπ (hg.toPower hc he hp hP) (hh.toPower hc he hp hP) heq
  rw [← toOrig_power hc he hp hP hg,← toOrig_power hc he hp hP hh,hs]

def sourceYProj (π : K) (P : BiPoly) (g : Src I → K) : Laurent (Core I P.natDegree) :=
  yProj π (toPower P g)

lemma OC.sourceYProj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hg : OC (srcDeg d c) g) :
    OC (laurentDeg (coreDeg d P.natDegree)) (sourceYProj π P g) :=
  (hg.toPower hc he hp hP).yProj hπ

theorem sourceY_surj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {q : Laurent (Core I P.natDegree)} (hq : OC (laurentDeg (coreDeg d P.natDegree)) q) :
    ∃ g, OC (srcDeg d c) g ∧ sourceYProj π P g = q := by
  obtain ⟨f,hf,heq⟩ := yProj_surj hπ hq
  exact ⟨_,hf.toOrig he hp hP,by rw [sourceYProj,toPower_orig hc he hp hP hf,heq]⟩

theorem sourceY_exact (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hg : OC (srcDeg d c) g) :
    (∃ h, OC (srcDeg d c) h ∧ sourceY π P h = g) ↔ sourceYProj π P g = 0 := by
  rw [sourceYProj,← yProj_exact hπ (hg.toPower hc he hp hP)]
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact ⟨_,hh.toPower hc he hp hP,(toPower_sourceY hc he hp hP hπ hh).symm⟩
  rintro ⟨f,hf,hfg⟩
  exact ⟨_,hf.toOrig he hp hP,by
    rw [sourceY_toOrig hc he hp hP π hf,hfg,toOrig_power hc he hp hP hg]⟩

end FullMoment.Affine
end
