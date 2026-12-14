import Mathlib
import Conjectures.Erdos.P52.Part031
import Conjectures.Erdos.P52.Part032
import Conjectures.Erdos.P52.Part033
import Conjectures.Erdos.P52.Part035

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace ChartIndex
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights GroupGrading ChartExpansion ChartSections SectionLines JetBall
open Finsupp (weight)

variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {r q d c a n z : ℕ}
  {x : Ex ι}

def pos : Slot ι → ℕ := Sum.elim (fun _ => 0) (fun j => j.2.val)
def width (p : ℕ) (i : Slot ι) := p ^ pos i
def scale (p : ℕ) (i : Slot ι) := p ^ (Dim ι - pos i)

def small (ι : Type) [DecidableEq ι] [Fintype ι] (p r : ℕ) : Finset (Ex ι) :=
  ball (width p) (scale p) (p^Dim ι) r

def large (ι : Type) [DecidableEq ι] [Fintype ι] (p d : ℕ) : Finset (Ex ι) :=
  (small ι p d).filter (fun x => weight (deg p) x ≤ ((d*p^Dim ι:ℕ):ℤ))

def stepCount (ι : Type) [Fintype ι] := Dim ι + 1
def slots (ι : Type) [DecidableEq ι] [Fintype ι] := Fintype.card (Slot ι)

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma position (i : Slot ι) : pos i ≤ Dim ι := by
  rcases i with j|⟨I,l⟩
  · exact Nat.zero_le _
  exact (Nat.le_of_lt_succ l.isLt).trans (card_le_univ I)

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma scales (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] :
    Scales (width p : Slot ι → ℕ) (scale p) (p^Dim ι) := by
  refine ⟨pow_pos (Fact.out : p.Prime).pos _,?_⟩
  intro i
  rw [width,scale,← pow_add,Nat.add_sub_of_le (position i)]

omit [Fact p.Prime] [DecidableEq ι] [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma ord_cast (p : ℕ) (x : Ex ι) : weight (ord p) x = ((weight (width p) x:ℕ):ℤ) := by
  rw [← stat_nat]
  have he : (ord p : Slot ι → ℤ) = fun i => (width p i:ℤ) := by
    funext i
    cases i <;> simp [width,pos,ord,GroupGrading.measure]
  rw [he]

omit [DecidableEq ι] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma limits (p : ℕ) (i : Slot ι) :
    ord p i ≤ deg p i ∧ deg p i ≤ (stepCount ι:ℤ)*ord p i := by
  rcases i with j|⟨I,l⟩
  · simp [ord,deg,GroupGrading.measure,stepCount]
  simp only [ord,deg,GroupGrading.measure,Sum.elim_inr,mul_zero,add_zero,one_mul,mul_one]
  constructor
  · exact le_mul_of_one_le_left (by positivity) (by simp)
  exact mul_le_mul_of_nonneg_right (by
    have hl : I.card ≤ Dim ι := card_le_univ _
    unfold stepCount; omega) (by positivity)

omit [DecidableEq ι] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma measured (p : ℕ) (x : Ex ι) :
    weight (ord p) x ≤ weight (deg p) x ∧
    weight (deg p) x ≤ (stepCount ι:ℤ) * weight (ord p) x := by
  rw [← stat_mul]
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  exact ⟨sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (limits p i).1 (by positivity)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (limits p i).2 (by positivity))⟩

set_option maxHeartbeats 4000000 in
lemma mem_small :
    x ∈ small ι p r ↔ weight (ord p) x ≤ ((r*p^Dim ι:ℕ):ℤ) := by
  rw [small,member (scales ι p),ord_cast,Nat.cast_le]

set_option maxHeartbeats 4000000 in
lemma mem_large :
    x ∈ large ι p d ↔ weight (deg p) x ≤ ((d*p^Dim ι:ℕ):ℤ) := by
  rw [large,mem_filter,mem_small,and_iff_right_of_imp]
  exact fun h => (measured p x).1.trans h

set_option maxHeartbeats 4000000 in
lemma included (h : stepCount ι*r ≤ d) : small ι p r ⊆ large ι p d := by
  intro x hx
  apply mem_large.mpr
  refine (measured p x).2.trans ?_
  have hh := mul_le_mul_of_nonneg_left (mem_small.mp hx) (Nat.cast_nonneg (α:=ℤ) (stepCount ι))
  refine hh.trans ?_
  exact_mod_cast show stepCount ι * (r*p^Dim ι) ≤ d*p^Dim ι from
    (mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ h)

set_option maxHeartbeats 4000000 in
lemma small_pos (ι : Type) [Fintype ι] [DecidableEq ι] (p r : ℕ) [Fact p.Prime] :
    0 < (small ι p r).card := JetBall.positive (scales ι p) _

set_option maxHeartbeats 4000000 in
lemma large_le (ι : Type) [Fintype ι] [DecidableEq ι] (p d : ℕ) [Fact p.Prime] :
    (large ι p d).card ≤ ((d+1)*p^Dim ι)^slots ι :=
  (card_filter_le _ _).trans (JetBall.bounded (scales ι p) _)

def aspect (ι : Type) [DecidableEq ι] [Fintype ι] (a c : ℕ) := (c*a+1)^slots ι

set_option maxHeartbeats 4000000 in
lemma compare (hn : 0 < n) (hq : q = a*n) :
    (large ι p (c*q)).card ≤ aspect ι a c * (small ι p (slots ι*n)).card := by
  refine (card_filter_le _ _).trans ?_
  exact ratio (scales ι p) hn le_rfl (show c*q ≤ c*a*n by rw [hq,mul_assoc])

def penalty (ι : Type) [DecidableEq ι] [Fintype ι] (a : ℕ) :=
  a + (slots ι+a+1)^slots ι

set_option maxHeartbeats 4000000 in
lemma slots_pos (ι : Type) [Fintype ι] [DecidableEq ι] : 0 < slots ι :=
  Fintype.card_pos_iff.mpr ⟨Sum.inr ⟨(∅ : Finset ι),0⟩⟩

set_option maxHeartbeats 4000000 in
lemma gap (h : z ≤ r) :
    Margin p (r*p^Dim ι) z (small ι p (r-z)) := by
  intro x hx
  refine (add_le_add (mem_small.mp hx) le_rfl).trans_eq ?_
  rw [← Nat.cast_add,← add_mul,Nat.sub_add_cancel h]

set_option maxHeartbeats 4000000 in
lemma bound_aperture (hs : penalty ι a ≤ z) (hq : q = a*n) :
    q ≤ z*(slots ι*n) := by
  rw [hq]
  exact Nat.mul_le_mul ((Nat.le_add_right a _).trans hs) (Nat.le_mul_of_pos_left _ (slots_pos ι))

set_option maxHeartbeats 4000000 in
lemma removable (hs : penalty ι a ≤ z) (hq : q = a*n) (hn : 0 < n) (hz : z ∣ q) :
    ((small ι p (slots ι*n)).card - (small ι p (slots ι*n-q/z)).card)*z ≤
      penalty ι a * (small ι p (slots ι*n)).card := by
  have hx := JetBall.loss (scales ι p) (.inr ⟨(∅ : Finset ι),0⟩) hn le_rfl
    (le_refl (slots ι*n)) hq.le hz (bound_aperture hs hq)
  exact hx.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

set_option maxHeartbeats 4000000 in
theorem smooth (K : Type) [Field K] [CharP K p]
    (hn : 0 < n) (hq : q = a*n) (hp : c*q^2 < p)
    (h : stepCount ι * (slots ι*n) ≤ c*q) :
    SmoothSections.Smooth q c (penalty ι a) (family p K (included (p:=p) h)) := by
  refine SectionLines.smooth K (included (p:=p) h) (r:=slots ι*n*p^Dim ι)
    (fun x => mem_small.mpr) (fun _ hv => mem_large.mp hv) hp ?_
  intro z hz hC hd
  have hr : q/z ≤ slots ι*n := by
    refine (Nat.div_le_div_right (bound_aperture hC hq)).trans ?_
    rw [Nat.mul_div_cancel_left _ hz]
  exact ⟨small ι p (slots ι*n-q/z),
    (JetBall.increasing (scales ι p) (Nat.sub_le _ _)).trans (included (p:=p) h),
    removable hC hq hn hd, gap hr⟩

end
end ChartIndex
end

section
namespace BlockPolynomials
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {J α β K : Type} [Fintype J] [Fintype α] [Fintype β] [Field K]

def merge (x : J → α →₀ ℕ) : (J × α) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => x i.1 i.2)
def part (x : (J × α) →₀ ℕ) (j : J) : α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => x (j,a))
def localWeight (j : J) (w : α → ℤ) := fun i : J × α => if i.1 = j then w i.2 else 0
def totalWeight (J : Type) (w : α → ℤ) := fun i : J × α => w i.2
def place (K : Type) [Field K] (j : J) :=
  (rename (R:=K) (Prod.mk j : α → J × α))
def combine (f : J → MvPolynomial α K) := ∏ j, place K j (f j)

set_option maxHeartbeats 4000000 in
lemma merge_part (x : (J × α) →₀ ℕ) : merge (part x) = x := by ext i; rfl
set_option maxHeartbeats 4000000 in
lemma part_merge (x : J → α →₀ ℕ) : part (merge x) = x := by funext i; ext a; rfl

set_option maxHeartbeats 4000000 in
lemma weight_formula (x : α →₀ ℕ) (w : α → ℤ) :
    weight w x = ∑ i, x i • w i := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]

set_option maxHeartbeats 4000000 in
lemma one_weight (x : (J × α) →₀ ℕ) (j : J) (w : α → ℤ) :
    weight (localWeight j w) x = weight w (part x j) := by
  simp only [localWeight,weight_formula,
    Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp; rfl
  intro i _ hi
  simp [hi]

set_option maxHeartbeats 4000000 in
lemma all_weights (x : (J × α) →₀ ℕ) (w : α → ℤ) :
    weight (totalWeight J w) x = ∑ j, weight w (part x j) := by
  simp only [totalWeight,weight_formula,
    Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 4000000 in
lemma merge_injective : Function.Injective (merge (J:=J) (α:=α)) :=
  Function.LeftInverse.injective part_merge

set_option maxHeartbeats 4000000 in
lemma sum_index (x : J → α →₀ ℕ) :
    ∑ j, Finsupp.mapDomain (Prod.mk j) (x j) = merge x := by
  ext ⟨i,a⟩
  rw [Finsupp.finsetSum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective i) (x i) a
  intro j _ hj
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u,he⟩
  exact hj (congrArg Prod.fst he)

omit [Fintype α] [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma prod_atom (s : Finset J) (x : J → α →₀ ℕ) (c : J → K) :
    ∏ i ∈ s, monomial (x i) (c i) = monomial (∑ i ∈ s, x i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,sum_insert hi,prod_insert hi,monomial_mul_monomial]

set_option maxHeartbeats 4000000 in
lemma collected (x : J → α →₀ ℕ) (c : J → K) :
    combine (fun j => monomial (x j) (c j)) = monomial (merge x) (∏ i, c i) := by
  simp only [combine,place,rename_monomial]
  rw [prod_atom,sum_index]

set_option maxHeartbeats 4000000 in
lemma assembled (f : J → MvPolynomial α K) :
    combine f = ∑ x ∈ Fintype.piFinset (fun j => (f j).support),
      monomial (merge x) (∏ j, (f j).coeff (x j)) := by
  have he (j : J) : place K j (f j) =
      ∑ x ∈ (f j).support, place K j (monomial x ((f j).coeff x)) := by
    rw [← map_sum,support_sum_monomial_coeff]
  unfold combine
  simp_rw [he]
  rw [Finset.prod_univ_sum]
  exact sum_congr rfl fun x _ => collected x (fun j => (f j).coeff (x j))

set_option maxHeartbeats 4000000 in
lemma combine_coeff (f : J → MvPolynomial α K) (y : J → α →₀ ℕ) :
    (combine f).coeff (merge y) = ∏ j, (f j).coeff (y j) := by
  rw [assembled,coeff_sum,sum_eq_single y]
  · rw [coeff_monomial,ite_eq_left rfl]
  · intro x _ hxy
    rw [coeff_monomial,ite_eq_right (fun h => hxy (merge_injective h))]
  intro hy
  rw [Fintype.mem_piFinset] at hy
  push Not at hy
  obtain ⟨j,hj⟩ := hy
  rw [prod_eq_zero (mem_univ j) (notMem_support_iff.mp hj),map_zero]; rfl

variable {V : Finset (α →₀ ℕ)}

def index (v : J → ↥V) := merge fun j => (v j).val

set_option maxHeartbeats 4000000 in
lemma index_injective : Function.Injective (index (J:=J) (V:=V)) := by
  intro x y h
  have hh := merge_injective h
  exact funext fun i => Subtype.ext (congrFun hh i)

def Shaped (V : Finset (α →₀ ℕ)) (f : MvPolynomial (J × α) K) :=
  ∀ x ∈ f.support, ∀ j, part x j ∈ V

set_option maxHeartbeats 4000000 in
lemma series {f : MvPolynomial (J × α) K} (h : Shaped V f) :
    f = ∑ v : J → ↥V, monomial (index v) (f.coeff (index v)) := by
  ext x
  rw [coeff_sum]
  by_cases hx : x ∈ f.support
  · let v : J → ↥V := fun i => ⟨part x i,h x hx i⟩
    have hv : index v = x := merge_part _
    rw [sum_eq_single_of_mem v (mem_univ _),coeff_monomial,ite_eq_left hv,hv]
    intro y _ hy
    exact (coeff_monomial ..).trans (ite_eq_right fun ht => hy (index_injective (ht.trans hv.symm)))
  rw [notMem_support_iff.mp hx]
  symm
  apply sum_eq_zero
  intro v _
  rw [coeff_monomial]
  split
  · rename_i he
    rw [he,notMem_support_iff.mp hx]
  rfl

end
end BlockPolynomials
end

section
namespace BlockMaps
noncomputable section
open Classical Finset MvPolynomial SignedWeights BlockPolynomials
open Finsupp (weight)

variable {J α β γ K : Type} [Fintype J] [Fintype α] [Fintype β] [Fintype γ] [Field K]
  {V : Finset (α →₀ ℕ)}

abbrev Hom (α β K : Type) [Field K] := MvPolynomial α K →ₐ[K] MvPolynomial β K

def change (u : J → Hom α β K) :=
  aeval (R:=K) (fun i : J × α => place K i.1 (u i.1 (X i.2)))

omit [Fintype J] [Fintype α] [Fintype β] in
set_option maxHeartbeats 4000000 in
lemma single (u : J → Hom α β K) (j : J) (f : MvPolynomial α K) :
    change u (place K j f) = place K j (u j f) := by
  have he : (change u).comp (place K j) = (place K j).comp (u j) := by
    ext i
    simp [change,place]
  exact DFunLike.congr_fun he f

omit [Fintype J] [Fintype α] [Fintype β] [Fintype γ] in
set_option maxHeartbeats 4000000 in
lemma composite (u : J → Hom β γ K) (v : J → Hom α β K) :
    (change u).comp (change v) = change (fun j => (u j).comp (v j)) := by
  ext ⟨i,a⟩
  simp only [AlgHom.comp_apply]
  have hx {X₁ X₂ : Type} (w : J → Hom X₁ X₂ K) (a : X₁) :
      change w (X (i,a)) = place K i (w i (X a)) := aeval_X _ _
  rw [hx,hx,single,AlgHom.comp_apply]

omit [Fintype α] [Fintype β] in
set_option maxHeartbeats 4000000 in
lemma block (u : J → Hom α β K) (f : J → MvPolynomial α K) :
    change u (combine f) = combine fun j => u j (f j) := by
  simp only [combine,map_prod,single]

omit [Fintype β] in
set_option maxHeartbeats 4000000 in
lemma image (u : J → Hom α β K) (x : J → α →₀ ℕ) (c : K) :
    change u (monomial (merge x) c) =
      C c * combine (fun j => u j (monomial (x j) 1)) := by
  have he : combine (fun j => monomial (x j) (1:K)) = monomial (merge x) 1 := by
    rw [collected x (fun _ => (1:K)),prod_const_one]
  rw [← block,he,← show change u (C c) = C c from (change u).commutes c,← map_mul,C_mul_monomial,mul_one]

set_option maxHeartbeats 4000000 in
lemma coefficients (u : J → Hom α β K) {f : MvPolynomial (J × α) K} (h : Shaped V f)
    (y : J → β →₀ ℕ) :
    (change u f).coeff (merge y) =
      ∑ v : J → ↥V, f.coeff (index v) * ∏ j, (u j (monomial (v j).val 1)).coeff (y j) := by
  conv_lhs => rw [series h,map_sum,coeff_sum]
  apply sum_congr rfl
  intro v _
  rw [index,image,coeff_C_mul,combine_coeff]

omit [Fintype J] [Fintype α] in
set_option maxHeartbeats 4000000 in
lemma place_aeval (j : J) (f : MvPolynomial α K) :
    place K j f = aeval (fun i => X (j,i)) f := by
  congr 1
  ext i
  simp [place]

omit [Fintype J] [Fintype α] [Fintype β] in
set_option maxHeartbeats 4000000 in
lemma transfer (u : J → Hom α β K) {w : J × α → ℤ} {v : J × β → ℤ} {d : ℤ}
    {f : MvPolynomial (J × α) K} (h : Bound w d f)
    (hu : ∀ j i, Bound (fun a => v (j,a)) (w (j,i)) (u j (X i))) :
    Bound v d (change u f) := by
  apply h.substitute
  rintro ⟨j,i⟩
  rw [place_aeval]
  exact (hu j i).substitute (fun x => Bound.var v (j,x))

omit [Fintype J] [Fintype α] [Fintype β] in
set_option maxHeartbeats 4000000 in
lemma transfer_local (u : J → Hom α β K) (j : J) {w : α → ℤ} {v : β → ℤ} {d : ℤ}
    {f : MvPolynomial (J × α) K} (h : Bound (localWeight j w) d f)
    (hu : ∀ i, Bound v (w i) (u j (X i))) :
    Bound (localWeight j v) d (change u f) := by
  apply transfer u h
  intro k i
  by_cases e : k = j
  · subst k
    simpa only [localWeight,ite_true] using hu i
  simp only [localWeight,ite_eq_right e]
  exact Bound.by_var _ (fun _ => le_rfl)

set_option maxHeartbeats 4000000 in
lemma combined_bound (w : α → ℤ) {d : ℤ} (f : J → MvPolynomial α K)
    (h : ∀ j, Bound w d (f j)) (j : J) :
    Bound (localWeight j w) d (combine f) := by
  have hv (y : J → α →₀ ℕ) (hy : merge y ∈ (combine f).support) :
      weight (localWeight j w) (merge y) ≤ d := by
    rw [one_weight,part_merge]
    rw [mem_support_iff,combine_coeff] at hy
    exact h j _ (mem_support_iff.mpr (fun he => hy (prod_eq_zero (mem_univ j) he)))
  intro x hx
  simpa only [merge_part] using hv (part x) (by rw [merge_part]; exact hx)

end
end BlockMaps
end

section
namespace BlockTests
noncomputable section
open Classical Finset MvPolynomial SignedWeights BlockPolynomials BlockMaps
open Finsupp (weight)

variable {J α β K : Type} [Fintype J] [Fintype α] [Fintype β] [Field K]
  {V : Finset (α →₀ ℕ)} {w : β → ℤ} {N : ℤ}

def test (v : J → ↥V → K) : MvPolynomial (J × α) K →ₗ[K] K where
  toFun f := ∑ x : J → ↥V, f.coeff (index x) * ∏ j, v j (x j)
  map_add' f g := by simp [add_mul,sum_add_distrib]
  map_smul' c f := by simp [smul_eq_mul,mul_sum,mul_assoc]

def atomAt (K : Type) [Field K] (b : J → ↥V) := monomial (index b) (1:K)

set_option maxHeartbeats 4000000 in
lemma on_atom (v : J → ↥V → K) (b : J → ↥V) :
    test v (atomAt K b) = ∏ j, v j (b j) := by
  change ∑ x : J → ↥V, (monomial (index b) (1:K)).coeff (index x) * _ = _
  rw [sum_eq_single_of_mem b (mem_univ _),coeff_monomial,ite_eq_left rfl,one_mul]
  intro y _ hy
  rw [coeff_monomial,ite_eq_right (fun h => hy (index_injective h.symm)),zero_mul]

set_option maxHeartbeats 4000000 in
lemma on_C (v : J → ↥V → K) (f : MvPolynomial (J × α) K) (c : K) :
    test v (C c * f) = c * test v f := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

def Localized (w : β → ℤ) (r : ℤ) (u : Hom α β K) (v : ↥V → K) :=
  ∃ (B : Finset (β →₀ ℕ)) (c : ↥B → K),
    (∀ y : ↥B, weight w y.val ≤ r) ∧ ∀ x : ↥V,
      v x = ∑ y : ↥B, c y * (u (monomial x.val 1)).coeff y.val

def ZeroThrough (w : β → ℤ) (N : ℤ) (f : MvPolynomial (J × β) K) :=
  Bound (fun i => -totalWeight J w i) (-N-1) f

set_option maxHeartbeats 4000000 in
lemma vanish {f : MvPolynomial (J × β) K} (h : ZeroThrough w N f)
    (x : J → β →₀ ℕ) (hx : ∑ j, weight w (x j) ≤ N) : f.coeff (merge x) = 0 := by
  by_contra hn
  have hh := h _ (mem_support_iff.mpr hn)
  have he : weight (fun i => -totalWeight J w i) (merge x) = -∑ j, weight w (x j) := by
    simpa [all_weights,part_merge] using stat_mul (totalWeight J w) (merge x) (-1)
  rw [he] at hh
  omega

set_option maxHeartbeats 4000000 in
theorem kill {u : J → Hom α β K} {r : J → ℤ} {v : J → ↥V → K}
    {f : MvPolynomial (J × α) K} (h : ∀ j, Localized w (r j) (u j) (v j))
    (hr : ∑ j, r j ≤ N) (hf : Shaped V f) (hz : ZeroThrough w N (change u f)) :
    test v f = 0 := by
  choose B c hB hv using h
  let T := ∀ j, ↥(B j)
  let a := fun j (x : ↥V) (y : ↥(B j)) => (u j (monomial x.val 1)).coeff y.val
  have he (x : J → ↥V) : ∏ j, v j (x j) =
      ∑ y : T, (∏ j, c j (y j)) * (∏ j, a j (x j) (y j)) := by
    simp_rw [hv]
    rw [Fintype.prod_sum]
    exact sum_congr rfl (fun y _ => prod_mul_distrib)
  change ∑ x : J → ↥V, f.coeff (index x) * ∏ j, v j (x j) = 0
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  have ht := vanish hz (fun j => (y j).val)
    ((sum_le_sum (fun j _ => hB j (y j))).trans hr)
  rw [BlockMaps.coefficients u hf] at ht
  refine Eq.trans ?_ (show (∏ j, c j (y j)) * _ = 0 from
    (congrArg ((∏ j, c j (y j)) * ·) ht).trans (mul_zero _))
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

end
end BlockTests
end

section
namespace WeightedFactors
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {α R : Type} [CommRing R] {w v : α → ℤ} {d : ℤ} {f g : MvPolynomial α R}

def opposite (w : α → ℤ) := fun i => -1 * w i

set_option maxHeartbeats 4000000 in
lemma op_weight (x : α →₀ ℕ) : weight (opposite w) x = -weight w x := by
  exact (stat_mul w x (-1)).trans (neg_one_mul _)

set_option maxHeartbeats 4000000 in
lemma separate (hf : f ≠ 0) (w : α → ℤ) :
    ∃ a : ℤ, ∃ x ∈ f.support, weight w x = a ∧ Bound w a f ∧
    ∃ P : MvPolynomial α R, P ≠ 0 ∧ Bound w a P ∧
      Bound (opposite w) (-a) P ∧ Bound w (a-1) (f-P) := by
  obtain ⟨x,hx,h⟩ := Finset.exists_max_image f.support (weight w) (support_nonempty.mpr hf)
  let s := f.support.filter (fun y => weight w y = weight w x)
  let P := ∑ y ∈ s, monomial y (f.coeff y)
  refine ⟨_,x,hx,rfl,h,P,?_,?_,?_,?_⟩
  · have hc : P.coeff x = f.coeff x := by
      rw [show P = ∑ y ∈ s, monomial y (f.coeff y) from rfl,coeff_sum,sum_eq_single_of_mem x
        (show x ∈ s from mem_filter.mpr ⟨hx,rfl⟩),coeff_monomial,ite_eq_left rfl]
      exact fun y _ hy => by rw [coeff_monomial,ite_eq_right hy]
    intro h0
    apply mem_support_iff.mp hx
    rw [← hc,h0]
    simp
  · refine Bound.sum fun y hy => (atom _ _ _).mono ?_
    exact (mem_filter.mp hy).2.le
  · refine Bound.sum fun y hy => (atom _ _ _).mono ?_
    rw [op_weight,(mem_filter.mp hy).2]
  have he : P + ∑ y ∈ f.support with ¬weight w y = weight w x, monomial y (f.coeff y) = f :=
    (sum_filter_add_sum_filter_not ..).trans (support_sum_monomial_coeff f)
  rw [sub_eq_iff_eq_add'.mpr he.symm]
  refine Bound.sum fun y hy => (atom _ _ _).mono ?_
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  have := h y hy
  omega

variable [IsDomain R]
set_option maxHeartbeats 4000000 in
lemma factor (hw : ∀ i, 0 ≤ w i) (hf : f ≠ 0) (h : Bound w d (f*g)) : Bound w d g := by
  by_cases hg : g = 0
  · rw [hg]
    exact Bound.zero _ _
  obtain ⟨a,x,hx,he,hf',P,hP,hp,hp',hr⟩ := separate hf w
  obtain ⟨b,_,_,_,hg',Q,hQ,_,hq',hs⟩ := separate hg w
  have ha : 0 ≤ a := by
    rw [← he,Finsupp.weight_apply,Finsupp.sum]
    exact sum_nonneg fun i _ => nsmul_nonneg (hw i) _
  apply hg'.mono
  by_contra! hh
  have hb : Bound w (a+b-1) (P*Q) := by
    rw [show P*Q = f*g - (f-P)*g - P*(g-Q) by ring]
    exact ((h.mono (by omega)).sub ((hr.mul hg').mono (by omega))).sub
      ((hp.mul hs).mono (by omega))
  obtain ⟨y,hy⟩ := support_nonempty.mpr (mul_ne_zero hP hQ)
  have h1 := hb _ hy
  have h2 := (hp'.mul hq') _ hy
  rw [op_weight] at h2
  omega
end
end WeightedFactors
end

section
namespace NestedBounds
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {α β R ι : Type} [CommRing R]

abbrev Nest (β α R : Type) [CommRing R] := MvPolynomial β (MvPolynomial α R)
def Budget (w : β → ℤ) (v : α → ℤ) (d : ℤ) (P : Nest β α R) :=
  ∀ i : β →₀ ℕ, Bound v (d - weight w i) (P.coeff i)

variable {w : β → ℤ} {v : α → ℤ} {d e : ℤ} {P Q : Nest β α R} {a : MvPolynomial α R}

set_option maxHeartbeats 4000000 in
lemma Budget.mono (h : Budget w v d P) (he : d ≤ e) : Budget w v e P :=
  fun i => (h i).mono (by omega)

set_option maxHeartbeats 4000000 in
lemma Budget.zero (w : β → ℤ) (v : α → ℤ) (d : ℤ) :
    Budget w v d (0 : Nest β α R) := by
  intro i
  simpa only [AddMonoidAlgebra.coeff_zero,Finsupp.coe_zero,Pi.zero_apply] using
    (Bound.zero (R := R) v (d - weight w i))

set_option maxHeartbeats 4000000 in
lemma Budget.coefficient (w : β → ℤ) (h : Bound v d a) : Budget w v d (C a) := by
  intro i
  rw [coeff_C]
  split
  · rename_i hi
    simpa [← hi] using h
  exact Bound.zero _ _

set_option maxHeartbeats 4000000 in
lemma Budget.variable (w : β → ℤ) (v : α → ℤ) (i : β) :
    Budget w v (w i) (X i : Nest β α R) := by
  intro j
  rw [coeff_X]
  split
  · rename_i h
    rw [← h,Finsupp.weight_single,one_smul,sub_self]
    exact Bound.one _
  exact Bound.zero _ _

set_option maxHeartbeats 4000000 in
lemma Budget.one (w : β → ℤ) (v : α → ℤ) : Budget w v 0 (1 : Nest β α R) := by
  simpa using Budget.coefficient w (Bound.one (R := R) v)

set_option maxHeartbeats 4000000 in
lemma Budget.add (h : Budget w v d P) (k : Budget w v d Q) : Budget w v d (P+Q) := by
  intro i
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (h i).add (k i)

set_option maxHeartbeats 4000000 in
lemma Budget.sub (h : Budget w v d P) (k : Budget w v d Q) : Budget w v d (P-Q) := by
  intro i
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact (h i).sub (k i)

set_option maxHeartbeats 4000000 in
lemma Budget.mul (h : Budget w v d P) (k : Budget w v e Q) : Budget w v (d+e) (P*Q) := by
  intro i
  rw [coeff_mul]
  apply Bound.sum
  rintro ⟨x,y⟩ hx
  have he : x+y = i := HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← he,map_add]
  exact ((h x).mul (k y)).mono (by omega)

set_option maxHeartbeats 4000000 in
lemma Budget.pow (h : Budget w v d P) (n : ℕ) : Budget w v (n*d) (P^n) := by
  induction n with
  | zero => simpa using (Budget.one (R := R) w v)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

set_option maxHeartbeats 4000000 in
lemma Budget.sum {s : Finset ι} {f : ι → Nest β α R} (h : ∀ i ∈ s, Budget w v d (f i)) :
    Budget w v d (∑ i ∈ s, f i) := by
  intro i
  rw [coeff_sum]
  exact Bound.sum fun j hj => h j hj i

set_option maxHeartbeats 4000000 in
lemma Budget.prod {s : Finset ι} {f : ι → Nest β α R} {b : ι → ℤ}
    (h : ∀ i ∈ s, Budget w v (b i) (f i)) :
    Budget w v (∑ i ∈ s,b i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact Budget.one _ _
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

set_option maxHeartbeats 4000000 in
lemma const_weight (r : ℤ) (x : β →₀ ℕ) :
    weight (fun _ => r) x = r * x.degree := by
  rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.degree_apply,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [nsmul_eq_mul,mul_comm]

set_option maxHeartbeats 4000000 in
lemma Budget.coeff (h : Budget (fun _ => 0) v d P) (i : β →₀ ℕ) : Bound v d (P.coeff i) := by
  simpa only [const_weight,zero_mul,sub_zero] using h i
end
end NestedBounds
end

section
namespace PivotChart
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittGrading PivotEnergy

variable {ι H Q R A B K : Type} {p n s b : ℕ}

structure Chart (ι H Q : Type) where
  row : H ↪ ι
  pivot : Option Q ↪ H
  col : H → Q → Option ι
  outside : ∀ i j k, col i j = some k → k ∉ Set.range row
  diag : ι → ℕ
  unit : ∀ j k, (col (pivot j) k).elim 0 diag = if j = some k then 1 else 0

variable (c : Chart ι H Q)
def key := c.row (c.pivot none)
def label (j : Q) := c.row (c.pivot (some j))
def entry [Zero R] (v : ι → R) (i : H) (j : Q) := (c.col i j).elim 0 v

def edit (v : ι → R) (w : H → R) := Function.extend c.row w v
def aux (v : ι → R) (j : Q) := v (label c j)
def residual [Zero R] [One R] (v : ι → R) (i : H) :=
  if i = c.pivot none then 1 else if i ∈ Set.range c.pivot then 0 else v (c.row i)

variable [Fintype Q] [CommRing A] [CommRing B]

def linear (v : ι → A) (u : Q → A) (i : H) := ∑ j, entry c v i j * u j

def fill (v : ι → A) (u : Q → A) (g : A) (y : H → A) :=
  edit c v (fun i => linear c v u i + g*y i)

def simplify (v : ι → A) := fill c v (aux c v) (v (key c)) (residual c v)

def free [Fintype H] := univ.image c.row \ univ.image (c.row ∘ c.pivot)

omit [Fintype Q] in
set_option maxHeartbeats 4000000 in
lemma inside (v : ι → R) (w : H → R) (i : H) : edit c v w (c.row i) = w i :=
  c.row.injective.extend_apply _ _ _

omit [Fintype Q] in
set_option maxHeartbeats 4000000 in
lemma untouched (v : ι → R) (w : H → R) {k : ι} (hk : k ∉ Set.range c.row) :
    edit c v w k = v k := Function.extend_apply' _ _ _ hk

omit [Fintype Q] in
set_option maxHeartbeats 4000000 in
lemma stable [Zero R] (v : ι → R) (w : H → R) (i : H) (j : Q) :
    entry c (edit c v w) i j = entry c v i j := by
  unfold entry
  cases he : c.col i j with
  | none => rfl
  | some k => exact untouched c _ _ (c.outside i j k he)

omit [Fintype Q] in
set_option maxHeartbeats 4000000 in
lemma map_entry (φ : A →+* B) (v : ι → A) (i : H) (j : Q) :
    φ (entry c v i j) = entry c (φ ∘ v) i j := by
  unfold entry
  cases c.col i j <;> simp

set_option maxHeartbeats 4000000 in
lemma map_linear (φ : A →+* B) (v : ι → A) (u : Q → A) (i : H) :
    φ (linear c v u i) = linear c (φ ∘ v) (φ ∘ u) i := by
  simp only [linear,map_sum,map_mul,map_entry,Function.comp_apply]

set_option maxHeartbeats 4000000 in
lemma map_fill (φ : A →+* B) (v : ι → A) (u : Q → A) (g : A) (y : H → A) :
    φ ∘ fill c v u g y = fill c (φ ∘ v) (φ ∘ u) (φ g) (φ ∘ y) := by
  funext k
  by_cases h : k ∈ Set.range c.row
  · obtain ⟨i,rfl⟩ := h
    simp only [Function.comp_apply,fill,inside,map_add,map_mul,map_linear]
  simp only [Function.comp_apply,fill,untouched c _ _ h]

set_option maxHeartbeats 4000000 in
lemma map_simplify (φ : A →+* B) (v : ι → A) :
    φ ∘ simplify c v = simplify c (φ ∘ v) := by
  have he : φ ∘ residual c v = residual c (φ ∘ v) := by
    funext i
    unfold residual
    simp [apply_ite φ]
  rw [simplify,map_fill,he]
  rfl

variable [Fintype H]

set_option maxHeartbeats 4000000 in
lemma free_card :
    (free c).card = Fintype.card H - (Fintype.card Q + 1) := by
  have hsub : univ.image (c.row ∘ c.pivot) ⊆ univ.image c.row := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,mem_univ (c.pivot i),rfl⟩
  rw [free,card_sdiff_of_subset hsub,card_image_of_injective _ c.row.injective,
    card_image_of_injective _ (c.row.injective.comp c.pivot.injective),
    card_univ,card_univ,Fintype.card_option]

set_option maxHeartbeats 4000000 in
lemma free_off {k : ι} (hk : k ∉ Set.range c.row) : score (key c) (free c) k = 0 := by
  have h0 : k ∉ free c := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact hk ⟨i,hi⟩
  have h1 : k ≠ key c := fun he => hk ⟨_,he.symm⟩
  simp [score,h0,h1]

set_option maxHeartbeats 4000000 in
lemma key_score : score (key c) (free c) (key c) = -1 := by
  have h : key c ∉ free c := fun hh => (mem_sdiff.mp hh).2
    (mem_image.mpr ⟨none,mem_univ _,rfl⟩)
  simp [score,h]

set_option maxHeartbeats 4000000 in
lemma label_score (j : Q) : score (key c) (free c) (label c j) = 0 := by
  have h : label c j ∉ free c := fun hh => (mem_sdiff.mp hh).2
    (mem_image.mpr ⟨some j,mem_univ _,rfl⟩)
  have he : label c j ≠ key c := fun h => by
    have hh := c.pivot.injective (c.row.injective h)
    contradiction
  simp [score,h,he]

variable [Field K] [Fact p.Prime] [CharP K p] [Infinite K]
def transform (p s : ℕ) (K : Type) [Field K] [Fact p.Prime] : Transform ι p s K :=
  simplify c (WittGrading.vars p (s+1) K)

omit [Fintype H] in
set_option maxHeartbeats 4000000 in
lemma bound (u : ι → ℤ) (a r t : ℤ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hV : ∀ k ∉ Set.range c.row, u k ≤ a)
    (hS : ∀ j, u (label c j) ≤ a)
    (hY : ∀ i, u (c.row i) ≤ r)
    (hG : u (key c) + r ≤ a+a) (l : ι) :
    Gr (place u t p) (a+a) t (transform c p s K l) := by
  let v : ι → WP p (s+1) (SlotCounts.Slot ι s) K := WittGrading.vars p (s+1) K
  have hb (i : ι) : Gr (place u t p) (u i) t (v i) := Gr.indet i
  have hL (i : H) (j : Q) : Gr (place u t p) a t (entry c v i j) := by
    unfold entry
    cases he : c.col i j with
    | none => exact Gr.zero p (s+1) _ a t
    | some k => exact (hb k).mono (hV _ (c.outside i j k he))
  have hR (i : H) : Gr (place u t p) r t (residual c v i) := by
    unfold residual
    split
    · exact (Gr.one p (s+1) _ _).mono hr
    split
    · exact Gr.zero p (s+1) _ _ _
    exact (hb _).mono (hY i)
  unfold transform simplify fill
  by_cases h : l ∈ Set.range c.row
  · obtain ⟨i,rfl⟩ := h
    rw [inside]
    refine Gr.add ?_ (((hb (key c)).mul (hR i) ht).mono hG) ht
    apply Gr.sum _ ht
    intro j _
    exact (hL i j).mul ((hb _).mono (hS j)) ht
  rw [untouched _ _ _ h]
  exact (hb l).mono ((hV l h).trans (by omega))

set_option maxHeartbeats 4000000 in
lemma feasible (hk : 8*b+16 + (Fintype.card Q + 1) ≤ Fintype.card H) :
    Feasible p b (key c) (free c) (transform c p s K) := by
  refine ⟨by rw [free_card]; omega,?_,?_,?_⟩
  · exact bound c (fun _ => 1) 1 1 0 (by decide) (by decide) (by decide) (by simp)
      (by simp) (by simp) (by decide)
  · exact bound c (fun _ => 0) 0 0 1 (by decide) (by decide) (by decide) (by simp)
      (by simp) (by simp) (by decide)
  refine bound c (score (key c) (free c)) 0 1 0 (by decide) (by decide) (by decide)
    (fun _ h => (free_off c h).le) (fun i => (label_score c i).le) ?_
    (by rw [key_score]; decide)
  intro i
  unfold score
  split <;> split <;> decide
end
end PivotChart
end

section
namespace VariableOrder
noncomputable section
open Classical Finset MvPolynomial SignedWeights

variable {α K E : Type} [Field K] [Field E] {i : α}
variable (u : MvPolynomial α K →+* E)

def move (i : α) : MvPolynomial α K →+* Polynomial E :=
  eval₂Hom ((Polynomial.C.comp u).comp C) fun j =>
    Polynomial.C (u (X j)) * if j = i then Polynomial.X else 1

set_option maxHeartbeats 4000000 in
lemma move_X (i j : α) :
    move u i (X j) = Polynomial.C (u (X j)) * if j = i then Polynomial.X else 1 := by
  simp [move]

set_option maxHeartbeats 4000000 in
lemma move_C (i : α) (x : K) : move u i (C x) = Polynomial.C (u (C x)) := by
  simp [move]

set_option maxHeartbeats 4000000 in
lemma monomial_move (i : α) (x : α →₀ ℕ) (a : K) :
    move u i (monomial x a) = Polynomial.C (u (monomial x a)) * Polynomial.X ^ x i := by
  rw [monomial_eq]
  simp only [map_mul,move_C,Finsupp.prod,map_prod,map_pow,move_X,mul_pow,prod_mul_distrib]
  have he : (∏ j ∈ x.support, (if j = i then (Polynomial.X : Polynomial E) else 1) ^ x j)
      = Polynomial.X ^ x i := by
    rw [prod_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    intro h
    simp [Finsupp.notMem_support_iff.mp h]
  rw [he,mul_assoc]

def part (i : α) (n : ℕ) (f : MvPolynomial α K) :=
  ∑ x ∈ f.support with x i = n, monomial x (f.coeff x)

set_option maxHeartbeats 4000000 in
lemma part_coeff (i : α) (f : MvPolynomial α K) {x : α →₀ ℕ} (hx : x ∈ f.support) :
    (part i (x i) f).coeff x = f.coeff x := by
  rw [part,coeff_sum,sum_eq_single x]
  · simp
  · intro y _ h
    simp [coeff_monomial,h]
  · simp [hx]

set_option maxHeartbeats 4000000 in
lemma test_coeff (i : α) (f : MvPolynomial α K) (n : ℕ) :
    (move u i f).coeff n = u (part i n f) := by
  conv_lhs => rw [← support_sum_monomial_coeff f,map_sum]
  rw [Polynomial.finsetSum_coeff,part,map_sum,sum_filter]
  apply sum_congr rfl
  intro x _
  rw [monomial_move,Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n = x i
  · simp [hn]
  simp [hn,Ne.symm hn]

set_option maxHeartbeats 4000000 in
theorem test {b : ℕ} {f : MvPolynomial α K} (hu : Function.Injective u)
    (h : Polynomial.X^b ∣ move u i f) : (X i)^b ∣ f := by
  rw [power_dvd_iff]
  intro x hx
  by_contra! hn
  have hh := Polynomial.X_pow_dvd_iff.mp h _ hn
  rw [test_coeff] at hh
  have he := part_coeff i f hx
  rw [hu (hh.trans (map_zero _).symm)] at he
  exact mem_support_iff.mp hx (he.symm.trans (by simp))

set_option maxHeartbeats 4000000 in
theorem under {β : Type} {f : MvPolynomial β K} {g : β → MvPolynomial α K} (i : α) :
    move u i (aeval g f) =
      eval₂Hom (Polynomial.C.comp (u.comp C)) (fun j => move u i (g j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C,algebraMap_eq,move_C,eval₂Hom_C]; rfl
  | add f h hf hh => rw [map_add,map_add,hf,hh,map_add]
  | mul_X f j hf => rw [map_mul,map_mul,hf,aeval_X,map_mul,eval₂Hom_X']
end
end VariableOrder
end

section
namespace PivotSolve
noncomputable section

open Classical Finset MvPolynomial PivotChart WittTools
variable {ι H Q A B E K : Type} [CommRing A] [CommRing B]
variable (c : Chart ι H Q) {p s : ℕ}

def minor (v : ι → A) : Matrix Q Q A :=
  Matrix.of fun j k => entry c v (c.pivot (some j)) k

def aug (v : ι → A) : Matrix (Option Q) (Option Q) A :=
  Matrix.of fun j k => k.elim (v (c.row (c.pivot j))) (entry c v (c.pivot j))

def specialize (A : Type) [CommRing A] (i : ι) :=
  if i = key c then (1:A) else if i ∈ Set.range c.row then 0 else c.diag i

set_option maxHeartbeats 4000000 in
lemma minor_map (v : ι → A) (φ : A →+* B) :
    (minor c v).map φ = minor c (φ ∘ v) := by
  ext j k
  exact map_entry c _ _ _ _

set_option maxHeartbeats 4000000 in
lemma aug_map (v : ι → A) (φ : A →+* B) :
    (aug c v).map φ = aug c (φ ∘ v) := by
  ext j k
  cases k with
  | none => rfl
  | some k => exact map_entry c _ _ _ _

set_option maxHeartbeats 4000000 in
lemma entry_special (A : Type) [CommRing A] (j : Option Q) (k : Q) :
    entry c (specialize c A) (c.pivot j) k = if j = some k then 1 else 0 := by
  have he := c.unit j k
  unfold entry
  cases h : c.col (c.pivot j) k with
  | none =>
    rw [h] at he
    have hn : j ≠ some k := by intro e; simp [e] at he
    simp [hn]
  | some i =>
    rw [h] at he
    have hi : i ≠ key c := fun e => c.outside _ _ _ h ⟨_,e.symm⟩
    change c.diag i = _ at he
    simp [specialize,hi,he,c.outside _ _ _ h,apply_ite Nat.cast]

set_option maxHeartbeats 4000000 in
lemma aug_special (A : Type) [CommRing A] : aug c (specialize c A) = 1 := by
  ext j k
  rw [Matrix.one_apply]
  cases k with
  | none =>
    change specialize c A (c.row (c.pivot j)) = _
    cases j with
    | none => simp [specialize,key]
    | some j =>
      have he : c.row (c.pivot (some j)) ≠ key c := by
        intro h
        have := c.pivot.injective (c.row.injective h)
        contradiction
      simp [specialize,he]
  | some k => exact entry_special c A j k

set_option maxHeartbeats 4000000 in
lemma minor_special (A : Type) [CommRing A] : minor c (specialize c A) = 1 := by
  ext j k
  rw [Matrix.one_apply]
  simpa [minor] using entry_special c A (some j) k

variable [Fintype Q]
set_option maxHeartbeats 4000000 in
lemma solve_minor {v : ι → A} (hd : IsUnit (minor c v).det) :
    ∃ z : Q → A, ∀ j, linear c v z (c.pivot (some j)) = v (label c j) := by
  let M := minor c v
  let y := fun j => v (label c j)
  let z := (M⁻¹).mulVec y
  have he : M.mulVec z = y := by
    unfold z
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hd,Matrix.one_mulVec]
  exact ⟨z,congrFun he⟩

set_option maxHeartbeats 4000000 in
lemma aug_separate [Nontrivial A] {v : ι → A} {z : Q → A} (ha : IsUnit (aug c v).det)
    (hz : ∀ j, linear c v z (c.pivot (some j)) = v (label c j)) :
    v (key c) - linear c v z (c.pivot none) ≠ 0 := by
  intro he
  let w : Option Q → A := fun j => j.elim 1 (fun k => -z k)
  have hw : (aug c v).mulVec w = 0 := by
    funext j
    rw [Matrix.mulVec,dotProduct,Fintype.sum_option]
    change v (c.row (c.pivot j))*1 +
      ∑ k, entry c v (c.pivot j) k * (-z k) = 0
    simp only [mul_one,mul_neg,sum_neg_distrib,← sub_eq_add_neg]
    cases j with
    | none => exact he
    | some j => exact sub_eq_zero.mpr (hz j).symm
  have hw0 : w = 0 := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr ha)
    rw [hw,Matrix.mulVec_zero]
  exact one_ne_zero (congrFun hw0 none)

variable [Fact p.Prime] [Field E] [CharP E p]
set_option maxHeartbeats 4000000 in
lemma solve {v : ι → W p (s+1) E}
    (h₁ : (minor c (base p s E ∘ v)).det ≠ 0)
    (h₂ : (aug c (base p s E ∘ v)).det ≠ 0) :
    ∃ z : Q → W p (s+1) E,
      (∀ j, linear c v z (c.pivot (some j)) = v (label c j)) ∧
      IsUnit (v (key c) - linear c v z (c.pivot none)) := by
  have hd : IsUnit (minor c v).det := by
    apply unit_of_base
    rw [← base_apply,RingHom.map_det,RingHom.mapMatrix_apply,minor_map]
    exact isUnit_iff_ne_zero.mpr h₁
  obtain ⟨z,hz⟩ := solve_minor c hd
  refine ⟨z,hz,?_⟩
  apply unit_of_base
  rw [← base_apply,map_sub,map_linear,isUnit_iff_ne_zero]
  apply aug_separate c (z := base p s E ∘ z) (isUnit_iff_ne_zero.mpr h₂)
  intro j
  rw [← map_linear,hz]
  rfl

set_option maxHeartbeats 4000000 in
lemma repack (v : ι → A) (u : Q → A) (g : A) (y : H → A)
    (hy : y (c.pivot none) = 1) (h0 : ∀ j, y (c.pivot (some j)) = 0) :
    ∃ w, w (key c) = g ∧ simplify c w = fill c v u g y := by
  let t (k : Option Q) : A := k.elim g u
  let r := Function.extend c.pivot t y
  let w := edit c v r
  have hp (j : Option Q) : w (c.row (c.pivot j)) = t j := by
    rw [show w = edit c v r from rfl,inside]
    exact c.pivot.injective.extend_apply _ _ _
  have hk : w (key c) = g := hp none
  have hu : aux c w = u := funext fun j => hp (some j)
  have he : residual c w = y := by
    funext i
    unfold PivotChart.residual
    by_cases hi : i ∈ Set.range c.pivot
    · obtain ⟨j,rfl⟩ := hi
      cases j with
      | none => simp [hy]
      | some j =>
        have hn : c.pivot (some j) ≠ c.pivot none :=
          fun h => Option.some_ne_none _ (c.pivot.injective h)
        simp [hn,h0]
    have hn : i ≠ c.pivot none := fun h => hi ⟨_,h.symm⟩
    rw [ite_eq_right hn,ite_eq_right hi,show w = edit c v r from rfl,inside]
    exact Function.extend_apply' t y i hi
  refine ⟨w,hk,?_⟩
  rw [simplify,hu,hk,he]
  funext k
  by_cases h : k ∈ Set.range c.row
  · obtain ⟨i,rfl⟩ := h
    simp only [fill,inside,linear,w,stable]
  rw [fill,fill,untouched _ _ _ h,untouched _ _ _ h]
  exact untouched _ _ _ h

set_option maxHeartbeats 4000000 in
lemma restore (v : ι → A) (u : Q → A) (g : A) (z : Q → A)
    (hz : ∀ j, linear c v z (c.pivot (some j)) = v (label c j))
    (hd : IsUnit (v (key c) - linear c v z (c.pivot none))) :
    ∃ w, g ∣ w (key c) ∧ simplify c w = fill c v u g (v ∘ c.row) := by
  let d := v (key c) - linear c v z (c.pivot none)
  obtain ⟨a,ha⟩ := (isUnit_iff_dvd_one.mp hd)
  have ha' : d*a = 1 := ha.symm
  let r (i : H) := (v (c.row i) - linear c v z i) * a
  let t (j : Q) := u j + g * z j
  have hn (j : Q) : r (c.pivot (some j)) = 0 := by
    unfold r
    rw [hz]
    simp [label]
  obtain ⟨w,hw,he⟩ := repack c v t (g*d) r ha' hn
  refine ⟨w,⟨d,hw⟩,he.trans ?_⟩
  have hl (i : H) : linear c v t i = linear c v u i + g * linear c v z i := by
    unfold linear t
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  unfold fill
  apply congrArg (edit c v)
  funext i
  dsimp [r]
  rw [hl]
  linear_combination g * (v (c.row i) - linear c v z i) * ha'

omit [Fact p.Prime] [CharP E p] in
set_option maxHeartbeats 4000000 in
lemma generic [Field K] (x : ι → A) (u : A →+* E) (hu : Function.Injective u)
    (t : A →+* K) (ht : t ∘ x = specialize c K) :
    (minor c (u ∘ x)).det ≠ 0 ∧ (aug c (u ∘ x)).det ≠ 0 := by
  have h (M : Matrix Q Q A) : u M.det = 0 → t M.det = 0 :=
    fun e => by rw [hu (e.trans (map_zero _).symm),map_zero]
  have h₁ : u (minor c x).det ≠ 0 := by
    intro he
    have hh := h _ he
    rw [RingHom.map_det,RingHom.mapMatrix_apply,minor_map,ht,minor_special,
      Matrix.det_one] at hh
    exact one_ne_zero hh
  have h₂ : u (aug c x).det ≠ 0 := by
    intro he
    have hh : t (aug c x).det = 0 := by rw [hu (he.trans (map_zero _).symm),map_zero]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,aug_map,ht,aug_special,
      Matrix.det_one] at hh
    exact one_ne_zero hh
  rw [RingHom.map_det,RingHom.mapMatrix_apply,minor_map] at h₁
  rw [RingHom.map_det,RingHom.mapMatrix_apply,aug_map] at h₂
  exact ⟨h₁,h₂⟩
end
end PivotSolve
end

section
namespace UniversalResidues
noncomputable section
open Classical Finset MvPolynomial
open WittTools WittGrading PivotChart PivotSolve PivotEnergy SlotCounts

variable {ι H Q A B K E α : Type} {p n s b : ℕ} [Field K] [CommRing A] [CommRing B]

abbrev Params (ι Q : Type) := ι ⊕ Option Q
abbrev RingOf (ι Q : Type) (s : ℕ) (K : Type) [Field K] :=
  Scalar (Params ι Q) s K

def col (p s : ℕ) (K : Type) [Field K] (i : ι) :
    WP p (s+1) (Slot (Params ι Q) s) K := WittGrading.vars p (s+1) K (.inl i)

def extra (p s : ℕ) (K : Type) [Field K] (j : Option Q) :
    WP p (s+1) (Slot (Params ι Q) s) K := WittGrading.vars p (s+1) K (.inr j)

def mark : Slot (Params ι Q) s := (.inr none,0)
def ind (i : ι) : Slot (Params ι Q) s := (.inl i,0)
def symbol (Q : Type) (s : ℕ) (K : Type) [Field K] (i : ι) : RingOf ι Q s K := X (ind i)

variable (c : Chart ι H Q) [Fintype Q] [Fact p.Prime]
def whole (p s : ℕ) (K : Type) [Field K] [Fact p.Prime] :
    ι → WP p (s+1) (Slot (Params ι Q) s) K :=
  fill c (col p s K) (extra p s K ∘ some) (extra p s K none) (col p s K ∘ c.row)

omit [Fintype Q] in
set_option maxHeartbeats 4000000 in
lemma changing (g : ι → WP p n α K) (u : Poly α K →+* A) (f : Poly (ι × Fin n) K) :
    u (subst g f) =
      eval₂Hom (u.comp C) (fun j : ι × Fin n => (change p n u (g j.1)).coeff j.2) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [subst,aeval_C,algebraMap_eq,eval₂Hom_C]; rfl
  | add f h hf hh => rw [map_add,map_add,hf,hh,map_add]
  | mul_X f j hf =>
    rcases j with ⟨i,j⟩
    rw [map_mul,subst_X,map_mul,hf,map_mul,eval₂Hom_X']
    rfl

variable [Field E]

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma independent (u : RingOf ι Q s K →+* E) (hu : Function.Injective u) :
    (minor c (u ∘ symbol Q s K)).det ≠ 0 ∧ (aug c (u ∘ symbol Q s K)).det ≠ 0 := by
  let e : Slot (Params ι Q) s → K := fun i => i.1.elim (specialize c K) (fun _ => 0)
  apply generic c (symbol Q s K) u hu (eval e)
  funext i
  exact eval_X _

variable [CharP E p]

def transported (p : ℕ) [Fact p.Prime] (u : RingOf ι Q s K →+* E) (i : ι) :=
  change p (s+1) u (col p s K i)

omit [Fintype Q] [CharP E p] in
set_option maxHeartbeats 4000000 in
lemma move_col (u : RingOf ι Q s K →+* E) (i : ι) :
    change p (s+1) (VariableOrder.move u mark) (col p s K i) =
      change p (s+1) Polynomial.C (transported p u i) := by
  apply TruncatedWittVector.ext
  intro j
  unfold col transported
  simp [col,change_apply,WittGrading.coeff_vars,VariableOrder.move_X,mark]

omit [Fintype Q] [CharP E p] in
set_option maxHeartbeats 4000000 in
lemma move_extra (u : RingOf ι Q s K →+* E) :
    Polynomial.X ∣ (change p (s+1) (VariableOrder.move u mark) (extra p s K none)).coeff 0 := by
  rw [change_apply,extra,WittGrading.coeff_vars,VariableOrder.move_X]
  simp [mark]

set_option maxHeartbeats 4000000 in
lemma lifted (u : RingOf ι Q s K →+* E) (hu : Function.Injective u) :
    ∃ w : ι → W p (s+1) (Polynomial E), Polynomial.X ∣ (w (key c)).coeff 0 ∧
      simplify c w =
        change p (s+1) (VariableOrder.move u mark) ∘ whole c p s K := by
  let v := transported p u
  have hv : base p s E ∘ v = u ∘ symbol Q s K := rfl
  have he := independent c u hu
  rw [← hv] at he
  obtain ⟨z,hz,hd⟩ := solve c he.1 he.2
  let T := change p (s+1) (Polynomial.C : E →+* Polynomial E)
  let F := change p (s+1) (VariableOrder.move u mark)
  let h := F (extra p s K none)
  have hV : F ∘ col p s K = T ∘ v := funext (move_col u)
  have hz' (j) : linear c (T ∘ v) (T ∘ z) (c.pivot (some j)) = (T ∘ v) (label c j) := by
    rw [← map_linear,hz]
    rfl
  have hd' := hd.map T
  rw [map_sub,map_linear] at hd'
  obtain ⟨w,hw,hw'⟩ := restore c (T ∘ v)
    (F ∘ (extra p s K ∘ some)) h (T ∘ z) hz' hd'
  refine ⟨w,?_,?_⟩
  · exact (move_extra u).trans (map_dvd (base p s (Polynomial E)) hw)
  change simplify c w = F ∘ whole c p s K
  rw [whole,map_fill,hV,← Function.comp_assoc F (col p s K) c.row,hV]
  exact hw'

set_option maxHeartbeats 4000000 in
lemma send (φ : K →+* A) (w : ι → W p (s+1) A)
    {f : Scalar ι s K}
    (h : X (key c,(0 : Fin (s+1))) ^ b ∣ subst (transform c p s K) f) :
    (w (key c)).coeff 0 ^ b ∣
      eval₂Hom φ (fun j : Slot ι s => (simplify c w j.1).coeff j.2) f := by
  let L : Scalar ι s K →+* A := eval₂Hom φ (fun j => (w j.1).coeff j.2)
  have hw : change p (s+1) L ∘ WittGrading.vars p (s+1) K = w := by
    funext i
    apply TruncatedWittVector.ext
    intro j
    rw [Function.comp_apply,change_apply,WittGrading.coeff_vars]
    exact eval₂Hom_X' _ _ _
  have hφ : L.comp C = φ := RingHom.ext fun t => eval₂Hom_C .. 
  have hx : L (X (key c,(0:Fin (s+1)))) = (w (key c)).coeff 0 := eval₂Hom_X' _ _ _
  have he := map_dvd L h
  rw [map_pow,hx,changing,hφ] at he
  have ht : change p (s+1) L ∘ transform c p s K = simplify c w := by
    rw [transform,map_simplify,hw]
  have hh : (w (key c)).coeff 0 ^ b ∣
    eval₂Hom φ (fun j : Slot ι s => ((change p (s+1) L ∘ transform c p s K) j.1).coeff j.2)
      f := he
  rwa [ht] at hh

set_option maxHeartbeats 4000000 in
lemma all_residues [CharP K p] {f : Scalar ι s K}
    (h : X (key c,(0 : Fin (s+1))) ^ b ∣ subst (transform c p s K) f) :
    X mark ^ b ∣ subst (whole c p s K) f := by
  let R := RingOf ι Q s K
  let E := FractionRing R
  let u := algebraMap R E
  have hu := IsFractionRing.injective R E
  apply VariableOrder.test u hu
  let _ : CharP E p := IsFractionRing.charP R p
  obtain ⟨w,hw,he⟩ := lifted (p := p) c u hu
  let L := VariableOrder.move u mark
  have hs := send c (L.comp C) w h
  rw [he] at hs
  rw [changing]
  exact (pow_dvd_pow_of_dvd hw b).trans hs

def Uniform (p b : ℕ) [Fact p.Prime] (f : Scalar ι s K) : Prop :=
  ∀ (α : Type) (v : ι → WP p (s+1) α K) (u : Q → WP p (s+1) α K)
    (g : WP p (s+1) α K) (y : H → WP p (s+1) α K),
      g.coeff 0 ^ b ∣ subst (fill c v u g y) f

set_option maxHeartbeats 4000000 in
lemma specialize_full {f : Scalar ι s K} (h : X mark ^ b ∣ subst (whole c p s K) f) :
    Uniform c p b f := by
  intro α v u g y
  let w : Params ι Q → WP p (s+1) α K := Sum.elim (edit c v y) (fun j => j.elim g u)
  let L := change p (s+1) (subst w).toRingHom
  have hw (i) : L (col p s K i) = edit c v y i := change_vars w (.inl i)
  have hu (j) : L (extra p s K (some j)) = u j := change_vars w (.inr (some j))
  have hg : L (extra p s K none) = g := change_vars w (.inr none)
  have hV : L ∘ col p s K = edit c v y := funext hw
  have hU : L ∘ (extra p s K ∘ some) = u := funext hu
  have ht : L ∘ whole c p s K = fill c v u g y := by
    rw [whole,map_fill,hV,hU,hg,← Function.comp_assoc L (col p s K) c.row,
      hV,edit,Function.extend_comp c.row.injective]
    funext k
    by_cases h : k ∈ Set.range c.row
    · obtain ⟨i,rfl⟩ := h
      change fill c (edit c v y) u g y (c.row i) = _
      simp only [fill,inside,linear,stable]
    change fill c (edit c v y) u g y k = _
    rw [fill,fill,untouched _ _ _ h,untouched _ _ _ h,untouched _ _ _ h]
  have hh := map_dvd (subst w) h
  rw [map_pow,mark,subst_X,subst_subst] at hh
  change g.coeff 0 ^ b ∣ subst (L ∘ whole c p s K) f at hh
  rwa [ht] at hh

set_option maxHeartbeats 4000000 in
theorem uniform_auxiliary {J : Type} [Fintype J] [Fintype ι] [Nonempty ι]
    {Rows Slopes : J → Type} [∀ j, Fintype (Rows j)] [∀ j, Fintype (Slopes j)]
    (charts : ∀ j, Chart ι (Rows j) (Slopes j))
    (hk : ∀ j, 8*b+16+(Fintype.card (Slopes j)+1) ≤ Fintype.card (Rows j)) :
    ∃ s T : ℕ, 0 < s ∧ s+1 ≤ T ∧ ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [Field K] [CharP K p] [Infinite K],
      ∃ f : Scalar ι s K, f ≠ 0 ∧ SignedWeights.Bound (deg p)
        ((3 * Fintype.card ι * (T*p^s):ℕ):ℤ) f ∧
          ∀ j, Uniform (charts j) p (b*(T*p^s)) f := by
  obtain ⟨s,T,hs,hT,h⟩ := MonomialGrid.data ι (Fintype.card J)
  refine ⟨s,T,hs,hT,?_⟩
  intro p hp K _ _ _
  obtain ⟨U,V,L,hv⟩ := h p hp.out.pos
  obtain ⟨f,hf,hd,hg⟩ := find_one (fun j => transform (charts j) p s K)
    (fun j => key (charts j)) (fun j => free (charts j))
    (fun j => feasible (charts j) (hk j)) hv
  exact ⟨f,hf,hd,fun j => specialize_full _ (all_residues _ (hg j))⟩
end
end UniversalResidues
end

section
namespace ResidueJets
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open PivotChart UniversalResidues

variable {ι H Q K A B α : Type} [Field K] [CommRing A] [CommRing B]
variable {p s b n : ℕ} [Fact p.Prime] {f : Scalar ι s K}
variable {c : Chart ι H Q} [Fintype Q]

set_option maxHeartbeats 4000000 in
lemma specialize (h : Uniform c p b f) (φ : K →+* A)
    (v : Points ι p s A) (u : Points Q p s A) (g : W p (s+1) A) (y : Points H p s A) :
    g.coeff 0 ^ b ∣ run φ (fill c v u g y) f := by
  let w : Points (Params ι Q) p s A := Sum.elim (edit c v y) (fun j => j.elim g u)
  let L := change p (s+1) (run φ w)
  have hw (i) : L (col p s K i) = edit c v y i := change_run φ w (.inl i)
  have hu (j) : L (extra p s K (some j)) = u j := change_run φ w (.inr (some j))
  have hg : L (extra p s K none) = g := change_run φ w (.inr none)
  have hV : L ∘ col p s K = edit c v y := funext hw
  have hU : L ∘ (extra p s K ∘ some) = u := funext hu
  have ht : L ∘ whole c p s K = fill c v u g y := by
    rw [whole,map_fill,hV,hU,hg,← Function.comp_assoc L (col p s K) c.row,
      hV,edit,Function.extend_comp c.row.injective]
    funext k
    by_cases h : k ∈ Set.range c.row
    · obtain ⟨i,rfl⟩ := h
      change fill c (edit c v y) u g y (c.row i) = _
      simp only [fill,inside,linear,stable]
    change fill c (edit c v y) u g y k = _
    rw [fill,fill,untouched _ _ _ h,untouched _ _ _ h,untouched _ _ _ h]
  have hz : (extra p s K (ι := ι) (Q := Q) none).coeff 0 ^ b ∣
      run C (whole c p s K) f :=
    h _ _ _ _ _
  have hh := map_dvd (run φ w) hz
  have hc : (run φ w).comp C = φ := RingHom.ext (run_C φ w)
  rw [map_pow,run_nat,hc] at hh
  change (L (extra p s K none)).coeff 0 ^ b ∣ run φ (L ∘ whole c p s K) f at hh
  rwa [ht,hg] at hh

set_option maxHeartbeats 4000000 in
lemma fill_offset (v : ι → A) (u : Q → A) (g : A) (y : H → A) (z : ι → A)
    (t : A) :
    (fun i => g*t*z i + fill c v u g y i) =
      fill c (fun i => g*t*z i + v i) u g
        (fun i => y i + t*(z (c.row i) - linear c z u i)) := by
  funext k
  by_cases h : k ∈ Set.range c.row
  · obtain ⟨i,rfl⟩ := h
    have he : linear c (fun a => g*t*z a + v a) u i =
        g*t*linear c z u i + linear c v u i := by
      rw [linear,linear,linear,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by unfold entry; cases c.col i j <;> simp; ring
    rw [fill,fill,inside,inside,he]
    ring
  rw [fill,fill,untouched _ _ _ h,untouched _ _ _ h]

variable {w : α → ℕ}
def dilate (w : α → ℕ) (t : A) : MvPolynomial α A →+* MvPolynomial α A :=
  (aeval (fun i => C (t ^ w i) * X i)).toRingHom

set_option maxHeartbeats 4000000 in
lemma dilate_X (w : α → ℕ) (t : A) (i : α) :
    dilate w t (X i) = C (t ^ w i) * X i := aeval_X _ _

set_option maxHeartbeats 4000000 in
lemma dilate_monomial (w : α → ℕ) (t : A) (x : α →₀ ℕ) (a : A) :
    dilate w t (monomial x a) = C (t ^ weight w x) * monomial x a := by
  rw [monomial_eq]
  change aeval (fun i => C (t ^ w i) * X i) _ = _
  simp only [map_mul,aeval_C,algebraMap_eq,Finsupp.prod,map_prod,map_pow,aeval_X,
    mul_pow,prod_mul_distrib]
  have he : ∏ i ∈ x.support, ((C t : MvPolynomial α A) ^ w i) ^ x i =
      C t ^ weight w x := by
    simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,Finsupp.weight_apply,Finsupp.sum,
      smul_eq_mul,mul_comm]
  rw [he]
  ring

set_option maxHeartbeats 4000000 in
lemma dilate_coeff (t : A) (f : MvPolynomial α A) (x : α →₀ ℕ) :
    (dilate w t f).coeff x = t ^ weight w x * f.coeff x := by
  conv_lhs => rw [← support_sum_monomial_coeff f,map_sum]
  rw [coeff_sum,sum_eq_single x]
  · rw [dilate_monomial,coeff_C_mul,coeff_monomial,ite_eq_left rfl]
  · intro i _ hi
    rw [dilate_monomial,coeff_C_mul,coeff_monomial,ite_eq_right hi,mul_zero]
  · exact fun h => by simp [notMem_support_iff.mp h]

omit [Fintype Q] in
set_option maxHeartbeats 4000000 in
lemma dilate_C (t : A) (a : A) : dilate w t (C a) = C a := by simp [dilate]

omit [Fintype Q] in
set_option maxHeartbeats 4000000 in
lemma dilate_series [CharP A p] (φ : K →+* A) (v : Points ι p s A)
    (f : Scalar ι s K) (t : A) :
    dilate (SlotCounts.wt p) t (series φ v f) =
      run (C.comp φ) (fun i => digit p (s+1) 0 (C t) * indets p s A i +
        change p (s+1) C (v i)) f := by
  let L := dilate (SlotCounts.wt p (ι := ι) (s := s)) t
  have hC : L.comp C = C := RingHom.ext (dilate_C t)
  have hX (i : ι) : change p (s+1) L (indets p s A i) =
      digit p (s+1) 0 (C t) * indets p s A i := by
    apply TruncatedWittVector.ext
    intro j
    rw [scale,← map_pow]
    exact dilate_X (SlotCounts.wt p) t (i,j)
  change L _ = _
  rw [series,run_nat]
  simp only [map_add,hX,change_comp,← RingHom.comp_assoc,hC]

set_option maxHeartbeats 4000000 in
lemma retained [CharP A p] (h : Uniform c p b f) (φ : K →+* A)
    (v : Points ι p s A) (u : Points Q p s A) (g : W p (s+1) A) (y : Points H p s A) :
    C (g.coeff 0 ^ b) ∣ dilate (SlotCounts.wt p) (g.coeff 0 ^ (s+1))
      (series φ (fill c v u g y) f) := by
  let L := change p (s+1) (C : A →+* MvPolynomial (Slot ι s) A)
  obtain ⟨t,ht⟩ := divisor (L g)
  rw [change_apply,← map_pow] at ht
  rw [dilate_series,ht]
  have he := fill_offset (c := c) (L ∘ v) (L ∘ u) (L g) (L ∘ y) (indets p s A) t
  rw [← map_fill] at he
  rw [show (fun i => L g*t*indets p s A i + change p (s+1) C (fill c v u g y i)) = _
    from he]
  rw [map_pow]
  exact specialize h (C.comp φ) _ _ (L g) _

set_option maxHeartbeats 4000000 in
lemma paid [CharP A p] (h : Uniform c p b f) (φ : K →+* A)
    (v : Points ι p s A) (u : Points Q p s A) (g : W p (s+1) A) (y : Points H p s A)
    (x : Expn ι s) :
    g.coeff 0 ^ b ∣ g.coeff 0 ^ ((s+1)*weight (SlotCounts.wt p) x) *
      run φ (fill c v u g y) (jet p x f) := by
  obtain ⟨P,hP⟩ := retained h φ v u g y
  refine ⟨P.coeff x,?_⟩
  rw [pow_mul,run_jet,← dilate_coeff,hP,coeff_C_mul]

variable [CharP K p]
set_option maxHeartbeats 4000000 in
lemma uniform_jet (h : Uniform c p b f) (x : Expn ι s)
    (hx : (s+1)*weight (SlotCounts.wt p) x + n ≤ b) : Uniform c p n (jet p x f) := by
  apply specialize_full
  let V := (col p s K : ι → WP p (s+1) (Slot (Params ι Q) s) K)
  let U := (extra p s K : Option Q → WP p (s+1) (Slot (Params ι Q) s) K)
  have hg := paid h C V (U ∘ some) (U none) (V ∘ c.row) x
  let X₀ := (X mark : RingOf ι Q s K)
  have hn : X₀ ≠ 0 := X_ne_zero _
  have hh := (pow_dvd_pow X₀ hx).trans hg
  rw [pow_add] at hh
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp hh

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma uniform_pow (h : Uniform c p b f) (m : ℕ) : Uniform c p (b*m) (f^m) := by
  intro α v u g y
  rw [map_pow,pow_mul]
  exact pow_dvd_pow_of_dvd (h α v u g y) _

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma uniform_mono (h : Uniform c p b f) (hn : n ≤ b) : Uniform c p n f :=
  fun α v u g y => (pow_dvd_pow _ hn).trans (h α v u g y)

omit [Fintype Q] in
set_option maxHeartbeats 4000000 in
lemma jet_energy [Infinite K] {d : ℤ} (hf : Bound (en p) d f) (x : Expn ι s) :
    Bound (en p) (d - weight (en p) x) (jet p x f) := by
  let w : Slot ι s → ℤ := en p
  have h : Bound (Sum.elim w w) d (together p f) := by
    refine substitute hf (g := fun i => branch p s K Sum.inl i + branch p s K Sum.inr i) ?_
    intro i
    apply Gr.add _ _ zero_le_one
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inl (i,j))
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inr (i,j))
  rw [jet,← together_series]
  exact PairedVariables.pair_bound h x

omit [Fintype Q] [Fact p.Prime] [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma energy_of_degree {d : ℤ} (hf : Bound (deg p) d f) : Bound (en p) (s*d) f := by
  refine (hf.scale (Nat.cast_nonneg s)).reweight ?_
  intro i
  simp only [en,deg,place,zero_mul,add_zero,one_mul,zero_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.2.isLt)
    (by positivity)
end
end ResidueJets
end
