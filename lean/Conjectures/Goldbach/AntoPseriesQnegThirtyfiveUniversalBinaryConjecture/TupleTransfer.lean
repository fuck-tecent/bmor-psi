import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Repetitions
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.RayIndex
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.GoodSupport

/-! Sort only the bins. All assignments of the two classes to the ordered
positions survive if their product class is principal. This permits the
use of rectangular product sums, including their diagonals. -/
open Finset Filter Topology CMGold MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35
open Grid UniqueFactorizationMonoid

inductive Channel | F | P | N | J | B
  deriving DecidableEq

def Channel.read (k : Channel) (d : Signed.Data) : ℝ :=
  match k with
  | .F => d.F
  | .P => d.P
  | .N => d.N
  | .J => d.J
  | .B => d.P + d.N

@[simp] theorem Channel.read_zero (k : Channel) : k.read Weights.zero = 0 := by
  cases k <;> simp [Channel.read,Weights.zero]

theorem Channel.nonneg (k : Channel) (d : Signed.Data) : 0 ≤ k.read d := by
  cases k
  exacts [d.hF,d.hP,d.hN,d.hJ,add_nonneg d.hP d.hN]

theorem Channel.le_size (k : Channel) (d : Signed.Data) : k.read d ≤ dataSize d := by
  simp only [dataSize,abs_of_nonneg d.hF,abs_of_nonneg d.hP,abs_of_nonneg d.hN,
    abs_of_nonneg d.hV,abs_of_nonneg d.hJ]
  cases k <;> simp only [Channel.read] <;>
    linarith only [d.hF,d.hP,d.hN,d.hV,d.hJ,abs_nonneg d.W]

namespace Tuple

def words : Finset (List ℕ) :=
  (((List.finite_length_le (Fin 14) 21).toFinset).image (List.map Fin.val)).filter
    fun p => p ≠ [] ∧ p.Pairwise (· ≤ ·)

theorem mem_words {p : List ℕ} :
    p ∈ words ↔ p ≠ [] ∧ p.length ≤ 21 ∧ (∀ i ∈ p, i < 14) ∧ p.Pairwise (· ≤ ·) := by
  simp only [words,mem_filter,mem_image,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨l,hl,rfl⟩,hn,hp⟩
    refine ⟨hn,by simpa using hl,?_,hp⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.isLt
  rintro ⟨hn,hl,h,hp⟩
  refine ⟨⟨p.pmap (fun i hi => (⟨i,hi⟩ : Fin 14)) h,by simpa using hl,?_⟩,hn,hp⟩
  rw [List.map_pmap]
  change List.pmap (fun i (_ : i < 14) => id i) p h = p
  rw [List.pmap_eq_map,List.map_id]

def options (i : ℕ) : Finset ℕ := {digit i false,digit i true}
def labels (p : List ℕ) := rows options p
def allowed (p : List ℕ) := (labels p).filter fun a => (a.map digitClass).prod = 1
def numOdd (a : List ℕ) := (a.filter oddDigit).length

theorem mem_options {i j : ℕ} : j ∈ options i ↔ 0 < j ∧ forget j = i := by
  rw [options,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl) <;> exact ⟨Nat.succ_pos _,forget_digit ..⟩
  rintro ⟨hj,rfl⟩
  have h := (digit_expansion hj).symm
  cases he : oddDigit j <;> rw [he] at h
  · exact Or.inl h
  exact Or.inr h

theorem mem_labels {p a : List ℕ} :
    a ∈ labels p ↔ (∀ j ∈ a, 0 < j) ∧ a.map forget = p := by
  unfold labels
  induction p generalizing a with
  | nil => cases a <;> simp [rows]
  | cons i p ih =>
    cases a with
    | nil => simp
    | cons j a =>
      rw [mem_rows_cons,mem_options,ih,List.forall_mem_cons,List.map_cons,List.cons.injEq]
      tauto

theorem class_prod (a : List ℕ) :
    (a.map digitClass).prod = if numOdd a % 2 = 0 then 1 else cl ram := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [List.map_cons,List.prod_cons,ih,digitClass]
    cases he : oddDigit i
    · have hn : numOdd (i::a) = numOdd a := by simp [numOdd,he]
      rw [hn,ite_eq_right (by decide : ¬false = true),one_mul]
    have hn : numOdd (i::a) = numOdd a + 1 := by simp [numOdd,he]
    rw [hn]
    by_cases h : numOdd a % 2 = 0
    · simp [h,show (numOdd a+1) % 2 ≠ 0 by omega]
    simp [h,show (numOdd a+1) % 2 = 0 by omega,ram_square_class]

theorem mem_allowed {p a : List ℕ} : a ∈ allowed p ↔ a ∈ labels p ∧ numOdd a % 2 = 0 := by
  rw [allowed,mem_filter,class_prod]
  split <;> simp_all [ram_nonprincipal]

theorem valid_labels {p a : List ℕ} (hp : ∀ i ∈ p, i < 14) (ha : a ∈ labels p) :
    ValidDigits a := by
  obtain ⟨h,rfl⟩ := mem_labels.mp ha
  exact fun j hj => ⟨h j hj,hp _ (List.mem_map_of_mem hj)⟩

theorem valid_allowed {p a : List ℕ} (hp : p ∈ words) (ha : a ∈ allowed p) :
    ValidDigits a :=
  valid_labels (mem_words.mp hp).2.2.1 (mem_allowed.mp ha).1

def GoodWord (a : List ℕ) := a.length = 1 ∨ (a.length = 2 ∧ numOdd a = 2)
def wordData (a : List ℕ) := Weights.vector (GoodWord a) (fun j => a.count j)
def score (k : Channel) (a : List ℕ) := k.read (wordData a)

theorem score_nonneg (k : Channel) (a : List ℕ) : 0 ≤ score k a := k.nonneg _

theorem good_iff {X : ℕ} {a : List ℕ} {l : List Idl} {x : R}
    (hp : ∀ p ∈ l, Prime p) (hl : l.map (label X) = a) (he : l.prod = prin x) :
    GoodWord a ↔ Irreducible x := by
  subst a
  rw [GoodWord,List.length_map]
  have hh : numOdd (l.map (label X)) = l.length ↔ ∀ p ∈ l, cl p ≠ 1 := by
    rw [numOdd,List.filter_map,List.length_map,List.length_filter_eq_length_iff]
    simp [label,oddClass]
  constructor
  · rintro (h|⟨h,h'⟩)
    · obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp h
      exact Atoms.atom (hp p List.mem_cons_self) (by simpa using he.symm)
    have hn := hh.mp (h'.trans h.symm)
    obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp h
    exact Atoms.pair (hp p (by simp)) (hp q (by simp)) (by simpa using he.symm) (hn q (by simp))
  intro hx
  have hf : normalizedFactors (prin x) = (l : Multiset Idl) := by rw [← he,factors_of_list hp]
  rcases (irreducible_iff _).mp hx with h|⟨p,q,hp',hq',h₁,h₂,h⟩
  · rw [factors_single h] at hf
    left
    simpa using congrArg Multiset.card hf.symm
  rw [h,normalizedFactors_mul hp'.ne_zero hq'.ne_zero,factors_single hp',factors_single hq'] at hf
  have ht : l.length = 2 := by simpa using congrArg Multiset.card hf.symm
  refine Or.inr ⟨ht,Eq.trans (hh.mpr ?_) ht⟩
  intro r hr
  have hr' : r ∈ (l : Multiset Idl) := hr
  rw [← hf,Multiset.mem_add,Multiset.mem_singleton,Multiset.mem_singleton] at hr'
  rcases hr' with rfl|rfl
  · exact h₁
  exact h₂

theorem wordData_eq {X : ℕ} (hx : 1 < X) {a : List ℕ} (ha : ValidDigits a)
    {l : List Idl} {x : R} (hl : l ∈ packet X a) (he : l.prod = prin x) :
    wordData a = data_of_element X x := by
  obtain ⟨hp,he'⟩ := (mem_packet hx ha).mp hl
  have hr : Rough X (prin x) := he ▸ packet_rough hx hl
  rw [data_of_element,ite_eq_left hr,wordData]
  apply Weights.vector_congr (good_iff hp he' he)
  intro j _ _
  rw [countsOf,← he,factors_of_list hp,Multiset.map_coe,he',Multiset.coe_count]

/-- The factorial divisor is attached to the bins before specifying classes. -/
def tower (k : Channel) (f : List ℕ → ℝ) :=
  ∑ p ∈ words, (∑ a ∈ allowed p, score k a * f a) / (stab p:ℝ)

def fiber (X : ℕ) (I : Idl) (a : List ℕ) := (packet X a).filter fun l => l.prod = I
def ordered (X : ℕ) (k : Channel) (I : Idl) :=
  tower k (fun a => ((fiber X I a).card:ℝ))

def group (X : ℕ) (I : Idl) (p : List ℕ) := (allowed p).biUnion (fiber X I)

def shape (X : ℕ) (I : Idl) :=
  ((normalizedFactors I).map (forget ∘ label X)).sort (· ≤ ·)

def factor (X : ℕ) (I : Idl) : ℝ :=
  ((group X I (shape X I)).card:ℝ) / stab (shape X I)

theorem mem_group {X : ℕ} (hx : 1 < X) {p : List ℕ} (hp : p ∈ words) {I : Idl}
    (hc : cl I = 1) {l : List Idl} :
    l ∈ group X I p ↔ (∀ q ∈ l, Prime q) ∧ l.prod = I ∧ l.map (forget ∘ label X) = p := by
  rw [group,mem_biUnion]
  constructor
  · rintro ⟨a,ha,hl⟩
    obtain ⟨hl',he⟩ := mem_filter.mp hl
    obtain ⟨h,h'⟩ := (mem_packet hx (valid_allowed hp ha)).mp hl'
    rw [← List.map_map,h']
    exact ⟨h,he,(mem_labels.mp (mem_allowed.mp ha).1).2⟩
  rintro ⟨h,rfl,he⟩
  have ha : l.map (label X) ∈ labels p := mem_labels.mpr ⟨by
    intro j hj
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hj
    exact label_pos X q,by rw [List.map_map,he]⟩
  have hv := valid_labels (mem_words.mp hp).2.2.1 ha
  have hl := (mem_packet hx hv).mpr ⟨h,rfl⟩
  exact ⟨_,mem_filter.mpr ⟨ha,(packet_class hx hv hl).symm.trans hc⟩,mem_filter.mpr ⟨hl,rfl⟩⟩

theorem group_shape {X : ℕ} (hx : 1 < X) {p : List ℕ} (hp : p ∈ words) {I : Idl}
    (hc : cl I = 1) {l : List Idl} (h : l ∈ group X I p) : p = shape X I := by
  obtain ⟨h₁,rfl,he⟩ := (mem_group hx hp hc).mp h
  apply List.Perm.eq_of_pairwise' (mem_words.mp hp).2.2.2 (Multiset.pairwise_sort ..)
  rw [← Multiset.coe_eq_coe,Multiset.sort_eq,factors_of_list h₁,Multiset.map_coe,he]

theorem shape_mem {X : ℕ} (hx : 1 < X) {x : R} (ha : x ∈ annulus X)
    (hr : Rough X (prin x)) : shape X (prin x) ∈ words := by
  have hu : massN (prin x) ≤ Real.exp (64 * logScale X) := by
    rw [cutoff_eq X hx,div_self (by norm_num : (64:ℝ) ≠ 0),Real.rpow_one]
    exact (mem_annulus.mp ha).2
  have hb : coord X (prin x) ≤ 64 := (coord_le_iff hx hr.1 _).mpr hu
  have hn : prin x ≠ 1 := by
    intro he
    have hl := (mem_annulus.mp ha).1
    rw [he,massN_one] at hl
    linarith [show (2:ℝ) ≤ X by exact_mod_cast (show 2 ≤ X by omega)]
  have hf : 0 < normalizedFactors (prin x) :=
    (normalizedFactors_pos _ hr.1).mpr (fun h => hn h.eq_one)
  rw [mem_words,shape]
  refine ⟨?_,?_,?_,Multiset.pairwise_sort ..⟩
  · rw [← List.length_pos_iff,Multiset.length_sort,Multiset.card_map]
    exact Multiset.card_pos.mpr hf.ne'
  · rw [Multiset.length_sort,Multiset.card_map]; exact rough_card hr (by linarith)
  intro i hi
  obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hi)
  obtain ⟨hp,hd⟩ := (mem_normalizedFactors_iff hr.1).mp hq
  have hq' : massN q ≤ massN (prin x) := Nat.cast_le.mpr (norm_le_of_dvd hd hr.1)
  rw [Function.comp_apply,label_bin]
  exact binOf_lt (hr.2 q hp hd) (le_trans ((coord_le_iff hx hp.ne_zero _).mpr (hq'.trans hu))
    (by norm_num))

theorem group_card_le {X : ℕ} (hx : 1 < X) {p : List ℕ} (hp : p ∈ words) {I : Idl}
    (hc : cl I = 1) : (group X I p).card ≤ stab p := by
  by_cases hm : (group X I p).Nonempty
  · obtain ⟨l,hl⟩ := hm
    obtain ⟨hp',he,hw⟩ := (mem_group hx hp hc).mp hl
    let s := (List.finRange l.length).toFinset
    let f := (forget ∘ label X) ∘ l.get
    have hs : s.val.map f = (p : Multiset ℕ) := by
      rw [Pattern.val_list (List.nodup_finRange _),Multiset.map_coe]
      unfold f
      rw [← List.map_map,List.map_get_finRange,hw]
    rw [← Pattern.orders_full hs]
    apply le_trans _ (card_image_le (f:=List.map l.get))
    apply card_le_card
    intro m hm
    obtain ⟨hq,he',hw'⟩ := (mem_group hx hp hc).mp hm
    have hperm : m.Perm ((List.finRange l.length).map l.get) := by
      rw [List.map_get_finRange,← Multiset.coe_eq_coe,← factors_of_list hq,← factors_of_list hp',
        he,he']
    have hidx : ∃ v, m = List.map l.get v ∧ v.Perm (List.finRange l.length) := by
      change Relation.Comp (fun m v => m = List.map l.get v) List.Perm m (List.finRange l.length)
      rw [List.eq_map_comp_perm]
      exact hperm
    obtain ⟨v,rfl,hv⟩ := hidx
    refine mem_image.mpr ⟨v,Pattern.mem_orders.mpr ⟨hv.nodup_iff.mpr
      (List.nodup_finRange _),fun i hi => List.mem_toFinset.mpr (hv.mem_iff.mp hi),?_⟩,rfl⟩
    rw [List.map_map] at hw'
    exact hw'
  rw [not_nonempty_iff_eq_empty.mp hm,card_empty]
  exact Nat.zero_le _

theorem group_orders {X : ℕ} (hx : 1 < X) {p : List ℕ} (hp : p ∈ words) {I : Idl}
    (hc : cl I = 1) (hs : Squarefree I) (he : shape X I = p) :
    group X I p = Pattern.orders (forget ∘ label X) (normalizedFactors I).toFinset p := by
  have hn := (squarefree_iff_nodup_normalizedFactors hs.ne_zero).mp hs
  have hw : (p : Multiset ℕ) = (normalizedFactors I).map (forget ∘ label X) := by
    rw [← he,shape,Multiset.sort_eq]
  ext l
  rw [mem_group hx hp hc,Pattern.mem_orders]
  constructor
  · rintro ⟨h,rfl,h'⟩
    rw [factors_of_list h,Multiset.coe_nodup] at hn
    rw [factors_of_list h]
    exact ⟨hn,fun q hq => Multiset.mem_toFinset.mpr hq,h'⟩
  rintro ⟨h,hl,h'⟩
  have hm : (l : Multiset Idl) ≤ normalizedFactors I :=
    (Multiset.le_iff_subset (Multiset.coe_nodup.mpr h)).mpr fun _ ht =>
      Multiset.mem_toFinset.mp (hl _ ht)
  have hlen := congrArg Multiset.card hw
  rw [Multiset.card_map,Multiset.coe_card,← h',List.length_map] at hlen
  have he' := Multiset.eq_of_le_of_card_le hm hlen.ge
  refine ⟨fun q hq => prime_of_normalized_factor q (Multiset.mem_of_le hm hq),?_,h'⟩
  change (l : Multiset Idl).prod = I
  rw [he']; exact Ideal.prod_normalizedFactors_eq_self hs.ne_zero

theorem factor_one {X : ℕ} (hx : 1 < X) {x : R} (ha : x ∈ annulus X)
    (hr : Rough X (prin x)) (hs : Squarefree (prin x)) : factor X (prin x) = 1 := by
  have hp := shape_mem hx ha hr
  have hn := (squarefree_iff_nodup_normalizedFactors hs.ne_zero).mp hs
  have he : (normalizedFactors (prin x)).toFinset.val.map (forget ∘ label X) =
      (shape X (prin x) : Multiset ℕ) := by
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hn,shape,Multiset.sort_eq]
  rw [factor,group_orders (I:=prin x) hx hp (cl_span _) hs rfl,Pattern.orders_full he]
  exact div_self (Nat.cast_ne_zero.mpr (stab_positive _).ne')

theorem ordered_group {X : ℕ} (hx : 1 < X) (x : R) (k : Channel)
    {p : List ℕ} (hp : p ∈ words) :
    (∑ a ∈ allowed p, score k a * ((fiber X (prin x) a).card:ℝ)) =
      k.read (data_of_element X x) * ((group X (prin x) p).card:ℝ) := by
  have hd : (↑(allowed p) : Set (List ℕ)).PairwiseDisjoint (fiber X (prin x)) := by
    intro a ha b hb hne
    apply disjoint_left.mpr
    intro l hl hm
    have ea := ((mem_packet hx (valid_allowed hp ha)).mp (mem_filter.mp hl).1).2
    have eb := ((mem_packet hx (valid_allowed hp hb)).mp (mem_filter.mp hm).1).2
    exact hne (ea.symm.trans eb)
  rw [group,card_biUnion hd,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  by_cases h : (fiber X (prin x) a).Nonempty
  · obtain ⟨l,hl⟩ := h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
    rw [score,wordData_eq hx (valid_allowed hp ha) h₁ h₂]
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,mul_zero]

theorem ordered_factor {X : ℕ} (hx : 1 < X) {x : R} (ha : x ∈ annulus X) (k : Channel) :
    ordered X k (prin x) = k.read (data_of_element X x) * factor X (prin x) := by
  have he : ordered X k (prin x) = ∑ p ∈ words,
      k.read (data_of_element X x) * ((group X (prin x) p).card:ℝ) / stab p :=
    sum_congr rfl fun _ hp => congrArg (· / _) (ordered_group hx x k hp)
  rw [he]
  by_cases hr : Rough X (prin x)
  · rw [sum_eq_single_of_mem _ (shape_mem hx ha hr),factor,mul_div_assoc]
    intro p hp hn
    have hg : group X (prin x) p = ∅ := eq_empty_of_forall_notMem fun _ h =>
      hn (group_shape hx hp (cl_span _) h)
    rw [hg,card_empty,Nat.cast_zero,mul_zero,zero_div]
  simp only [data_of_element,ite_eq_right hr,Channel.read_zero,zero_mul,zero_div,sum_const_zero]

theorem ordered_bounds {X : ℕ} (hx : 1 < X) {x : R} (ha : x ∈ annulus X) (k : Channel) :
    0 ≤ ordered X k (prin x) ∧ ordered X k (prin x) ≤ k.read (data_of_element X x) := by
  rw [ordered_factor hx ha k]
  have hn := k.nonneg (data_of_element X x)
  refine ⟨mul_nonneg hn (by unfold factor; positivity),?_⟩
  by_cases hr : Rough X (prin x)
  · apply mul_le_of_le_one_right hn
    exact (div_le_one (Nat.cast_pos.mpr (stab_positive _))).mpr
      (Nat.cast_le.mpr (group_card_le hx (shape_mem hx ha hr) (cl_span _)))
  simp only [data_of_element,ite_eq_right hr,Channel.read_zero,zero_mul,le_refl]

end Tuple

theorem ordered_source_identity {X : ℕ} (hx : 1 < X) {x : R} (ha : x ∈ annulus X)
    (h : ¬Repeated X x) (k : Channel) :
    k.read (data_of_element X x) = Tuple.ordered X k (prin x) := by
  rw [Tuple.ordered_factor hx ha k]
  by_cases hr : Rough X (prin x)
  · have hs : Squarefree (prin x) := by by_contra hs; exact h ⟨hr,hs⟩
    rw [Tuple.factor_one hx ha hr hs,mul_one]
  simp only [data_of_element,ite_eq_right hr,Channel.read_zero,zero_mul]

namespace Tuple

def shell (X : ℕ) (a : List ℕ) :=
  (packet X a).filter fun l => (X:ℝ)/2 < massN l.prod ∧ massN l.prod ≤ X

def rayShell (X : ℕ) {d : Idl} (r : (O ⧸ d)ˣ) (a : List ℕ) :=
  (shell X a).filter fun l => generatorResidue (1:Idl⁰) r l.prod

def raw (X : ℕ) (k : Channel) := tower k fun a => ((shell X a).card:ℝ)
def projected (X : ℕ) (k : Channel) {d : Idl} (r : (O ⧸ d)ˣ) :=
  tower k fun a => ((rayShell X r a).card:ℝ)

theorem tower_congr {f g : List ℕ → ℝ} {k : Channel}
    (he : ∀ p ∈ words, ∀ a ∈ allowed p, f a = g a) : tower k f = tower k g := by
  refine sum_congr rfl fun p hp => ?_
  exact congrArg (· / (stab p:ℝ)) (sum_congr rfl fun a ha => by rw [he p hp a ha])

theorem tower_mono {f g : List ℕ → ℝ} {k : Channel}
    (he : ∀ p ∈ words, ∀ a ∈ allowed p, f a ≤ g a) : tower k f ≤ tower k g := by
  refine sum_le_sum fun p hp => div_le_div_of_nonneg_right (sum_le_sum fun a ha => ?_)
    (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (he p hp a ha) (score_nonneg _ _)

theorem tower_sum {ι : Type*} (s : Finset ι) (k : Channel) (f : ι → List ℕ → ℝ) :
    (∑ i ∈ s, tower k (f i)) = tower k (fun a => ∑ i ∈ s, f i a) := by
  unfold tower
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_div,sum_comm]
  simp only [mul_sum]

theorem tower_mul (k : Channel) (f : List ℕ → ℝ) (c : ℝ) :
    tower k f * c = tower k (fun a => f a * c) := by
  simp only [tower,sum_mul,div_mul_eq_mul_div,mul_assoc]

theorem shell_fibers (X : ℕ) {d : Idl} (hr : ram ∣ d) (r : (O ⧸ d)ˣ) (a : List ℕ) :
    (∑ x ∈ annulus X with red d x = ↑r, (fiber X (prin x) a).card) = (rayShell X r a).card := by
  let s := (annulus X).filter (fun x => red d x = ↑r)
  have ht (l : List Idl) (hl : l ∈ packet X a) :
      (s.filter (fun x => l.prod = prin x)).card =
      if l ∈ rayShell X r a then 1 else 0 := by
    by_cases h : l ∈ rayShell X r a
    · obtain ⟨hsh,hg⟩ := mem_filter.mp h
      obtain ⟨x,⟨he,hx⟩,hu⟩ := (one_generator hr r _).mp hg
      have hs : x ∈ s := mem_filter.mpr ⟨mem_annulus.mpr (by rw [he];exact (mem_filter.mp hsh).2),hx⟩
      rw [ite_eq_left h,card_eq_one]
      refine ⟨x,?_⟩
      ext y
      rw [mem_filter,mem_singleton]
      exact ⟨fun hy => hu y ⟨hy.2.symm,(mem_filter.mp hy.1).2⟩,by rintro rfl; exact ⟨hs,he.symm⟩⟩
    rw [ite_eq_right h,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hx'⟩ := mem_filter.mp hs
    exact h (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by rw [he];exact mem_annulus.mp ha⟩,
      (generator_iff ..).mpr ⟨x,he.symm,hx'⟩⟩)
  have sub : rayShell X r a ⊆ packet X a := fun l h => (mem_filter.mp (mem_filter.mp h).1).1
  change (∑ x ∈ s, (fiber X (prin x) a).card) = _
  simp only [fiber,card_filter]
  rw [sum_comm]
  have h' (l : List Idl) (hl : l ∈ packet X a) :
      (∑ x ∈ s, if l.prod = prin x then 1 else 0) =
        if l ∈ rayShell X r a then (1:ℕ) else 0 := by rw [← card_filter]; exact ht l hl
  rw [sum_congr rfl h',← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]

theorem projected_eq (X : ℕ) (k : Channel) {d : Idl} (hr : ram ∣ d) (r : (O ⧸ d)ˣ) :
    (∑ x ∈ annulus X with red d x = ↑r, ordered X k (prin x)) = projected X k r := by
  unfold ordered projected
  rw [tower_sum]
  apply tower_congr
  intro p _ a _
  rw [← Nat.cast_sum,shell_fibers X hr]

theorem divisibility_sum (X : ℕ) (k : Channel) {z : R} {B : ℕ} {H d : Idl}
    {r s : (O ⧸ H)ˣ} (h : Admissible z B H r s) (hd : d ≠ 0) (hc : IsCoprime H d) :
    ∃ u : (O ⧸ (H*d))ˣ, (∀ x : R, red (H*d) x = ↑u ↔ red H x = ↑r ∧ d ∣ prin (z-x)) ∧
      (∑ x ∈ annulus X with red H x = ↑r ∧ d ∣ prin (z-x), ordered X k (prin x)) =
        projected X k u := by
  obtain ⟨u,hu⟩ := h.orientation hd hc
  refine ⟨u,hu,?_⟩
  rw [← projected_eq X k (h.ram_dvd.trans (dvd_mul_right ..)) u]
  exact sum_congr (filter_congr fun x _ => (hu x).symm) (fun _ _ => rfl)

theorem raySource_add (X : ℕ) {d : Idl} (r : (O ⧸ d)ˣ) :
    projected X .B r = projected X .P r + projected X .N r := by
  simp only [projected,tower,score,Channel.read,add_mul,sum_add_distrib,add_div]

theorem raw_add (X : ℕ) : raw X .B = raw X .P + raw X .N := by
  simp only [raw,tower,score,Channel.read,add_mul,sum_add_distrib,add_div]

end Tuple
end Disc35
end
