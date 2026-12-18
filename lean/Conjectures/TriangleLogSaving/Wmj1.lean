import Mathlib

/- Partition consecutive binary blocks by digit parity.  A root of unity
   is nontrivial on one of the blocks, giving Thue–Morse cancellation.
   On addition of a power of two only the block containing that power
   and a single carry into the upper part need be accounted for. -/
open Finset
open scoped Classical
namespace DigitBlocks

def spec (U : Finset ℕ) (z : ℂ) := ∑ x ∈ U, z^x

lemma trivial_spec (U : Finset ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖spec U z‖ ≤ U.card := by
  unfold spec
  exact (norm_sum_le _ _).trans (by simp [norm_pow,hz])

lemma spec_union {U V : Finset ℕ} (hd : Disjoint U V) (z : ℂ) :
    spec (U ∪ V) z = spec U z + spec V z := sum_union hd

lemma spec_shift (U : Finset ℕ) (z : ℂ) (B : ℕ) :
    spec (U.image (B+·)) z = z^B * spec U z := by
  unfold spec
  rw [sum_image (show Function.Injective (B+·) from fun _ _ h => Nat.add_left_cancel h).injOn, mul_sum]
  exact sum_congr rfl fun _ _ => pow_add _ _ _

lemma pair_bound {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1-z)*(1-z^2)‖ ≤ 7/2 := by
  have hs := parallelogram_law_with_norm ℝ (1:ℂ) z
  rw [hz,norm_one] at hs
  have hp := norm_add_le (1:ℂ) z
  rw [hz,norm_one] at hp
  rw [show (1:ℂ)-z^2=(1-z)*(1+z) by ring,norm_mul,norm_mul]
  let a := ‖1+z‖
  have hn : 0 ≤ a := norm_nonneg _
  change a^2+‖1-z‖^2=2*(1^2+1^2) at hs
  change ‖1-z‖*(‖1-z‖*a) ≤ 7/2
  by_cases ha : a ≤ 3/2
  · nlinarith [congrArg (fun t => t*a) hs,
      mul_nonneg (sq_nonneg (a-1)) (by linarith : 0 ≤ a+2)]
  · have hu : a ≤ 2 := by unfold a;linarith
    have hm : ‖1-z‖^2 ≤ 7/4 := by nlinarith
    nlinarith [mul_le_mul hm hu hn (by norm_num)]

def Balanced (B q : ℕ) (U : Bool → Finset ℕ) : Prop :=
  (∀ b, U b ⊆ range B) ∧ (∀ b, (U b).card = q) ∧ Disjoint (U false) (U true)

def attach (B : ℕ) (U : Bool → Finset ℕ) (b : Bool) :=
  U b ∪ (U (!b)).image (B+·)

lemma lower_upper {B q : ℕ} {U : Bool → Finset ℕ} (h : Balanced B q U) (b c : Bool) :
    Disjoint (U b) ((U c).image (B+·)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hh := mem_range.mp (h.1 b hx)
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  omega

lemma balance_attach {B q : ℕ} {U : Bool → Finset ℕ} (h : Balanced B q U) :
    Balanced (B*2) (q*2) (attach B U) := by
  refine ⟨?_,?_,?_⟩
  · intro b x hx
    rcases mem_union.mp hx with h₁|h₁
    · have := mem_range.mp (h.1 b h₁)
      exact mem_range.mpr (by omega)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h₁
      have := mem_range.mp (h.1 (!b) hy)
      exact mem_range.mpr (by omega)
  · intro b
    rw [attach,card_union_of_disjoint (lower_upper h _ _),
      card_image_of_injective _ (show Function.Injective (B+·) from fun _ _ e => Nat.add_left_cancel e),
      h.2.1,h.2.1]
    omega
  · apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hl|hl <;> rcases mem_union.mp hy with hr|hr
    · exact disjoint_left.mp h.2.2 hl hr
    · exact disjoint_left.mp (lower_upper h _ _) hl hr
    · exact disjoint_left.mp (lower_upper h _ _) hr hl
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
      obtain ⟨b,hb,eq⟩ := mem_image.mp hr
      obtain rfl := Nat.add_left_cancel eq
      exact disjoint_left.mp h.2.2 hb ha

def contrast (U : Bool → Finset ℕ) (z : ℂ) := spec (U false) z - spec (U true) z

lemma contrast_attach {B q : ℕ} {U : Bool → Finset ℕ} (h : Balanced B q U) (z : ℂ) :
    contrast (attach B U) z = contrast U z * (1-z^B) := by
  unfold contrast attach
  rw [spec_union (lower_upper h _ _),spec_union (lower_upper h _ _),
    spec_shift,spec_shift]
  simp only [Bool.not_false,Bool.not_true]
  ring

lemma make_block (n : ℕ) :
    ∃ q : ℕ, 0 < q ∧ 2*q=2^(2*(n+1)) ∧ ∃ U : Bool → Finset ℕ,
      Balanced (2*q) q U ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖contrast U z‖ ≤ (2*q:ℝ)*(7/8:ℝ)^n := by
  induction n with
  | zero =>
    let U := fun b : Bool => ({if b then 1 else 0}:Finset ℕ)
    have h : Balanced 2 1 U := by unfold Balanced U;decide
    have hh := balance_attach h
    refine ⟨2,by decide,by decide,attach 2 U,hh,?_⟩
    intro z hz
    refine (norm_sub_le _ _).trans ?_
    have h₁ := trivial_spec (attach 2 U false) hz
    have h₂ := trivial_spec (attach 2 U true) hz
    rw [hh.2.1] at h₁ h₂
    norm_num at h₁ h₂ ⊢
    linarith
  | succ n ih =>
    obtain ⟨q,hq,he,U,hu,hb⟩ := ih
    let V := attach (2*q) U
    have hv : Balanced (2*q*2) (q*2) V := balance_attach hu
    refine ⟨q*2*2,by omega,?_,attach (2*q*2) V,?_,?_⟩
    · rw [show 2*(n+1+1) = 2*(n+1)+2 by ring,pow_add,← he]
      ring
    · rw [show 2*(q*2*2)=2*q*2*2 by ring]
      exact balance_attach hv
    · intro z hz
      rw [contrast_attach hv,contrast_attach hu, pow_mul z (2*q) 2, mul_assoc,norm_mul]
      have h := pair_bound (z:=z^(2*q)) (by simp [norm_pow,hz])
      refine (mul_le_mul (hb z hz) h (norm_nonneg _) (by positivity)).trans_eq ?_
      push_cast
      rw [pow_succ];ring

lemma spectral_block {q n : ℕ} {U : Bool → Finset ℕ} (hu : Balanced (2*q) q U)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖contrast U z‖ ≤ (2*q:ℝ)*(7/8:ℝ)^n)
    {z : ℂ} (hz : ‖z‖ = 1) (hn : z ≠ 1) (hp : z^(2*q)=1) (b : Bool) :
    ‖spec (U b) z‖ ≤ (q:ℝ)*(7/8:ℝ)^n := by
  have he : U false ∪ U true = range (2*q) := by
    apply eq_of_subset_of_card_le (union_subset (hu.1 _) (hu.1 _))
    rw [card_union_of_disjoint hu.2.2,hu.2.1,hu.2.1,card_range,two_mul]
  have hzero : spec (U false) z + spec (U true) z = 0 := by
    rw [←spec_union hu.2.2,he,spec,geom_sum_eq hn,hp]
    simp
  have h := hb z hz
  cases b
  · rw [show contrast U z = (2:ℂ)*spec (U false) z by unfold contrast;linear_combination -hzero,
        norm_mul] at h
    norm_num at h
    linarith
  · rw [show contrast U z = -(2:ℂ)*spec (U true) z by unfold contrast;linear_combination hzero,
        norm_mul,norm_neg] at h
    norm_num at h
    linarith


def pack (B : ℕ) (U V : Finset ℕ) := (U ×ˢ V).image fun p => p.1 + B*p.2

lemma mem_pack {B : ℕ} {U V : Finset ℕ} {x : ℕ} :
    x ∈ pack B U V ↔ ∃ a ∈ U, ∃ b ∈ V, a+B*b=x := by
  simp [pack,and_assoc]

lemma digits {B a a' b b' : ℕ} (ha : a<B) (ha' : a'<B)
    (he : a+B*b=a'+B*b') : a=a' ∧ b=b' := by
  have h := congrArg (· % B) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt ha'] at h
  subst a'
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)⟩

lemma pack_inj {B : ℕ} {U V : Finset ℕ} (h : U ⊆ range B) :
    Set.InjOn (fun p : ℕ × ℕ => p.1+B*p.2) (↑(U ×ˢ V):Set (ℕ × ℕ)) := by
  intro p hp q hq he
  have hh := digits (mem_range.mp (h (mem_product.mp hp).1)) (mem_range.mp (h (mem_product.mp hq).1)) he
  exact Prod.ext hh.1 hh.2

lemma card_pack {B : ℕ} {U V : Finset ℕ} (h : U ⊆ range B) :
    (pack B U V).card = U.card * V.card := by
  rw [pack,card_image_of_injOn (pack_inj h),card_product]

lemma pack_spec {B : ℕ} {U V : Finset ℕ} (h : U ⊆ range B) (z : ℂ) :
    spec (pack B U V) z = spec U z * spec V (z^B) := by
  unfold spec pack
  rw [sum_image (pack_inj h),sum_product,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by simp [pow_add,pow_mul]

def bucket (B : ℕ) (U : Bool → Finset ℕ) : (k : ℕ) → (Fin k → Bool) → Finset ℕ
  | 0, _ => {0}
  | k+1, t => pack B (U (t 0)) (bucket B U k (Fin.tail t))

variable {q : ℕ} {U : Bool → Finset ℕ}

lemma bucket_card (h : Balanced (2*q) q U) (k : ℕ) (t : Fin k → Bool) :
    (bucket (2*q) U k t).card = q^k := by
  induction k with
  | zero => simp [bucket]
  | succ k ih =>
    rw [bucket,card_pack (h.1 _),h.2.1,ih,pow_succ']

lemma bucket_range (h : Balanced (2*q) q U) (k : ℕ) (t : Fin k → Bool) :
    bucket (2*q) U k t ⊆ range ((2*q)^k) := by
  induction k with
  | zero => simp [bucket]
  | succ k ih =>
    intro x hx
    rw [bucket,mem_pack] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    have ha' := mem_range.mp (h.1 _ ha)
    have hb' := mem_range.mp (ih _ hb)
    rw [mem_range,pow_succ']
    nlinarith

lemma bucket_disj (h : Balanced (2*q) q U) (k : ℕ) (t t' : Fin k → Bool) (hne : t ≠ t') :
    Disjoint (bucket (2*q) U k t) (bucket (2*q) U k t') := by
  induction k with
  | zero => exact False.elim (hne (Subsingleton.elim _ _))
  | succ k ih =>
    apply disjoint_left.mpr
    intro x hx hy
    rw [bucket,mem_pack] at hx hy
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨a',ha',b',hb',he⟩ := hy
    obtain ⟨rfl,rfl⟩ := digits (mem_range.mp (h.1 _ ha')) (mem_range.mp (h.1 _ ha)) he
    have he₀ : t 0 = t' 0 := by
      cases ht : t 0 <;> cases ht' : t' 0
      · rfl
      · rw [ht] at ha
        rw [ht'] at ha'
        exact False.elim (disjoint_left.mp h.2.2 ha ha')
      · rw [ht] at ha
        rw [ht'] at ha'
        exact False.elim (disjoint_left.mp h.2.2 ha' ha)
      · rfl
    have he₁ : Fin.tail t = Fin.tail t' := by
      by_contra hn
      exact disjoint_left.mp (ih _ _ hn) hb hb'
    apply hne
    rw [← Fin.cons_self_tail t,← Fin.cons_self_tail t',he₀,he₁]

lemma bucket_spec {n : ℕ} (h : Balanced (2*q) q U)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖contrast U z‖ ≤ (2*q:ℝ)*(7/8:ℝ)^n)
    (k : ℕ) (t : Fin k → Bool) (z : ℂ)
    (hz : ‖z‖ = 1) (hn : z ≠ 1) (hp : z^((2*q)^k)=1) :
    ‖spec (bucket (2*q) U k t) z‖ ≤ (q:ℝ)^k*(7/8:ℝ)^n := by
  induction k generalizing z with
  | zero => exact False.elim (hn (by simpa using hp))
  | succ k ih =>
    rw [bucket,pack_spec (h.1 _) z,norm_mul]
    have hu : ‖z^(2*q)‖ = 1 := by rw [norm_pow,hz,one_pow]
    by_cases he : z^(2*q) = 1
    · have ht := trivial_spec (bucket (2*q) U k (Fin.tail t)) hu
      rw [bucket_card h,Nat.cast_pow] at ht
      refine (mul_le_mul (spectral_block h hb hz hn he (t 0)) ht (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [pow_succ];ring
    · have ht := trivial_spec (U (t 0)) hz
      rw [h.2.1] at ht
      rw [pow_succ' _ k,pow_mul] at hp
      exact (mul_le_mul ht (ih _ _ hu he hp) (norm_nonneg _) (by positivity)).trans_eq
        (by rw [pow_succ];ring)

def shifts (M : ℕ) (X : Finset ℕ) :=
  X.biUnion (fun x => (range M).image (fun i => x+2^i))

lemma mem_shifts {M x : ℕ} {X : Finset ℕ} :
    x ∈ shifts M X ↔ ∃ y ∈ X, ∃ i < M, y+2^i=x := by
  simp [shifts]

lemma pack_shifts {a c : ℕ} {Z V : Finset ℕ} (h : Z ⊆ range (2^a)) :
    shifts (a+c) (pack (2^a) Z V) ⊆
      pack (2^a) Z (shifts c V) ∪
      pack (2^a) (range (2^a)) (V ∪ V.image (1+·)) := by
  intro z hz
  obtain ⟨x,hx,i,hi,rfl⟩ := mem_shifts.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_pack.mp hx
  by_cases he : a ≤ i
  · apply mem_union_left
    refine mem_pack.mpr ⟨u,hu,v+2^(i-a),mem_shifts.mpr ⟨v,hv,i-a,by omega,rfl⟩,?_⟩
    rw [mul_add,←pow_add,Nat.add_sub_of_le he];ring
  · apply mem_union_right
    have hi' : 2^i < (2:ℕ)^a := Nat.pow_lt_pow_right (by decide) (by omega)
    have hu' := mem_range.mp (h hu)
    by_cases hlt : u+2^i < 2^a
    · exact mem_pack.mpr ⟨u+2^i,mem_range.mpr hlt,v,mem_union_left _ hv,by ring⟩
    · refine mem_pack.mpr ⟨u+2^i-2^a,mem_range.mpr (by omega),1+v,
        mem_union_right _ (mem_image_of_mem _ hv),?_⟩
      rw [mul_add,mul_one]
      omega

lemma bucket_shifts (h : Balanced (2*q) q U) (a : ℕ) (ha : 2*q=2^a)
    (k : ℕ) (t : Fin k → Bool) :
    (shifts (a*k) (bucket (2*q) U k t)).card ≤ 4*k*q^k := by
  induction k with
  | zero => simp [bucket,shifts]
  | succ k ih =>
    let V := bucket (2*q) U k (Fin.tail t)
    have hv : V.card = q^k := bucket_card h _ _
    have hw := ih (Fin.tail t)
    have ht : U (t 0) ⊆ range (2^a) := by rw [←ha];exact h.1 _
    rw [bucket, Nat.mul_succ, Nat.add_comm]
    change (shifts (a+a*k) (pack (2*q) (U (t 0)) V)).card ≤ _
    rw [ha]
    have hw' : (shifts (a*k) V).card ≤ 4*k*q^k := hw
    refine (card_le_card (pack_shifts (c:=a*k) (V:=V) ht)).trans ((card_union_le _ _).trans ?_)
    rw [card_pack ht,card_pack (Subset.refl _),card_range,h.2.1,←ha]
    have h₂ : (V ∪ V.image (1+·)).card ≤ q^k+q^k :=
      (card_union_le _ _).trans (by rw [hv];exact Nat.add_le_add_left (card_image_le.trans_eq hv) _)
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hw') (Nat.mul_le_mul_left _ h₂)).trans_eq
      (by rw [pow_succ];ring)

lemma combine {n a k : ℕ} (h : Balanced (2*q) q U) (ha : 2*q=2^a)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖contrast U z‖ ≤ (2*q:ℝ)*(7/8:ℝ)^n)
    (T : Finset (Fin k → Bool)) :
    let Y := T.biUnion (bucket (2*q) U k)
    Y ⊆ range ((2*q)^k) ∧ Y.card = T.card*q^k ∧
    (shifts (a*k) Y).card ≤ 4*k*Y.card ∧
    ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → z^((2*q)^k) = 1 →
    ‖spec Y z‖ ≤ (Y.card:ℝ)*(7/8:ℝ)^n := by
  intro Y
  have hd : (↑T : Set (Fin k → Bool)).PairwiseDisjoint (bucket (2*q) U k) :=
    fun t _ t' _ he => bucket_disj h k t t' he
  have hc : Y.card = T.card*q^k := by
    rw [show Y = _ from rfl,card_biUnion hd]
    exact sum_const_nat fun t _ => bucket_card h k t
  refine ⟨?_,hc,?_,?_⟩
  · intro x hx
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
    exact bucket_range h k t ht
  · have hs : shifts (a*k) Y ⊆ T.biUnion (fun t => shifts (a*k) (bucket (2*q) U k t)) := by
      intro x hx
      obtain ⟨y,hy,i,hi,rfl⟩ := mem_shifts.mp hx
      obtain ⟨t,ht,hyt⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨t,ht,mem_shifts.mpr ⟨y,hyt,i,hi,rfl⟩⟩
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (s:=T) fun t _ => bucket_shifts h a ha k t).trans_eq ?_
    rw [sum_const,smul_eq_mul,hc]
    ring
  · intro z hz hn hp
    rw [hc]
    unfold spec Y
    rw [sum_biUnion hd]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (s:=T) fun t _ => bucket_spec h hb k t z hz hn hp).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    push_cast
    ring

lemma exact_size {n a k H K : ℕ} (hq : 0<q) (h : Balanced (2*q) q U) (ha : 2*q=2^a)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖contrast U z‖ ≤ (2*q:ℝ)*(7/8:ℝ)^n)
    (hh : (2*q)^k=H) (hK : K ≤ H) :
    ∃ X ⊆ range H, X.card=K ∧ (shifts (a*k) X).card ≤ 4*k*K+a*k*q^k ∧
    ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → z^H = 1 →
    ‖spec X z‖ ≤ (K:ℝ)*(7/8:ℝ)^n + (q:ℝ)^k := by
  have hu : K / q^k ≤ (univ : Finset (Fin k → Bool)).card := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [←hh,mul_pow] at hK
    exact (Nat.div_le_div_right hK).trans_eq (Nat.mul_div_cancel _ (by positivity))
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq hu
  let Y := T.biUnion (bucket (2*q) U k)
  obtain ⟨hy,hc,hs,he⟩ := combine h ha hb T
  rw [hh] at hy
  rw [ht] at hc
  have hyk : Y.card ≤ K := hc.trans_le (Nat.div_mul_le_self _ _)
  have hd : K-Y.card ≤ (range H \ Y).card := by
    rw [card_sdiff_of_subset hy,card_range];exact Nat.sub_le_sub_right hK _
  obtain ⟨R,hr,hcr⟩ := exists_subset_card_eq hd
  have hdis : Disjoint Y R := disjoint_left.mpr fun x hx hxR => (mem_sdiff.mp (hr hxR)).2 hx
  have hrq : R.card ≤ q^k := by
    have hl := Nat.lt_div_mul_add (a:=K) (show 0 < q^k by positivity)
    rw [hcr,show Y.card = K/q^k*q^k from hc]
    omega
  refine ⟨Y ∪ R,union_subset hy (hr.trans sdiff_subset),?_,?_,?_⟩
  · rw [card_union_of_disjoint hdis,hcr]
    omega
  · have ht' : shifts (a*k) (Y ∪ R) ⊆ shifts (a*k) Y ∪ shifts (a*k) R := by
      intro x hx
      obtain ⟨y,hy',i,hi,rfl⟩ := mem_shifts.mp hx
      rcases mem_union.mp hy' with hh|hh
      · exact mem_union_left _ (mem_shifts.mpr ⟨y,hh,i,hi,rfl⟩)
      · exact mem_union_right _ (mem_shifts.mpr ⟨y,hh,i,hi,rfl⟩)
    refine (card_le_card ht').trans ((card_union_le _ _).trans (Nat.add_le_add
      (hs.trans (Nat.mul_le_mul_left _ hyk)) ?_))
    unfold shifts
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (s:=R) (g:=fun _ => a*k) (fun x _ => card_image_le.trans_eq (card_range _))).trans ?_
    rw [sum_const,smul_eq_mul,mul_comm R.card]
    exact Nat.mul_le_mul_left _ hrq
  · intro z hz hn hp
    rw [spec_union hdis]
    rw [←hh] at hp
    exact (norm_add_le _ _).trans (add_le_add
      ((he z hz hn hp).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hyk) (by positivity)))
      ((trivial_spec R hz).trans (by exact_mod_cast hrq)))


lemma decay {n M : ℕ} (hn : 16384 ≤ n) (hm : M ≤ 4*n^2) :
    2 * (7/8:ℝ)^n ≤ Real.exp (-((M:ℝ)^(1/3:ℝ))) := by
  have hn' : (16384:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (M:ℝ) ≤ 4*(n:ℝ)^2 := by exact_mod_cast hm
  have hcube : (M:ℝ)^(1/3:ℝ) ≤ n/16 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))]
  have h₁ : (2:ℝ) ≤ (15/14:ℝ)^n := by
    have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/14) n
    rw [show (1:ℝ)+1/14=15/14 by norm_num] at hh
    linarith
  calc
    _ ≤ (15/14:ℝ)^n * (7/8)^n := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (15/16:ℝ)^n := by rw [← mul_pow];norm_num
    _ ≤ (Real.exp (-1/16))^n := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1/16)]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)

lemma size_bounds {M H : ℕ} (hm : 4 ≤ M) (hh : H=2^M) :
    let K := ⌊2/Real.log 2*(H:ℝ)/M⌋₊
    H ≤ M*K ∧ M*K ≤ 3*H ∧ K ≤ H := by
  intro K
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  have hm' : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h₁ : (H:ℝ) < (K:ℝ)*M := by
    have hf : 2/Real.log 2*(H:ℝ)/M < (K:ℝ)+1 := Nat.lt_floor_add_one _
    have hh' : (M:ℝ) < H := by exact_mod_cast (show M < H by rw [hh];exact Nat.lt_two_pow_self)
    have hh₂ : 2 ≤ 2/Real.log 2 := (le_div_iff₀ hp).mpr (by linarith)
    linarith [(div_lt_iff₀ hm').mp hf,mul_le_mul_of_nonneg_right hh₂ (Nat.cast_nonneg (α:=ℝ) H)]
  have h₂ : (K:ℝ)*M ≤ 3*H := by
    have hf : (K:ℝ) ≤ 2/Real.log 2*(H:ℝ)/M := Nat.floor_le (by positivity)
    have hh₂ : 2/Real.log 2 ≤ 3 := (div_le_iff₀ hp).mpr (by linarith)
    exact ((le_div_iff₀ hm').mp hf).trans (mul_le_mul_of_nonneg_right hh₂ (by positivity))
  have h₃ : M*K ≤ 3*H := by rw [mul_comm]; exact_mod_cast h₂
  refine ⟨?_,h₃,?_⟩
  · rw [mul_comm];exact_mod_cast h₁.le
  · nlinarith

lemma growth (m : ℕ) :
    ∃ n : ℕ, 16384 ≤ n ∧ m ≤ n ∧
     let M := 2*(n+1)*n
     6*M ≤ 2^n ∧ (M:ℝ) ≤ (7/4:ℝ)^n := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 4/7) (by norm_num)
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/24 by norm_num)))
  let n := max k (max m 16384)
  have hn : 16384 ≤ n := by unfold n;omega
  let M := 2*(n+1)*n
  have hs : M ≤ 4*n^2 := by unfold M;nlinarith
  have hr : 6*(M:ℝ) ≤ (7/4:ℝ)^n := by
    have h : (n:ℝ)^2*(4/7:ℝ)^n < 1/24 := hk n (by unfold n;omega)
    rw [show (4/7:ℝ) = (7/4:ℝ)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv] at h
    have hs' : (M:ℝ) ≤ 4*(n:ℝ)^2 := by exact_mod_cast hs
    linarith [(div_lt_iff₀ (by positivity)).mp h]
  refine ⟨n,hn,by unfold n;omega,?_,?_⟩
  · have he := hr.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (7/4:ℝ) ≤ 2) n)
    exact_mod_cast he
  · change (M:ℝ) ≤ _
    linarith [Nat.cast_nonneg (α:=ℝ) M]

lemma shadow_budget {K H M q n : ℕ} (hn : 16384 ≤ n) (hm : M=2*(n+1)*n)
    (hh : (2*q)^n=H) (hk : M*K ≤ 3*H) (hg : 6*M ≤ 2^n) :
    3*(4*n*K+M*q^n) ≤ H := by
  have hc : 72*n ≤ M := by rw [hm];nlinarith
  have h₁ : 72*n*K ≤ 3*H := (Nat.mul_le_mul_right K hc).trans hk
  have h₂ := Nat.mul_le_mul_right (q^n) hg
  rw [←mul_pow,hh] at h₂
  nlinarith

lemma error_budget {K H M q n : ℕ} (hp : 0<M) (hh : (2*q)^n=H)
    (hk : H ≤ M*K) (hg : (M:ℝ) ≤ (7/4:ℝ)^n) :
    (q:ℝ)^n ≤ (K:ℝ)*(7/8:ℝ)^n := by
  have h₁ : ((2:ℝ)*q)^n ≤ M*K := by exact_mod_cast hh.trans_le hk
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (M:ℝ))).mp
  refine (mul_le_mul_of_nonneg_right hg (show 0 ≤ (q:ℝ)^n by positivity)).trans ?_
  rw [←mul_pow]
  refine le_trans (b:=((2:ℝ)*q)^n*(7/8:ℝ)^n) ?_ ?_
  · rw [←mul_pow,show (7/4:ℝ)*q=2*q*(7/8) by ring]
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)

lemma char_spec {H j : ℕ} (hj : j ∈ Ico 1 H)
    (X : Finset ℕ) (R : ℝ)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → z^H = 1 → ‖spec X z‖ ≤ R) :
    ‖∑ x ∈ X, Complex.exp (2*Real.pi*Complex.I*j*x/H)‖ ≤ R := by
  obtain ⟨hj,hjh⟩ := mem_Ico.mp hj
  have hh : H ≠ 0 := by omega
  let z := Complex.exp (2*Real.pi*Complex.I/H)
  have hp : IsPrimitiveRoot z H := Complex.isPrimitiveRoot_exp H hh
  have hn : z^j ≠ 1 := fun e => hjh.not_ge (Nat.le_of_dvd hj ((hp.pow_eq_one_iff_dvd _).mp e))
  have hz : (z^j)^H = 1 := by rw [← pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow]
  rw [show (∑ x ∈ X, Complex.exp (2*Real.pi*Complex.I*j*x/H)) = spec X (z^j) by
    apply sum_congr rfl
    intro x _
    unfold z
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
    congr 1
    ring]
  exact bound _ (Complex.norm_eq_one_of_pow_eq_one hz hh) hn hz

end DigitBlocks

open DigitBlocks

theorem Conjectures.TriangleLogSaving.Wmj1 : (
open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ M ≥ max 4 m,
let H : ℕ := 2^M
let G := Finset.range H
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let T := fun X : Finset ℕ => (X.biUnion fun x => D.image (fun d => x+d)) ∩ G
∃ X ⊆ G, X.card = ⌊2/Real.log 2*H/M⌋₊ ∧ 3*(T X).card ≤ H ∧
 ∀ j ∈ Finset.Ico 1 H, ‖∑ x ∈ X, Complex.exp (2*Real.pi*Complex.I*j*x/H)‖ ≤
 X.card*Real.exp (-((M:ℝ)^c))
) := by
  classical
  refine ⟨1/3,by norm_num,?_⟩
  intro m
  obtain ⟨n,hn,hmn,hg₁,hg₂⟩ := growth m
  let a := 2*(n+1)
  let M := a*n
  have hmn' : n ≤ M := by unfold M a;nlinarith
  have hm : 4 ≤ M := by omega
  refine ⟨M,by omega,?_⟩
  intro H G D T
  let K := ⌊2/Real.log 2*(H:ℝ)/M⌋₊
  obtain ⟨q,hq,e,U,hu,hb⟩ := make_block n
  have he : (2*q)^n = H := by rw [e,←pow_mul]
  obtain ⟨hk₁,hk₂,hk₃⟩ := size_bounds (H:=H) hm rfl
  obtain ⟨X,hx,ce,hshadow,hfourier⟩ := exact_size (K:=K) hq hu e hb he hk₃
  refine ⟨X,hx,ce,?_,?_⟩
  · have hs : T X ⊆ shifts M X := by
      intro y hy
      obtain ⟨x,hx',ht⟩ := mem_biUnion.mp (mem_inter.mp hy).1
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact mem_shifts.mpr ⟨x,hx',i,mem_range.mp hi,rfl⟩
    exact (Nat.mul_le_mul_left 3 ((card_le_card hs).trans hshadow)).trans
      (shadow_budget hn rfl he hk₂ hg₁)
  · intro j hj
    rw [ce]
    apply char_spec hj
    intro z hz hnz hp
    refine (hfourier z hz hnz hp).trans ?_
    have he₁ := error_budget (K:=K) (M:=M) (by omega) he hk₁ hg₂
    have he₂ := decay (M:=M) hn (by unfold M a;nlinarith)
    linarith [mul_le_mul_of_nonneg_left he₂ (Nat.cast_nonneg (α:=ℝ) K)]
