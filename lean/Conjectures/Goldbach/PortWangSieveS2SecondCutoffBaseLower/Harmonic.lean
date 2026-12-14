import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Parity
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Products
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Sieve
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Volumes
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Potential

section

/-! Both retained and repaired weights are filtered by the labels
of their descending prime lists. The Rosser tests themselves remain
exact and are handled by the Fourier expansion. -/
noncomputable section
namespace WangS3.Packets
open Finset WangSieve WangS1.Split
open WangS1 (bin)
open WangS4.Pack (UpperData)
open WangS3.Geometry (Flexible)

def Invariant (k : ℕ) (F : Finset ℕ → Prop) : Prop :=
  ∀ {r : ℕ} (x y : Fin r → ℕ), StrictAnti x → StrictAnti y →
    (∀ i, bin k (x i) = bin k (y i)) → (F (univ.image x) ↔ F (univ.image y))

variable {ι : Type}

structure StableAt (T : ι → Tariff) (B : BadFamily) (k : ℕ) : Prop where
  bad : ∀ j < nGrid, ∀ i, Invariant k (B k (b j) i)
  rows : ∀ j < nGrid, ∀ l, Invariant k ((T l).row k (b j))

def Chosen (T : ι → Tariff) (B : BadFamily) (l : ι) (k : ℕ) (m : ℝ) (S : Finset ℕ) : Prop :=
  (∃ i, B k m i S) ∧ First (B k m) S ∧ ∃ h : ∃ i, (T i).row k m S, h.choose = l

def Carries {α : Type*} (k : ℕ) (F : Finset ℕ → Prop) (v : α → ℝ) (xs : List α) : Prop :=
  ∃ (r : ℕ) (x : Fin r → ℕ), StrictAnti x ∧ F (univ.image x) ∧
    xs.map v = (List.finRange r).map (fun i => bin k (x i))

def Retained (B : BadFamily) (k : ℕ) : Prop :=
  ∀ j < nGrid, ∀ (ν : ℝ), 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ {r : ℕ} (x : Fin r → ℕ), StrictAnti x → ¬ Covered (B k (b j)) (univ.image x) →
      let v := fun i => bin k (x i)
      let xs := List.finRange r
      UpperData (5825/10000-b j) v xs →
      49998/100000 ≤ b j + mass v xs → b j + mass v xs ≤ 582495/1000000 →
      Flexible v xs (b j) ν

def Repaired (T : ι → Tariff) (B : BadFamily) (k : ℕ) : Prop :=
  ∀ j < nGrid, ∀ l, ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ {α : Type} (v : α → ℝ) (xs ys : List α),
      Carries k (Chosen T B l k (b j)) v xs →
      UpperData (5825/10000-b j) v xs →
      UpperData ((T l).d+1/1000000) v ys →
      (∀ p ∈ ys, v p ≤ 5/100) →
      49998/100000 ≤ b j + mass v xs + mass v ys →
      b j + mass v xs + mass v ys ≤ 582495/1000000 →
      Flexible v (xs ++ ys) (b j) ν

end WangS3.Packets
end

end

section

/-! Descending initial segments remain initial segments in the ordered
tuple of dyadic labels. Exact Rosser eligibility is imposed separately. -/
noncomputable section
namespace WangS3.Packets
open Finset WangSieve
open WangS1 (bin)
open scoped Classical

variable {r k j : ℕ} {x y : Fin r → ℕ}
  {ι : Type} {T : ι → Tariff} {B : BadFamily}

def down (x : Fin r → ℕ) (i : Fin r) : Fin (i.val+1) → ℕ :=
  fun q => x ⟨q.val,q.isLt.trans_le i.isLt⟩

theorem down_anti (hx : StrictAnti x) (i : Fin r) : StrictAnti (down x i) := by
  intro u v huv
  exact hx (show (⟨u.val,u.isLt.trans_le i.isLt⟩ : Fin r) <
    ⟨v.val,v.isLt.trans_le i.isLt⟩ from huv)

theorem down_eq (hx : StrictAnti x) (i : Fin r) :
    (univ.image x).filter (fun p => x i ≤ p) = univ.image (down x i) := by
  ext p
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨u,rfl⟩,hu⟩
    have h : u ≤ i := le_of_not_gt fun hi => (hx hi).not_ge hu
    exact ⟨⟨u.val,Nat.lt_succ_of_le h⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨⟨⟨u.val,u.isLt.trans_le i.isLt⟩,rfl⟩,hx.antitone
      (show (⟨u.val,u.isLt.trans_le i.isLt⟩ : Fin r) ≤ i from Nat.le_of_lt_succ u.isLt)⟩

theorem Invariant.down_iff {F : Finset ℕ → Prop} (h : Invariant k F)
    (hx : StrictAnti x) (hy : StrictAnti y) (he : ∀ i, bin k (x i) = bin k (y i))
    (i : Fin r) :
    F ((univ.image x).filter (fun p => x i ≤ p)) ↔
      F ((univ.image y).filter (fun p => y i ≤ p)) := by
  rw [down_eq hx,down_eq hy]
  exact h _ _ (down_anti hx i) (down_anti hy i) fun _ => he _

theorem StableAt.covered (h : StableAt T B k) (hj : j < nGrid) :
    Invariant k (Covered (B k (b j))) := by
  have go {r : ℕ} {x y : Fin r → ℕ} (hx : StrictAnti x) (hy : StrictAnti y)
      (he : ∀ i, bin k (x i) = bin k (y i))
      (hc : Covered (B k (b j)) (univ.image x)) : Covered (B k (b j)) (univ.image y) := by
    obtain ⟨p,hp,i,hi⟩ := hc
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact ⟨y u,mem_image_of_mem _ (mem_univ u),i,
      (Invariant.down_iff (h.bad j hj i) hx hy he u).mp hi⟩
  intro r x y hx hy he
  exact ⟨go hx hy he,go hy hx fun i => (he i).symm⟩

theorem StableAt.first (h : StableAt T B k) (hj : j < nGrid) :
    Invariant k (First (B k (b j))) := by
  have go {r : ℕ} {x y : Fin r → ℕ} (hx : StrictAnti x) (hy : StrictAnti y)
      (he : ∀ i, bin k (x i) = bin k (y i))
      (hc : First (B k (b j)) (univ.image x)) : First (B k (b j)) (univ.image y) := by
    intro p hp i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    have hh := hc _ (mem_image_of_mem _ (mem_univ u)) i
      ((Invariant.down_iff (h.bad j hj i) hx hy he u).mpr hi)
    apply filter_eq_self.mpr
    intro q hq
    obtain ⟨v,_,rfl⟩ := mem_image.mp hq
    have hmem : x v ∈ (univ.image x).filter (fun p => x u ≤ p) := by
      rw [hh]
      exact mem_image_of_mem _ (mem_univ v)
    exact hy.antitone (le_of_not_gt fun huv => (hx huv).not_ge (mem_filter.mp hmem).2)
  intro r x y hx hy he
  exact ⟨go hx hy he,go hy hx fun i => (he i).symm⟩

private def assigned (l : ι) (P : ι → Prop) := ∃ h : ∃ i, P i, h.choose = l

theorem StableAt.chosen (h : StableAt T B k) (hj : j < nGrid) (l : ι) :
    Invariant k (Chosen T B l k (b j)) := by
  intro r x y hx hy he
  have hb : (∃ i, B k (b j) i (univ.image x)) ↔ ∃ i, B k (b j) i (univ.image y) :=
    exists_congr fun i => h.bad j hj i _ _ hx hy he
  have hr : (fun i => (T i).row k (b j) (univ.image x)) =
      (fun i => (T i).row k (b j) (univ.image y)) :=
    funext fun i => propext (h.rows j hj i _ _ hx hy he)
  exact and_congr hb (and_congr (h.first hj _ _ hx hy he) (iff_of_eq (congrArg (assigned l) hr)))

theorem chosen_original {l : ι} {m : ℝ} {S : Finset ℕ} (h : Chosen T B l k m S) :
    (T l).row k m S := by
  obtain ⟨_,_,u,rfl⟩ := h
  exact u.choose_spec

theorem chosen_even (he : EvenCells B k) (hj : j < nGrid) {l : ι} {S : Finset ℕ}
    (h : Chosen T B l k (b j) S) : Even S.card := by
  obtain ⟨i,hi⟩ := h.1
  exact he j hj i S hi

end WangS3.Packets
end

end

section

/-! Prime sets are read in descending order. Cutting at a prime corresponds to taking an initial segment of the label list. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

def desc (k : ℕ) (S : Finset ℕ) : List ℝ :=
  (List.finRange S.card).map (fun i => bin k (descendingTuple S rfl i))

theorem desc_length (k : ℕ) (S : Finset ℕ) : (desc k S).length = S.card := by simp [desc]

theorem card_image (hx : StrictAnti x) : (univ.image x).card = r := by
  rw [Finset.card_image_of_injective _ hx.injective,card_univ,Fintype.card_fin]

theorem desc_of (hc : S.card = r) (k : ℕ) :
    desc k S = (List.finRange r).map (fun i => bin k (descendingTuple S hc i)) := by
  subst r
  rfl

theorem image_desc (k : ℕ) (hx : StrictAnti x) :
    desc k (univ.image x) = (List.finRange r).map (fun i => bin k (x i)) := by
  have he := descending_tuple_unique hx (card_image hx) (fun i => mem_image_of_mem x (mem_univ i))
  rw [desc_of (card_image hx)]
  exact congrArg (fun u : Fin r → ℕ => (List.finRange r).map (fun i => bin k (u i))) he.symm

theorem desc_invariant (k : ℕ) (p : List ℝ → Prop) :
    Invariant k (fun S => p (desc k S)) := by
  intro n a b ha hb he
  dsimp only
  rw [image_desc k ha,image_desc k hb,funext he]

theorem desc_take (k : ℕ) (hx : StrictAnti x) (i : Fin r) :
    desc k ((univ.image x).filter (fun p => x i ≤ p)) =
      (desc k (univ.image x)).take (i.val+1) := by
  rw [down_eq hx,image_desc k (down_anti hx i),image_desc k hx]
  apply List.ext_getElem
  · simp
  intro l hl hr
  simp [down]

theorem mass_labels (v : α → ℝ) (xs : List α) :
    mass id (xs.map v) = mass v xs := by simp [mass]

theorem term_labels (v : α → ℝ) (xs : List α) :
    term id (xs.map v) = term v xs := by
  funext i
  by_cases hi : i < xs.length
  · rw [term_eq (by simpa using hi : i < (xs.map v).length),term_eq hi]
    simp
  · rw [term_nil (by simpa using le_of_not_gt hi : (xs.map v).length ≤ i),
      term_nil (le_of_not_gt hi)]

theorem acc_labels (v : α → ℝ) (xs : List α) :
    acc id (xs.map v) = acc v xs := by
  funext i
  simp only [acc,← List.map_take,mass_labels]

theorem data_labels {d : ℝ} (h : UpperData d v xs) : UpperData d id (xs.map v) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [term_labels]; exact h.pos
  · rw [term_labels]; exact h.cap
  · rw [term_labels]; exact h.mono
  · rw [term_labels,acc_labels]; exact h.cube
  · rw [mass_labels]; exact h.total

theorem term_take_in {i n : ℕ} (h : i < n) :
    term v (xs.take n) i = term v xs i := by
  by_cases hi : i < xs.length
  · rw [term_eq (by simpa using lt_min h hi : i < (xs.take n).length),term_eq hi]
    simp
  · rw [term_nil (by rw [List.length_take]; exact (min_le_right _ _).trans (le_of_not_gt hi) : (xs.take n).length ≤ i),
      term_nil (le_of_not_gt hi)]

theorem acc_take_in {i n : ℕ} (h : i ≤ n) :
    acc v (xs.take n) i = acc v xs i := by
  simp [acc,List.take_take,min_eq_left h]

theorem truncated {d : ℝ} (h : UpperData d v xs) (n : ℕ) : UpperData d v (xs.take n) := by
  have ht {i : ℕ} (hi : n ≤ i) : term v (xs.take n) i = 0 :=
    term_nil (by rw [List.length_take]; exact (min_le_left _ _).trans hi)
  have hp (i) : 0 ≤ term v (xs.take n) i := by
    by_cases hi : i < n
    · rw [term_take_in hi]; exact h.pos i
    rw [ht (le_of_not_gt hi)]
  have hs : mass v (xs.take n) ≤ d := by
    change acc v xs n ≤ d
    linarith only [h.square n,h.pos n]
  refine ⟨hp,?_,?_,?_,hs⟩
  · intro i
    by_cases hi : i < n
    · rw [term_take_in hi]; exact h.cap i
    rw [ht (le_of_not_gt hi)]
    norm_num
  · intro i j hij
    by_cases hj : j < n
    · rw [term_take_in hj,term_take_in (hij.trans_lt hj)]; exact h.mono hij
    rw [ht (le_of_not_gt hj)]; exact hp i
  · intro i he
    by_cases hi : i < n
    · rw [acc_take_in hi.le,term_take_in hi]; exact h.cube i he
    have hni := le_of_not_gt hi
    rw [ht hni,acc,List.take_take,min_eq_right hni,mul_zero,add_zero]
    exact hs

end WangS3.Slices
end

end

section

/-! Use the uniform Mertens bound on the filtered set, with the same placement argument as in the second cutoff. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

theorem regular_general {ε a : ℝ} (hε : 0 < ε) (ha : ε < a) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, N ≤ 2^k → ∀ η : ℝ,
      WangS7.Poly.Transfer.Regular ((largeQ η N).filter fun p => a ≤ bin k p) (bin k) phiWeight ε := by
  filter_upwards [prime_harmonic ε a hε (hε.trans ha)] with k hk N hN η
  let S := (largeQ η N).filter fun p => a ≤ bin k p
  have hb (p : ℕ) (hp : p ∈ S) : a ≤ bin k p ∧ bin k p ≤ 1 :=
    ⟨(mem_filter.mp hp).2,(bin_le _ _).trans (by norm_num)⟩
  have hp (p : ℕ) (h : p ∈ S) := band_gt (mem_filter.mp h).1
  have hc (p : ℕ) (h : p ∈ S) : (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ) :=
    (band_mem.mp (mem_filter.mp h).1).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num))
  refine ⟨bin_mono k,hε.le,fun p h => ⟨ha.trans_le (hb p h).1,(hb p h).2⟩,
    fun p h => (phiWeight_bounds (hp p h).2).1,?_⟩
  intro P ht l u hl hlu hh
  rcases P.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div hl).mpr hlu)) hε.le
  obtain ⟨p,hp'⟩ := hne
  have h₀ : max l a ≤ min u 1 :=
    (max_le (hh p hp').1 (hb p (ht hp')).1).trans (le_min (hh p hp').2 (hb p (ht hp')).2)
  refine (hk P (fun p h => hp p (ht h)) _ _ (le_max_right _ _) h₀ (min_le_right _ _)
    (fun q hq => ⟨max_le (hh q hq).1 (hb q (ht hq)).1,
      le_min (hh q hq).2 (hb q (ht hq)).2,hc q (ht hq)⟩)).trans ?_
  have hn := hl.trans_le (le_max_left l a)
  have hu := hn.trans_le h₀
  exact add_le_add (Real.log_le_log (div_pos hu hn) (div_le_div₀
    (hl.trans_le hlu).le (min_le_left _ _) hl (le_max_left _ _))) le_rfl

def pool (k N : ℕ) (η : ℝ) := (largeQ η N).filter fun p => 1/2000 ≤ bin k p

theorem regular : ∀ᶠ k : ℕ in atTop, ∀ N, N ≤ 2^k → ∀ η,
    WangS7.Poly.Transfer.Regular (pool k N η) (bin k) phiWeight (1/10000000) :=
  regular_general (by norm_num) (by norm_num)

end WangS3.Slices
end

end

section

/-! The discrete kernel for a single prime. The input measure can be any
finite regular pool of primes. No independence of successive choices is
required, since the estimate applies to every subset of that pool. -/

noncomputable section
namespace WangS3.Kernel
open Finset
open WangS7.Poly.Transfer

variable {Q S : Finset ℕ} {z w f : ℕ → ℝ} {ε η B a b u v : ℝ}

theorem span (hr : Regular Q z w ε) (hs : S ⊆ Q)
    (hB : 0 < B) (ha : 0 < a) (hab : a ≤ b)
    (he : ε*(1+a) ≤ η*(b-a)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : ∀ p ∈ S, a ≤ (B-z p)/z p ∧ (B-z p)/z p ≤ b)
    (hf : ∀ p ∈ S, f p ≤ u/(B-z p)+v) :
    (∑ p ∈ S, w p * f p) ≤ (1+η)*(b-a)/a*u/B + (1+η)*(b-a)/(1+a)*v := by
  have hb := ha.trans_le hab
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+b := by positivity
  have hz (p : ℕ) (hp : p ∈ S) : B/(1+b) ≤ z p ∧ z p ≤ B/(1+a) := by
    have hp' := hr.slack.trans_lt (hr.bound p (hs hp)).1
    have hx := hy p hp
    rw [le_div_iff₀ hp',div_le_iff₀ hp'] at hx
    rw [div_le_iff₀ h₂,le_div_iff₀ h₁]
    constructor <;> linarith only [hx.1,hx.2]
  have hw : (∑ p ∈ S, w p) ≤ (1+η)*(b-a)/(1+a) := by
    refine (hr.harmonic S hs (B/(1+b)) (B/(1+a)) (by positivity)
      (div_le_div_of_nonneg_left hB.le h₁ (by linarith only [hab])) hz).trans ?_
    have hq : B/(1+a)/(B/(1+b)) = (1+b)/(1+a) := by field_simp
    rw [hq]
    refine (add_le_add (Real.log_le_sub_one_of_pos (div_pos h₂ h₁))
      (le_rfl : ε ≤ ε)).trans ?_
    field_simp
    linarith only [he]
  calc
    _ ≤ ∑ p ∈ S, w p * (u/(B*a/(1+a))+v) := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ((hf p hp).trans ?_)
        (hr.nn p (hs hp))
      refine add_le_add (div_le_div_of_nonneg_left hu (by positivity) ?_) le_rfl
      rw [div_le_iff₀ h₁]
      have hp' := (le_div_iff₀ h₁).mp (hz p hp).2
      linarith only [hp']
    _ = (∑ p ∈ S, w p) * (u/(B*a/(1+a))+v) := by rw [sum_mul]
    _ ≤ (1+η)*(b-a)/(1+a)*(u/(B*a/(1+a))+v) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by field_simp

theorem span_grid {N j : ℕ} (hr : Regular Q z w ε) (hs : S ⊆ Q)
    (hB : 0 < B) (hN : 1 ≤ N) (hN' : N ≤ 2000) (hj : j < 800*N)
    (he : ε ≤ 1/10^14) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : ∀ p ∈ S, z p ≤ B/2)
    (hy : ∀ p ∈ S, ⌊((B-z p)/z p)*N⌋₊ = j)
    (hf : ∀ p ∈ S, f p ≤ u/(B-z p)+v) :
    (∑ p ∈ S, w p * f p) ≤ (1+1/10^6)/(j:ℝ)*u/B + (1+1/10^6)/((j:ℝ)+N)*v := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]
    positivity
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h₀ (p : ℕ) (hp : p ∈ S) : 1 ≤ (B-z p)/z p := by
    have hz := hr.slack.trans_lt (hr.bound p (hs hp)).1
    exact (le_div_iff₀ hz).mpr (by linarith only [hx p hp])
  have hj' : 0 < (j:ℝ) := by
    obtain ⟨p,hp⟩ := hne
    have hl : (N:ℝ) ≤ (B-z p)/z p*N := by
      simpa using mul_le_mul_of_nonneg_right (h₀ p hp) hn.le
    have hl' : N ≤ j := by rw [← hy p hp]; exact Nat.le_floor hl
    exact lt_of_lt_of_le hn (by exact_mod_cast hl')
  have jc : (j:ℝ) + N ≤ 1602000 := by
    exact_mod_cast (show j+N ≤ 1602000 by omega)
  have hb : (j:ℝ)/N ≤ ((j:ℝ)+1)/N := by gcongr; linarith
  have he' : ε*(1+(j:ℝ)/N) ≤ 1/10^6*(((j:ℝ)+1)/N-(j:ℝ)/N) := by
    have h₁ := mul_le_mul_of_nonneg_right he (show 0 ≤ (j:ℝ)+N by positivity)
    field_simp
    linarith only [h₁,jc]
  have hcell (p : ℕ) (hp : p ∈ S) :
      (j:ℝ)/N ≤ (B-z p)/z p ∧ (B-z p)/z p ≤ ((j:ℝ)+1)/N := by
    have ht := h₀ p hp
    rw [div_le_iff₀ hn,le_div_iff₀ hn,← hy p hp]
    exact ⟨Nat.floor_le (mul_nonneg (by linarith only [ht]) hn.le),
      (Nat.lt_floor_add_one _).le⟩
  refine (span hr hs hB (div_pos hj' hn) hb he' hu hv hcell hf).trans_eq ?_
  have h₁ : ((j:ℝ)+1)/N-(j:ℝ)/N = 1/(N:ℝ) := by ring
  have h₂ : 1+(j:ℝ)/N = ((j:ℝ)+N)/N := by field_simp; ring
  rw [h₁,h₂]
  field_simp


theorem grid {N lo hi : ℕ} {u v : ℕ → ℝ} (hr : Regular Q z w ε) (hs : S ⊆ Q)
    (hB : 0 < B) (hN : 1 ≤ N) (hN' : N ≤ 2000) (hhi : hi ≤ 800*N)
    (he : ε ≤ 1/10^14) (hu : ∀ j ∈ Ico lo hi, 0 ≤ u j)
    (hv : ∀ j ∈ Ico lo hi, 0 ≤ v j)
    (hx : ∀ p ∈ S, z p ≤ B/2)
    (hy : ∀ p ∈ S, lo ≤ ⌊((B-z p)/z p)*N⌋₊ ∧ ⌊((B-z p)/z p)*N⌋₊ < hi)
    (hf : ∀ p ∈ S, f p ≤ u ⌊((B-z p)/z p)*N⌋₊/(B-z p)+v ⌊((B-z p)/z p)*N⌋₊) :
    (∑ p ∈ S, w p * f p) ≤
      (∑ j ∈ Ico lo hi, (1+1/10^6)/(j:ℝ)*u j)/B +
      ∑ j ∈ Ico lo hi, (1+1/10^6)/((j:ℝ)+N)*v j := by
  let idx (p : ℕ) := ⌊((B-z p)/z p)*N⌋₊
  have hm : ∀ p ∈ S, idx p ∈ Ico lo hi := fun p hp => mem_Ico.mpr (hy p hp)
  rw [← sum_fiberwise_of_maps_to hm (fun p => w p * f p),sum_div,← sum_add_distrib]
  refine sum_le_sum fun j hj => span_grid hr
    (fun p hp => hs (mem_filter.mp hp).1) hB hN hN' ((mem_Ico.mp hj).2.trans_le hhi)
    he (hu j hj) (hv j hj) (fun p hp => hx p (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2) ?_
  intro p hp
  obtain ⟨hp,hj'⟩ := mem_filter.mp hp
  rw [← hj']
  exact hf p hp

end WangS3.Kernel

end
end

section

/-! Each nonempty subset is grouped by its largest prime. Erasing this prime
gives an injective map on its group, and the ordered label list loses its head. -/
noncomputable section
namespace WangS3.Kernel
open Finset WangSieve Dyadic2k.RI

variable {z w : ℕ → ℝ} {s t : Finset ℕ} {p : ℕ} {J : Finset (Finset ℕ)}
  {F : Finset ℕ → ℝ}

def labels (z : ℕ → ℝ) (s : Finset ℕ) : List ℝ :=
  (List.finRange s.card).map (fun i => z (descendingTuple s rfl i))

theorem labels_of {r : ℕ} (z : ℕ → ℝ) (hs : s.card = r) :
    labels z s = (List.finRange r).map (fun i => z (descendingTuple s hs i)) := by
  subst r
  rfl

@[simp] theorem labels_empty (z : ℕ → ℝ) : labels z ∅ = [] := by simp [labels]

theorem labels_insert (z : ℕ → ℝ) (h : ∀ q ∈ s, q < p) :
    labels z (insert p s) = z p :: labels z s := by
  have hn : p ∉ s := fun hm => lt_irrefl p (h _ hm)
  have hc := card_insert_of_notMem hn
  let f : Fin s.card → ℕ := descendingTuple s rfl
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i.rev
  let g : Fin (s.card+1) → ℕ := Fin.cons p f
  have hg : StrictAnti g := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact fun h => (lt_irrefl _ h).elim
      | succ j => simpa [g] using fun _ : (0:Fin (s.card+1)) < j.succ => h _ (hf j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact fun h => (Fin.not_lt_zero _ h).elim
      | succ j =>
        intro h
        simpa only [g,Fin.cons_succ] using
          (show f j < f i from descending_tuple_anti s rfl (Fin.succ_lt_succ_iff.mp h))
  have hm (i : Fin (s.card+1)) : g i ∈ insert p s := by
    induction i using Fin.cases with
    | zero => simp [g]
    | succ i => exact (show g i.succ = f i by simp [g]).symm ▸ mem_insert_of_mem (hf i)
  have he := descending_tuple_unique hg hc hm
  rw [labels_of z hc,← he,List.finRange_succ]
  simp [labels,g,f,Function.comp_def]

def peak (s : Finset ℕ) := if h : s.Nonempty then s.max' h else 0

def heads (J : Finset (Finset ℕ)) : Finset ℕ := (J.erase ∅).image peak

def children (J : Finset (Finset ℕ)) (p : ℕ) : Finset (Finset ℕ) :=
  ((J.erase ∅).filter fun s => peak s = p).image (fun s => s.erase p)

theorem peak_mem (h : s ≠ ∅) : peak s ∈ s := by
  have h' := nonempty_iff_ne_empty.mpr h
  rw [peak,dite_eq_left h']
  exact max'_mem s h'

theorem le_peak (hq : p ∈ s) : p ≤ peak s := by
  have h' : s.Nonempty := ⟨p,hq⟩
  rw [peak,dite_eq_left h']
  exact le_max' s p hq

theorem mem_children (ht : t ∈ children J p) :
    insert p t ∈ J ∧ ∀ q ∈ t, q < p := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨hs',rfl⟩ := mem_filter.mp hs
  obtain ⟨hne,hJ⟩ := mem_erase.mp hs'
  rw [insert_erase (peak_mem hne)]
  refine ⟨hJ,fun q hq => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hq
  exact lt_of_le_of_ne (le_peak h₂) h₁

theorem head_child (hp : p ∈ heads J) : ∃ t, t ∈ children J p := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨hs,rfl⟩)⟩

def pay (w : ℕ → ℝ) (F : Finset ℕ → ℝ) (J : Finset (Finset ℕ)) :=
  ∑ s ∈ J, F s * ∏ q ∈ s, w q

theorem pay_children (w : ℕ → ℝ) (F : Finset ℕ → ℝ) (J : Finset (Finset ℕ)) :
    pay w F (J.erase ∅) =
      ∑ p ∈ heads J, w p * pay w (fun t => F (insert p t)) (children J p) := by
  have hm (s : Finset ℕ) (hs : s ∈ J.erase ∅) : peak s ∈ heads J := mem_image_of_mem _ hs
  unfold pay
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun p _ => ?_
  have h (s : Finset ℕ) (hs : s ∈ (J.erase ∅).filter fun s => peak s = p) : p ∈ s := by
    obtain ⟨hs',rfl⟩ := mem_filter.mp hs
    exact peak_mem (mem_erase.mp hs').1
  have hinj : Set.InjOn (fun s : Finset ℕ => s.erase p)
      (↑((J.erase ∅).filter fun s => peak s = p)) := by
    intro s hs t ht he
    simpa [insert_erase (h _ hs),insert_erase (h _ ht)] using
      congrArg (fun u : Finset ℕ => insert p u) he
  rw [children,sum_image hinj,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [insert_erase (h s hs),← mul_prod_erase s w (h s hs)]
  ring

end WangS3.Kernel

end
end

section

/-! Adapted from the ordered subset argument in the single-mark work.
Here the first decision is a square test, and the total level may reach 0.6. -/
noncomputable section
namespace WangS2.Kernel
open Finset WangS3.Kernel WangS7.Poly.Transfer

variable {N l : ℕ} {U V : ℕ → ℕ → ℝ} {G H : ℕ → ℝ}
  {Q S : Finset ℕ} {z w f : ℕ → ℝ} {ε B a x : ℝ}

def state (N : ℕ) (B a : ℝ) := ⌊(B/a)*N⌋₊

def Step (l : ℕ) (B a x : ℝ) : Prop :=
  77/100000 ≤ x ∧ x ≤ a ∧ (if Even l then (3:ℝ) else 2)*x ≤ B

def toll (N : ℕ) (G H : ℕ → ℝ) (l : ℕ) (B a : ℝ) : ℝ :=
  (if stop l then G (state N B a) else 0)/B +
    (if stop l then H (state N B a) else 0)

def cost (N : ℕ) (U V : ℕ → ℕ → ℝ) (l : ℕ) (B a : ℝ) : ℝ :=
  U (grade l) (state N B a) / B + V (grade l) (state N B a)

theorem state_mem (hn : 1 ≤ N) (hb : 77/100000 ≤ a) (ha : a ≤ B)
    (hB : B ≤ 3/5) : state N B a ∈ Ico N (800*N) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha' : 0 < a := by linarith only [hb]
  have h₁ : 1 ≤ B/a := (one_le_div ha').mpr ha
  have h₂ : B/a < 800 := (div_lt_iff₀ ha').mpr (by linarith only [hb,hB])
  refine mem_Ico.mpr ⟨Nat.le_floor ?_,(Nat.floor_lt (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans h₁) hn'.le)).mpr ?_⟩
  · simpa using mul_le_mul_of_nonneg_right h₁ hn'.le
  · push_cast
    exact mul_lt_mul_of_pos_right h₂ hn'

theorem Step.half (h : Step l B a x) : x ≤ B/2 := by
  have h' := h.2.2
  split at h' <;> linarith only [h',h.1]

theorem Step.interval (h : Step l B a x) (hn : 1 ≤ N) (hB : B ≤ 3/5) :
    start N l (state N B a) ≤ state N (B-x) x ∧ state N (B-x) x < 800*N := by
  have hx : 0 < x := by linarith only [h.1]
  have ha := hx.trans_le h.2.1
  have hh := h.half
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm := mem_Ico.mp (state_mem hn h.1 (by linarith : x ≤ B-x) (by linarith))
  refine ⟨max_le ?_ (Nat.sub_le_iff_le_add.mpr ?_),hm.2⟩
  · by_cases he : Even l
    · rw [ite_eq_left he]
      have h' := h.2.2
      rw [ite_eq_left he] at h'
      apply Nat.le_floor
      push_cast
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mpr (by linarith only [h'])) hn'.le
    · rw [ite_eq_right he,one_mul]
      exact hm.1
  · have h₀ : B/a ≤ (B-x)/x + 1 := by
      rw [div_add_one hx.ne',sub_add_cancel]
      exact div_le_div_of_nonneg_left (by linarith) hx h.2.1
    have h₁ : (B/a)*N ≤ (B-x)/x*N+N := by
      simpa [add_mul] using mul_le_mul_of_nonneg_right h₀ hn'.le
    unfold state
    rw [← Nat.floor_add_natCast (show 0 ≤ (B-x)/x*N by
      exact mul_nonneg (div_nonneg (by linarith) hx.le) hn'.le) N]
    exact Nat.floor_le_floor h₁

theorem transition (hr : Regular Q z w ε) (hs : S ⊆ Q)
    (he : ε ≤ 1/10^14) (hp : Potential N U V G H)
    (hb : 77/100000 ≤ a) (ha : a ≤ B) (hB : B ≤ 3/5)
    (hx : ∀ p ∈ S, Step l B a (z p))
    (hf : ∀ p ∈ S, f p ≤ cost N U V (l+1) (B-z p) (z p)) :
    toll N G H l B a + (∑ p ∈ S, w p * f p) ≤ cost N U V l B a := by
  have hB' : 0 < B := by linarith only [hb,ha]
  have hj := state_mem hp.pos hb ha hB
  have h₁ := grid (u := U (grade (l+1))) (v := V (grade (l+1)))
    (lo := start N l (state N B a)) hr hs hB' hp.pos hp.cap le_rfl he
    (fun j _ => hp.u _ j) (fun j _ => hp.v _ j)
    (fun p h => (hx p h).half) (fun p h => (hx p h).interval hp.pos hB) hf
  have h₂ := div_le_div_of_nonneg_right (hp.first l _ hj) hB'.le
  rw [add_div] at h₂
  unfold toll cost
  linarith only [h₁,h₂,hp.second l _ hj]

def Path (N : ℕ) (G H : ℕ → ℝ) : ℕ → ℝ → ℝ → List ℝ → ℝ → Prop
  | l, B, a, [], u => stop l ∧ u ≤ toll N G H l B a
  | l, B, a, x::xs, u => Step l B a x ∧ Path N G H (l+1) (B-x) x xs u


variable {J : Finset (Finset ℕ)} {F : Finset ℕ → ℝ}

theorem account_paths (hr : Regular Q z w ε) (he : ε ≤ 1/10^14)
    (hp : Potential N U V G H)
    (hb : 77/100000 ≤ a) (ha : a ≤ B) (hB : B ≤ 3/5)
    (hs : ∀ s ∈ J, s ⊆ Q)
    (hpath : ∀ s ∈ J, Path N G H l B a (labels z s) (F s))
    (n : ℕ) (hn : ∀ s ∈ J, s.card ≤ n) :
    pay w F J ≤ cost N U V l B a := by
  induction n using Nat.strong_induction_on generalizing l B a J F with
  | ind n ih =>
    have h₀ : pay w F J ≤ toll N G H l B a + pay w F (J.erase ∅) := by
      by_cases h : ∅ ∈ J
      · have hf := hpath ∅ h
        rw [labels_empty,Path] at hf
        unfold pay
        rw [← add_sum_erase J _ h,prod_empty,mul_one]
        exact add_le_add hf.2 le_rfl
      · rw [erase_eq_of_notMem h]
        refine le_add_of_nonneg_left ?_
        have hB₀ : 0 < B := by linarith only [hb,ha]
        unfold toll
        split
        · exact add_nonneg (div_nonneg (hp.g _) hB₀.le) (hp.h _)
        · simp
    have h₁ : heads J ⊆ Q := by
      intro p hx
      obtain ⟨t,ht⟩ := head_child hx
      exact hs _ (mem_children ht).1 (mem_insert_self _ _)
    have h₂ (p : ℕ) (hx : p ∈ heads J) : Step l B a (z p) := by
      obtain ⟨t,ht⟩ := head_child hx
      obtain ⟨hJ,hl⟩ := mem_children ht
      have h := hpath _ hJ
      rw [labels_insert z hl,Path] at h
      exact h.1
    rw [pay_children] at h₀
    refine h₀.trans (transition hr h₁ he hp hb ha hB h₂ ?_)
    intro p hx
    have hx' := h₂ p hx
    have hc (t : Finset ℕ) (ht : t ∈ children J p) : t.card < n := by
      obtain ⟨hJ,hl⟩ := mem_children ht
      have h := hn _ hJ
      rw [card_insert_of_notMem (show p ∉ t from fun hp => lt_irrefl p (hl _ hp))] at h
      exact h
    have hpos : 0 < n := by
      obtain ⟨t,ht⟩ := head_child hx
      exact (Nat.zero_le _).trans_lt (hc t ht)
    refine ih (n-1) (by omega) hx'.1 (by linarith only [hx'.half] : z p ≤ B-z p)
      (by linarith only [hB,hx'.1]) ?_ ?_ ?_
    · intro t ht
      exact (subset_insert p t).trans (hs _ (mem_children ht).1)
    · intro t ht
      obtain ⟨hJ,hl⟩ := mem_children ht
      have h := hpath _ hJ
      rw [labels_insert z hl,Path] at h
      exact h.2
    · intro t ht
      have := hc t ht
      omega

end WangS2.Kernel
end

end
