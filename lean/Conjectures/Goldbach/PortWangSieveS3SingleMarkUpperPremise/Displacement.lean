import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Masks
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Mass
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Measure
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Reimbursement
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Restoration
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Feasible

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

/-! The threshold argument adapts esieve.Follow from the single-mark third band
(Goldbach-Proofs, Apache-2.0, revision f600e1b8), with a finer uniform rounding bound. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

theorem lower_tag {p : ℕ} (hk : 1000000000 ≤ k) (hu : N ≤ 2^k) (hN : 1 < N)
    (hp : p ≠ 0) : (N:ℝ)^(bin k p-1/1000000000) ≤ p := by
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hkR : (1000000000:ℝ) ≤ k := by exact_mod_cast hk
  have hkr : (0:ℝ) < k := by linarith
  have hl : bin k p ≤ ((Nat.log 2 p + 1 : ℕ):ℝ) / k := min_le_right _ _
  rw [le_div_iff₀ hkr,Nat.cast_add,Nat.cast_one] at hl
  calc
    _ ≤ (N:ℝ)^(((Nat.log 2 p:ℕ):ℝ)/k) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
      rw [le_div_iff₀ hkr]
      linarith only [hkR,hl]
    _ ≤ (((2^k:ℕ):ℝ))^(((Nat.log 2 p:ℕ):ℝ)/k) :=
      Real.rpow_le_rpow (by positivity) hn (by positivity)
    _ ≤ (p:ℝ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_div_cancel₀ _ hkr.ne',Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 hp

theorem cube_bound {p : ℕ} {c : ℝ} (hk : 1000000000 ≤ k) (hu : N ≤ 2^k) (hN : 1 < N)
    (hs : S ⊆ largeQ η N) (hc : S.card ≤ 1000)
    (ht : 58250/100000 ≤ b j + (∑ q ∈ S, bin k q) + 3*c)
    (hp : p ∈ largeQ η N) (hn : p ∉ band η c N) :
    ⌊(N:ℝ)^(d j)⌋₊ ≤ S.prod id * p^3 := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hp' : (N:ℝ)^c ≤ p := by
    obtain ⟨h,o,n,v,_⟩ := band_mem.mp hp
    exact le_of_not_ge (fun t => hn (band_mem.mpr ⟨h,o,n,v,t⟩))
  have hs' : (N:ℝ)^(∑ q ∈ S, (bin k q - 1/1000000000)) ≤ (S.prod id:ℕ) := by
    rw [Nat.cast_prod, Real.rpow_sum_of_pos (by linarith)]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun q hq => lower_tag hk hu hN (band_info (hs hq)).1.ne_zero)
  have h' : (N:ℝ)^(d j) ≤ ((S.prod id * p^3:ℕ):ℝ) := by
    push_cast only [Nat.cast_mul,Nat.cast_pow]
    refine le_trans ?_ (mul_le_mul hs' (pow_le_pow_left₀ (by positivity) hp' 3)
      (by positivity) (by positivity))
    rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ N), ←Real.rpow_add (by linarith : (0:ℝ) < N)]
    apply Real.rpow_le_rpow_of_exponent_le h1
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    have hc' : (S.card:ℝ) ≤ 1000 := by exact_mod_cast hc
    unfold d
    linarith only [ht,hc']
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(d j))).trans h'

theorem desc_set (hc : S.card = r) : univ.image (descendingTuple S hc) = S := by
  have hs : univ.image (descendingTuple S hc) ⊆ S := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact S.orderEmbOfFin_mem hc i.rev
  exact eq_of_subset_of_card_le hs (by rw [Slices.card_image (descending_tuple_anti S hc),hc])

theorem desc_sum (k : ℕ) (S : Finset ℕ) : (desc k S).sum = ∑ p ∈ S, bin k p := by
  have he := sum_image (f:=bin k) (s:=univ) (descending_tuple_anti S rfl).injective.injOn
  rw [desc_set] at he
  rw [he,desc,← List.ofFn_eq_map,List.sum_ofFn]

theorem desc_mem {p : ℕ} (hp : p ∈ S) : bin k p ∈ desc k S := by
  have he : p ∈ univ.image (descendingTuple S rfl) := by rwa [desc_set]
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

structure Allow (s c : ℝ) (m : ℝ) (ys : List ℝ) : Prop where
  size : ys.length ≤ 1000
  high : m + ys.sum + s ≤ 58249/100000
  low : 58250/100000 ≤ m + ys.sum + 3*c
  large : ∀ w ∈ ys, c + 1/10000000 ≤ w

theorem fits_of_allow {t : Tariff} (hk : 1000000000 ≤ k) (hu : N ≤ 2^k) (hN : 1 < N)
    (h : ∀ j < nGrid, ∀ S, t.row k (b j) S → Allow t.d t.c (b j) (desc k S)) :
    t.Fits η k N := by
  intro j hj S hs hr
  obtain ⟨hl,hm,hc,hp⟩ := h j hj S hr
  rw [desc_length] at hl
  rw [desc_sum] at hm hc
  refine ⟨?_,fun p hq hn => cube_bound hk hu hN hs hl hc hq hn,?_⟩
  · intro p hq
    apply lt_of_lt_of_le _ (lower_tag hk hu hN (band_info (hs hq)).1.ne_zero)
    apply Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN)
    linarith only [hp _ (desc_mem hq)]
  apply Nat.le_floor
  rw [Nat.cast_prod]
  have h₀ : (1:ℝ) ≤ (↑(2^k:ℕ):ℝ) := by norm_cast; exact Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ ∏ p ∈ S, (↑(2^k:ℕ):ℝ)^bin k p := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp' => ?_
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact bin_covers (by omega) ((band_mem.mp (hs hp')).2.2.2.2.trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
    _ ≤ _ := by
      rw [← Real.rpow_sum_of_pos (by linarith : (0:ℝ) < (↑(2^k:ℕ):ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le h₀ (by linarith only [hm])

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

/-! Each obstruction is charged in a unique interval of width one millionth. The continuation cutoff and the replacement level use opposite endpoints. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

structure Zone where
  size : ℕ
  mask : ℝ → List ℝ → Prop
  depth : ℝ → ℝ

def slot (P : ℝ) := ⌊1000000 * P⌋₊
def lo (P : ℝ) := (slot P:ℝ)/1000000

theorem tight_round {P : ℝ} (hp : 0 ≤ P) : lo P ≤ P ∧ P < lo P + 1/1000000 := by
  have h₁ := Nat.floor_le (by positivity : 0 ≤ 1000000*P)
  have h₂ := Nat.lt_floor_add_one (1000000*P)
  unfold lo slot
  constructor <;> linarith only [h₁,h₂]

theorem round {P : ℝ} (hp : 0 ≤ P) : lo P ≤ P ∧ P < lo P + 1/10000 :=
  ⟨(tight_round hp).1,by linarith only [(tight_round hp).2]⟩

def bandCut (l : ℝ) := (58250/100000-l)/3
def stopCut (d : ℝ) := (d-1/1000000)/3

structure Active (l d : ℝ) : Prop where
  start : 415/1000 ≤ l
  pos : 32/1000000 ≤ d
  cap : d ≤ 14999/100000
  sum : l + d ≤ 582488/1000000

variable {z : Zone} {ys : List ℝ}

def admissible (z : Zone) (i : Fin 1000000) :=
  Active ((i.val:ℝ)/1000000) (z.depth ((i.val:ℝ)/1000000))
abbrev Cell (z : Zone) := {i : Fin 1000000 // admissible z i}

def left (i : Cell z) : ℝ := (i.val.val:ℝ)/1000000
theorem active (i : Cell z) : Active (left i) (z.depth (left i)) := i.property

structure Region (z : Zone) (m : ℝ) (ys : List ℝ) : Prop where
  length : ys.length = z.size
  pos : 0 < ys.length
  parity : Even ys.length
  lower : 9/100 ≤ m
  upper : m ≤ 25/128
  data : UpperData (5825/10000-m) id ys
  minimum : 77/100000 < term id ys (ys.length-1)
  edge : 58270/100000 ≤ m + ys.sum + 2*term id ys (ys.length-1)
  mark : z.mask m ys
  ok : Active (lo (m+ys.sum)) (z.depth (lo (m+ys.sum)))

def fee (z : Zone) (i : Cell z) : Tariff :=
  ⟨z.depth (left i),stopCut (z.depth (left i)),bandCut (left i),
   fun k m S => Region z m (desc k S) ∧ slot (m+(desc k S).sum) = i.val.val⟩

theorem fee_valid (i : Cell z) : (fee z i).Valid := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := active i
  simp only [Tariff.Valid,fee,stopCut,bandCut]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

theorem active_bounds {l d : ℝ} (h : Active l d) : l ≤ 1 := by
  linarith only [h.sum,h.pos]

theorem Region.toRow (h : Region z m (desc k S)) : ∃ i, (fee z i).row k m S := by
  have hl := h.ok
  have hu : slot (m+(desc k S).sum) < 1000000 := by
    have hh := hl.sum
    have he := hl.pos
    unfold lo at hh he
    exact_mod_cast (show (slot (m+(desc k S).sum):ℝ) < 1000000 by linarith only [hh,he])
  exact ⟨⟨⟨_,hu⟩,hl⟩,h,rfl⟩

theorem Region.small (h : Region z m ys) {w : ℝ} (hw : w ∈ ys) :
    77/100000 < w := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have hh := h.data.mono (show i ≤ ys.length-1 by omega)
  rw [term_eq hi,id_eq] at hh
  exact h.minimum.trans_le hh

theorem Region.square (h : Region z m ys) :
    m + ys.sum + term id ys (ys.length-1) ≤ 5825/10000 := by
  have he : ys.length = ys.length-1+1 := by have := h.pos; omega
  have hh : acc id ys (ys.length-1+1) = ys.sum := by
    rw [← he,acc,List.take_length]
    simp [mass]
  rw [acc_succ] at hh
  linarith only [hh,h.data.square (ys.length-1)]

theorem Region.size (h : Region z m ys) : ys.length ≤ 1000 := by
  have hb : (ys.length:ℝ)*(77/100000) ≤ ys.sum := by
    have hall : ∀ w ∈ ys, 77/100000 ≤ w := fun _ hw => (h.small hw).le
    clear h
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hall y List.mem_cons_self,
        ih (fun w hw => hall w (List.mem_cons_of_mem y hw))]
  exact_mod_cast (show (ys.length:ℝ) ≤ 1000 by
    linarith only [hb,h.lower,h.square,h.minimum])

theorem Region.nonneg (h : Region z m ys) : 0 ≤ m + ys.sum := by
  have hh := h.ok.start
  by_contra! hn
  rw [lo,slot,Nat.floor_of_nonpos (by linarith only [hn] : 1000000*(m+ys.sum) ≤ 0)] at hh
  norm_num at hh

theorem Region.allow (h : Region z m ys) :
    Allow (z.depth (lo (m+ys.sum))) (bandCut (lo (m+ys.sum))) m ys := by
  obtain ⟨hl,hu⟩ := tight_round h.nonneg
  refine ⟨h.size,by linarith only [hu,h.ok.sum],?_,?_⟩
  · unfold bandCut
    linarith only [hl]
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have hh := h.data.mono (show i ≤ ys.length-1 by omega)
  rw [term_eq hi,id_eq] at hh
  unfold bandCut
  linarith only [hu,hh,h.edge,h.minimum]

theorem fee_fits (hk : 1000000000 ≤ k) (hu : N ≤ 2^k) (hN : 1 < N)
    (i : Cell z) : (fee z i).Fits η k N := by
  apply fits_of_allow hk hu hN
  intro j _ S h
  have he : left i = lo (b j + (desc k S).sum) := by rw [lo,h.2]; rfl
  simp only [fee,he]
  exact h.1.allow

end WangS3.Slices
end

end

section

/-! All overlapping regions share a single rule for the earliest cut. The extra grid coordinate is unique within each region. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

variable {ι : Type} {Z : ι → Zone}

abbrev Rows (Z : ι → Zone) := Σ u, Cell (Z u)
def fees (Z : ι → Zone) (i : Rows Z) := fee (Z i.1) i.2

def bad (Z : ι → Zone) : BadFamily := fun k m _ S => ∃ u, Region (Z u) m (desc k S)

theorem stable (Z : ι → Zone) (k : ℕ) : StableAt (fees Z) (bad Z) k := by
  refine ⟨fun j _ _ => desc_invariant k (fun ys => ∃ u, Region (Z u) (b j) ys),?_⟩
  rintro j _ ⟨u,i⟩
  exact desc_invariant k (fun ys => Region (Z u) (b j) ys ∧ slot (b j+ys.sum) = i.val.val)

theorem parity (Z : ι → Zone) (k : ℕ) : EvenCells (bad Z) k := by
  rintro j _ _ S ⟨u,h⟩
  simpa only [desc_length] using h.parity

theorem nonempty (Z : ι → Zone) (k : ℕ) : NonemptyCells (bad Z) k := by
  rintro j _ _ S ⟨u,h⟩
  exact Finset.card_pos.mp (by simpa only [desc_length] using h.pos)

theorem covers (Z : ι → Zone) (k : ℕ) : Covers (bad Z) (fees Z) k := by
  rintro j _ _ S ⟨u,h⟩
  obtain ⟨i,hi⟩ := h.toRow
  exact ⟨⟨u,i⟩,hi⟩

theorem valid (i : Rows Z) : (fees Z i).Valid := fee_valid i.2

theorem cap (i : Rows Z) : (fees Z i).d ≤ 14999/100000 := (active i.2).cap

theorem all_fit (Z : ι → Zone) :
    ∀ᶠ k in atTop, ∀ N : ℕ, 1 < N → N ≤ 2^k → ∀ η, ∀ l, (fees Z l).Fits η k N := by
  filter_upwards [eventually_ge_atTop 1000000000] with k hk N hN hu η l
  exact fee_fits hk hu hN l.2

def Free (Z : ι → Zone) (m : ℝ) (ys : List ℝ) : Prop :=
  ∀ n, 0 < n → n ≤ ys.length → ∀ u, ¬ Region (Z u) m (ys.take n)

theorem free (hx : StrictAnti x) (h : ¬ Covered (bad Z k m) (univ.image x)) :
    Free Z m (desc k (univ.image x)) := by
  rintro (_|n) hn hu u hb
  · omega
  rw [desc_length,Slices.card_image hx] at hu
  let i : Fin r := ⟨n,hu⟩
  apply h
  exact ⟨x i,mem_image_of_mem x (mem_univ i),0,u,by rw [desc_take k hx]; exact hb⟩

theorem first_free (hx : StrictAnti x) (h : First (bad Z k m) (univ.image x)) :
    Free Z m ((desc k (univ.image x)).take (r-1)) := by
  rintro (_|n) hn hu u hb
  · omega
  rw [List.length_take,desc_length,Slices.card_image hx] at hu
  have hnr : n+1 < r := by omega
  rw [List.take_take,min_eq_left (by omega : n+1 ≤ r-1)] at hb
  let i : Fin r := ⟨n,hnr.le⟩
  have he := h (x i) (mem_image_of_mem x (mem_univ i)) 0
    ⟨u,by rw [desc_take k hx]; exact hb⟩
  rw [down_eq hx] at he
  have hc := congrArg Finset.card he
  rw [Slices.card_image (down_anti hx i),Slices.card_image hx] at hc
  exact hnr.ne hc

def Shield (Z : ι → Zone) : Prop :=
  ∀ {α : Type} {v : α → ℝ} {xs : List α} {m ν : ℝ},
    9/100 ≤ m → m ≤ 25/128 → 333/1000 ≤ ν → ν ≤ 1/2 →
    UpperData (5825/10000-m) v xs → Free Z m (xs.map v) → Packed v xs m ν

def Fixable (z : Zone) : Prop :=
  ∀ {α : Type} {v : α → ℝ} {xs ys : List α} {m ν : ℝ},
    333/1000 ≤ ν → ν ≤ 1/2 → Region z m (xs.map v) →
    Packed v (xs.take (xs.length-1)) m ν → UpperData (5825/10000-m) v xs →
    UpperData (z.depth (lo (m+mass v xs))+1/1000000) v ys →
    (∀ p ∈ ys, v p ≤ 5/100) → Flexible v (xs ++ ys) m ν

theorem retained (hs : Shield Z) (k : ℕ) : Retained (bad Z) k := by
  intro j hj ν hn hv r x hx he
  dsimp only
  intro hd _ _
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  apply Packed.flexible
  refine hs (ha.trans hb.le) hc hn hv hd ?_
  simpa only [image_desc k hx] using free hx he

theorem repaired (hs : Shield Z) (hfix : ∀ u, Fixable (Z u)) (k : ℕ) :
    Repaired (fees Z) (bad Z) k := by
  rintro j hj ⟨u,i⟩ ν hn hv α v xs ys ⟨r,x,hx,hc,he⟩ hd hr hy _ _
  have hw := chosen_original hc
  rw [← image_desc k hx] at he
  have hz : Region (Z u) (b j) (xs.map v) := by rw [he]; exact hw.1
  have hil : lo (b j + mass v xs) = left i := by
    rw [mass,he,lo,hw.2]
    rfl
  refine hfix u hn hv hz ?_ hd (by rw [hil]; exact hr) hy
  apply hs hz.lower hz.upper hn hv (truncated hd _)
  have hl : xs.length = r := by
    simpa only [List.length_map,desc_length,Slices.card_image hx] using congrArg List.length he
  rw [List.map_take,hl,he]
  exact first_free hx hc.2.1

end WangS3.Slices
end

end

section

/-! The first two possible lengths use a coarser replacement on the narrow cells. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

def deep (l : ℝ) := 56479/100000-l
def light (_l : ℝ) := (1899:ℝ)/1000000
def tiny (_l : ℝ) := (399:ℝ)/1000000

def upperFour : Zone := ⟨4,fun m ys => HighFour id ys m,deep⟩
def lowerFour : Zone := ⟨4,fun m ys => LowFour id ys m,light⟩
def thinSix (i : Fin 3) : Zone :=
  ⟨6,fun m ys => Obstruction id ys m 5 ∧ Slim id ys m i,light⟩
def broadSix (i : Fin 8) : Zone :=
  ⟨6,fun m ys => Obstruction id ys m 5 ∧ ¬ HighFour id ys m ∧ ¬ LowFour id ys m ∧
      (∀ t, ¬ Slim id ys m t) ∧ Six id ys m i,deep⟩

abbrev Short := (Fin 2) ⊕ (Fin 3 ⊕ Fin 8)
def short : Short → Zone
  | .inl i => if i=0 then upperFour else lowerFour
  | .inr (.inl i) => thinSix i
  | .inr (.inr i) => broadSix i

theorem active_deep {p : ℝ} (hl : 42/100 ≤ p) (hu : p ≤ 564/1000) :
    Active (lo p) (deep (lo p)) := by
  obtain ⟨h₁,h₂⟩ := round (by linarith only [hl] : 0 ≤ p)
  unfold deep
  constructor <;> linarith only [h₁,h₂,hl,hu]

theorem active_light {p : ℝ} (hl : 42/100 ≤ p) (hu : p ≤ 579/1000) :
    Active (lo p) (light (lo p)) := by
  obtain ⟨h₁,h₂⟩ := round (by linarith only [hl] : 0 ≤ p)
  unfold light
  constructor <;> linarith only [h₁,h₂,hl,hu]

theorem active_tiny {p : ℝ} (hl : 42/100 ≤ p) (hu : p ≤ 5818/10000) :
    Active (lo p) (tiny (lo p)) := by
  obtain ⟨h₁,h₂⟩ := round (by linarith only [hl] : 0 ≤ p)
  unfold tiny
  constructor <;> linarith only [h₁,h₂,hl,hu]

theorem make_region {z : Zone} {i : ℕ} (hm : 9/100 ≤ m) (hu : m ≤ 25/128)
    (h : UpperData (5825/10000-m) v xs) (hi : i < xs.length)
    (he : Even (i+1)) (hn : i+1 = z.size)
    (hl : 77/100000 < term v xs i)
    (hr : 58270/100000 ≤ m + acc v xs (i+1) + 2*term v xs i)
    (hb : z.mask m ((xs.take (i+1)).map v))
    (ha : Active (lo (m + acc v xs (i+1))) (z.depth (lo (m + acc v xs (i+1))))) :
    Region z m ((xs.map v).take (i+1)) := by
  rw [← List.map_take]
  have hlen : ((xs.take (i+1)).map v).length = i+1 := by
    rw [List.length_map,List.length_take,min_eq_left hi]
  refine ⟨hlen.trans hn,by omega,by rw [hlen]; exact he,hm,hu,data_labels (truncated h _),
    ?_,?_,hb,ha⟩
  · rw [hlen,Nat.add_sub_cancel,term_labels,term_take_in (Nat.lt_succ_self i)]
    exact hl
  rw [hlen,Nat.add_sub_cancel,term_labels,term_take_in (Nat.lt_succ_self i)]
  exact hr

theorem cut_obstruction {z : Zone} {i : ℕ} (hm : 9/100 ≤ m) (hu : m ≤ 25/128)
    (h : UpperData (5825/10000-m) v xs) (hi : i < xs.length)
    (he : Even (i+1)) (hn : i+1 = z.size) (ho : Obstruction v xs m i)
    (hb : z.mask m ((xs.take (i+1)).map v))
    (ha : Active (lo (m + acc v xs (i+1))) (z.depth (lo (m + acc v xs (i+1))))) :
    Region z m ((xs.map v).take (i+1)) := by
  refine make_region hm hu h hi he hn (last_lower h ho) ?_ hb ha
  unfold Obstruction at ho
  rw [acc_succ]
  linarith only [ho,h.pos i]

theorem cut_four_high (hm : 9/100 ≤ m) (hu : m ≤ 25/128)
    (h : UpperData (5825/10000-m) v xs) (hi : 3 < xs.length) (hb : HighFour v xs m) :
    Region upperFour m ((xs.map v).take 4) := by
  have ha := h.mono (show 0 ≤ 3 by decide)
  have hc := h.mono (show 1 ≤ 3 by decide)
  have hd := h.mono (show 2 ≤ 3 by decide)
  have he : 42/100 ≤ m + acc v xs 4 := by
    simp only [acc_succ,acc_zero]
    linarith only [hm,hb.2,ha,hc,hd]
  refine make_region hm hu h hi (by decide) rfl (by linarith only [hb.2])
    (by linarith only [he,hb.2]) ?_ (active_deep he ?_)
  · change HighFour id _ _
    rw [HighFour,term_labels,term_take_in (show 3 < 3+1 by decide)]
    exact hb
  rw [acc_succ]
  linarith only [h.square 3,hb.2]

theorem cut_four_low (hm : 9/100 ≤ m) (hu : m ≤ 25/128)
    (h : UpperData (5825/10000-m) v xs) (hi : 3 < xs.length) (hb : LowFour v xs m) :
    Region lowerFour m ((xs.map v).take 4) := by
  have hl := (low_four h hu hb).2.2
  have he : 499835/1000000 ≤ m + acc v xs 4 := by
    unfold LowFour at hb
    simp only [acc_succ,acc_zero]
    linarith only [hb,h.mono (show 0 ≤ 3 by decide)]
  refine make_region hm hu h hi (by decide) rfl (by linarith only [hl])
    (by linarith only [he,hl]) ?_ (active_light (by linarith only [he]) ?_)
  · change LowFour id _ _
    rw [LowFour,term_labels,term_take_in (show 1 < 3+1 by decide),
      term_take_in (show 2 < 3+1 by decide),term_take_in (show 3 < 3+1 by decide)]
    exact hb
  rw [acc_succ]
  linarith only [h.square 3,hl]

end WangS3.Slices
end

end

section

/-! The cube comparison also holds before taking an integer cutoff.
The loss from all dyadic labels is at most one millionth. -/
noncomputable section
namespace WangS3
open Finset Filter WangSieve
open WangS1 (bin)

namespace Slices

theorem sharp {z : Zone} {k N : ℕ} {η : ℝ}
    (hk : 1000000000 ≤ k) (hu : N ≤ 2^k) (hN : 1 < N) (i : Cell z) :
    (fee z i).Sharp η k N := by
  intro j _ S hs hr
  have he : left i = lo (b j + (desc k S).sum) := by rw [lo,hr.2]; rfl
  have ht : 58250/100000 ≤ b j + (∑ p ∈ S, bin k p) + 3*(fee z i).c := by
    rw [← desc_sum]
    change _ ≤ _ + 3 * bandCut (left i)
    rw [he]
    exact hr.1.allow.low
  have hc : S.card ≤ 1000 := by simpa only [desc_length] using hr.1.size
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  have hs' : (N:ℝ)^(∑ q ∈ S, (bin k q - 1/1000000000)) ≤ (S.prod id:ℕ) := by
    rw [Nat.cast_prod,Real.rpow_sum_of_pos (by linarith)]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun q hq => lower_tag hk hu hN (band_info (hs hq)).1.ne_zero)
  refine (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(d j))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs' (by positivity))
  rw [← Real.rpow_add (by linarith : (0:ℝ) < N)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hc' : (S.card:ℝ) ≤ 1000 := by exact_mod_cast hc
  unfold d
  linarith only [ht,hc']

theorem all_sharp {ι : Type} (Z : ι → Zone) : ∀ᶠ k : ℕ in atTop,
    ∀ N : ℕ, 1 < N → N ≤ 2^k → ∀ η : ℝ, ∀ l, (fees Z l).Sharp η k N := by
  filter_upwards [eventually_ge_atTop 1000000000] with k hk N hN hu η l
  exact sharp hk hu hN l.2

end Slices
end WangS3
end

end

section

/-! The lower endpoint of the last exponent controls the admissible depth on every six-term cell. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

theorem six_observed (ho : Obstruction v xs m 5) :
    Obstruction id ((xs.take 6).map v) m 5 := by
  rw [Obstruction,acc_labels,term_labels,term_take_in (show 5<6 by decide),
    acc_take_in (show 5 ≤ 6 by decide)]
  exact ho

theorem thin_floor {i : Fin 3} (hc : Slim v xs m i) :
    24/1000 ≤ term v xs 5 := by
  unfold Slim slimMask at hc
  fin_cases i <;> norm_num at hc <;> linarith

set_option maxHeartbeats 650000 in
theorem broad_floor {i : Fin 8}
    (h : UpperData (5825/10000-m) v xs) (hc : Six v xs m i) (hu : m ≤ 25/128)
    (ho : Obstruction v xs m 5) : 185/10000 ≤ term v xs 5 := by
  have h₀ := h.cap 0
  have h₂ := h.cube 2 (by decide)
  have h₄ := h.cube 4 (by decide)
  have h₁ := h.mono (show 0 ≤ 1 by decide)
  have h₃ := h.mono (show 1 ≤ 2 by decide)
  have h₅ := h.mono (show 2 ≤ 3 by decide)
  have h₆ := h.mono (show 3 ≤ 4 by decide)
  have h₇ := h.mono (show 4 ≤ 5 by decide)
  unfold Obstruction at ho
  simp only [acc_succ,acc_zero] at h₂ h₄ ho
  unfold Six sixMask at hc
  fin_cases i <;> norm_num at hc <;>
    linarith only [hc,hu,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,ho]

theorem six_range (h : UpperData (5825/10000-m) v xs) (ho : Obstruction v xs m 5)
    (hl : 185/10000 ≤ term v xs 5) : 42/100 ≤ m + acc v xs 6 ∧ m + acc v xs 6 ≤ 564/1000 := by
  unfold Obstruction at ho
  rw [show 6=5+1 by decide,acc_succ]
  constructor <;> linarith only [ho,hl,h.square 5,h.cap 5]

theorem cut_thin {i : Fin 3} (hm : 9/100 ≤ m) (hu : m ≤ 25/128)
    (h : UpperData (5825/10000-m) v xs) (hi : 5 < xs.length)
    (ho : Obstruction v xs m 5) (hc : Slim v xs m i) :
    Region (thinSix i) m ((xs.map v).take 6) := by
  have hl := thin_floor hc
  have hr := six_range h ho (by linarith only [hl])
  refine cut_obstruction hm hu h hi (by decide) rfl ho ⟨six_observed ho,?_⟩
    (active_light hr.1 (by linarith only [hr.2]))
  rw [Slim,term_labels]
  rw [term_take_in (show 0 < 6 by decide)]
  rw [term_take_in (show 1 < 6 by decide)]
  rw [term_take_in (show 2 < 6 by decide)]
  rw [term_take_in (show 3 < 6 by decide)]
  rw [term_take_in (show 4 < 6 by decide)]
  rw [term_take_in (show 5 < 6 by decide)]
  exact hc

theorem cut_broad {i : Fin 8} (hm : 9/100 ≤ m) (hu : m ≤ 25/128)
    (h : UpperData (5825/10000-m) v xs) (hi : 5 < xs.length)
    (ho : Obstruction v xs m 5) (hh : ¬HighFour v xs m) (hl : ¬LowFour v xs m)
    (ht : ∀ t, ¬Slim v xs m t) (hc : Six v xs m i) :
    Region (broadSix i) m ((xs.map v).take 6) := by
  have hr := six_range h ho (broad_floor h hc hu ho)
  refine cut_obstruction hm hu h hi (by decide) rfl ho ⟨six_observed ho,?_,?_,?_,?_⟩
    (active_deep hr.1 hr.2)
  · rw [HighFour,term_labels,term_take_in (show 3 < 6 by decide)]
    exact hh
  · rw [LowFour,term_labels,term_take_in (show 1 < 6 by decide),
      term_take_in (show 2 < 6 by decide),term_take_in (show 3 < 6 by decide)]
    exact hl
  · intro t
    rw [Slim,term_labels]
    rw [term_take_in (show 0 < 6 by decide)]
    rw [term_take_in (show 1 < 6 by decide)]
    rw [term_take_in (show 2 < 6 by decide)]
    rw [term_take_in (show 3 < 6 by decide)]
    rw [term_take_in (show 4 < 6 by decide)]
    rw [term_take_in (show 5 < 6 by decide)]
    exact ht t
  rw [Six,term_labels]
  rw [term_take_in (show 0 < 6 by decide)]
  rw [term_take_in (show 1 < 6 by decide)]
  rw [term_take_in (show 2 < 6 by decide)]
  rw [term_take_in (show 3 < 6 by decide)]
  rw [term_take_in (show 4 < 6 by decide)]
  rw [term_take_in (show 5 < 6 by decide)]
  exact hc

end WangS3.Slices
end

end

section

/-! Choose a replacement depth using the ratio of available mass to the last exponent. Both grid coordinates are rounded in the favorable direction. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

def rest (p : ℝ) := 5825/10000 - p
def ratio (n a : ℕ) : ℝ := 1 - (n:ℝ)/a
def index (n : ℕ) (b x : ℝ) := ⌊b/x*n⌋₊

def depth (n a : ℕ) (l : ℝ) :=
  let s := rest l - 1/1000000
  let w := ratio n a * s
  min (s-11/1000000)
    (min (1898/1000000 + 6*w)
      (min (468/1000000 + 3/4*s + 3/4*w) (278/1000000 + 947/1000*s)))

theorem ratio_bounds {n : ℕ} {b x : ℝ} (hn : 0 < n)
    (hx : 0 < x) (hb : x ≤ b) : n ≤ index n b x ∧
    0 ≤ ratio n (index n b x) ∧ ratio n (index n b x) ≤ 1 ∧
    ratio n (index n b x) * b ≤ b-x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb' := hx.trans_le hb
  have hj : n ≤ index n b x :=
    Nat.le_floor (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((one_le_div hx).mpr hb) hn'.le)
  have hj' : (n:ℝ) ≤ index n b x := by exact_mod_cast hj
  have ha := hn'.trans_le hj'
  have hi : (index n b x:ℝ) ≤ b/x*n := Nat.floor_le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hx] at hi
  unfold ratio
  refine ⟨hj,sub_nonneg.mpr ((div_le_one ha).mpr hj'),
    sub_le_self _ (by positivity),?_⟩
  rw [sub_mul,one_mul,div_mul_eq_mul_div,sub_le_sub_iff_left]
  exact (le_div_iff₀ ha).mpr (by linarith only [hi])

theorem depth_active {n : ℕ} {p x : ℝ} (hn : 0 < n) (hp : 44/100 ≤ p)
    (hx : 77/100000 < x) (hb : x ≤ rest p) :
    Active (lo p) (depth n (index n (rest p) x) (lo p)) := by
  obtain ⟨_,hr,_,_⟩ := ratio_bounds hn (by linarith only [hx] : 0 < x) hb
  obtain ⟨hl,hu⟩ := tight_round (by linarith only [hp] : 0 ≤ p)
  have hs : 769/1000000 ≤ rest (lo p) - 1/1000000 := by
    unfold rest at *
    linarith only [hl,hx,hb]
  have hw := mul_nonneg hr (by linarith only [hs] : 0 ≤ rest (lo p) - 1/1000000)
  refine ⟨by linarith only [hp,hu],?_,?_,?_⟩
  · simp only [depth,le_min_iff]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hs,hw]
  · have hh : depth n (index n (rest p) x) (lo p) ≤ rest (lo p) - 1/1000000 - 11/1000000 :=
      min_le_left _ _
    unfold rest at hh ⊢
    linarith only [hh,hp,hu]
  have hh : depth n (index n (rest p) x) (lo p) ≤ rest (lo p) - 1/1000000 - 11/1000000 :=
    min_le_left _ _
  unfold rest at hh ⊢
  linarith only [hh]

theorem depth_allow {n : ℕ} {p x : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    (hx : 0 < x) (hb : x ≤ rest p) :
    WangS3.Geometry.Allow p x (depth n (index n (rest p) x) (lo p)+1/1000000) := by
  obtain ⟨_,hr,_,hm⟩ := ratio_bounds hn hx hb
  have hs : rest (lo p) - 1/1000000 ≤ rest p := by
    unfold rest
    linarith only [(tight_round hp).2]
  have hw := (mul_le_mul_of_nonneg_left hs hr).trans hm
  generalize ha : index n (rest p) x = j at *
  have hd : depth n j (lo p) ≤
      min (rest (lo p) - 1/1000000 - 11/1000000)
        (min (1898/1000000 + 6*(ratio n j * (rest (lo p) - 1/1000000)))
          (min (468/1000000 + 3/4*(rest (lo p) - 1/1000000) +
            3/4*(ratio n j * (rest (lo p) - 1/1000000)))
            (278/1000000 + 947/1000*(rest (lo p) - 1/1000000)))) := le_rfl
  simp only [le_min_iff] at hd
  unfold rest at hs hw hd
  unfold WangS3.Geometry.Allow
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hs,hw,hd]

end WangS3.Slices
end

end

section

/-! Restoring a pruned initial segment. The wider channel is sufficient except on the four narrow cells. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

variable {ys : List α}

theorem light_done (hp : Packed v (xs.take (xs.length-1)) m ν)
    (hd : UpperData (5825/10000-m) v xs)
    (hy : UpperData (19/10000) v ys) (hl : 0 < xs.length)
    (hz : 24/1000 ≤ term v xs (xs.length-1)) (hb : term v xs (xs.length-1) ≤ 82665/1000000) :
    Flexible v (xs ++ ys) m ν := by
  let i := xs.length-1
  have hi : i < xs.length := by unfold i; omega
  have he : xs.take i ++ [xs[i]] = xs := by
    rw [← List.take_succ_eq_append_getElem hi,show i+1=xs.length by unfold i; omega,
      List.take_length]
  have hw := hd.square i
  have ht : term v xs (xs.length-1) = v xs[i] := term_eq hi
  rw [← he]
  exact repair hp (by unfold acc at hw; dsimp [i] at *; linarith only [ht,hw])
    (by linarith only [ht,hb]) hy.total (by linarith only [ht,hy.total,hz])

theorem deep_done (h : Wide v xs m ν)
    (hr : UpperData (deep (lo (m + mass v xs))+1/1000000) v ys)
    (hc : ∀ p ∈ ys, v p ≤ 5/100) (hp : 0 ≤ m + mass v xs) :
    Flexible v (xs ++ ys) m ν := by
  apply h.attach hr _ hc
  unfold deep
  linarith only [(tight_round hp).2]

theorem fix_upperFour : Fixable upperFour := by
  intro α v xs ys m ν hn hv r _ hd hr hc
  have hl : xs.length = 4 := by simpa [upperFour] using r.length
  have ha : HighFour v xs m := by
    have he := r.mark
    change HighFour id (xs.map v) m at he
    rwa [HighFour,term_labels] at he
  have h := wide_four (by linarith only [r.lower]) r.upper hn hv hd (by omega) ha
  rw [← hl,List.take_length] at h
  exact deep_done h hr hc r.nonneg

theorem fix_lowerFour : Fixable lowerFour := by
  intro α v xs ys m ν _ _ r hp hd hr _
  have hl : xs.length = 4 := by simpa [lowerFour] using r.length
  have ha : LowFour v xs m := by
    have he := r.mark
    change LowFour id (xs.map v) m at he
    rwa [LowFour,term_labels] at he
  obtain ⟨_,he,hx⟩ := low_four hd r.upper ha
  have hy : UpperData (19/10000) v ys := by norm_num [lowerFour,light] at hr ⊢; exact hr
  refine light_done hp hd hy (by omega) ?_ ?_
  · rw [hl]; linarith only [hx]
  rw [hl]; exact (hd.mono (show 0 ≤ 4-1 by decide)).trans he

theorem fix_thinSix (i : Fin 3) : Fixable (thinSix i) := by
  intro α v xs ys m ν _ _ r hp hd hr _
  have hl : xs.length = 6 := by simpa [thinSix] using r.length
  have hc : Slim v xs m i := by
    have he := r.mark.2
    rwa [Slim,term_labels] at he
  have hy : UpperData (19/10000) v ys := by norm_num [thinSix,light] at hr ⊢; exact hr
  refine light_done hp hd hy (by omega) ?_ ?_
  · rw [hl]; exact thin_floor hc
  rw [hl]
  have hh := hd.cube 4 (by decide)
  simp only [acc_succ,acc_zero] at hh
  change term v xs 5 ≤ _
  linarith only [r.lower,hh,hd.mono (show 0 ≤ 5 by decide),hd.mono (show 1 ≤ 5 by decide),
    hd.mono (show 2 ≤ 5 by decide),hd.mono (show 3 ≤ 5 by decide),hd.mono (show 4 ≤ 5 by decide)]

theorem fix_broadSix (i : Fin 8) : Fixable (broadSix i) := by
  intro α v xs ys m ν hn hv r _ hd hr hc
  have hl : xs.length = 6 := by simpa [broadSix] using r.length
  obtain ⟨ho,hh,hl',ht,_⟩ := r.mark
  simp only [Obstruction,HighFour,LowFour,Slim,term_labels,acc_labels] at ho hh hl' ht
  have h := wide_six (by linarith only [r.lower]) r.upper hn hv hd (by omega) ho hh hl' ht
  rw [← hl,List.take_length] at h
  exact deep_done h hr hc r.nonneg

theorem fix_short (u : Short) : Fixable (short u) := by
  rcases u with i | (i | i)
  · simp only [short]; split
    · exact fix_upperFour
    · exact fix_lowerFour
  · exact fix_thinSix i
  exact fix_broadSix i

end WangS3.Slices
end

end

section

/-! All later obstructions are charged. A length and a ratio bin determine a unique schedule. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

abbrev Long (n : ℕ) := Fin 1001 × Fin (2*n)

def lastTag (ys : List ℝ) := term id ys (ys.length-1)
def balance (m : ℝ) (ys : List ℝ) := 5825/10000 - m - ys.sum

def long (n : ℕ) (i : Long n) : Zone :=
  ⟨i.1.val,fun m ys => 8 ≤ ys.length ∧ balance m ys + 385/1000000 < 3/2*lastTag ys ∧
      index n (balance m ys) (lastTag ys) = i.2.val,depth n i.2.val⟩

def zones (n : ℕ) : Short ⊕ Long n → Zone := Sum.elim short (long n)

theorem long_unique {n : ℕ} {i l : Long n} {ys : List ℝ}
    (h : Region (long n i) m ys) (h' : Region (long n l) m ys) : i = l :=
  Prod.ext (Fin.ext (h.length.symm.trans h'.length)) (Fin.ext (h.mark.2.2.symm.trans h'.mark.2.2))

theorem fix_long {n : ℕ} (hn : 0 < n) (i : Long n) : Fixable (long n i) := by
  intro α v xs ys m ν _ _ r hp hd hr hc
  have hl := r.mark.1
  rw [List.length_map] at hl
  apply adaptive hp hd hl r.lower hr hc
  have hx := r.minimum
  have hb := r.square
  have he := r.mark.2.2
  unfold balance lastTag at he
  simp only [List.length_map,term_labels] at hx hb he
  have he' : index n (rest (m+mass v xs)) (term v xs (xs.length-1)) = i.2.val := by
    rw [rest,← sub_sub,mass]; exact he
  change WangS3.Geometry.Allow _ _ (depth n i.2.val _+1/1000000)
  rw [← he']
  exact depth_allow hn r.nonneg (by linarith only [hx])
    (by unfold rest mass; linarith only [hb])

theorem long_bounds {i : ℕ} (hm : 9/100 ≤ m)
    (h : UpperData (5825/10000-m) v xs) (ho : Obstruction v xs m i) :
    let p := m + acc v xs (i+1)
    let x := term v xs i
    44/100 ≤ p ∧ x ≤ rest p ∧ rest p + 385/1000000 < 3/2*x ∧ i+1 ≤ 1000 := by
  have hl := last_lower h ho
  have hv := h.square i
  unfold Obstruction at ho
  dsimp only [rest]
  rw [acc_succ]
  refine ⟨by linarith only [ho,h.cap i],by linarith only [hv],by linarith only [ho],?_⟩
  have hs : (i:ℝ)*term v xs i ≤ acc v xs i := by
    suffices ∀ k ≤ i, (k:ℝ)*term v xs i ≤ acc v xs k from this i le_rfl
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Nat.cast_succ,acc_succ]
      linarith only [ih (by omega),h.mono (show k ≤ i by omega)]
  by_contra! he
  have hi : (1000:ℝ) ≤ i := by exact_mod_cast (show 1000 ≤ i by omega)
  have ht := mul_le_mul_of_nonneg_right hi (h.pos i)
  linarith only [hl,ht,hs,hv,hm]

theorem cut_long {n i : ℕ} (hn : 0 < n) (hm : 9/100 ≤ m) (hu : m ≤ 25/128)
    (h : UpperData (5825/10000-m) v xs) (hi : i < xs.length)
    (he : Even (i+1)) (hl : 8 ≤ i+1) (ho : Obstruction v xs m i) :
    ∃ t, Region (long n t) m ((xs.map v).take (i+1)) := by
  obtain ⟨hp,hb,he',hl'⟩ := long_bounds hm h ho
  have hx := last_lower h ho
  let r := rest (m+acc v xs (i+1))
  let x := term v xs i
  have hx' : 0 < x := by unfold x; linarith only [hx]
  have ht : index n r x < 2*n := by
    have hf : r / x < 2 := (div_lt_iff₀ hx').mpr (by
      unfold r x; linarith only [he',hx])
    apply Nat.floor_lt (by have : 0 < r := hx'.trans_le hb; positivity) |>.mpr
    push_cast
    exact mul_lt_mul_of_pos_right hf (by exact_mod_cast hn)
  refine ⟨(⟨i+1,by omega⟩,⟨_,ht⟩),cut_obstruction hm hu h hi he rfl ho ?_
    (depth_active hn hp hx hb)⟩
  have hlen : ((xs.take (i+1)).map v).length = i+1 := by
    rw [List.length_map,List.length_take,min_eq_left hi]
  have ht' : lastTag ((xs.take (i+1)).map v) = x := by
    rw [lastTag,hlen,Nat.add_sub_cancel,term_labels,term_take_in (Nat.lt_succ_self i)]
  have hv : balance m ((xs.take (i+1)).map v) = r := by
    unfold r balance rest
    rw [← sub_sub]
    rfl
  exact ⟨by rw [hlen]; exact hl,by rw [ht',hv]; exact he',by rw [hv,ht']⟩

end WangS3.Slices
end

end

section

/-! An unpaid path is packable at every step. A first paid path has a packable proper initial segment, which suffices for the replacement. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

theorem shield {n : ℕ} (hn : 0 < n) : Shield (zones n) := by
  intro α v xs m ν hm hu hlo hhi h hf
  apply pack_of_steps hu hlo h
  intro i hi h3 ho ha
  have he : Even (i+1) := by
    rw [Nat.even_add_one]
    exact Nat.not_even_iff_odd.mpr ho
  have h₁ : ¬ HighFour v xs m := by
    intro hh
    exact hf 4 (by decide) (by rw [List.length_map]; omega) (.inl (.inl 0))
      (cut_four_high hm hu h (by omega) hh)
  have h₂ : ¬ LowFour v xs m := by
    intro hh
    exact hf 4 (by decide) (by rw [List.length_map]; omega) (.inl (.inl 1))
      (cut_four_low hm hu h (by omega) hh)
  by_cases hh : i = 3
  · subst i
    exact four (by linarith only [hm]) hu hlo hhi h hi ha h₁ h₂
  by_cases hj : i = 5
  · subst i
    have hu' : 6 ≤ (xs.map v).length := by rw [List.length_map]; exact hi
    have hs : ∀ j, ¬ Slim v xs m j := fun j hj =>
      hf 6 (by decide) hu' (.inl (.inr (.inl j))) (cut_thin hm hu h hi ha hj)
    exact six (by linarith only [hm]) hu hlo hhi h hi ha h₁ h₂ fun j hc =>
      hf 6 (by decide) hu' (.inl (.inr (.inr j))) (cut_broad hm hu h hi ha h₁ h₂ hs hc)
  have hl : 8 ≤ i+1 := by obtain ⟨l,hl⟩ := he; omega
  obtain ⟨t,ht⟩ := cut_long hn hm hu h hi he hl ha
  exact False.elim (hf (i+1) (by omega) (by rw [List.length_map]; exact hi) (.inr t) ht)

theorem fixes {n : ℕ} (hn : 0 < n) (u : Short ⊕ Long n) : Fixable (zones n u) := by
  rcases u with u | u
  · exact fix_short u
  exact fix_long hn u

theorem geometry {n : ℕ} (hn : 0 < n) (k : ℕ) :
    StableAt (fees (zones n)) (bad (zones n)) k ∧ Retained (bad (zones n)) k ∧
    Repaired (fees (zones n)) (bad (zones n)) k ∧ EvenCells (bad (zones n)) k ∧
    NonemptyCells (bad (zones n)) k ∧ Covers (bad (zones n)) (fees (zones n)) k :=
  ⟨stable _ _,retained (shield hn) _,repaired (shield hn) (fixes hn) _,
    parity _ _,nonempty _ _,covers _ _⟩

end WangS3.Slices
end

end
