import Mathlib

open Finset
open scoped Classical
namespace Cells

def mom (A : Finset ℕ) (p : ℕ → ℝ) (j : ℕ) := ∑ i ∈ A, p i*(i.choose j:ℝ)
def tilt (p : ℕ → ℝ) (a : ℕ) (i : ℕ) := p i*((i:ℝ)-a)


lemma tilt_mom {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) (p : ℕ → ℝ) (j : ℕ) :
    mom (A.erase a) (tilt p a) j =
    (j-(a:ℝ))*mom A p j + ((j:ℝ)+1)*mom A p (j+1) := by
  have ht : mom (A.erase a) (tilt p a) j = mom A (tilt p a) j := by
    unfold mom
    rw [←add_sum_erase _ _ ha]
    simp [tilt]
  rw [ht]
  unfold mom
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : (i.choose (j+1):ℝ)*(j+1)=(i.choose j:ℝ)*((i:ℝ)-j) := by
    by_cases hj : j ≤ i
    · have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq i j)
      simpa [Nat.cast_sub hj] using h
    · simp [Nat.choose_eq_zero_of_lt (show i < j by omega),
        Nat.choose_eq_zero_of_lt (show i < j+1 by omega)]
  unfold tilt
  linear_combination -p i * he

lemma zero_of_mom {A : Finset ℕ} {p : ℕ → ℝ} {i : ℕ} (hi : i ∈ A)
    (h : ∀ j < A.card, mom A p j = 0) : p i = 0 := by
  by_cases hcard : 1 < A.card
  · obtain ⟨a,ha,hai⟩ := exists_mem_ne hcard i
    have hz : tilt p a i = 0 := by
      apply zero_of_mom (A:=A.erase a) (mem_erase.mpr ⟨Ne.symm hai,hi⟩)
      intro j hj
      rw [card_erase_of_mem ha] at hj
      rw [tilt_mom ha,h j (by omega),h (j+1) (by omega)]
      ring
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (by exact_mod_cast hai.symm))
  · have e : A = {i} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by rw [card_singleton];omega) |>.symm
    subst A
    simpa [mom] using h 0 (by simp)
termination_by A.card
decreasing_by exact card_erase_lt_of_mem ha

lemma build {k : ℕ} {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) (hk : A.card = k+1) :
    ∃ p, p i ≠ 0 ∧ ∀ j < k, mom A p j = 0 := by
  induction k generalizing A with
  | zero => exact ⟨fun _ => (1:ℝ),one_ne_zero,fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨a,ha,hai⟩ := exists_mem_ne (show 1 < A.card by omega) i
    obtain ⟨q,hq,hqj⟩ := ih (mem_erase.mpr ⟨Ne.symm hai,hi⟩)
      (by rw [card_erase_of_mem ha,hk];omega)
    let z := fun x : ℕ => q x/((x:ℝ)-a)
    let p := fun x => if x = a then -(∑ y ∈ A.erase a, z y) else z x
    have he : ∀ x ∈ A.erase a, p x = z x := fun x hx => ite_eq_right (mem_erase.mp hx).1
    have h₀ : mom A p 0 = 0 := by
      simp only [mom,Nat.choose_zero_right,Nat.cast_one,mul_one]
      rw [←add_sum_erase _ _ ha,sum_congr rfl he]
      simp [p]
    refine ⟨p,?_,?_⟩
    · rw [he i (mem_erase.mpr ⟨hai.symm,hi⟩)]
      exact div_ne_zero hq (sub_ne_zero.mpr (by exact_mod_cast hai.symm))
    intro j hj
    induction j with
    | zero => exact h₀
    | succ j ihj =>
      have e : mom (A.erase a) (tilt p a) j = mom (A.erase a) q j := by
        apply sum_congr rfl
        intro x hx
        have hxa := (mem_erase.mp hx).1
        unfold tilt
        rw [he x hx,show z x*((x:ℝ)-a)=q x from div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hxa))]
      rw [tilt_mom ha,hqj j (by omega),ihj (by omega),mul_zero,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (by positivity)

def part (m d a : ℕ) := (range (m+1)).filter fun i => i % d = a

lemma card_part {m d a : ℕ} (hd : 0 < d) (ha : a < d) :
    (part m d a).card = m/d + if a ≤ m % d then 1 else 0 := by
  rw [←card_range (m/d + if a ≤ m % d then 1 else 0)]
  apply card_bij (fun i _ => i/d)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hle := Nat.div_le_div_right (c:=d) (Nat.lt_succ_iff.mp (mem_range.mp hi))
    rw [mem_range]
    split
    · omega
    · have h := Nat.mod_add_div i d
      have hm := Nat.mod_add_div m d
      rw [mem_range] at hi
      by_contra hn
      have e : i/d = m/d := by omega
      rw [e] at h
      omega
  · intro i hi j hj e
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have h := Nat.mod_add_div i d
    rw [hi',e,←hj',Nat.mod_add_div] at h
    exact h.symm
  · intro j hj
    rw [mem_range] at hj
    refine ⟨a+d*j,mem_filter.mpr ⟨mem_range.mpr ?_,by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩,?_⟩
    · have hm := Nat.mod_add_div m d
      by_cases h : j < m/d
      · have h' := Nat.mul_le_mul_left d h
        rw [Nat.mul_succ] at h'
        omega
      · split at hj
        · have e : j=m/d := by omega
          rw [e]
          omega
        · omega
    · rw [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt ha,zero_add]

lemma atom {m d a : ℕ} (hd : 0 < d) (ha : a ≤ m % d) :
    ∃ p : ℕ → ℝ, p a ≠ 0 ∧ (∀ i, i % d ≠ a → p i = 0) ∧
      (∀ b j, j < m/d → mom (part m d b) p j = 0) ∧
      ∀ b, mom (part m d b) p (m/d) = if b=a then 1 else 0 := by
  have had := ha.trans_lt (Nat.mod_lt _ hd)
  have hcard : (part m d a).card = m/d+1 := by rw [card_part hd had,ite_eq_left ha]
  have haa : a ∈ part m d a := mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (ha.trans (Nat.mod_le _ _))),Nat.mod_eq_of_lt had⟩
  obtain ⟨q,hq,hqj⟩ := build haa hcard
  let C := mom (part m d a) q (m/d)
  have hc : C ≠ 0 := by
    intro he
    apply hq
    apply zero_of_mom haa
    intro j hj
    rw [hcard] at hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h|rfl
    · exact hqj j h
    · exact he
  let p := fun i => if i % d = a then q i / C else 0
  have he : ∀ b j, mom (part m d b) p j = if b = a then mom (part m d a) q j / C else 0 := by
    intro b j
    by_cases hb : b = a
    · subst b
      rw [ite_eq_left rfl]
      unfold mom
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      unfold p
      rw [ite_eq_left (mem_filter.mp hi).2]
      ring
    · rw [ite_eq_right hb]
      apply sum_eq_zero
      intro i hi
      simp [p,(mem_filter.mp hi).2,hb]
  refine ⟨p,by simp [p,Nat.mod_eq_of_lt had,hq,hc],fun i hi => ite_eq_right hi,?_,?_⟩
  · intro b j hj
    rw [he,hqj j hj]
    simp
  · intro b
    rw [he,show mom (part m d a) q (m/d) / C = 1 from div_self hc]

lemma mom_diff (A : Finset ℕ) (p q : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    mom A (fun i => p i - c*q i) j = mom A p j - c*mom A q j := by
  simp [mom,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

def law (m : ℕ) (p : ℕ → ℝ) := (∀ i ∈ range (m+1), 0 ≤ p i) ∧ ∑ i ∈ range (m+1), p i = 1
def total (m d : ℕ) (w p : ℕ → ℝ) := ∑ a ∈ range d, w a*mom (part m d a) p (m/d)

def recover (m d : ℕ) (w : ℕ → ℝ) := ∀ p q, law m p → law m q →
 (∀ a < d, ∀ j < m/d, mom (part m d a) p j = mom (part m d a) q j) →
 total m d w p = total m d w q → p 0 = q 0

lemma signed {m d : ℕ} {w : ℕ → ℝ} (hd : 0 < d) (hm : d ≤ m)
    (h : recover m d w) (z : ℕ → ℝ)
    (hz : ∀ a < d, ∀ j < m/d, mom (part m d a) z j = 0)
    (ht : total m d w z = 0) : z 0 = 0 := by
  have hs : ∑ i ∈ range (m+1), z i = 0 := by
    rw [←sum_fiberwise_of_maps_to (g:=fun i => i % d) (t:=range d)
      (fun i _ => mem_range.mpr (Nat.mod_lt i hd))]
    apply sum_eq_zero
    intro a ha
    simpa [mom,part] using hz a (mem_range.mp ha) 0 (Nat.div_pos hm hd)
  let u := fun i => |z i| + 1
  let c := ∑ i ∈ range (m+1), u i
  have hc : 0 < c := sum_pos (fun i _ => by unfold u;positivity) ⟨0,by simp⟩
  let p := fun i => (u i+z i)/c
  let q := fun i => u i/c
  have hp : law m p := by
    constructor
    · intro i _
      apply div_nonneg _ hc.le
      unfold u
      linarith [neg_le_abs (z i)]
    · unfold p
      rw [←sum_div,sum_add_distrib,hs,add_zero]
      exact div_self hc.ne'
  have hq : law m q := by
    constructor
    · intro i _
      unfold q u
      positivity
    · unfold q
      rw [←sum_div]
      exact div_self hc.ne'
  have he : ∀ a j, mom (part m d a) p j - mom (part m d a) q j =
      mom (part m d a) z j / c := by
    intro a j
    unfold mom
    rw [←sum_sub_distrib,sum_div]
    apply sum_congr rfl
    intro i _
    unfold p q
    ring
  have hpq : p 0 = q 0 := by
    apply h p q hp hq
    · intro a ha j hj
      apply sub_eq_zero.mp
      rw [he,hz a ha j hj,zero_div]
    · apply sub_eq_zero.mp
      rw [←zero_div c,←ht]
      unfold total
      rw [←sum_sub_distrib,sum_div]
      apply sum_congr rfl
      intro a _
      rw [←mul_sub,he,mul_div_assoc]
  unfold p q at hpq
  have e : u 0+z 0=u 0 := (div_left_inj₀ hc.ne').mp hpq
  linarith

lemma necessary {m d : ℕ} {w : ℕ → ℝ} (hd : 0 < d) (hm : d ≤ m)
    (h : recover m d w) :
    w 0 ≠ 0 ∧ ∀ a : ℕ, 1 ≤ a → a ≤ m % d → w a = 0 := by
  obtain ⟨p,hp,_,hpj,hpt⟩ := atom hd (Nat.zero_le (m % d))
  constructor
  · intro hw
    apply hp
    apply signed hd hm h p (fun a _ j hj => hpj a j hj)
    simp [total,hpt,mul_ite,hw,hd]
  · intro a ha hma
    by_contra hw
    obtain ⟨q,_,hq,hqj,hqt⟩ := atom hd hma
    let c := w 0 / w a
    have e : p 0 - c*q 0 = 0 := by
      apply signed hd hm h (fun i => p i-c*q i)
      · intro b _ j hj
        rw [mom_diff,hpj b j hj,hqj b j hj];ring
      · have had := hma.trans_lt (Nat.mod_lt _ hd)
        simp only [total,mom_diff,hpt,hqt,mul_sub,sum_sub_distrib]
        simp [mul_ite,hd,had,c,mul_div_cancel₀ _ hw]
    rw [hq 0 (by simp [show 0 ≠ a by omega]),mul_zero,sub_zero] at e
    exact hp e

lemma sufficient {m d : ℕ} {w : ℕ → ℝ} (hd : 0 < d) (h₀ : w 0 ≠ 0)
    (hw : ∀ a : ℕ, 1 ≤ a → a ≤ m % d → w a = 0) : recover m d w := by
  intro p q _ _ h ht
  let z := fun i => p i - 1*q i
  have he : ∀ a < d, ∀ j < m/d, mom (part m d a) z j = 0 := by
    intro a ha j hj
    unfold z
    rw [mom_diff,one_mul,h a ha j hj,sub_self]
  have hs : ∑ a ∈ range d, w a*mom (part m d a) z (m/d) = 0 := by
    simp only [z,mom_diff]
    simp only [one_mul,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr ht
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hd) (by
    intro a ha ha0
    by_cases hma : a ≤ m % d
    · rw [hw a (by omega) hma,zero_mul]
    · have hc : (part m d a).card = m/d := by
        rw [card_part hd (mem_range.mp ha),ite_eq_right hma,add_zero]
      have hz : ∀ i ∈ part m d a, z i = 0 := by
        intro i hi
        apply zero_of_mom hi
        rw [hc]
        exact he a (mem_range.mp ha)
      rw [show mom (part m d a) z (m/d) = 0 by
        exact sum_eq_zero (fun i hi => by rw [hz i hi,zero_mul]),mul_zero])] at hs
  have hz : z 0 = 0 := by
    apply zero_of_mom (A:=part m d 0) (by simp [part])
    intro j hj
    rw [card_part hd hd,ite_eq_left (Nat.zero_le _)] at hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h|rfl
    · exact he 0 hd j h
    · exact (mul_eq_zero.mp hs).resolve_left h₀
  simpa [z,sub_eq_zero] using hz

end Cells

open Cells

theorem Conjectures.TriangleLogSaving.Mbp03 : (
open scoped Classical in
∀ m d : ℕ, 1 ≤ d → d ≤ m → ∀ w : ℕ → ℝ,
let I := Finset.range (m+1)
let law := fun p : ℕ → ℝ => (∀ i ∈ I, 0 ≤ p i) ∧ ∑ i ∈ I, p i = 1
let r := m/d
let cell := fun (p : ℕ → ℝ) (a j : ℕ) =>
 ∑ i ∈ I, if i % d = a then p i * (i.choose j : ℝ) else 0
let total := fun p : ℕ → ℝ => ∑ a ∈ Finset.range d, w a * cell p a r
(∀ p q, law p → law q →
 (∀ a < d, ∀ j < r, cell p a j = cell q a j) → total p = total q → p 0 = q 0) ↔
 w 0 ≠ 0 ∧ ∀ a : ℕ, 1 ≤ a → a ≤ m % d → w a = 0
) := by
  intro m d hd hm w
  have h : recover m d w ↔ w 0 ≠ 0 ∧ ∀ a : ℕ, 1 ≤ a → a ≤ m % d → w a = 0 :=
    ⟨necessary hd hm,fun hh => sufficient hd hh.1 hh.2⟩
  simpa only [recover,Cells.law,Cells.total,mom,part,sum_filter] using h
