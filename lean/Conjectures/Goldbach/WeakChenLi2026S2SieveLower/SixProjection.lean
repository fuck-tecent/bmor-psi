import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixScan
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixChoice

/-! Projection of the first-moment coordinate onto the interval determined by
the remaining labels. -/

namespace Wang2.Tail.Six

private theorem in_append {xs zs : List (ℕ × ℕ)} {ys ws : List ℝ}
    (h : List.Forall₂ InBin ys xs) (g : List.Forall₂ InBin ws zs) :
    List.Forall₂ InBin (ys ++ ws) (xs ++ zs) := by
  induction h with
  | nil => exact g
  | cons hx _ ih => exact .cons hx ih

private theorem scan_bound {a b : ℕ} {xs done : List (ℕ × ℕ)} {ys zs : List ℝ}
    {t r : ℝ} {v : Multiset ℝ} {c : ℕ}
    (hb : b ≤ 72510) (ht : InBin t (a,b)) (hr : RiskAt t v r)
    (hd : List.Forall₂ InBin ys done) (hs : List.Forall₂ InBin zs xs)
    (he : (↑(ys ++ zs) : Multiset ℝ) = r ::ₘ v)
    (hc : 2*10^6*(0.58002-v.sum-r-3*t) ≤ (c:ℝ)) :
    2*10^6*(0.58002-v.sum-r-3*t) ≤ (scan a b done xs c:ℝ) := by
  induction hs generalizing done ys c with
  | nil => exact hc
  | @cons y x ys' xs' hx hx' ih =>
    rw [scan]
    split
    · next h => simpa [h] using hc
    have hz : y ::ₘ (↑(ys ++ ys') : Multiset ℝ) = r ::ₘ v := by
      rw [← he]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      ac_rfl
    apply ih (.cons hx hd)
    · simpa only [List.cons_append, ← Multiset.cons_coe] using hz
    · split
      · rw [Nat.cast_min]
        exact le_min hc (choice_bound hb ht hx (in_append hd hx') hz hr)
      · exact hc

private theorem le_sub_nat {m n : ℕ} {x : ℝ} (h : x ≤ (m:ℝ)-n) :
    x ≤ ((m-n:ℕ):ℝ) := by
  have : (m:ℝ) ≤ ↑(m-n:ℕ) + (n:ℝ) :=
    by exact_mod_cast (show m ≤ m-n+n by omega)
  linarith only [this,h]

private theorem sub_nat_le {m n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (m:ℝ)-n ≤ x) :
    ((m-n:ℕ):ℝ) ≤ x := by
  rcases le_total n m with h'|h'
  · rwa [Nat.cast_sub h']
  · simpa [Nat.sub_eq_zero_of_le h'] using hx

theorem bound_sound {a b : ℕ} {xs : List (ℕ × ℕ)} {ys : List ℝ} {t r : ℝ}
    (ha : 17200 ≤ a) (hb : b ≤ 72510) (ht : InBin t (a,b))
    (hi : List.Forall₂ InBin ys xs) (hr : RiskAt t (↑ys) r) :
    2*10^6*(0.58002-ys.sum-r-3*t) ≤ (bound a b xs:ℝ) := by
  have hl : (a:ℝ) ≤ 10^6*t := ht.1
  have hu : 10^6*t ≤ (b:ℝ) := ht.2
  have ha' : (17200:ℝ) ≤ a := by exact_mod_cast ha
  have hab : 17200 ≤ b := by exact_mod_cast ha'.trans (hl.trans hu)
  have ht' : 0 ≤ t := by linarith only [ha',hl]
  have hr' : 0 ≤ r := ht'.trans hr.1
  have h0 : 0 ≤ 0.58002-ys.sum-r-3*t := hr.2.2.1
  have h1 : 2*(0.58002-ys.sum-r-3*t) ≤ t-0.0172 := hr.2.2.2.1
  let l := max a (580020 - Six.hi xs - 3*b - (b-17200+1)/2)
  let u := min 161820 (580020 - lo xs - 3*a)
  have hL : (l:ℝ) ≤ 10^6*r := by
    unfold l
    rw [Nat.cast_max]
    refine max_le (by linarith only [hl, hr.1]) ?_
    rw [Nat.sub_sub, Nat.sub_sub]
    apply sub_nat_le (by positivity)
    have hh : (b:ℝ) ≤ 17200 + 2 * ↑((b-17200+1)/2:ℕ) := by
      exact_mod_cast (show b ≤ 17200 + 2*((b-17200+1)/2) by omega)
    push_cast
    linarith only [hh, le_hi hi, h1, hu]
  have hU : 10^6*r ≤ (u:ℝ) := by
    unfold u
    rw [Nat.cast_min]
    refine le_min (by norm_num; linarith only [hr.2.1]) ?_
    rw [Nat.sub_sub]
    apply le_sub_nat
    push_cast
    linarith only [lo_le hi,h0,hl]
  have hle : l ≤ u := by exact_mod_cast hL.trans hU
  change _ ≤ (↑(if u < l then (0 : ℕ) else
    scan a b [(l,u)] xs (min (2*(580020 - lo xs - l - 3*a)) (b-17200)) : ℕ) : ℝ)
  rw [ite_eq_right (not_lt.mpr hle)]
  have hx : List.Forall₂ InBin [r] [(l,u)] := .cons ⟨hL,hU⟩ .nil
  apply scan_bound hb ht hr hx hi rfl
  rw [Nat.cast_min, Nat.cast_sub hab]
  apply le_min
  · rw [Nat.cast_mul, Nat.sub_sub, Nat.sub_sub]
    have hh : 10^6*(0.58002-ys.sum-r-3*t) ≤
        ↑(580020-(lo xs+(l+3*a)):ℕ) := by
      apply le_sub_nat
      push_cast
      linarith only [lo_le hi, hL, hl]
    norm_num
    linarith only [hh]
  · norm_num
    linarith only [h1,hu]

end Wang2.Tail.Six
