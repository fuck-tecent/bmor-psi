import Conjectures.LonelyRunner.CoreForbiddenOverlap.Lines
import Mathlib.Data.Nat.ModEq

open Finset
open scoped Classical BigOperators
noncomputable section
namespace CoreOverlap

theorem coords_inj {a c i j : ℕ} (hac : a.Coprime c)
    (hi : i < c) (hj : j < c) (h : coord a c i = coord a c j) : i = j := by
  have h₁ := coord_mod a c i
  rw [h] at h₁
  have h₂ := h₁.symm.trans (coord_mod a c j)
  have h₃ : a*i ≡ a*j [MOD c] := Int.natCast_modEq_iff.mp (by push_cast; exact h₂)
  exact (Nat.ModEq.cancel_left_of_coprime hac.symm.gcd_eq_one h₃).eq_of_lt_of_lt hi hj

theorem window_short {a b c i j l : ℕ} (hb : 0 < b)
    (hi : window a b c i l) (hj : window a b c j l) :
    10*(coord a c i - coord a c j) < (c:ℤ) := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ b by exact_mod_cast hb.le)
  linarith only [hi.2, hj.1]

theorem not_small_slope {a b c : ℕ} {e : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hn : a+b ≠ c)
    (he : (a:ℤ)*e ≡ b [ZMOD c]) : 2 ≤ |e| := by
  have hc : 0 < (c:ℤ) := by omega
  have hb : 0 ≤ (b:ℤ) := by omega
  have hb' : (b:ℤ) < c := by omega
  have h : ((a:ℤ)*e) % c = b := by
    rw [he.eq, Int.emod_eq_of_lt hb hb']
  by_contra hlt
  rw [abs_eq_max_neg] at hlt
  have ht : e = 0 ∨ e = 1 ∨ e = -1 := by omega
  rcases ht with rfl|rfl|rfl
  · rw [mul_zero,Int.zero_emod] at h
    omega
  · rw [mul_one,Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega
  · have he' : (a:ℤ)*(-1) ≡ (c:ℤ)-a [ZMOD c] := by
      rw [mul_neg_one, sub_eq_add_neg, Int.modEq_modulus_add_iff]
    rw [he'.eq, Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega

theorem slope_info {a b c i j : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hn : a+b ≠ c)
    (hx : coord a c i - coord a c j = 1) :
    2 ≤ |coord b c i-coord b c j| ∧
      ∀ k, (c:ℤ) ∣ coord b c k - (coord b c i-coord b c j)*coord a c k := by
  let e := coord b c i - coord b c j
  have h := (coord_mod a c i).sub (coord_mod a c j)
  rw [hx, ← mul_sub] at h
  have h' := (coord_mod b c i).sub (coord_mod b c j)
  rw [← mul_sub] at h'
  have he : (a:ℤ)*e ≡ b [ZMOD c] := by
    refine (h'.mul_left a).trans ?_
    rw [mul_left_comm (a:ℤ) (b:ℤ)]
    simpa using h.symm.mul_left b
  refine ⟨not_small_slope ha hab hbc hn he, ?_⟩
  intro k
  apply Int.modEq_iff_dvd.mp
  refine ((coord_mod a c k).mul_left e).trans (Int.ModEq.trans ?_ (coord_mod b c k).symm)
  rw [← mul_assoc, mul_comm e]
  exact he.mul_right k

theorem column_count {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hac : a.Coprime c) (hn : a+b ≠ c) (l : ℕ) :
    (∑ j ∈ range c, if zone a b c j l then 1 else 0 : ℕ) ≤ (c+19)/20 := by
  rw [← sum_filter, ← card_eq_sum_ones]
  refine lattice_count (X:=coord a c) (Y:=coord b c) (by omega) ?_ ?_ ?_ ?_
  · intro i hi j hj he
    exact coords_inj hac (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) he
  · intro i hi j hj
    exact window_short (ha.trans hab) (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
  · intro i hi j hj
    exact window_short ha (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2
  · intro i _ j _ hx
    obtain ⟨he,hdiv⟩ := slope_info ha hab hbc hn hx
    exact ⟨he,fun k _ => hdiv k⟩

theorem overlap_square {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hac : a.Coprime c) (hn : a+b ≠ c) :
    overlap a b c ≤ 2*a*b*((c+19)/20) := by
  have he : (overlap a b c : ℝ) = ((cells a b c).card:ℝ) :=
    (three_overlap ha hab hbc).symm.trans (three_cells ha hab hbc)
  have he' : overlap a b c = (cells a b c).card := by exact_mod_cast he
  rw [he', cells_sum, Finset.sum_comm]
  simpa only [sum_const, card_range, smul_eq_mul] using
    (Finset.sum_le_sum (s:=range (2*a*b)) (fun l _ => column_count ha hab hbc hac hn l))

-- An inverse of a modulo c cuts the sum down to a small interval of residues.
theorem thinSum_eq {a c u : ℕ} (ha : 0 < a) (hac : a < c) (hu : a*u ≡ 1 [MOD c])
    (b : ℕ) : thinSum a b c u = overlap a b c := by
  let r := (a+c-1)/20
  let m := fun i : ℕ => (u*(c-r+i)) % c
  let s := range (2*r+1)
  have hc : 0 < c := by omega
  have hi (i : ℕ) : m i < c := Nat.mod_lt _ hc
  have hm (i : ℕ) (hi' : i ∈ s) : centre a c (m i) = c/2-r+i := by
    have hi'' : i < 2*r+1 := mem_range.mp hi'
    have he : a * m i ≡ c-r+i [MOD c] := by
      refine ((Nat.mod_modEq _ c).mul_left a).trans ?_
      rw [← mul_assoc]
      simpa only [one_mul] using hu.mul_right (c-r+i)
    have ht : c-r+i+c/2 = c+(c/2-r+i) := by dsimp [r]; omega
    have hf := he.add_right (c/2)
    rw [ht, Nat.modEq_modulus_add_iff] at hf
    exact ((Nat.mod_modEq _ _).trans hf).eq_of_lt_of_lt (Nat.mod_lt _ hc) (by
      dsimp [r] at *
      omega)
  have hinj : Set.InjOn m s := by
    intro i h₁ j h₂ hij
    have hh := hm i h₁
    rw [hij,hm j h₂] at hh
    omega
  have hsub : s.image m ⊆ range c := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hi i)
  have hs (j : ℕ) (hj : j ∈ range c) (hn : near a c j = true) : j ∈ s.image m := by
    simp only [near,decide_eq_true_eq] at hn
    let i := centre a c j + r - c/2
    have his : i ∈ s := mem_range.mpr (by
      dsimp [i,r]
      omega)
    have he : centre a c (m i) = centre a c j := by
      rw [hm i his]
      dsimp [i,r]
      omega
    refine mem_image.mpr ⟨i,his,?_⟩
    apply coords_inj (Nat.coprime_of_mul_modEq_one u hu) (hi i) (mem_range.mp hj)
    rw [coord,coord,he]
  change sumTo (2*r+1) (fun i => checkedCell a b c (m i)) = sumTo c (checkedCell a b c)
  rw [sumTo_eq,sumTo_eq]
  calc
    _ = ∑ j ∈ s.image m, checkedCell a b c j := (sum_image hinj).symm
    _ = _ := by
      refine sum_subset hsub ?_
      intro j hj hnot
      have hn : near a c j = false := by
        cases he : near a c j with
        | false => rfl
        | true => exact (hnot (hs j hj he)).elim
      simp [checkedCell,hn]

theorem quickOverlap_eq {a b c : ℕ} (ha : 0 < a) (hac : a < c) :
    quickOverlap a b c = overlap a b c := by
  unfold quickOverlap
  dsimp only
  split
  next h =>
    refine thinSum_eq ha hac ?_ b
    change (a*tryInverse 12 a c) % c = 1 % c
    rw [h, Nat.mod_eq_of_lt (show 1 < c by omega)]
  next => rfl

-- For small boxes, two short projections in different directions would give
-- a nonzero determinant of magnitude below the modulus.
theorem no_cross {x y u v c : ℤ} (hc : 0 < c) (hmax : c ≤ 85)
    (hx : |x| < 3) (hv : |v| < 3) (hy : 3 ≤ |y|) (hu : 3 ≤ |u|)
    (hy' : 10*|y| < c) (hu' : 10*|u| < c) (hd : c ∣ x*v-u*y) : False := by
  have h₁ : |x*v| ≤ 4 := by
    rw [abs_mul]
    exact mul_le_mul (by omega : |x| ≤ 2) (by omega : |v| ≤ 2) (abs_nonneg _) (by decide)
  have h₂ : 9 ≤ |u*y| := by
    rw [abs_mul]
    exact mul_le_mul hu hy (by decide) (abs_nonneg _)
  have h₃ : 100*|u*y| ≤ 85*c := by
    rw [abs_mul]
    have hh := mul_le_mul hu'.le hy'.le (by positivity) hc.le
    linarith only [hh,mul_le_mul_of_nonneg_right hmax hc.le]
  have h₄ : |x*v-u*y| < c := by
    rw [abs_eq_max_neg] at h₁ h₃ ⊢
    omega
  have he := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd h₄)
  rw [he] at h₁
  omega

theorem far_residue {r c y : ℤ} (hr : 2 < r) (hr' : r+2 < c) (h : y ≡ r [ZMOD c]) :
    3 ≤ |y| := by
  by_contra hlt
  rw [abs_eq_max_neg] at hlt
  have he := Int.eq_zero_of_abs_lt_dvd h.dvd (by rw [abs_eq_max_neg]; omega)
  omega

theorem short_step {k c y x : ℤ} (hk : 2 < k) (hk' : k+2 < c)
    (hs : 2 < (2*k) % c) (hs' : (2*k) % c + 2 < c)
    (hx : x ≠ 0) (h : y ≡ k*x [ZMOD c]) : 3 ≤ |x| ∨ 3 ≤ |y| := by
  have hp {i j : ℤ} (hi : 1 ≤ i) (hi' : i ≤ 2) (he : j ≡ k*i [ZMOD c]) : 3 ≤ |j| := by
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · rw [mul_one] at he
      exact far_residue hk hk' he
    · rw [mul_comm k] at he
      exact far_residue hs hs' (he.trans (Int.mod_modEq _ _).symm)
  by_cases h₁ : 3 ≤ |x|
  · exact Or.inl h₁
  right
  rw [abs_eq_max_neg] at h₁
  rcases lt_or_gt_of_ne hx with h₂|h₂
  · rw [← abs_neg y]
    exact hp (i:=-x) (by omega) (by omega) (by rw [mul_neg]; exact h.neg)
  · exact hp (by omega : 1 ≤ x) (by omega) h

theorem separate_count {s : Finset ℕ} {X Y : ℕ → ℤ} {c k : ℤ}
    (hc : 0 < c) (hmax : c ≤ 85)
    (hi : (↑s : Set ℕ).InjOn X)
    (hx : ∀ i ∈ s, ∀ j ∈ s, 10*(X i - X j) < c)
    (hy : ∀ i ∈ s, ∀ j ∈ s, 10*(Y i - Y j) < c)
    (hk : 2 < k) (hk' : k+2 < c) (hs : 2 < (2*k) % c) (hs' : (2*k) % c + 2 < c)
    (he : ∀ i, Y i ≡ k*X i [ZMOD c]) :
    30*((s.card:ℤ)-1) < c := by
  have hm (i j) : Y i - Y j ≡ k*(X i-X j) [ZMOD c] := by
    rw [mul_sub]
    exact (he i).sub (he j)
  have step (i) (hi' : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) :
      3 ≤ |X i-X j| ∨ 3 ≤ |Y i-Y j| :=
    short_step hk hk' hs hs' (fun h => hne (hi hi' hj (sub_eq_zero.mp h))) (hm i j)
  by_cases hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 3 ≤ |X i-X j|
  · exact width_bound s X (by decide : (0:ℤ) < 3) hc hsep hx
  push Not at hsep
  obtain ⟨i,hi',j,hj,hne,h₁⟩ := hsep
  have h₂ := (step i hi' j hj hne).resolve_left h₁.not_ge
  refine width_bound s Y (by decide : (0:ℤ) < 3) hc ?_ hy
  intro p hp q hq hpq
  by_contra! h₃
  have h₄ := (step p hp q hq hpq).resolve_right h₃.not_ge
  have h₅ : 10*|Y i-Y j| < c := by
    rw [abs_eq_max_neg]
    have h := hy i hi' j hj
    have h' := hy j hj i hi'
    omega
  have h₆ : 10*|X p-X q| < c := by
    rw [abs_eq_max_neg]
    have h := hx p hp q hq
    have h' := hx q hq p hp
    omega
  apply no_cross hc hmax h₁ h₃ h₂ h₄ h₅ h₆
  apply Int.modEq_iff_dvd.mp
  refine ((hm i j).mul_left (X p-X q)).trans ?_
  rw [show (X p-X q)*(k*(X i-X j)) = (X i-X j)*(k*(X p-X q)) by ring]
  exact ((hm p q).mul_left (X i-X j)).symm

theorem separate_column {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hac : a.Coprime c) (h : slopeCheck a b c = true) (l : ℕ) :
    (∑ j ∈ range c, if zone a b c j l then 1 else 0 : ℕ) ≤ (c+29)/30 := by
  let k := (b*tryInverse 12 a c) % c
  have hh : c ≤ 85 ∧ (a*k) % c = b ∧ 2 < k ∧ k+2 < c ∧
      2 < (2*k) % c ∧ (2*k) % c + 2 < c := of_decide_eq_true h
  obtain ⟨hmax,hr,hk,hk',hs,hs'⟩ := hh
  have hr' : k*a ≡ b [MOD c] := by
    rw [mul_comm,← hr]
    exact (Nat.mod_modEq _ _).symm
  have hk₀ : (k:ℤ)*a ≡ b [ZMOD c] := by
    simpa only [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hr'
  have he (i : ℕ) : coord b c i ≡ (k:ℤ)*coord a c i [ZMOD c] := by
    refine (coord_mod b c i).trans ?_
    have hm := hk₀.mul_right i
    rw [mul_assoc] at hm
    exact hm.symm.trans ((coord_mod a c i).symm.mul_left k)
  rw [← sum_filter, ← card_eq_sum_ones]
  let S := (range c).filter (fun j => zone a b c j l)
  have h' : 30*((S.card:ℤ)-1) < (c:ℤ) := by
    have hc : (0:ℤ) < c := by exact_mod_cast (ha.trans (hab.trans hbc))
    refine separate_count (s:=S) hc (by omega) ?_ ?_ ?_
      (by exact_mod_cast hk) (by exact_mod_cast hk') (by exact_mod_cast hs)
      (by exact_mod_cast hs') he
    · intro i hi j hj hij
      exact coords_inj hac (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) hij
    · intro i hi j hj
      exact window_short (ha.trans hab) (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
    · intro i hi j hj
      exact window_short ha (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2
  change S.card ≤ _
  omega

theorem overlap_separate {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hac : a.Coprime c) (h : slopeCheck a b c = true) :
    overlap a b c ≤ 2*a*b*((c+29)/30) := by
  have he : (overlap a b c : ℝ) = ((cells a b c).card:ℝ) :=
    (three_overlap ha hab hbc).symm.trans (three_cells ha hab hbc)
  have he' : overlap a b c = (cells a b c).card := by exact_mod_cast he
  rw [he', cells_sum, Finset.sum_comm]
  simpa only [sum_const, card_range, smul_eq_mul] using
    (Finset.sum_le_sum (s:=range (2*a*b)) (fun l _ => separate_column ha hab hbc hac h l))

end CoreOverlap
