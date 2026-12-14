import Conjectures.LonelyRunner.CoreForbiddenOverlap.Grid

open Finset
open scoped Classical BigOperators
noncomputable section
namespace CoreOverlap

def coord (a c j : ℕ) : ℤ := (centre a c j : ℤ) - ((c/2 : ℕ):ℤ)

theorem coord_mod (a c j : ℕ) :
    coord a c j ≡ (a:ℤ)*j [ZMOD c] := by
  have h : (centre a c j : ℤ) ≡ ((a*j+c/2 : ℕ):ℤ) [ZMOD c] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  unfold coord
  push_cast at h
  simpa using h.sub_right ((c/2 : ℕ):ℤ)

theorem coord_unique {a c j : ℕ} {x : ℤ}
    (h : x ≡ (a:ℤ)*j [ZMOD c]) (h₁ : -(c:ℤ) < 2*x) (h₂ : 2*x < (c:ℤ)) :
    x = coord a c j := by
  let m := ((c/2 : ℕ):ℤ)
  have h' := (h.trans (coord_mod a c j).symm).add_right m
  have h'' : (x+m) % c = (centre a c j : ℤ) % c := by
    simpa only [coord, show ((c/2 : ℕ):ℤ) = m from rfl, sub_add_cancel] using h'.eq
  have hc : centre a c j < c := Nat.mod_lt _ (by omega)
  dsimp [m] at h''
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h''
  unfold coord
  omega

def window (a b c j l : ℕ) : Prop :=
  -((b:ℤ)*c) ≤ 20*b*coord a c j + l - (a:ℤ)*b ∧
    20*b*coord a c j + l - (a:ℤ)*b < (b:ℤ)*c

theorem window_iff {a b c j l : ℕ} (hb : 0 < b) (hac : a < c) (hl : l < 2*a*b) :
    slot (b*c) (((l + 20*(a*b)*j:ℕ):ℤ) - ((a*b:ℕ):ℤ)) ↔ window a b c j l := by
  have hp : (0:ℤ) < b := by omega
  have hp' : (a:ℤ)*b < (b:ℤ)*c := by
    rw [mul_comm (b:ℤ)]
    exact mul_lt_mul_of_pos_right (by omega) hp
  have hl' : (l:ℤ) < 2*(a:ℤ)*b := by exact_mod_cast hl
  have eq (k : ℤ) :
      ((l + 20*(a*b)*j:ℕ):ℤ) - ((a*b:ℕ):ℤ) - 20*((b*c:ℕ):ℤ)*k =
        20*(b:ℤ)*((a:ℤ)*j - c*k) + l - (a:ℤ)*b := by
    push_cast
    ring
  constructor
  · rintro ⟨k,hk⟩
    rw [eq k] at hk
    push_cast at hk
    let x := (a:ℤ)*j - c*k
    have he : x = coord a c j := by
      apply coord_unique
      · exact Int.sub_modulus_mul_modEq_iff.mpr (Int.ModEq.refl _)
      · apply lt_of_mul_lt_mul_left _ hp.le
        dsimp [x]
        linarith only [hk.1,hl',hp']
      · apply lt_of_mul_lt_mul_left _ hp.le
        dsimp [x]
        have hc : 0 < c := by omega
        have hpos : 0 < (b:ℤ)*c := by positivity
        linarith only [hk.2,Int.natCast_nonneg l,hp',hpos]
    unfold window
    rw [← he]
    exact hk
  · intro hw
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp (coord_mod a c j)
    refine ⟨k, ?_⟩
    rw [eq, hk, add_sub_cancel_right]
    push_cast
    exact hw

theorem window_bounds (a b c j l : ℕ) :
    window a b c j l ↔ lower a b c j ≤ l ∧ l < upper a b c j := by
  unfold window lower upper coord
  rw [mul_sub]
  have he₁ : ((a*b : ℕ):ℤ) = (a:ℤ)*b := by push_cast; rfl
  have he₂ : ((b*c : ℕ):ℤ) = (b:ℤ)*c := by push_cast; rfl
  have he₃ : ((20*b*centre a c j : ℕ):ℤ) = 20*b*(centre a c j:ℤ) := by push_cast; rfl
  have he₄ : ((20*b*(c/2) : ℕ):ℤ) = 20*b*((c/2 : ℕ):ℤ) := by push_cast; rfl
  rw [← he₁, ← he₂, ← he₃, ← he₄]
  omega

def zone (a b c j l : ℕ) := window a b c j l ∧ window b a c j l

def cells (a b c : ℕ) : Finset (ℕ × ℕ) :=
  (range c ×ˢ range (2*a*b)).filter fun u => zone a b c u.1 u.2

def gridPred (a b c i : ℕ) : Prop :=
  slot (b*c) ((i:ℤ) - ((a*b:ℕ):ℤ)) ∧ slot (a*c) ((i:ℤ) - ((a*b:ℕ):ℤ)) ∧
    i % (20*(a*b)) < 2*(a*b)

theorem grid_zone {a b c j l : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hl : l < 2*a*b) :
    gridPred a b c (l+20*(a*b)*j) ↔ zone a b c j l := by
  have hl' : l < 2*b*a := by rwa [mul_right_comm]
  have e := window_iff (j:=j) ha hbc hl'
  rw [mul_comm b a] at e
  have h : (l + 20*(a*b)*j) % (20*(a*b)) < 2*(a*b) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [mul_assoc] at hl; omega)]
    rwa [← mul_assoc]
  rw [gridPred, zone, window_iff (ha.trans hab) (hab.trans hbc) hl, e, and_iff_left h]

theorem cells_card {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (cells a b c).card = ((range (20*(a*b)*c)).filter (gridPred a b c)).card := by
  let d := 20*(a*b)
  have hb := ha.trans hab
  have hd : 0 < d := by unfold d; positivity
  have br (l : ℕ) (hl : l < 2*a*b) : l < d := by
    rw [mul_assoc] at hl
    unfold d
    omega
  refine card_bij' (fun u _ => u.2 + d*u.1) (fun i _ => (i/d,i % d)) ?_ ?_ ?_ ?_
  · rintro ⟨j,l⟩ hu
    simp only [cells,mem_filter,mem_product,mem_range] at hu
    obtain ⟨⟨hj,hl⟩,hz⟩ := hu
    refine mem_filter.mpr ⟨mem_range.mpr ?_, (grid_zone ha hab hbc hl).mpr hz⟩
    have h := Nat.mul_le_mul_left d hj
    rw [Nat.mul_succ] at h
    change l + d*j < d*c
    have := br l hl
    omega
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have hi' : i < c*d := by rw [mul_comm]; exact mem_range.mp hi
    have hl : i % d < 2*a*b := by rw [mul_assoc]; exact hp.2.2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr hi'),
      mem_range.mpr hl⟩, (grid_zone ha hab hbc hl).mp ?_⟩
    change gridPred a b c (i % d + d*(i/d))
    rwa [Nat.mod_add_div]
  · rintro ⟨j,l⟩ hu
    have hl : l < d := br l (mem_range.mp (mem_product.mp (mem_filter.mp hu).1).2)
    exact Prod.ext (by
      change (l+d*j)/d = j
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hl, zero_add]) (by
      change (l+d*j) % d = l
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl])
  · intro i _
    exact Nat.mod_add_div _ _

theorem three_cells {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    20*(a:ℝ)*b*c * three a b c = ((cells a b c).card:ℝ) := by
  let N := 20*(a*b)*c
  let f := fun t => hits a t ∧ hits b t ∧ hits c t
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hn : 0 < N := by unfold N; positivity
  have hm : MeasurableSet {t | f t} :=
    (hits_meas a).inter ((hits_meas b).inter (hits_meas c))
  have hp (t) : f (t+1) ↔ f t := by simp only [f, hits_period]
  have ht := translate_vol hm hp (-(((a*b : ℕ):ℝ)/N))
  simp_rw [← sub_eq_add_neg] at ht
  rw [three, three_set, ← ht, cells_card ha hab hbc, mul_comm]
  have he : 20*(a:ℝ)*b*c = N := by unfold N; push_cast; ring
  rw [he]
  refine grid_count hn _ ?_ (gridPred a b c) ?_
  · exact fun _ h => h.1
  intro i hi t ht'
  have h := strip_sub hn hi ht'
  have e₁ := slot_grid (v:=a) (w:=b*c) hn (by positivity) (by unfold N; ring) ht' (a*b)
  have e₂ := slot_grid (v:=b) (w:=a*c) hn (by positivity) (by unfold N; ring) ht' (a*b)
  have e₃ := slot_grid (v:=c) (w:=a*b) hn (by positivity) rfl ht' (a*b)
  have e₄ : slot (a*b) ((i:ℤ) - ((a*b:ℕ):ℤ)) ↔ i % (20*(a*b)) < 2*(a*b) := by
    rw [slot_iff (by positivity : 0 < a*b), sub_add_cancel]
    norm_cast
  simp only [gridPred, spanSet, Set.mem_ofPred_eq, f,h,true_and,e₁,e₂,e₃,e₄]

theorem cells_sum (a b c : ℕ) : (cells a b c).card =
    ∑ j ∈ range c, ∑ l ∈ range (2*a*b), if zone a b c j l then 1 else 0 := by
  rw [cells, card_eq_sum_ones, sum_filter, sum_product]

theorem row_count (a b c j : ℕ) :
    (∑ l ∈ range (2*a*b), if zone a b c j l then 1 else 0 : ℕ) = cell a b c j := by
  let L := max (lower a b c j) (lower b a c j)
  let U := min (2*a*b) (min (upper a b c j) (upper b a c j))
  have he : ((range (2*a*b)).filter (zone a b c j)) = Ico L U := by
    ext l
    simp only [mem_filter, mem_range, zone, window_bounds, mem_Ico, L, U, max_le_iff, lt_min_iff]
    tauto
  rw [← sum_filter, ← card_eq_sum_ones, he, Nat.card_Ico]
  rfl

theorem near_of_window {a b c j l : ℕ} (hb : 0 < b) (hl : l < 2*a*b)
    (h : window a b c j l) : near a c j = true := by
  have hb' : 0 < (b:ℤ) := by omega
  have hl' : (l:ℤ) < 2*(a:ℤ)*b := by exact_mod_cast hl
  unfold window coord at h
  have h₁ : 20*(centre a c j:ℤ) < 20*((c/2:ℕ):ℤ) + ((a:ℤ)+c) := by
    apply lt_of_mul_lt_mul_left _ hb'.le
    linarith only [h.2,Int.natCast_nonneg l]
  have h₂ : 20*((c/2:ℕ):ℤ) < 20*(centre a c j:ℤ) + ((a:ℤ)+c) := by
    apply lt_of_mul_lt_mul_left _ hb'.le
    linarith only [h.1,hl']
  simp only [near,decide_eq_true_eq]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem checkedCell_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c j : ℕ) :
    checkedCell a b c j = cell a b c j := by
  unfold checkedCell
  split
  · rfl
  next hn =>
    rw [← row_count]
    symm
    apply sum_eq_zero
    intro l hl
    apply ite_eq_right
    intro hz
    have hl' := mem_range.mp hl
    exact hn (Bool.and_eq_true_iff.mpr ⟨near_of_window hb hl' hz.1,
      near_of_window ha (by rwa [mul_right_comm]) hz.2⟩)

theorem three_overlap {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    20*(a:ℝ)*b*c * three a b c = (overlap a b c : ℝ) := by
  rw [three_cells ha hab hbc, cells_sum, overlap, sumTo_eq]
  simp_rw [row_count,checkedCell_eq ha (ha.trans hab)]

end CoreOverlap
