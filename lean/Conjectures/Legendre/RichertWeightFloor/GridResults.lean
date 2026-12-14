import Conjectures.Legendre.RichertWeightFloor.GridInit
import Conjectures.Legendre.RichertWeightFloor.GridIndex

open Set

namespace LegendreFloor.Grid

open Sieve

noncomputable section

private def edge (i : ℕ) : ℝ := (i:ℝ)/K

private def Good (a : ℝ) (U L : Vec) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {d : ℕ}, d < N →
    AtCell K (col d) (row d) P →
    (U d < top K → E P a 1 (U d)) ∧ E P a (-1) (L d)

private def Rows (k : ℕ) (σ : ℝ) (X Y : Vec) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {d : ℕ}, d < N →
    AtCell K (col d) (row d) P → (σ = 1 → X d < top K) →
    (σ = -1 → Y d < top K) → Line P (edge (k-1)) (edge k) σ (X d) (Y d)

private def Mode (k c : ℕ) (σ : ℝ) : Prop :=
  (σ = 1 ∧ c = cap K (k-1)) ∨ (σ = -1 ∧ c = top K)

private theorem cap_le_top (i : ℕ) : cap K i ≤ top K := by
  exact (Nat.add_le_add_right (Nat.div_le_self (S*K) i) 1).trans (by decide)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}
variable {k c x u v d : ℕ} {X Y : Vec} {σ : ℝ}

private theorem avg_line (hk : 3 ≤ k) (hk' : k < K)
    (hc : Mode k c σ) (h0 : E P (edge (k-1)) σ x) (hr : Rows k (-σ) X Y)
    (hu : u < N) (hv : v < N)
    (hs : ∀ t ∈ Icc (edge (k-1)) (edge k),
      AtCell K (col u) (row u) (addPrime P t) ∨
      AtCell K (col v) (row v) (addPrime P t))
    (ht : avg k (X u) (X v) (Y u) (Y v) < c) :
    Line P (edge (k-1)) (edge k) σ x (avg k (X u) (X v) (Y u) (Y v)) := by
  have hx (ha : -σ = 1) : max (X u) (X v) < top K := by
    rcases hc with ⟨h,_⟩ | ⟨_,rfl⟩
    · linarith only [h,ha]
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) ht
  have hy (ha : -σ = -1) : max (Y u) (Y v) < top K := by
    rcases hc with ⟨_,rfl⟩ | ⟨h,_⟩
    · exact lt_of_not_ge fun h =>
        (not_le_of_gt ht) (cap_le_avg_of_top_le_max_right (by omega) h)
    · linarith only [h,ha]
  have hsg : σ = 1 ∨ σ = -1 := hc.imp And.left And.left
  have ha : 0 < edge (k-1) := by
    have := Nat.sub_pos_of_lt (show 1 < k by omega)
    unfold edge K
    positivity
  apply line_step (K := K) rfl rfl (by decide) hk hk' hsg h0
  intro t ht'
  rcases hs t ht' with h | h
  · exact line_mono ha (hr hu h (fun e => (max_lt_iff.mp (hx e)).1)
      (fun e => (max_lt_iff.mp (hy e)).1)) (le_max_left _ _) (le_max_left _ _)
  · exact line_mono ha (hr hv h (fun e => (max_lt_iff.mp (hx e)).2)
      (fun e => (max_lt_iff.mp (hy e)).2)) (le_max_right _ _) (le_max_right _ _)


private theorem slopeVal_line (hd : d < N) (h : AtCell K (col d) (row d) P)
    (hk : 3 ≤ k) (hk' : k < K)
    (hc : Mode k c σ) (h0 : E P (edge (k-1)) σ x) (hr : Rows k (-σ) X Y)
    (ht : σ = -1 → slopeVal c k X Y d < top K) :
    Line P (edge (k-1)) (edge k) σ x (slopeVal c k X Y d) := by
  have hc' : c ≤ top K := hc.elim (fun h => h.2.le.trans (cap_le_top _))
    (fun h => h.2.le)
  by_cases he : slopeVal c k X Y d = c
  · rw [he]
    rcases hc with ⟨rfl,rfl⟩ | ⟨hs,htop⟩
    · exact line_upper_cap rfl rfl (by decide) hk hk' h0
    · exact False.elim ((ne_of_lt (ht hs)) (he.trans htop))
  have hlt : slopeVal c k X Y d < c := lt_of_le_of_ne (min_le_left _ _) he
  have hm : min (leftVal k X Y d) (rightVal k X Y d) ≤ c := by
    by_contra! h'
    exact he (min_eq_left h'.le)
  rw [slopeVal,min_eq_right hm] at hlt ⊢
  rcases le_total (leftVal k X Y d) (rightVal k X Y d) with hle | hle
  · rw [min_eq_left hle] at hlt ⊢
    by_cases hv : col d+k < H
    · rw [leftVal,ite_eq_left hv] at hlt ⊢
      obtain ⟨hl,hr'⟩ := leftVal_indices_lt hd hv
      exact avg_line hk hk' hc h0 hr hl hr' (fun _ => left_cells hd h hk hv) hlt
    · rw [leftVal,ite_eq_right hv] at hlt
      exact False.elim ((not_le_of_gt hlt) hc')
  · rw [min_eq_right hle] at hlt ⊢
    let q := (k-1)/2
    let z := d+(q+1)*M
    let w := if d < H then z else d+q*M
    by_cases hv : 3*M ≤ d ∧ z < N
    · have hw : w < N := by
        unfold w
        split
        · exact hv.2
        · exact (rightVal_indices_lt (k := k) hv).1
      have e : rightVal k X Y d = avg k (X w) (X z) (Y w) (Y z) := by
        unfold rightVal
        dsimp only
        rw [ite_eq_left hv]
        unfold w
        split <;> rfl
      rw [e] at hlt ⊢
      exact avg_line hk hk' hc h0 hr hw hv.2 (fun _ => right_cells hd h hk hv) hlt
    · unfold rightVal at hlt
      dsimp only at hlt
      rw [ite_eq_right hv] at hlt
      exact False.elim ((not_le_of_gt hlt) hc')


private theorem slopes_correct {U L : Vec} (hk : 3 ≤ k) (hk' : k < K)
    (h : Good (edge (k-1)) U L) (r : ℕ) :
    Rows k 1 U (slopes k U L r).1 ∧ Rows k (-1) L (slopes k U L r).2 := by
  induction r with
  | zero =>
    rw [slopes]
    constructor
    · intro ι _ _ P d hd hp hu _
      exact line_upper_cap rfl rfl (by decide) hk hk' ((h hd hp).1 (hu rfl))
    · intro ι _ _ P d hd hp _ hl
      exact False.elim (lt_irrefl (top K) (hl rfl))
  | succ r ih =>
    rw [slopes]
    constructor
    · intro ι _ _ P d hd hp hu hl
      exact slopeVal_line hd hp hk hk' (.inl ⟨rfl,rfl⟩)
        ((h hd hp).1 (hu rfl)) ih.2 hl
    · intro ι _ _ P d hd hp hu hl
      exact slopeVal_line hd hp hk hk' (.inr ⟨rfl,rfl⟩)
        (h hd hp).2 (by rw [neg_neg]; exact ih.1) hl

private theorem advance_correct {U L : Vec} (hk : 3 ≤ k) (hk' : k < K)
    (h : Good (edge (k-1)) U L) : Good (edge k) (advance k U L).1 (advance k U L).2 := by
  have hs := slopes_correct hk hk' h (passes k)
  intro ι _ _ P d hd hp
  let Z := slopes k U L (passes k)
  change (upEnd K k (U d) (Z.1 d) < top K →
    E P (edge k) 1 (upEnd K k (U d) (Z.1 d))) ∧
    E P (edge k) (-1) (loEnd K k (L d) (Z.2 d))
  constructor
  · intro ht
    have hu : U d < top K := by
      unfold upEnd at ht
      exact lt_of_le_of_lt (Nat.le_add_right _ _) ((min_lt_iff.mp ht).resolve_left
        (lt_irrefl _))
    exact upper_endpoint rfl rfl (by decide) hk hk'
      (hs.1 hd hp (fun _ => hu) (by norm_num)) ht
  · exact lower_endpoint_if rfl rfl (by decide) hk hk'
      (fun hl => hs.2 hd hp (by norm_num) (fun _ => hl))

private theorem run_correct (r : ℕ) (hr : r+2 ≤ M) :
    Good (edge (r+2)) (run r).1 (run r).2 := by
  induction r with
  | zero =>
    rw [run,show edge (0+2) = 2/(K:ℝ) by norm_num [edge]]
    intro ι _ _ P d hd hp
    exact grid_first hd hp
  | succ r ih =>
    have hm : M < K := by decide
    rw [run]
    intro ι _ _ P d hd hp
    exact advance_correct (k := r+3) (U := (run r).1) (L := (run r).2)
      (by omega) (by omega) (by
        intro ι _ _ P d hd hp
        exact ih (by omega) hd hp) hd hp

theorem grid_proof (hd : d < N) (h : AtCell K (col d) (row d) P) :
    ((run 208).1 d < top K → E P (1/8) 1 ((run 208).1 d)) ∧
      E P (1/8) (-1) ((run 208).2 d) := by
  have he : edge (208+2) = 1/8 := by norm_num [edge,K]
  have hgood := run_correct 208 (by decide) hd h
  rw [he] at hgood
  exact hgood

end

end LegendreFloor.Grid
