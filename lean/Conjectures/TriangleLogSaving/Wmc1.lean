import Mathlib

-- Interval sums, cumulative sums and the records of local modifications.
noncomputable section
namespace TH
open Finset
open scoped Classical

abbrev Seq := ℕ → ℝ
def S (a : Seq) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
def D (a : Seq) (N h x : ℕ) : ℝ :=
  ∑ j ∈ Ioc (x-h) (min x N), a j
def Energy (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
def Good (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  Energy a N B ∧ (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Icc 1 N, a i) = 0

def P (a : Seq) (N : ℕ) : ℝ :=
  (range (2*N+1)).sup' (by simp) (fun t => |S a N t|)

def F (a : Seq) (N x : ℕ) : ℝ := ∑ j ∈ Icc 1 (min N x), a j
def window (N h x : ℕ) : Finset ℕ := Ioc (x-h) (min x N)
def ends (N H s : ℕ) : Finset ℕ := (Icc 1 (2*N)).filter fun y => y % H = s
def budget (a : Seq) (N H : ℕ) (R : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ H → (∑ x ∈ Icc 1 (2*N), (D a N d x)^2) ≤ d * R
def edits (a b : Seq) (N : ℕ) : ℝ := ((Icc 1 N).filter fun i => a i ≠ b i).card

structure Patch (a b : Seq) (N H s : ℕ) (R : ℝ) : Prop where
  bound : ∀ i ∈ Icc 1 N, |b i| ≤ 1
  bal : ∀ y ∈ ends N H s, D b N H y = 0
  local_cost : ∀ y ∈ ends N H s, (∑ j ∈ window N H y, |a j - b j|) ≤ |D a N H y|
  full : (∑ y ∈ ends N H s, D a N H y ^ 2) ≤ 2*R
  part : (∑ y ∈ ends N H s, ∑ d ∈ Icc 1 H, D a N d y ^ 2) ≤ 2*H*R
  count : edits a b N ^ 2 * H ≤ 18*N*R

end TH
end

-- Arbitrary interval sums as differences of truncated cumulative sums.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem D_prefix (a : Seq) (N h x : ℕ) :
    D a N h x = F a N x - F a N (x-h) := by
  have hu : Icc 1 (min N x) = Icc 1 (min N (x-h)) ∪ Ioc (x-h) (min x N) := by
    ext i
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (min N (x-h))) (Ioc (x-h) (min x N)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hj
    omega
  rw [F,hu,sum_union hd,D,F,add_sub_cancel_left]

end TH
end

-- Sort the windows by endpoint residue. Averaging chooses a shift
-- controlling both the full blocks and all their shorter suffixes.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem patch_sep {N H s y z : ℕ} (hy : y ∈ ends N H s)
    (hz : z ∈ ends N H s) (hlt : y < z) : y+H ≤ z := by
  have ey := Nat.mod_add_div y H
  have ez := Nat.mod_add_div z H
  rw [(mem_filter.mp hy).2] at ey
  rw [(mem_filter.mp hz).2] at ez
  have h : y/H < z/H := by
    by_contra! he
    have := Nat.mul_le_mul_left H he
    omega
  have hm := Nat.mul_le_mul_left H (show y/H + 1 ≤ z/H from h)
  rw [Nat.mul_succ] at hm
  omega

def patchOwner (H s x : ℕ) :=
  if x % H ≤ s then H*(x/H)+s else H*(x/H)+s+H

theorem patch_owner {N H s x : ℕ} (hh : 1 ≤ H) (hn : H ≤ N) (hs : s < H)
    (hx : x ∈ Icc 1 N) :
    patchOwner H s x ∈ ends N H s ∧ x ∈ window N H (patchOwner H s x) := by
  have hd := Nat.mod_add_div x H
  have hr := Nat.mod_lt x hh
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  simp only [patchOwner,ends,window,mem_filter,mem_Icc,mem_Ioc]
  split_ifs <;> simp [Nat.mod_eq_of_lt hs] <;> omega

theorem patch_unique {N H s x y z : ℕ} (hy : y ∈ ends N H s) (hz : z ∈ ends N H s)
    (hxy : x ∈ window N H y) (hxz : x ∈ window N H z) : y = z := by
  simp only [window,mem_Ioc] at hxy hxz
  rcases lt_trichotomy y z with h|h|h
  · have := patch_sep hy hz h
    omega
  · exact h
  · have := patch_sep hz hy h
    omega

theorem patch_window_sub {N H y : ℕ} : window N H y ⊆ Icc 1 N := by
  intro x hx
  have := mem_Ioc.mp hx
  exact mem_Icc.mpr (by omega)

theorem sum_windows {N H s : ℕ} (hh : 1 ≤ H) (hn : H ≤ N) (hs : s < H) (f : Seq) :
    (∑ j ∈ Icc 1 N, f j) = ∑ y ∈ ends N H s, ∑ j ∈ window N H y, f j := by
  have he : Icc 1 N = (ends N H s).biUnion (window N H) := by
    ext x
    constructor
    · intro hx
      exact mem_biUnion.mpr ⟨_,patch_owner hh hn hs hx⟩
    · intro hx
      obtain ⟨_,_,hj⟩ := mem_biUnion.mp hx
      exact patch_window_sub hj
  rw [he]
  apply sum_biUnion
  intro y hy z hz hne
  exact disjoint_left.mpr fun _ hxy hxz => hne (patch_unique hy hz hxy hxz)

theorem patch_count_ends {N H s : ℕ} (hn : H ≤ N) :
    (ends N H s).card*H ≤ 3*N := by
  let J (y : ℕ) := Ioc y (y+H)
  have hd : Set.PairwiseDisjoint (↑(ends N H s) : Set ℕ) J := by
    intro y hy z hz hne
    apply disjoint_left.mpr
    intro x hxy hxz
    simp only [J,mem_Ioc] at hxy hxz
    rcases lt_or_gt_of_ne hne with h|h
    · have := patch_sep hy hz h
      omega
    · have := patch_sep hz hy h
      omega
  have hsub : (ends N H s).biUnion J ⊆ Icc 1 (3*N) := by
    intro x hx
    obtain ⟨y,hy,hj⟩ := mem_biUnion.mp hx
    have h₁ := mem_Icc.mp (mem_filter.mp hy).1
    have h₂ := mem_Ioc.mp hj
    exact mem_Icc.mpr (by omega)
  have hc := card_le_card hsub
  rw [card_biUnion hd] at hc
  simpa [J,sum_const,smul_eq_mul] using hc

theorem patch_shift {N H : ℕ} {a : Seq} {R : ℝ} (hh : 1 ≤ H) (hr : 0 ≤ R)
    (he : budget a N H R) :
    ∃ s < H, (∑ y ∈ ends N H s, D a N H y ^ 2) ≤ 2*R ∧
      (∑ y ∈ ends N H s, ∑ d ∈ Icc 1 H, D a N d y ^ 2) ≤ 2*H*R := by
  let C (y : ℕ) := (H:ℝ)*D a N H y ^ 2 + ∑ d ∈ Icc 1 H, D a N d y ^ 2
  have hav : (∑ s ∈ range H, ∑ y ∈ ends N H s, C y) =
      ∑ y ∈ Icc 1 (2*N), C y := by
    simp only [ends,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp [Nat.mod_lt y hh]
  have hpart : (∑ y ∈ Icc 1 (2*N), ∑ d ∈ Icc 1 H, D a N d y ^ 2) ≤ H*((H:ℝ)*R) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _d ∈ Icc 1 H, (H:ℝ)*R := by
        apply sum_le_sum
        intro d hd
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
        exact (he d h₁ h₂).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hr)
      _ = _ := by simp [sum_const,nsmul_eq_mul]
  have hsum : (∑ s ∈ range H, ∑ y ∈ ends N H s, C y) ≤
      ∑ _s ∈ range H, 2*(H:ℝ)*R := by
    rw [hav,sum_const,nsmul_eq_mul,card_range]
    unfold C
    rw [sum_add_distrib,← mul_sum]
    linarith only [hpart,mul_le_mul_of_nonneg_left (he H hh le_rfl) (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  obtain ⟨s,hs,h⟩ := exists_le_of_sum_le (show (range H).Nonempty from ⟨0,mem_range.mpr hh⟩) hsum
  refine ⟨s,mem_range.mp hs,?_⟩
  unfold C at h
  rw [sum_add_distrib,← mul_sum] at h
  have hA : 0 ≤ ∑ y ∈ ends N H s, ∑ d ∈ Icc 1 H, D a N d y ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ y ∈ ends N H s, D a N H y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp : (0:ℝ) < H := by exact_mod_cast hh
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h,hA]
  · linarith only [h,mul_nonneg hp.le hB]

end TH
end

-- Balance a block by spending exactly its absolute imbalance in total variation.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem patch_fill {J : Finset ℕ} {p : Seq} {t : ℝ}
    (hp : ∀ i ∈ J, |p i| ≤ 1) (ht : 0 ≤ t) (hs : t ≤ ∑ i ∈ J, p i) :
    ∃ e : Seq, (∀ i ∈ J, 0 ≤ e i ∧ e i ≤ 1 + p i) ∧
      (∑ i ∈ J, e i) = t ∧
      (∑ i ∈ J, if e i = 0 then (0:ℝ) else 1) ≤ t+1 := by
  induction J using Finset.induction_on generalizing t with
  | empty =>
    rw [sum_empty] at hs
    have ht0 : t = 0 := le_antisymm hs ht
    exact ⟨fun _ => 0,by simp [ht0]⟩
  | @insert i J hi ih =>
    have hp' (j : ℕ) (hj : j ∈ J) := hp j (mem_insert_of_mem hj)
    have hcap := abs_le.mp (hp i (mem_insert_self _ _))
    rw [sum_insert hi] at hs
    by_cases hsmall : t ≤ 1 + p i
    · let e : Seq := fun j => if j = i then t else 0
      refine ⟨e,?_,?_,?_⟩
      · intro j hj
        have hj' := abs_le.mp (hp j hj)
        unfold e
        split_ifs <;> constructor <;> first | subst j; assumption | linarith
      · simp [e]
      · have hz : (∑ j ∈ J, if e j = 0 then (0:ℝ) else 1) = 0 := by
          apply sum_eq_zero
          intro j hj
          have hji : j ≠ i := by rintro rfl; exact hi hj
          simp [e,hji]
        rw [sum_insert hi,hz]
        split <;> linarith
    let u := if p i ≤ 0 then 0 else 1 + p i
    have hu : 0 ≤ u ∧ u ≤ 1+p i ∧ u ≤ t ∧ t-u ≤ ∑ j ∈ J, p j := by
      unfold u
      split <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
    have hc : (if u = 0 then (0:ℝ) else 1) ≤ u := by
      unfold u
      split_ifs <;> first | contradiction | linarith
    obtain ⟨e,he,hE,hc'⟩ := ih hp' (sub_nonneg.mpr hu.2.2.1) hu.2.2.2
    let v : Seq := fun j => if j = i then u else e j
    have hv (j : ℕ) (hj : j ∈ J) : v j = e j := by
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [v,hji]
    have hvi : v i = u := by simp [v]
    refine ⟨v,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [hvi]
        exact ⟨hu.1,hu.2.1⟩
      · rw [hv j hj]
        exact he j hj
    · rw [sum_insert hi,hvi,sum_congr rfl hv,hE]
      ring
    · have hv' : (∑ j ∈ J, if v j = 0 then (0:ℝ) else 1) =
          ∑ j ∈ J, if e j = 0 then (0:ℝ) else 1 := by
        exact sum_congr rfl fun j hj => by rw [hv j hj]
      rw [sum_insert hi,hvi,hv']
      linarith only [hc,hc']

theorem patch_local {a : Seq} {J : Finset ℕ} (ha : ∀ i ∈ J, |a i| ≤ 1) :
    ∃ b : Seq, (∀ i ∈ J, |b i| ≤ 1) ∧ (∑ i ∈ J, b i) = 0 ∧
      (∑ i ∈ J, |a i-b i|) ≤ |∑ i ∈ J, a i| ∧
      (∑ i ∈ J, if a i ≠ b i then (1:ℝ) else 0) ≤ |∑ i ∈ J, a i| + 1 := by
  let t := ∑ i ∈ J, a i
  let σ : ℝ := if 0 ≤ t then 1 else -1
  have hs : σ = 1 ∨ σ = -1 := by unfold σ; split <;> simp
  have hs' : |σ| = 1 := by rcases hs with h|h <;> simp [h]
  have ht : σ * t = |t| := by
    unfold σ
    split
    · rename_i h
      rw [one_mul,abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  have hp : ∀ i ∈ J, |σ * a i| ≤ 1 := by
    intro i hi
    rw [abs_mul,hs',one_mul]
    exact ha i hi
  have hsum : |t| ≤ ∑ i ∈ J, σ * a i := by
    rw [← mul_sum]
    exact ht.ge
  obtain ⟨e,he,hsum',hcnt⟩ := patch_fill (p := fun i => σ * a i) hp (abs_nonneg t) hsum
  let b : Seq := fun i => a i - σ * e i
  refine ⟨b,?_,?_,?_,?_⟩
  · intro i hi
    have ha' := abs_le.mp (ha i hi)
    have hu := he i hi
    unfold b
    rcases hs with h|h <;> rw [h] at hu ⊢ <;> rw [abs_le] <;> constructor <;> linarith
  · unfold b
    rw [sum_sub_distrib, ← mul_sum, hsum', ← ht, ← mul_assoc]
    have hss : σ * σ = 1 := by rcases hs with h|h <;> rw [h] <;> norm_num
    rw [hss,one_mul]
    exact sub_self _
  · apply le_of_eq
    refine Eq.trans ?_ hsum'
    apply sum_congr rfl
    intro i hi
    unfold b
    rw [sub_sub_cancel,abs_mul,hs',abs_of_nonneg (he i hi).1,one_mul]
  · refine le_trans ?_ hcnt
    apply sum_le_sum
    intro i _
    by_cases h : e i = 0
    · simp [b,h]
    · rw [ite_eq_right h]
      split <;> norm_num

end TH
end

-- The local modifications fit together with a sublinear edit count.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem patch_edit_count {N H s : ℕ} {a b : Seq} {R : ℝ} (hh : 1 ≤ H)
    (hn : H ≤ N) (hs : s < H) (hr : 3 * (N:ℝ) ≤ R)
    (hfull : (∑ y ∈ ends N H s, D a N H y ^ 2) ≤ 2*R)
    (hloc : ∀ y ∈ ends N H s,
      (∑ i ∈ window N H y, if a i ≠ b i then (1:ℝ) else 0) ≤ |D a N H y|+1) :
    edits a b N ^ 2 * H ≤ 18*N*R := by
  let Y := ends N H s
  let u := fun y => |D a N H y|+1
  have hR : 0 ≤ R := (by positivity : (0:ℝ) ≤ 3*N).trans hr
  have hY : (Y.card:ℝ) * H ≤ 3*N := by
    exact_mod_cast (patch_count_ends (s:=s) hn)
  have hY' : (Y.card:ℝ) ≤ R := by
    calc
      _ ≤ Y.card * (H:ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hh)
      _ ≤ _ := hY.trans hr
  have hsum : edits a b N ≤ ∑ y ∈ Y, u y := by
    calc
      _ = ∑ i ∈ Icc 1 N, if a i ≠ b i then (1:ℝ) else 0 := by
        simp only [edits,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      _ ≤ _ := by
        rw [sum_windows hh hn hs]
        exact sum_le_sum hloc
  have hsq : (∑ y ∈ Y, u y ^ 2) ≤ 6*R := by
    calc
      _ ≤ ∑ y ∈ Y, (2 * D a N H y ^ 2 + 2) := by
        apply sum_le_sum
        intro y _
        unfold u
        nlinarith [sq_nonneg (|D a N H y|-1),sq_abs (D a N H y)]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        change (∑ y ∈ Y, D a N H y ^ 2) ≤ _ at hfull
        linarith only [hfull,hY']
  calc
    _ ≤ (∑ y ∈ Y, u y)^2 * H :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 2) (Nat.cast_nonneg _)
    _ ≤ Y.card * (∑ y ∈ Y, u y ^ 2) * H :=
      mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq (Nat.cast_nonneg _)
    _ = (Y.card * (H:ℝ)) * (∑ y ∈ Y, u y ^ 2) := by ring
    _ ≤ (3*(N:ℝ)) * (6*R) :=
      mul_le_mul hY hsq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem patch_exists {N H : ℕ} {a : Seq} {R : ℝ} (hh : 1 ≤ H) (hn : H ≤ N)
    (hr : 3 * (N:ℝ) ≤ R) (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1) (he : budget a N H R) :
    ∃ s < H, ∃ b : Seq, Patch a b N H s R := by
  have hR : 0 ≤ R := (by positivity : (0:ℝ) ≤ 3*N).trans hr
  obtain ⟨s,hs,hfull,hpart⟩ := patch_shift hh hR he
  have hlocal (y : ℕ) :=
    patch_local (J := window N H y) (a := a) (fun i hi => ha i (patch_window_sub hi))
  let g (y : ℕ) := Classical.choose (hlocal y)
  have hg (y : ℕ) := Classical.choose_spec (hlocal y)
  let b : Seq := fun x => g (patchOwner H s x) x
  have hb (y : ℕ) (hy : y ∈ ends N H s) (x : ℕ) (hx : x ∈ window N H y) :
      b x = g y x := by
    obtain ⟨ho,hx'⟩ := patch_owner hh hn hs (patch_window_sub hx)
    unfold b
    rw [patch_unique ho hy hx' hx]
  refine ⟨s,hs,b,⟨?_,?_,?_,hfull,hpart,?_⟩⟩
  · intro x hx
    exact (hg _).1 x (patch_owner hh hn hs hx).2
  · intro y hy
    exact (sum_congr rfl (hb y hy)).trans (hg y).2.1
  · intro y hy
    apply le_trans _ (hg y).2.2.1
    apply sum_le_sum
    intro x hx
    rw [hb y hy x hx]
  · apply patch_edit_count hh hn hs hr hfull
    intro y hy
    apply le_trans _ (hg y).2.2.2
    apply sum_le_sum
    intro x hx
    rw [hb y hy x hx]

end TH
end

-- A short interval intersects at most two blocks. Each index contributes
-- to exactly d intervals of length d, including near the right boundary.
noncomputable section
namespace TH
open Finset
open scoped Classical

def Covers (N H s : ℕ) : Prop :=
  ∀ f : Seq, (∑ j ∈ Icc 1 N, f j) = ∑ y ∈ ends N H s, ∑ j ∈ window N H y, f j

theorem in_window {j N H y : ℕ} (hj : j ∈ window N H y) : j ∈ Icc 1 N := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
  exact mem_Icc.mpr (by omega)

def piece (z : Seq) (N H y d x : ℕ) : ℝ :=
  ∑ j ∈ window N H y, if j ∈ window N d x then z j else 0

variable {N H s d x y : ℕ} {z : Seq}

theorem piece_eq (z : Seq) (N H y d x : ℕ) :
    piece z N H y d x = ∑ j ∈ (window N H y).filter (fun j => j ∈ window N d x), z j :=
  (sum_filter _ _).symm

theorem reblock (hc : Covers N H s) (z : Seq) (d x : ℕ) :
    D z N d x = ∑ y ∈ ends N H s, piece z N H y d x := by
  have he : (Icc 1 N).filter (fun j => j ∈ window N d x) = window N d x := by
    ext j
    rw [mem_filter]
    exact and_iff_right_of_imp in_window
  have h := hc (fun j => if j ∈ window N d x then z j else 0)
  rw [← sum_filter,he] at h
  exact h

theorem piece_range (h : piece z N H y d x ≠ 0) : x < y+d ∧ y < x+H := by
  rw [piece_eq] at h
  obtain ⟨j,hj,_⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
  rw [window,mem_Ioc] at h₁ h₂
  omega

theorem piece_count (z : Seq) (hle : d ≤ H) (s x N : ℕ) :
    ((ends N H s).filter fun y => piece z N H y d x ≠ 0).card ≤ 2 := by
  let T := (ends N H s).filter fun y => piece z N H y d x ≠ 0
  have hsep {y v : ℕ} (hy : y ∈ T) (hv : v ∈ T) (hs : y < v) : y < x ∧ x < v := by
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have h₁ := piece_range hy'
    have h₂ := piece_range hv'
    have h₃ := patch_sep hy hv hs
    omega
  have h₁ : (T.filter fun y => y ≤ x).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with he|he|he
    · have := hsep hi hj he; omega
    · exact he
    · have := hsep hj hi he; omega
  have h₂ : (T.filter fun y => x < y).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with he|he|he
    · have := hsep hi hj he; omega
    · exact he
    · have := hsep hj hi he; omega
  have he := card_filter_add_card_filter_not (s:=T) (fun y => y ≤ x)
  simp only [not_le] at he
  change T.card ≤ 2
  omega

theorem piece_sum (hd : d ≤ N) (z : Seq) (H y : ℕ) :
    (∑ x ∈ Icc 1 (2*N), piece z N H y d x) = d * ∑ j ∈ window N H y, z j := by
  unfold piece
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  have he : (Icc 1 (2*N)).filter (fun x => j ∈ window N d x) = Ico j (j+d) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (in_window hj)
    ext x
    simp only [mem_filter,mem_Icc,window,mem_Ioc,mem_Ico]
    omega
  rw [← sum_filter,he,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]

end TH
end

-- Charge the squared cost of a short interval to its two possible blocks.
noncomputable section
namespace TH
open Finset
open scoped Classical
variable {a b : Seq} {N H s y d x : ℕ} {R : ℝ}

theorem D_sub (a b : Seq) (N h x : ℕ) : D (a-b) N h x = D a N h x - D b N h x := by
  simp only [D,Pi.sub_apply,sum_sub_distrib]

theorem corr_short (hp : Patch a b N H s R) (hy : y ∈ ends N H s) (hd : d ≤ H) :
    |D (a-b) N d y| ≤ |D a N H y| := by
  have hs : window N d y ⊆ window N H y := by
    intro j hj
    rw [window,mem_Ioc] at hj ⊢
    omega
  apply le_trans _ (hp.local_cost _ hy)
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)

theorem piece_sq (hp : Patch a b N H s R) (hy : y ∈ ends N H s) (d x : ℕ) :
    (piece (a-b) N H y d x)^2 ≤ |D a N H y| * piece (fun i => |a i - b i|) N H y d x := by
  have he : |piece (a-b) N H y d x| ≤ piece (fun i => |a i - b i|) N H y d x := by
    rw [piece_eq,piece_eq]
    exact abs_sum_le_sum_abs _ _
  have hu : piece (fun i => |a i - b i|) N H y d x ≤ |D a N H y| := by
    rw [piece_eq]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)).trans (hp.local_cost _ hy)
  rw [← sq_abs,sq]
  exact mul_le_mul (he.trans hu) he (abs_nonneg _) (abs_nonneg _)

theorem corr_local (hp : Patch a b N H s R) (hc : Covers N H s) (hd : d ≤ H) (x : ℕ) :
    (D (a-b) N d x)^2 ≤ 2 * ∑ y ∈ ends N H s,
      |D a N H y| * piece (fun i => |a i - b i|) N H y d x := by
  let f (y : ℕ) := piece (a-b) N H y d x
  let T := (ends N H s).filter fun y => f y ≠ 0
  have he : D (a-b) N d x = ∑ y ∈ T, f y := by
    rw [reblock hc]
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hn
    by_contra hf
    exact hn (mem_filter.mpr ⟨hy,hf⟩)
  have hT : (T.card:ℝ) ≤ 2 := by exact_mod_cast piece_count (a-b) hd s x N
  rw [he]
  calc
    _ ≤ (T.card:ℝ) * ∑ y ∈ T, f y ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 2 * ∑ y ∈ ends N H s, f y ^ 2 :=
      mul_le_mul hT (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun _ hy => piece_sq hp hy d x) (by norm_num)

theorem corr_bound (hp : Patch a b N H s R) (hc : Covers N H s)
    (hn : H ≤ N) (hd : d ≤ H) :
    (∑ x ∈ Icc 1 (2*N), (D (a-b) N d x)^2) ≤ 4*d*R := by
  calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), 2 * ∑ y ∈ ends N H s,
        |D a N H y| * piece (fun i => |a i - b i|) N H y d x :=
      sum_le_sum fun x _ => corr_local hp hc hd x
    _ ≤ 2 * ∑ y ∈ ends N H s, (d:ℝ) * (D a N H y)^2 := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro y hy
      rw [← mul_sum,piece_sum (hd.trans hn)]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hp.local_cost y hy) (Nat.cast_nonneg d)) (abs_nonneg _)).trans
      rw [mul_left_comm,← sq,sq_abs]
    _ ≤ 2 * (d * (2*R)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.full (Nat.cast_nonneg _))
        (by norm_num)
    _ = _ := by ring

theorem patched_budget (hp : Patch a b N H s R) (hc : Covers N H s)
    (hn : H ≤ N) (he : budget a N H R) : budget b N H (10*R) := by
  intro d hd hd'
  calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), (2*(D a N d x)^2 + 2*(D (a-b) N d x)^2) := by
      apply sum_le_sum
      intro x _
      rw [D_sub]
      nlinarith only [sq_nonneg (2*D a N d x - D b N d x)]
    _ ≤ 2 * (d*R) + 2 * (4*d*R) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (he d hd hd') (by norm_num))
        (mul_le_mul_of_nonneg_left (corr_bound hp hc hn hd') (by norm_num))
    _ = _ := by ring

end TH
end

-- Every chosen endpoint has zero cumulative sum after the edits. This turns
-- the cumulative sums inside a block into suffix sums controlled by the shift.
noncomputable section
namespace TH
open Finset
open scoped Classical

variable {a b : Seq} {N H s y d x : ℕ} {R : ℝ}

theorem patched_sum (hp : Patch a b N H s R) (hc : Covers N H s) :
    (∑ j ∈ Icc 1 N, b j) = 0 := by
  rw [hc b]
  exact sum_eq_zero fun _ hy => hp.bal _ hy

theorem at_boundary (hp : Patch a b N H s R) (hc : Covers N H s)
    (hy : y ∈ ends N H s) : F b N y = 0 := by
  have he := hc (fun j => if j ≤ y then b j else 0)
  have hs : (Icc 1 N).filter (fun j => j ≤ y) = Icc 1 (min N y) := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,hs] at he
  unfold F
  rw [he]
  apply sum_eq_zero
  intro z hz
  rcases le_or_gt z y with h|h
  · apply Eq.trans _ (hp.bal z hz)
    apply sum_congr rfl
    intro i hi
    rw [window,mem_Ioc] at hi
    exact ite_eq_left (by omega)
  · have hsep := patch_sep hy hz h
    apply sum_eq_zero
    intro i hi
    rw [window,mem_Ioc] at hi
    exact ite_eq_right (by omega)

theorem local_partial (hp : Patch a b N H s R) (hc : Covers N H s)
    (hy : y ∈ ends N H s) (hx : x ∈ window N H y) :
    (F b N x)^2 ≤ 2 * (D a N (y-x) y)^2 + 2 * (D a N H y)^2 := by
  rw [window,mem_Ioc] at hx
  have h₁ := D_sub a b N (y-x) y
  rw [D_prefix b,at_boundary hp hc hy,show y-(y-x)=x by omega] at h₁
  have h₂ := sq_le_sq.mpr (corr_short hp hy (by omega : y-x ≤ H))
  rw [h₁] at h₂
  nlinarith only [h₂,sq_nonneg (2 * D a N (y-x) y + F b N x)]

theorem window_remainder (a : Seq) (N H y : ℕ) :
    (∑ x ∈ window N H y, (D a N (y-x) y)^2) ≤
      ∑ d ∈ Icc 1 H, (D a N d y)^2 := by
  have hinj : Set.InjOn (fun x => y-x) (↑(window N H y) : Set ℕ) := by
    intro x hx z hz he
    have h₁ := mem_Ioc.mp hx
    have h₂ := mem_Ioc.mp hz
    dsimp only at he
    omega
  have hsub : (window N H y).image (fun x => y-x) ⊆ insert 0 (Icc 1 H) := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    rw [window,mem_Ioc] at hx
    rw [mem_insert,mem_Icc]
    omega
  calc
    _ = ∑ d ∈ (window N H y).image (fun x => y-x), (D a N d y)^2 := (sum_image hinj).symm
    _ ≤ ∑ d ∈ insert 0 (Icc 1 H), (D a N d y)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = _ := by
      rw [sum_insert (by simp),D_prefix a N 0 y,Nat.sub_zero,sub_self,zero_pow (by decide),zero_add]

theorem partial_block (hp : Patch a b N H s R) (hc : Covers N H s) (hy : y ∈ ends N H s) :
    (∑ x ∈ window N H y, (F b N x)^2) ≤
    2 * (∑ d ∈ Icc 1 H, (D a N d y)^2) + 2*H*(D a N H y)^2 := by
  apply (sum_le_sum (fun _ hx => local_partial hp hc hy hx)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (window_remainder _ _ _ _) (by norm_num))
  have hcard : (window N H y).card ≤ H := by rw [window,Nat.card_Ioc]; omega
  rw [← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by norm_num)) (sq_nonneg _)

theorem patched_prefix (hp : Patch a b N H s R) (hc : Covers N H s) :
    (∑ x ∈ Icc 1 (2*N), (F b N x)^2) ≤ 8 * (H:ℝ) * R := by
  have ht : (∑ x ∈ Icc 1 (2*N), (F b N x)^2) = ∑ x ∈ Icc 1 N, (F b N x)^2 := by
    symm
    apply sum_subset
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    · intro x hx hn
      rw [mem_Icc] at hx hn
      rw [F,min_eq_left (by omega : N ≤ x),patched_sum hp hc,zero_pow (by decide)]
  rw [ht,hc (fun x => (F b N x)^2)]
  apply (sum_le_sum (fun _ hy => partial_block hp hc hy)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp.part (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hp.full (by positivity : (0:ℝ) ≤ 2*H))).trans_eq (by ring)

end TH
end

-- Telescope over dyadic interval lengths up to the block size. The final
-- term uses the cumulative sum estimate. All shorter terms use the square budget.
noncomputable section
namespace TH
open Finset
open scoped Classical

private def cross (f g : Seq) (t : ℕ) : ℝ :=
  ∑ x ∈ Ico 1 t, f x * g (t-x)

private theorem cross_comm (f g : Seq) (t : ℕ) : cross f g t = cross g f t := by
  unfold cross
  apply sum_bij (fun x _ => t-x)
  · intro x hx
    rw [mem_Ico] at hx ⊢
    omega
  · intro x hx y hy he
    rw [mem_Ico] at hx hy
    omega
  · intro y hy
    rw [mem_Ico] at hy
    exact ⟨t-y,mem_Ico.mpr (by omega),by omega⟩
  · intro x hx
    rw [mem_Ico] at hx
    rw [show t-(t-x) = x by omega,mul_comm]

private theorem cross_shift (f : Seq) {g : Seq} (hg : g 0 = 0) (d t : ℕ) :
    cross f (fun x => g (x-d)) t = cross f g (t-d) := by
  unfold cross
  have he (x : ℕ) : t-x-d = t-d-x := by omega
  simp only [he]
  symm
  apply sum_subset
  · intro x hx
    rw [mem_Ico] at hx ⊢
    omega
  · intro x hx hn
    rw [mem_Ico] at hx hn
    rw [show t-d-x = 0 by omega,hg,mul_zero]

private theorem cross_step (b : Seq) (N d t : ℕ) :
    2 * cross (D b N d) (F b N) t - cross (D b N (2*d)) (F b N) t =
      cross (D b N d) (D b N d) t := by
  let f := D b N d
  let g := F b N
  have hf : f 0 = 0 := by simp [f,D]
  have hg : g 0 = 0 := by simp [g,F]
  have hd : D b N (2*d) = fun x => f x + f (x-d) := by
    funext x
    simp only [f,D_prefix,show x-d-d = x-2*d by omega]
    ring
  have he : cross (D b N (2*d)) g t = cross f g t + cross f g (t-d) := by
    rw [hd,show cross (fun x => f x + f (x-d)) g t =
        cross f g t + cross (fun x => f (x-d)) g t by
        simp only [cross,add_mul,sum_add_distrib]]
    rw [cross_comm (fun x => f (x-d)),cross_shift _ hf,cross_comm g f]
  have hs : cross f f t = cross f g t - cross f g (t-d) := by
    have h' : cross f f t = cross f (fun x => g x - g (x-d)) t := by
      exact congrArg (fun v => cross f v t) (funext (D_prefix b N d))
    rw [h',← cross_shift _ hg d t]
    simp only [cross,mul_sub,sum_sub_distrib]
  change 2 * cross f g t - cross (D b N (2*d)) g t = cross f f t
  rw [he,hs]
  ring

private theorem cross_one (b : Seq) (N t : ℕ) :
    cross (D b N 1) (F b N) t = S b N t := by
  have h0 : F b N 0 = 0 := by simp [F]
  have h1 (x : ℕ) (hx : 1 ≤ x) :
      D b N 1 x = if x ≤ N then b x else 0 := by
    by_cases h : x ≤ N
    · have hw : Ioc (x-1) (min x N) = {x} := by
        ext j
        rw [mem_Ioc,mem_singleton]
        omega
      rw [D,hw,sum_singleton,ite_eq_left h]
    · have hw : Ioc (x-1) (min x N) = ∅ := by
        ext j
        simp only [mem_Ioc,notMem_empty,iff_false]
        omega
      simp [D,h,hw]
  calc
    _ = ∑ x ∈ Icc 1 t, D b N 1 x * F b N (t-x) := by
      unfold cross
      apply sum_subset
      · intro x hx
        rw [mem_Ico] at hx
        exact mem_Icc.mpr (by omega)
      · intro x hx hn
        rw [mem_Icc] at hx
        rw [mem_Ico] at hn
        rw [show t-x=0 by omega,h0,mul_zero]
    _ = ∑ x ∈ (Icc 1 t).filter (fun x => x ≤ N), b x * F b N (t-x) := by
      rw [sum_filter]
      refine sum_congr rfl fun x hx => ?_
      rw [h1 x (mem_Icc.mp hx).1,ite_mul,zero_mul]
    _ = _ := by
      have he : (Icc 1 t).filter (fun x => x ≤ N) = Icc 1 (min N t) := by
        ext x
        simp only [mem_filter,mem_Icc]
        omega
      rw [he]
      rfl

private theorem cross_bound {N t : ℕ} (ht : t ≤ 2*N) (f g : Seq) :
    2*|cross f g t| ≤
      (∑ x ∈ Icc 1 (2*N), (f x)^2) + ∑ x ∈ Icc 1 (2*N), (g x)^2 := by
  have hs : Ico 1 t ⊆ Icc 1 (2*N) := by
    intro i hi
    rw [mem_Ico] at hi
    exact mem_Icc.mpr (by omega)
  have he : (∑ x ∈ Ico 1 t, (g (t-x))^2) = ∑ x ∈ Ico 1 t, (g x)^2 := by
    refine sum_bij (fun x _ => t-x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [mem_Ico] at hx ⊢
      omega
    · intro x hx y hy heq
      rw [mem_Ico] at hx hy
      omega
    · intro y hy
      rw [mem_Ico] at hy
      exact ⟨t-y,mem_Ico.mpr (by omega),by omega⟩
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ Ico 1 t, ((f x)^2 + (g (t-x))^2) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      nlinarith only [sq_nonneg (|f x| - |g (t-x)|),sq_abs (f x),sq_abs (g (t-x))]
    _ ≤ _ := by
      rw [sum_add_distrib,he]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
        (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)

private theorem cross_descent {N k t : ℕ} {b : Seq} {R : ℝ}
    (ht : t ≤ 2*N) (he : budget b N (2^k) (10*R))
    (hf : (∑ x ∈ Icc 1 (2*N), F b N x ^ 2) ≤ 8 * ((2^k:ℕ):ℝ) * R) :
    ∀ j d : ℕ, 1 ≤ d → d*2^j = 2^k →
      |cross (D b N d) (F b N) t| ≤ (9+5*(j:ℝ))*d*R := by
  intro j
  induction j with
  | zero =>
    intro d hd hdk
    rw [pow_zero,mul_one] at hdk
    subst d
    have ha := cross_bound ht (D b N (2^k)) (F b N)
    push_cast at *
    have h' := he (2^k) hd le_rfl
    push_cast at h'
    linarith
  | succ j ih =>
    intro d hd hdk
    have hdk' : 2*d*2^j = 2^k := by
      rw [← hdk,pow_succ]
      ring
    have hi := ih (2*d) (by omega) hdk'
    have hd' : d ≤ 2^k := by
      rw [← hdk]
      exact Nat.le_mul_of_pos_right d (by positivity)
    have h₁ := he d hd hd'
    have h₂ := cross_bound ht (D b N d) (D b N d)
    have h₃ : 2 * |cross (D b N d) (F b N) t| ≤
        |cross (D b N d) (D b N d) t| + |cross (D b N (2*d)) (F b N) t| := by
      rw [← cross_step, ← sub_le_iff_le_add]
      have h := abs_sub_abs_le_abs_sub (2*cross (D b N d) (F b N) t)
        (cross (D b N (2*d)) (F b N) t)
      rwa [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    push_cast at hi ⊢
    linarith

theorem patched_peak {N k : ℕ} {b : Seq} {R : ℝ} (_hn : 2^k ≤ N) (_hr : 0 ≤ R)
    (he : budget b N (2^k) (10*R))
    (hf : (∑ x ∈ Icc 1 (2*N), F b N x ^ 2) ≤ 8 * ((2^k:ℕ):ℝ) * R) :
    P b N ≤ (9+5*(k:ℝ))*R := by
  unfold P
  apply sup'_le
  intro t ht
  have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
  have h := cross_descent ht' he hf k 1 le_rfl (one_mul _)
  simpa only [cross_one,Nat.cast_one,mul_one] using h

end TH
end

-- Fix the exponent before choosing N. A small power of N suffices for
-- the block size and leaves room for both the edit and peak estimates.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem scale_log2 : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem scale_window {N k : ℕ} {α δ : ℝ} (hn : 0 < (N:ℝ))
    (ha : α ≤ 1) (hδ : δ = α/16)
    (hu : (k:ℝ) ≤ α * Real.log N) (hl : α * Real.log N ≤ 2*k) :
    2^k ≤ N ∧ Real.exp (4*δ*Real.log N) ≤ ((2^k:ℕ):ℝ) := by
  have hn' : 1 ≤ (N:ℝ) := by
    exact_mod_cast (show 1 ≤ N from (by exact_mod_cast hn : 0 < N))
  have hlog := Real.log_nonneg hn'
  constructor
  · have h : (2:ℝ)^k ≤ N := by
      apply (Real.log_le_log_iff (by positivity) hn).mp
      rw [Real.log_pow]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) scale_log2.2).trans
        (hu.trans (mul_le_of_le_one_left hlog ha))
    exact_mod_cast h
  · push_cast
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_exp, Real.log_pow, hδ]
    linarith [mul_le_mul_of_nonneg_left scale_log2.1 (Nat.cast_nonneg (α:=ℝ) k)]

private theorem scale_budget {B C : ℝ} {H N : ℕ} (hB : 0 < B) (hC : 4*B ≤ C)
    (hn : 0 < (N:ℝ)) (hl : 1 ≤ Real.log N) (hH : H ≤ N)
    (a : Seq) (he : Energy a N B) :
    budget a N H (C*N*Real.log N^2) := by
  intro d hd hdh
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have hdn : (d:ℝ) ≤ N := by exact_mod_cast hdh.trans hH
  have hm : (2:ℝ) ≤ N := by linarith [Real.log_le_sub_one_of_pos hn]
  have h₁ : 1 ≤ 2*(N:ℝ)/d := (one_le_div hdp).mpr (by linarith)
  have h₂ : 2*(N:ℝ)/d ≤ (N:ℝ)^2 := by
    apply le_trans (div_le_self (by positivity) hd')
    nlinarith
  have hu := Real.log_le_log (by linarith : (0:ℝ) < 2*N/d) h₂
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  refine (he d hd (hdh.trans hH)).trans ?_
  calc
    _ ≤ B*d*N*(2*Real.log N)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h₁) hu 2) (by positivity)
    _ = d*(4*B*N*Real.log N^2) := by ring
    _ ≤ _ := by gcongr

private theorem scale_price {α C u L n : ℝ} {k : ℕ}
    (hc : 0 < C) (hn : 0 < n) (hl : 1 ≤ L) (ha : 1 ≤ α*L)
    (hu : α*(28*C) ≤ u) (hk : (k:ℝ) ≤ α*L) :
    2*((9+5*(k:ℝ))*(C*n*L^2)) ≤ u*n*L^3 := by
  have h0 : 0 < L := by linarith
  calc
    _ ≤ 2*((14*(α*L))*(C*n*L^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = α*(28*C)*n*L^3 := by ring
    _ ≤ _ := by gcongr

private theorem scale_exp {C L δ : ℝ} (hc : 0 < C) (hl : 1 ≤ L) (hδ : 0 < δ)
    (h : 4*Real.sqrt (18*C)/δ^2 ≤ L) : 18*C*L^2 ≤ Real.exp (δ*L)^2 := by
  have hL : 0 < L := by linarith
  have h₁ := (div_le_iff₀ (by positivity : 0 < δ^2)).mp h
  have h₂ : Real.sqrt (18*C)*L ≤ Real.exp (δ*L) := by
    calc
      _ ≤ (δ*L/2)^2 := by linarith [mul_le_mul_of_nonneg_right h₁ hL.le]
      _ ≤ Real.exp (δ*L/2)^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (δ*L/2)]) _
      _ = _ := by
        rw [sq,← Real.exp_add,add_halves]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rwa [mul_pow,Real.sq_sqrt (by positivity)] at h₃

private theorem scale_edits {H N : ℕ} {C δ : ℝ} (hn : 0 < (N:ℝ)) (hc : 0 < C)
    (hl : 1 ≤ Real.log N) (hδ : 0 < δ) (h : 4*Real.sqrt (18*C)/δ^2 ≤ Real.log N)
    (hH : Real.exp (4*δ*Real.log N) ≤ H)
    (e : ℝ) (he : e^2 * H ≤ 18*N*(C*N*Real.log N^2)) :
    e ≤ (N:ℝ)^(1-δ) := by
  have hp : (0:ℝ) < H := (Real.exp_pos _).trans_le hH
  have hid : (N:ℝ)^2 * Real.exp (δ*Real.log N)^2 =
      ((N:ℝ)^(1-δ))^2 * Real.exp (4*δ*Real.log N) := by
    rw [Real.rpow_def_of_pos hn, ← Real.exp_log hn]
    simp only [Real.log_exp,sq,← Real.exp_add]
    congr 1
    ring
  have hs : e^2 ≤ ((N:ℝ)^(1-δ))^2 := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ 18*N*(C*N*Real.log N^2) := he
      _ = (N:ℝ)^2*(18*C*Real.log N^2) := by ring
      _ ≤ (N:ℝ)^2 * Real.exp (δ*Real.log N)^2 :=
        mul_le_mul_of_nonneg_left (scale_exp hc hl hδ h) (sq_nonneg _)
      _ = _ := hid
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (sq_nonneg _)
  exact le_of_sq_le_sq hs (by positivity)

theorem scales {B u : ℝ} (hB : 0 < B) (hu : 0 < u) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X : ℕ, ∀ N ≥ X, ∃ k : ℕ, ∃ R : ℝ,
      2^k ≤ N ∧ 3*(N:ℝ) ≤ R ∧
      (∀ a : Seq, Energy a N B → budget a N (2^k) R) ∧
      2*((9+5*(k:ℝ))*R) ≤ u*N*Real.log N^3 ∧
      (∀ e : ℝ, e^2 * ((2^k:ℕ):ℝ) ≤ 18*N*R → e ≤ (N:ℝ)^(1-δ)) := by
  let C := 4*(B+1)
  let α := min 1 (u/(28*C))
  let δ := α/16
  have hc : 0 < C := by unfold C; positivity
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ 1 := min_le_left _ _
  have ha'' : α*(28*C) ≤ u := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδ : 0 < δ := by unfold δ; positivity
  let T := max 1 (max (2/α) (4*Real.sqrt (18*C)/δ^2))
  obtain ⟨X,hX⟩ := exists_nat_gt (Real.exp T)
  refine ⟨δ,hδ,by unfold δ; linarith,X,?_⟩
  intro N hN
  have hex : Real.exp T ≤ N := hX.le.trans (Nat.cast_le.mpr hN)
  have hn : 0 < (N:ℝ) := (Real.exp_pos T).trans_le hex
  have hT := Real.log_le_log (Real.exp_pos _) hex
  rw [Real.log_exp] at hT
  obtain ⟨hl,hT'⟩ := max_le_iff.mp hT
  obtain ⟨hα,hδ'⟩ := max_le_iff.mp hT'
  have h₂ : 2 ≤ α * Real.log N := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hα
  let k := ⌊α * Real.log N⌋₊
  have hk : (k:ℝ) ≤ α*Real.log N := Nat.floor_le (by linarith)
  have hk' : α*Real.log N ≤ 2*k := by
    have ht : α*Real.log N < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨hwin,hexp⟩ := scale_window hn ha' (show δ = α/16 from rfl) hk hk'
  refine ⟨k,C*N*Real.log N^2,hwin,?_,?_,?_,?_⟩
  · have hc' : 3 ≤ C := by unfold C; linarith
    exact (mul_le_mul_of_nonneg_right hc' hn.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  · exact scale_budget hB (by unfold C; linarith) hn hl hwin
  · exact scale_price hc hn hl (by linarith) ha'' hk
  · exact scale_edits hn hc hl hδ hδ' hexp

end TH
end

-- Apply the uniform bounds to every input with a sufficiently large peak.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem reduce_peak :
    ∀ B u : ℝ, 0 < B → 0 < u → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X : ℕ, ∀ N ≥ X,
    ∀ a : Seq, Good a N B → u*N*Real.log N^3 ≤ P a N →
    let J := Icc 1 N
    ∃ b : Seq, (∀ i ∈ J, |b i| ≤ 1) ∧ ∑ i ∈ J, b i = 0 ∧
      2*P b N ≤ P a N ∧ ((J.filter fun i => a i ≠ b i).card:ℝ) ≤ (N:ℝ)^(1-δ) := by
  intro B u hB hu
  obtain ⟨δ,hδ,hδ',X,hX⟩ := scales hB hu
  refine ⟨δ,hδ,hδ',X,?_⟩
  intro N hN a ha hl J
  obtain ⟨k,R,hn,hr,he,hp,hs⟩ := hX N hN
  have hh : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have hb := he a ha.1
  obtain ⟨s,hs',b,hb'⟩ := patch_exists hh hn hr ha.2.1 hb
  have hc : Covers N (2^k) s := sum_windows hh hn hs'
  refine ⟨b,hb'.bound,patched_sum hb' hc,?_,hs _ hb'.count⟩
  have ht := patched_peak hn (le_trans (by positivity) hr)
    (patched_budget hb' hc hn hb) (patched_prefix hb' hc)
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans (hp.trans hl)

end TH
end

theorem Conjectures.TriangleLogSaving.Wmc1 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
∀ B u : ℝ, 0 < B → 0 < u → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X : ℕ, ∀ N ≥ X,
∀ a : ℕ → ℝ, Good a N B → u*N*Real.log N^3 ≤ P a N →
let J := Finset.Icc 1 N
∃ b : ℕ → ℝ, (∀ i ∈ J, |b i| ≤ 1) ∧ ∑ i ∈ J, b i = 0 ∧
 2*P b N ≤ P a N ∧ ((J.filter fun i => a i ≠ b i).card:ℝ) ≤ (N:ℝ)^(1-δ)) := by
  exact TH.reduce_peak
