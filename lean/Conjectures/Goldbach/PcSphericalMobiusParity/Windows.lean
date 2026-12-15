import Conjectures.Goldbach.PcSphericalMobiusParity.Offsets

open Finset CarryGap PCDist
noncomputable section
namespace SpherePC

def win (b : ℕ) (s : ℤ) (m l : ℕ) :=
  if s = 1 then Icc (b-m) (b-m+l-1) else Icc (m-l) (m-1)

theorem win_size {b m l} (s) (hm : m ≤ b) (hl : l ≤ m) (hp : 0 < l) :
    (∃ n k, win b s m l = Icc n k ∧ k < b) ∧ (win b s m l).card = l := by
  unfold win
  split <;> rw [Nat.card_Icc] <;> exact ⟨⟨_,_,rfl,by omega⟩,by omega⟩

theorem win_unit {b m : ℕ} (s) (hm : m ≤ b) (hp : 2 ≤ m) :
    ∃ u ∈ win b s m m, u.Coprime b := by
  unfold win
  split
  · exact ⟨b-1,mem_Icc.mpr ⟨by omega,by omega⟩,
      (Nat.coprime_self_sub_left (by omega : 1 ≤ b)).mpr (Nat.coprime_one_left _)⟩
  · exact ⟨1,mem_Icc.mpr ⟨by omega,by omega⟩,Nat.coprime_one_left _⟩

theorem win_in {b m l : ℕ} (s) (hm : m ≤ b) (hl : l ≤ m)
    {w : ℕ} (hw : w < l) : orient b s (m-1-w) ∈ win b s m l ∧
      m-1-orient b s (orient b s (m-1-w)) = w := by
  unfold win orient
  split <;> rw [mem_Icc] <;> omega

theorem win_out {b m l : ℕ} (s) (hm : m ≤ b) (hl : l ≤ m) (hp : 0 < l)
    {x : ℕ} (hx : x ∈ win b s m l) :
    m-1-orient b s x < l ∧ orient b s (m-1-(m-1-orient b s x)) = x := by
  unfold win at hx
  unfold orient
  split at hx <;> rw [mem_Icc] at hx <;> split <;> omega

variable {h : ℕ}

def topPlan (r s t : Fin h → ℕ) (i : Fin h) := max (r i) (max (s i) (t i))

namespace Cfg

variable (a : Cfg h)

theorem top_ok {r s t} (hr : r ∈ grid a.mdl.plans) (hs : s ∈ grid a.mdl.plans)
    (ht : t ∈ grid a.mdl.plans) : topPlan r s t ∈ grid a.mdl.plans :=
  a.valid_iff.mpr fun i => max_le (a.valid hr i) (max_le (a.valid hs i) (a.valid ht i))

theorem len_anti {i r s} (he : r i ≤ s i) : a.len s i ≤ a.len r i :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left a.d (Nat.add_le_add_left he _)) _

theorem top_min (r s t i) :
    a.len (topPlan r s t) i = min (a.len r i) (min (a.len s i) (a.len t i)) := by
  have e (x y : ℕ) : a.d * (a.l i + max x y) =
      max (a.d * (a.l i+x)) (a.d * (a.l i+y)) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left a.d (Nat.add_le_add_left h _))]
    · rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left a.d (Nat.add_le_add_left h _))]
  unfold len topPlan
  rw [e,e]; omega

theorem top_mem {w r s t} : w ∈ grid (a.mdl.digits (topPlan r s t)) ↔
    w ∈ grid (a.mdl.digits r) ∧ w ∈ grid (a.mdl.digits s) ∧ w ∈ grid (a.mdl.digits t) := by
  have eq (u) : w ∈ grid (a.mdl.digits u) ↔ ∀ i, w i < a.len u i := by
    simp only [mem,Model.digits,mem_range]
    rfl
  simp only [eq,a.top_min,lt_min_iff,forall_and]

theorem top_pairs {z r s t} : z ∈ grid (a.mdl.pairs (topPlan r s t)) ↔
    z ∈ grid (a.mdl.pairs r) ∧ z ∈ grid (a.mdl.pairs s) ∧ z ∈ grid (a.mdl.pairs t) := by
  have eq (u) : z ∈ grid (a.mdl.pairs u) ↔
      (fun i => (z i).1) ∈ grid (a.mdl.digits u) ∧
      (fun i => (z i).2) ∈ grid (a.mdl.digits u) := by
    simp only [mem,Model.pairs,Params.sqr,mem_product,forall_and,Model.digits]
  simp only [eq,a.top_mem]
  tauto

def window (σ : Fin h → ℤ) (s R : Fin h → ℕ) (i : Fin h) :=
  win a.b (σ i) (a.len s i) (a.len R i)

def undo (σ : Fin h → ℤ) (s x : Fin h → ℕ) (i : Fin h) :=
  a.len s i - 1 - orient a.b (σ i) (x i)

theorem regular_window (σ) {s R} (hr : R ∈ grid a.mdl.plans) (hle : s ≤ R) :
    Regular a.b (a.window σ s R) := by
  intro i
  obtain ⟨hi,he⟩ := win_size (σ i) (a.len_le s i) (a.len_anti (hle i)) (a.len_pos hr i)
  exact ⟨hi,he.symm ▸ a.allowed hr i,he.symm ▸ a.length_lb hr i⟩

theorem window_bij (σ) {s R : Fin h → ℕ} (hr : R ∈ grid a.mdl.plans) (hle : s ≤ R) :
    (∀ w ∈ grid (a.mdl.digits R), a.move σ s w ∈ grid (a.window σ s R) ∧
      a.undo σ s (a.move σ s w) = w) ∧
    (∀ x ∈ grid (a.window σ s R), a.undo σ s x ∈ grid (a.mdl.digits R) ∧
      a.move σ s (a.undo σ s x) = x) := by
  constructor
  · intro w hw
    have hh (i) := win_in (σ i) (a.len_le s i) (a.len_anti (hle i))
      (mem_range.mp (mem.mp hw i))
    exact ⟨mem.mpr fun i => (hh i).1,funext fun i => (hh i).2⟩
  · intro x hx
    have hh (i) := win_out (σ i) (a.len_le s i) (a.len_anti (hle i))
      (a.len_pos hr i) (mem.mp hx i)
    exact ⟨mem.mpr fun i => mem_range.mpr (hh i).1,funext fun i => (hh i).2⟩

theorem window_sum (σ) {s R : Fin h → ℕ} (hr : R ∈ grid a.mdl.plans) (hle : s ≤ R)
    (f : (Fin h → ℕ) → ℝ) :
    (∑ w ∈ grid (a.mdl.digits R), f w) =
    ∑ x ∈ grid (a.window σ s R), f (a.undo σ s x) := by
  obtain ⟨hu,hv⟩ := a.window_bij σ hr hle
  exact sum_bij' (fun w _ => a.move σ s w) (fun x _ => a.undo σ s x)
    (fun _ h => (hu _ h).1) (fun _ h => (hv _ h).1)
    (fun _ h => (hu _ h).2) (fun _ h => (hv _ h).2)
    (fun _ h => congrArg f (hu _ h).2.symm)

theorem window_card (σ) {s R : Fin h → ℕ} (hr : R ∈ grid a.mdl.plans) (hle : s ≤ R) :
    (grid (a.window σ s R)).card = (grid (a.mdl.digits R)).card := by
  obtain ⟨hu,hv⟩ := a.window_bij σ hr hle
  exact (card_bij' (fun w _ => a.move σ s w) (fun x _ => a.undo σ s x)
    (fun _ h => (hu _ h).1) (fun _ h => (hv _ h).1)
    (fun _ h => (hu _ h).2) (fun _ h => (hv _ h).2)).symm

end Cfg
end SpherePC
