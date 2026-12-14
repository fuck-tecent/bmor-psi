import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace MinimalFibers
open Finset Filter
open scoped Classical

def tot (v : ℕ) := ∃ n : ℕ, 0 < n ∧ Nat.totient n=v
def ell (v : ℕ) := if h : tot v then Nat.find h else 0
def V (x : ℝ) := (Icc 1 ⌊x⌋₊).filter tot
def W (x : ℝ) := (Icc 1 ⌊x⌋₊).image Nat.totient
def N (x : ℝ) (k : ℕ) := (V x).filter fun (v : ℕ) =>
  (k:ℝ)*x < ell v ∧ (ell v:ℝ) ≤ ((k:ℝ)+1)*x
def tail (x : ℝ) (K : ℕ) := (V x).filter fun (v : ℕ) =>
  ((K:ℝ)+1)*x < (ell v:ℝ)

lemma vpos {x : ℝ} (hx : 1 ≤ x) : (0:ℝ) < (V x).card := by
  have h : 1 ∈ V x := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa)⟩,
    1,by decide,Nat.totient_one⟩
  exact_mod_cast card_pos.mpr ⟨1,h⟩

lemma first {x : ℝ} (hx : 1 ≤ x) :
    W x = (V x).filter fun v => (ell v:ℝ) ≤ x := by
  have h0 : 0 ≤ x := by linarith
  ext v
  constructor
  · intro hv
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    have h : tot n.totient := ⟨n,ha,rfl⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.totient_pos.mpr ha,(Nat.totient_le _).trans hb⟩,h⟩,?_⟩
    rw [ell,dif_pos h,← Nat.le_floor_iff h0]
    exact (Nat.find_min' h (show 0 < n ∧ n.totient=n.totient from ⟨ha,rfl⟩)).trans hb
  · intro hv
    obtain ⟨hv,hb⟩ := mem_filter.mp hv
    have h := (mem_filter.mp hv).2
    rw [ell,dif_pos h,← Nat.le_floor_iff h0] at hb
    exact mem_image.mpr ⟨Nat.find h,mem_Icc.mpr ⟨(Nat.find_spec h).1,hb⟩,(Nat.find_spec h).2⟩

lemma split_top (x : ℝ) (k : ℕ) (hx : 1 ≤ x) :
    (N x (k+1)).card + (tail x (k+1)).card = (tail x k).card := by
  have hu : N x (k+1) ∪ tail x (k+1) = tail x k := by
    ext v
    simp only [N,tail,mem_union,mem_filter,Nat.cast_add,Nat.cast_one]
    have hs : ((k:ℝ)+1)*x ≤ ((k:ℝ)+1+1)*x := by linarith
    constructor
    · rintro (⟨h,h1,_⟩|⟨h,h2⟩)
      · exact ⟨h,h1⟩
      · exact ⟨h,hs.trans_lt h2⟩
    · rintro ⟨h,h1⟩
      rcases le_or_gt (ell v:ℝ) (((k:ℝ)+1+1)*x) with h2|h2
      · exact Or.inl ⟨h,h1,h2⟩
      · exact Or.inr ⟨h,h2⟩
  have hd : Disjoint (N x (k+1)) (tail x (k+1)) :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2.not_ge (mem_filter.mp h).2.2
  rw [← card_union_of_disjoint hd,hu]

lemma partition (x : ℝ) (K : ℕ) (hx : 1 ≤ x) :
    (W x).card + (∑ k ∈ Icc 1 K, (N x k).card) + (tail x K).card = (V x).card := by
  induction K with
  | zero =>
    rw [first hx]
    simpa [tail,not_le] using card_filter_add_card_filter_not (s := V x)
      (fun v => (ell v:ℝ) ≤ x)
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega)]
    have := split_top x k hx
    omega

end MinimalFibers