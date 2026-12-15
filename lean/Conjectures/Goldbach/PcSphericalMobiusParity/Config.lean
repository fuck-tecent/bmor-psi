import Conjectures.Goldbach.PcSphericalMobiusParity.Joint
import Conjectures.Goldbach.PcPointwiseSieveP4

open Finset Function CarryGap PCDist
noncomputable section
namespace SpherePC

structure Cfg (h : ℕ) where
  b : ℕ
  d : ℕ
  K : ℕ
  J : Finset (Fin h)
  l : Fin h → ℕ
  o : Fin h → ℕ
  p : ℝ
  base : Cases b d K
  caps : ∀ i, Caps b d K (l i)
  bound : ∀ i, o i ≤ K
  hp : 0 < p
  hq : p ≤ 1/2

def orient (b : ℕ) (s : ℤ) (n : ℕ) := if s = 1 then b-1-n else n
def start (b : ℕ) (s : ℤ) (m : ℕ) := if s = 1 then b-m else 0

theorem orient_lt {b n : ℕ} (s : ℤ) (hn : n < b) : orient b s n < b := by
  unfold orient; split <;> omega

theorem orient_inv {b n : ℕ} (s : ℤ) (hn : n < b) : orient b s (orient b s n) = n := by
  unfold orient; split <;> omega

theorem orient_mem {b m n : ℕ} (s : ℤ) (hm : m ≤ b) (hn : n < m) :
    orient b s n ∈ Ico (start b s m) (start b s m + m) := by
  rw [mem_Ico]; unfold orient start; split <;> omega

theorem orient_back {b m n : ℕ} (s : ℤ) (hm : m ≤ b)
    (hn : n ∈ Ico (start b s m) (start b s m + m)) :
    n < b ∧ orient b s n < m := by
  rw [mem_Ico] at hn
  unfold orient; unfold start at hn
  split <;> split at hn <;> omega

namespace Cfg
variable {h : ℕ} (a : Cfg h)

theorem hb : 100 ≤ a.b := base_large a.base
theorem hd : a.d = 1 ∨ a.d = 2 := by have := a.base; unfold Cases at this; omega
theorem hk : 1 ≤ a.K := by have := a.base; unfold Cases at this; omega
theorem kb : a.K ≤ a.b := by have := a.base; unfold Cases at this; omega

theorem short (i : Fin h) : 25 * (a.d * (a.l i + a.K)) ≤ a.b := by
  have hl := a.caps i
  rcases a.base with ⟨_,hd,hk⟩|h'|⟨hb,_,hd,hk,_⟩
  · have := hl.1 ⟨hd,hk⟩
    rw [hd]; omega
  · have := hl.2.1 h'
    rw [h'.2.2.1]; omega
  · have := hl.2.2 ⟨hb,hd,hk⟩
    rw [hd]; omega

def mdl : Model (Fin h) :=
  ⟨fun i => ⟨a.b,a.d,a.K,a.l i,a.o i,a.p,a.hb,a.hd,a.hk,a.bound i,a.hp,
    by linarith [a.hq],by have := a.short i; omega⟩,a.J⟩

def len (r : Fin h → ℕ) (i : Fin h) := a.b - a.d * (a.l i + r i)
def span (σ : Fin h → ℤ) (r : Fin h → ℕ) (i : Fin h) :=
  Ico (start a.b (σ i) (a.len r i)) (start a.b (σ i) (a.len r i) + a.len r i)

def readD (σ : Fin h → ℤ) (x : Fin h → ℕ) (i : Fin h) := orient a.b (σ i) (x i)
def num (σ : Fin h → ℤ) (x : Fin h → ℕ) := value a.b (a.readD σ x)
def both (σ : Fin h → ℤ) (F : ℕ → ℝ) (z : Pair (Fin h)) :=
  F (a.num σ (fun i => (z i).1)) * F (a.num σ (fun i => (z i).2))

theorem valid {r} (hr : r ∈ grid a.mdl.plans) (i : Fin h) : r i ≤ a.K :=
  Nat.le_of_lt_succ (mem_range.mp (mem.mp hr i))

theorem valid_iff {r} : r ∈ grid a.mdl.plans ↔ ∀ i : Fin h, r i ≤ a.K :=
  ⟨a.valid,fun hv => mem.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (hv i))⟩

theorem len_le (r i) : a.len r i ≤ a.b := Nat.sub_le ..

theorem length_lb {r} (hr : r ∈ grid a.mdl.plans) (i) :
    24*a.b ≤ 25*a.len r i := by
  have ht := a.short i
  have := Nat.mul_le_mul_left a.d (Nat.add_le_add_left (a.valid hr i) (a.l i))
  unfold len
  omega

theorem len_pos {r} (hr : r ∈ grid a.mdl.plans) (i) : 0 < a.len r i := by
  have := a.length_lb hr i; have := a.hb; omega

theorem allowed {r} (hr : r ∈ grid a.mdl.plans) (i) : Allowed a.b (a.len r i) :=
  (permitted a.base (a.valid hr i) (a.caps i)).2

theorem num_lt {x : Fin h → ℕ} (σ) (hx : ∀ i, x i < a.b) : a.num σ x < a.b^h :=
  value_lt _ _ fun i => orient_lt _ (hx i)

theorem both_le {F : ℕ → ℝ} (σ) (hf : ∀ x < a.b^h, |F x| ≤ 1) :
    ∀ z ∈ grid a.mdl.states, |a.both σ F z| ≤ 1 := by
  intro z hz
  have he (i) : (z i).1 < a.b ∧ (z i).2 < a.b := by
    obtain ⟨h1,h2⟩ := ((a.mdl.s i).mem_sqr _ _).mp (mem.mp hz i)
    exact ⟨h1.trans_le ((a.mdl.s i).m_le _),h2.trans_le ((a.mdl.s i).m_le _)⟩
  rw [both,abs_mul]
  exact (mul_le_mul (hf _ (a.num_lt _ (fun i => (he i).1)))
    (hf _ (a.num_lt _ (fun i => (he i).2))) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

end Cfg
end SpherePC
