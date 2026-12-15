import Conjectures.Goldbach.PcSphericalMeanSquare.Flow
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseFixedShiftApDistribution2

namespace SphMS
open Finset Function CarryGap PCDist
noncomputable section
namespace SpherePC

structure Cfg (h : ℕ) where
  cutoff : ℕ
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
  ⟨fun i => ⟨a.cutoff,a.b,a.d,a.K,a.l i,a.o i,a.p,a.hb,a.hd,a.hk,a.bound i,a.hp,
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
end
end SphMS

namespace SphMS
open Finset PCDist Real
noncomputable section
namespace SpherePC

def eFn (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def Flat (X : ℕ) (F : ℕ → ℝ) : Prop :=
  (∀ x < X, |F x| ≤ 1) ∧ (∀ j ∈ range X,
    ‖((X:ℂ)⁻¹) * ∑ x ∈ range X, (F x:ℂ) * eFn ((j:ℝ) * (x:ℝ) / (X:ℝ))‖ ≤
      (X:ℝ)^(-(243/1000:ℝ)))

def Fits (b d m : ℕ) :=
  (d = 1 ∧ (m = b-2 ∨ m = b-1 ∨ m = b)) ∨
    (d = 2 ∧ ((Odd b ∧ (m = b-2 ∨ m = b)) ∨
      (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2*(b/50) ≤ m ∧ m ≤ b)))

abbrev Two (h : ℕ) := (Fin h → ℕ) × (Fin h → ℕ)

def tag {h} (d : ℕ) (V : Finset (Fin h)) (x : Two h) (i : Fin h) : ℤ × ℕ × ℕ :=
  if i ∈ V then (0,0,0) else ((x.1 i:ℤ) - x.2 i,Nat.mod (x.1 i) d,Nat.mod (x.2 i) d)

def rect {h} (V : Finset (Fin h)) (x s m : Fin h → ℕ) :=
  grid fun i => if i ∈ V then {x i} else Ico (s i) (s i + m i)

def vals {h} (b : ℕ) (F : ℕ → ℝ) (x : Two h) := F (value b x.1) * F (value b x.2)

def DD (b d h : ℕ) (M : ℝ) :=
  ∀ (V : Finset (Fin h)) (x y s m : Fin h → ℕ) (F : ℕ → ℝ), V.card ≤ h/20000 →
    (∀ i ∈ V, x i < b ∧ y i < b) →
    (∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) →
    Flat (b^h) F →
    let t := rect V x s m ×ˢ rect V y s m
    ∀ g : Two h → ℝ, (∀ u ∈ t, ∀ v ∈ t, tag d V u = tag d V v → g u = g v) →
      (∑ u ∈ t, (2 * vals b F u * g u - g u ^ 2)) ≤ (t.card:ℝ) * M

theorem flat_complex {X : ℕ} {F} (hx : 0 < X) (hf : Flat X F) :
    ((X:ℝ)⁻¹ * ∑ x ∈ range X, ‖(F x:ℂ)‖ ^ 2 ≤ 1 * (X:ℝ)^((1/50000:ℝ))) ∧
    (∀ x ∈ range X, ‖(F x:ℂ)‖ ≤ 1 * (X:ℝ)^((1/50000:ℝ))) := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  have hb : 1 ≤ 1 * (X:ℝ)^((1/50000:ℝ)) := by
    rw [one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have h (x) (hx : x ∈ range X) : ‖(F x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hf.1 x (mem_range.mp hx)
  refine ⟨le_trans ?_ hb,fun x hx => (h x hx).trans hb⟩
  rw [inv_mul_le_iff₀ hp,mul_one]
  exact (sum_le_sum (fun x h' => pow_le_one₀ (norm_nonneg _) (h x h'))).trans_eq (by simp)

end SpherePC
end
end SphMS

namespace SphMS
open Finset CarryGap PCDist
noncomputable section
namespace SpherePC

def reflPt (b : ℕ) (s : ℤ) (u : Pt) : Pt := (orient b s u.1,orient b s u.2)

theorem reflPt_key {b d : ℕ} {s : ℤ} {x y : Pt}
    (hd : d = 1 ∨ d = 2) (hx : x.1 < b ∧ x.2 < b) (hy : y.1 < b ∧ y.2 < b)
    (he : (x.1:ℤ) - x.2 = (y.1:ℤ) - y.2) (hm : Nat.mod x.1 d = Nat.mod y.1 d) :
    ((reflPt b s x).1:ℤ) - (reflPt b s x).2 = ((reflPt b s y).1:ℤ) - (reflPt b s y).2 ∧
      Nat.mod (reflPt b s x).1 d = Nat.mod (reflPt b s y).1 d := by
  simp only [reflPt,orient,show Nat.mod = (fun x y : ℕ => x % y) from rfl] at *
  rcases hd with rfl|rfl <;> split <;> constructor <;> omega

namespace Cfg
variable {h : ℕ} (a : Cfg h)

theorem fits {r} (hr : r ∈ grid a.mdl.plans) (i) : Fits a.b a.d (a.len r i) := by
  have hl := a.caps i
  have hh := a.valid hr i
  rcases a.base with ⟨_,hd,hk⟩|h'|⟨hb,ho,hd,hk,_⟩
  · have := hl.1 ⟨hd,hk⟩
    refine Or.inl ⟨hd,?_⟩
    rw [len,hd]; omega
  · have := hl.2.1 h'
    refine Or.inr ⟨h'.2.2.1,Or.inl ⟨h'.2.1,?_⟩⟩
    rw [len,h'.2.2.1]; omega
  · have := hl.2.2 ⟨hb,hd,hk⟩
    refine Or.inr ⟨hd,Or.inr ⟨hb,ho,?_,?_,a.len_le ..⟩⟩
    · rw [len,hd]
      obtain ⟨k,hk'⟩ := ho
      exact ⟨k-(a.l i+r i),by omega⟩
    · rw [len,hd]; omega

def begins (σ : Fin h → ℤ) (r : Fin h → ℕ) := fun i => start a.b (σ i) (a.len r i)

def toTwo (σ : Fin h → ℤ) (z : Pair (Fin h)) : Two h :=
  (a.readD σ (fun i => (z i).1),a.readD σ (fun i => (z i).2))

def ofTwo (σ : Fin h → ℤ) (x : Two h) : Pair (Fin h) :=
  fun i => reflPt a.b (σ i) (x.1 i,x.2 i)

def twoBox (σ : Fin h → ℤ) (r) (V : Finset (Fin h)) (z : Pair (Fin h)) :=
  rect V (a.toTwo σ z).1 (a.begins σ r) (a.len r) ×ˢ
    rect V (a.toTwo σ z).2 (a.begins σ r) (a.len r)

theorem pair_lt {z} (hz : z ∈ grid a.mdl.states) (i) :
    (z i).1 < a.b ∧ (z i).2 < a.b := by
  obtain ⟨h1,h2⟩ := ((a.mdl.s i).mem_sqr _ _).mp (mem.mp hz i)
  exact ⟨h1.trans_le ((a.mdl.s i).m_le _),h2.trans_le ((a.mdl.s i).m_le _)⟩

theorem twoBox_mem (σ r V z x) :
    x ∈ a.twoBox σ r V z ↔
      (∀ i ∈ V, x.1 i = (a.toTwo σ z).1 i ∧ x.2 i = (a.toTwo σ z).2 i) ∧
      (∀ i ∉ V, x.1 i ∈ a.span σ r i ∧ x.2 i ∈ a.span σ r i) := by
  simp only [twoBox,mem_product,rect,mem]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro i hi
      simpa only [hi,ite_true,mem_singleton] using And.intro (h1 i) (h2 i)
    · intro i hi
      simpa only [hi,ite_false,begins,span] using And.intro (h1 i) (h2 i)
  · rintro ⟨h1,h2⟩
    constructor <;> intro i <;> by_cases hi : i ∈ V
    · simpa [hi] using (h1 i hi).1
    · simpa only [hi,ite_false,begins,span] using (h2 i hi).1
    · simpa [hi] using (h1 i hi).2
    · simpa only [hi,ite_false,begins,span] using (h2 i hi).2

theorem cut_spec (r V) {z} (hz : z ∈ grid (a.mdl.pairs r)) (w) :
    w ∈ grid (Model.cut (a.mdl.pairs r) V z) ↔
      w ∈ grid (a.mdl.pairs r) ∧ ∀ i ∈ V, w i = z i := by
  rw [← Model.cut_eq V hz,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro he i hi
    simpa [Model.restrict,hi] using congrFun he i
  · intro he
    funext i
    by_cases hi : i ∈ V
    · simp [Model.restrict,hi,he i hi]
    · simp [Model.restrict,hi]

theorem toTwo_ok (σ r V) {z} (hz : z ∈ grid (a.mdl.pairs r)) {w}
    (hw : w ∈ grid (Model.cut (a.mdl.pairs r) V z)) :
    a.toTwo σ w ∈ a.twoBox σ r V z ∧ a.ofTwo σ (a.toTwo σ w) = w := by
  obtain ⟨hw,hf⟩ := (a.cut_spec r V hz _).mp hw
  constructor
  · rw [a.twoBox_mem]
    constructor
    · intro i hi
      simp only [toTwo,readD,hf i hi,and_self]
    · intro i _
      have ht := ((a.mdl.s i).mem_sqr _ _).mp (mem.mp hw i)
      exact ⟨orient_mem _ (a.len_le r i) ht.1,orient_mem _ (a.len_le r i) ht.2⟩
  · funext i
    have hi := a.pair_lt (a.mdl.pairs_sub _ hw) i
    exact Prod.ext (orient_inv _ hi.1) (orient_inv _ hi.2)

theorem ofTwo_ok (σ r V) {z} (hz : z ∈ grid (a.mdl.pairs r)) {x}
    (hx : x ∈ a.twoBox σ r V z) :
    a.ofTwo σ x ∈ grid (Model.cut (a.mdl.pairs r) V z) ∧
      a.toTwo σ (a.ofTwo σ x) = x ∧ ∀ i, x.1 i < a.b ∧ x.2 i < a.b := by
  obtain ⟨h1,h2⟩ := (a.twoBox_mem _ _ _ _ _).mp hx
  have hv (i) (hi : i ∈ V) : a.ofTwo σ x i = z i := by
    have ht := a.pair_lt (a.mdl.pairs_sub _ hz) i
    simp only [ofTwo,(h1 i hi).1,(h1 i hi).2,toTwo,readD,reflPt,
      orient_inv _ ht.1,orient_inv _ ht.2]
  have hn (i) (hi : i ∉ V) := And.intro
    (orient_back (σ i) (a.len_le r i) (h2 i hi).1)
    (orient_back (σ i) (a.len_le r i) (h2 i hi).2)
  have hh (i) : x.1 i < a.b ∧ x.2 i < a.b := by
    by_cases hi : i ∈ V
    · rw [(h1 i hi).1,(h1 i hi).2]
      have ht := a.pair_lt (a.mdl.pairs_sub _ hz) i
      exact ⟨orient_lt _ ht.1,orient_lt _ ht.2⟩
    · exact ⟨(hn i hi).1.1,(hn i hi).2.1⟩
  refine ⟨(a.cut_spec _ _ hz _).mpr ⟨mem.mpr ?_,hv⟩,
    Prod.ext (funext fun i => orient_inv _ (hh i).1) (funext fun i => orient_inv _ (hh i).2),hh⟩
  intro i
  by_cases hi : i ∈ V
  · rw [hv i hi]; exact mem.mp hz i
  · exact ((a.mdl.s i).mem_sqr _ _).mpr ⟨(hn i hi).1.2,(hn i hi).2.2⟩

end Cfg
end SpherePC
end
end SphMS

