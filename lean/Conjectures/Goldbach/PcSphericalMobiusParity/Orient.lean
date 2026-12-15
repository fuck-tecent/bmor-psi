import Conjectures.Goldbach.PcSphericalMobiusParity.Projection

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
