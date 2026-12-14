import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Base
namespace Phase

structure Row where
  num : ℕ
  len : ℕ
  ok : Bool

def nil : Row := ⟨0,0,true⟩

def plus (a b : Row) : Row := ⟨a.num+b.num, a.len+b.len, a.ok && b.ok⟩

def block (l : List ℕ) (a : ℕ → Row) : Row :=
  l.foldr (fun i y => plus (a i) y) nil

def Sound (a : Row) (f : ℕ → ℤ) : Prop :=
  a.ok = true → a.len ≤ 2048 → ∀ t < 2048,
  (lane a.num t:ℤ) = (a.len:ℤ)*2^50 + f t ∧ lane a.num t ≤ a.len * 2^51

lemma sound_congr {a : Row} {f g : ℕ → ℤ} (h : Sound a f)
    (e : ∀ t < 2048, f t = g t) : Sound a g := by
  intro p l t ht
  rw [← e t ht]
  exact h p l t ht

lemma nil_ok : Sound nil (fun _ => 0) := by
  intro p h t ht
  simp [nil, lane]

lemma plus_ok {a b : Row} {f g : ℕ → ℤ} (ha : Sound a f) (hb : Sound b g) :
    Sound (plus a b) (fun t => f t + g t) := by
  intro p l t ht
  dsimp [plus] at p l ⊢
  obtain ⟨pa,pb⟩ := Bool.and_eq_true_iff.mp p
  have A := ha pa (by omega)
  have B := hb pb (by omega)
  rw [lane_add (by
    intro j hj
    have := (A j (by omega)).2
    have := (B j (by omega)).2
    omega)]
  obtain ⟨_,_⟩ := A t ht
  obtain ⟨_,_⟩ := B t ht
  omega

lemma block_ok (l : List ℕ) (hl : l.Nodup) (a : ℕ → Row) (f : ℕ → ℕ → ℤ)
    (h : ∀ i ∈ l.toFinset, Sound (a i) (f i)) :
    Sound (block l a) (fun t => ∑ i ∈ l.toFinset, f i t) := by
  induction l with
  | nil => simp only [List.toFinset_nil, Finset.sum_empty]; exact nil_ok
  | cons i l ih =>
    obtain ⟨il,nd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons] at h
    apply sound_congr (plus_ok (h i (by simp)) (ih nd fun j hj => h j (by simp [hj])))
    intro t _
    simp [il]

lemma range_ok (n : ℕ) (a : ℕ → Row) (f : ℕ → ℕ → ℤ)
    (h : ∀ i ∈ Finset.range n, Sound (a i) (f i)) :
    Sound (block (List.range n) a) (fun t => ∑ i ∈ Finset.range n, f i t) := by
  have e : (List.range n).toFinset = Finset.range n := by ext; simp
  rw [← e] at h ⊢
  exact block_ok _ List.nodup_range a f h

def verify (a : Row) : Bool :=
  a.ok && decide (a.len ≤ 2048) &&
  (a.num + low 2048 * (2^63 - a.len * 2^50)) &&& (low 2048 * 2^63) == low 2048 * 2^63

lemma verify_ok {a : Row} {f : ℕ → ℤ} (h : Sound a f) (pass : verify a = true)
    {t : ℕ} (ht : t<2048) : 0 ≤ f t := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pass
  obtain ⟨⟨ok,b⟩,ea⟩ := pass
  have H := h ok b
  have hscale (i : ℕ) (hi : i<2048) :=
    lane_scale hi (a:=2^63 - a.len * 2^50) (by omega)
  have lo := lane_test ea ht
  rw [lane_add (by
    intro j hj
    rw [hscale j (by omega)]
    have := (H j (by omega)).2
    omega), hscale _ ht] at lo
  have := (H t ht).1
  omega

end Phase
