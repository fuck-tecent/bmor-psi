import Mathlib
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.PrimeBlock

/-!
A path is stored as a balanced tree of left summands. Reading the
leaves in order strictly increases the row and strictly decreases the
column. A color class of the proposed covering meets it at most once.
-/

namespace GoldbachBoard

def board (n B H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range H) ×ˢ (Finset.range B)).filter (fun x =>
    Nat.Prime (x.1 * B + x.2) ∧ Nat.Prime (n - (x.1 * B + x.2)))

def cell (B p : ℕ) : ℕ × ℕ := (p / B, p % B)

def down (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∧ b.2 < a.2

def weak (a b : ℕ × ℕ) : Prop := a.1 ≤ b.1 ∧ b.2 ≤ a.2

def segment (n B H p q t : ℕ) : Prop :=
  ∃ A : Finset (ℕ × ℕ), A ⊆ board n B H ∧ A.card = t ∧ A.Nonempty ∧
    (∀ a ∈ A, weak (cell B p) a ∧ weak a (cell B q)) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → down a b ∨ down b a

theorem segment_one (n B H U p : ℕ) (hB : 0 < B) (hl : p < H * B)
    (hp : primeTest U p = true) (hq : primeTest U (n - p) = true) :
    segment n B H p p 1 := by
  refine ⟨{cell B p}, Finset.singleton_subset_iff.mpr ?_, Finset.card_singleton _, Finset.singleton_nonempty _, ?_, ?_⟩
  · have hr := (Nat.div_lt_iff_lt_mul hB).mpr hl
    have hc := Nat.mod_lt p hB
    have he : p / B * B + p % B = p := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod p B
    simp only [cell, board, Finset.mem_filter, Finset.mem_product, Finset.mem_range, he]
    exact ⟨⟨hr, hc⟩, primeTest_sound hp, primeTest_sound hq⟩
  · simp [weak]
  · simp

theorem segment_join {n B H p q u v i j : ℕ}
    (h : segment n B H p q i) (k : segment n B H u v j)
    (hstep : down (cell B q) (cell B u)) : segment n B H p v (i + j) := by
  obtain ⟨A, hA, hi, aa, ra, ca⟩ := h
  obtain ⟨D, hD, hj, dd, rd, cd⟩ := k
  have cross : ∀ a ∈ A, ∀ b ∈ D, down a b := by
    intro a ha b hb
    have xa := (ra a ha).2
    have xb := (rd b hb).1
    unfold down at *
    unfold weak at xa xb
    omega
  have sep : Disjoint A D := Finset.disjoint_left.mpr fun {a} ha hd =>
    (lt_irrefl a.1) (cross a ha a hd).1
  obtain ⟨a₀, ha₀⟩ := aa
  obtain ⟨d₀, hd₀⟩ := dd
  refine ⟨A ∪ D, Finset.union_subset hA hD, ?_, ⟨a₀, Finset.mem_union_left _ ha₀⟩, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint sep, hi, hj]
  · intro a hu
    rcases Finset.mem_union.mp hu with ha | ha
    · refine ⟨(ra a ha).1, ?_⟩
      have x := cross a ha d₀ hd₀
      have y := (rd d₀ hd₀).2
      unfold weak at y ⊢
      unfold down at x
      omega
    · refine ⟨?_, (rd a ha).2⟩
      have x := cross a₀ ha₀ a ha
      have y := (ra a₀ ha₀).1
      unfold weak at y ⊢
      unfold down at x
      omega
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with xa | xa <;>
      rcases Finset.mem_union.mp hb with xb | xb
    · exact ca a xa b xb hab
    · exact Or.inl (cross a xa b xb)
    · exact Or.inr (cross b xb a xa)
    · exact cd a xa b xb hab

inductive Path where
  | dot (p : ℕ)
  | tie (a b : Path)

namespace Path

def first : Path → ℕ
  | dot p => p
  | tie a _ => first a

def last : Path → ℕ
  | dot p => p
  | tie _ b => last b

def len : Path → ℕ
  | dot _ => 1
  | tie a b => len a + len b

def valid (n B H U : ℕ) : Path → Bool
  | dot p => decide (p < H * B) && primeTest U p && primeTest U (n - p)
  | tie a b => valid n B H U a && valid n B H U b &&
      decide (a.last / B < b.first / B) && decide (b.first % B < a.last % B)

theorem sound {n B H U : ℕ} (hB : 0 < B) {t : Path} (h : t.valid n B H U = true) :
    segment n B H t.first t.last t.len := by
  induction t with
  | dot p =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact segment_one n B H U p hB h.1.1 h.1.2 h.2
  | tie a b ha hb =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact segment_join (ha h.1.1.1) (hb h.1.1.2) ⟨h.1.2, h.2⟩

theorem certify (n B H U p q t : ℕ) (a : Path)
    (h : (decide (0 < B) && a.valid n B H U && (a.first == p) &&
      (a.last == q) && (a.len == t)) = true) : segment n B H p q t := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hb, hv⟩, rfl⟩, rfl⟩, rfl⟩
  exact sound hb hv

end Path

theorem color_lower {n B H p q t d : ℕ} (hs : segment n B H p q t)
    (c : ℕ × ℕ → ℕ) (hc : ∀ x ∈ board n B H, c x < d)
    (hc' : ∀ x ∈ board n B H, ∀ y ∈ board n B H, c x = c y →
      (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∨ (y.1 ≤ x.1 ∧ y.2 ≤ x.2)) : t ≤ d := by
  obtain ⟨A, hA, ht, _, _, hpath⟩ := hs
  have hin : Set.InjOn c A := by
    intro a ha b hb he
    by_contra hn
    have h := hpath a ha b hb hn
    have h' := hc' a (hA ha) b (hA hb) he
    unfold down at h
    omega
  have him : A.image c ⊆ Finset.range d := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hc x (hA hx))
  have hb := Finset.card_le_card him
  rwa [Finset.card_image_of_injOn hin, ht, Finset.card_range] at hb

end GoldbachBoard
