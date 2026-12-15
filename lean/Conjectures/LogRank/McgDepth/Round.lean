import Conjectures.LogRank.McgDepth.Both
import Conjectures.LogRank.McgDepth.Tree
namespace MCdepth
open Finset Tree
open scoped Classical
variable {n : ℕ}
def Down (P : B n → Prop) := ∀ X X', X ⊆ X' → P X' → P X
def miss (P : B n → Prop) (Z : B n) (X : B n) := P X ∧ ¬ Z ⊆ X
theorem downMiss {P : B n → Prop} (hp : Down P) (Z : B n) : Down (miss P Z) :=
  fun _ _ h hx => ⟨hp _ _ h hx.1,fun h' => hx.2 (h'.trans h)⟩
theorem stepBound (a : B n → ℝ) (Y : B n) (P : B n → Prop)
    (hlive : (live a Y P).Nonempty)
    (b l : ℕ) (hb : 0 < b) (hl : 0 < l) (hs : (terms a).card < 2^l)
    (pack : Packed (val a) b) :
    ∃ K ∈ pool (terms a) (1+2*l*(4*b)), ¬ K ⊆ Y ∧
      8*b * (live a Y (miss P (Y ∪ K))).card ≤ (8*b-1) * (live a Y P).card := by
  let L := live a Y P
  obtain ⟨D,⟨hne,K,hK,rfl⟩,hk⟩ := pop a Y L (filter_subset _ _) hlive b l hb hl hs pack
  refine ⟨K,hK,sdiff_nonempty.mp hne,?_⟩
  have sub : live a Y (miss P (Y ∪ K)) ⊆ L.filter fun S => ¬ K \ Y ⊆ S := by
    intro S h
    obtain ⟨ht,hp,hmiss⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hp⟩,fun e => hmiss ?_⟩
    refine union_subset subset_union_left ?_
    intro x hx
    by_cases hy : x ∈ Y
    · exact mem_union_left _ hy
    · exact mem_union_right _ (e (mem_sdiff.mpr ⟨hx,hy⟩))
  have sum := card_filter_add_card_filter_not (s := L) (fun S => K \ Y ⊆ S)
  have e := Nat.mul_le_mul_left (8*b) (Nat.add_le_add_left (card_le_card sub) (L.filter fun S => K \ Y ⊆ S).card)
  rw [sum,mul_add] at e
  rw [Nat.sub_mul,one_mul]
  change 8*b * _ ≤ 8*b * L.card - L.card
  omega

theorem chain (a : B n → ℝ) (P : B n → Prop) (hp : Down P)
    (b l : ℕ) (hb : 0 < b) (hl : 0 < l) (hs : (terms a).card < 2^l)
    (pack : Packed (val a) b) (Y : B n) :
    let G := pool (terms a) (1+2*l*(4*b))
    ∃ (T : ℕ → B n) (r : ℕ), T 0 = Y ∧ r ≤ (G.filter fun K => ¬ K ⊆ Y).card ∧
      live a (T r) P = ∅ ∧
      ∀ i < r, 8*b * (live a (T i) (miss P (T (i+1)))).card ≤
        (8*b-1) * (live a Y P).card := by
  intro G
  induction hrem : Fintype.card (Fin n) - Y.card using Nat.strong_induction_on generalizing Y with
  | ind m ih =>
    by_cases hn : (live a Y P).Nonempty
    · obtain ⟨K,hK,hnot,hs₀⟩ := stepBound a Y P hn b l hb hl hs pack
      have hy : Y ⊂ Y ∪ K := ⟨subset_union_left,fun e => hnot (subset_union_right.trans e)⟩
      obtain ⟨T,r,e,hr,he,hi⟩ := ih (Fintype.card (Fin n) - (Y ∪ K).card) (by have := card_lt_card hy; have := card_le_univ (Y ∪ K); omega) (Y ∪ K) rfl
      have lt : (G.filter fun K' => ¬ K' ⊆ Y ∪ K) ⊂ (G.filter fun K' => ¬ K' ⊆ Y) := by
        constructor
        · intro K2 h; exact mem_filter.mpr ⟨(mem_filter.mp h).1,fun h2 => (mem_filter.mp h).2 (h2.trans subset_union_left)⟩
        · intro h
          exact (mem_filter.mp (h (mem_filter.mpr ⟨hK,hnot⟩))).2 subset_union_right
      refine ⟨(fun i => Nat.casesOn i Y T),r+1,rfl,Nat.succ_le_of_lt (hr.trans_lt (card_lt_card lt)),he,?_⟩
      intro i h
      cases i with
      | zero => simpa [e] using hs₀
      | succ j => exact (hi j (by omega)).trans (Nat.mul_le_mul_left _ (live_sub a hy.1 P hp))
    · exact ⟨fun _ => Y,0,rfl,Nat.zero_le _,not_nonempty_iff_eq_empty.mp hn,by simp⟩

def width (b l : ℕ) := l * (1+(1+2*l*(4*b)))
theorem size (G : Finset (B n)) (b l : ℕ) (hs : G.card < 2^l) :
    (pool G (1+2*l*(4*b))).card ≤ 2^width b l := by
  unfold width
  rw [pow_mul,pow_add,pow_one]
  exact (poolCard _ _).trans (Nat.mul_le_mul hs.le (Nat.pow_le_pow_left hs _))

theorem finish (a : B n → ℝ) (Y : B n) (P : B n → Prop) (hp : Down P)
    (he : live a Y P = ∅) (d : ℕ) :
    Can (val a) (fun X => P X ∧ Y ⊆ X) d := by
  apply constant (fixOn a Y ∅)
  intro X hx
  rw [← union_eq_right.mpr hx.2, ← val_fix]
  apply empty_val
  intro S hS hs
  have h : S ∈ live a Y P := mem_filter.mpr ⟨hS,hp _ _ (union_subset hx.2 hs) hx.1⟩
  rw [he] at h
  exact notMem_empty _ h

theorem solve (a : B n → ℝ) (b l : ℕ) (hb : 0 < b) (hl : 0 < l)
    (hs : (terms a).card < 2^l) (pack : Packed (val a) b)
    (d : ℕ) (Y : B n) (P : B n → Prop) (hp : Down P)
    (cost : (8*b-1)^d * (live a Y P).card < (8*b)^d) :
    Can (val a) (fun X => P X ∧ Y ⊆ X) (d*(width b l+1)) := by
  induction d generalizing Y P with
  | zero =>
    simp only [pow_zero,one_mul] at cost
    exact finish a Y P hp (card_eq_zero.mp (by omega)) _
  | succ d ih =>
    obtain ⟨T,r,e,hr,he,hi⟩ := chain a P hp b l hb hl hs pack Y
    have hr' := hr.trans ((card_filter_le _ _).trans (size _ b l hs))
    rw [Nat.succ_mul,← add_assoc]
    apply branch (T r)
    · refine (binary (P := P) T 0 r (width b l) (Nat.zero_le _) (by simpa) ?_).mono
        (fun X h => ⟨h.1.1,e.symm ▸ h.1.2,h.2⟩)
      intro i _ hir
      refine (ih (T i) (miss P (T (i+1))) (downMiss hp _) ?_).mono
        (fun X h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩)
      apply Nat.lt_of_mul_lt_mul_left (a := 8*b)
      rw [pow_succ',pow_succ] at cost
      rw [mul_left_comm]
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (hi i hir)) ?_
      convert cost using 1 <;> ring
    · exact (finish a (T r) P hp he _).mono fun _ h => ⟨h.1.1,h.2⟩
end MCdepth
