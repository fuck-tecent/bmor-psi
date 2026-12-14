import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

/-!
Signed comparison using the packed words of PrimePowerAP, wanyank,
Task0ad539d62a93ecfbfe274a9d, be18a54a4, Apache-2.0.

Let A and B be the two nonnegative contributions to the signed row A - B.
The threshold T has bias 2^89. To compare the two signed quantities it
suffices to compare A + 2^89 with B + T. Both fit below the tag bit.
-/

namespace QuadAP.LaneCheck

open PrimePowerAP.WordOps PrimePowerAP.NodeMoments

def run (w n : ℕ) (u : Bool) (pos neg threshold : ℕ) : Bool :=
  let base := ones w n
  let tag := base <<< (w - 1)
  let x := (base <<< 89) + pos
  let y := threshold + neg
  let d := if u then tag + y - x else tag + x - y
  (d &&& tag) == tag

theorem run_fits {w n : ℕ} (hw : 96 ≤ w) {u : Bool} {A B T : ℕ → ℕ}
    (ha : Fits 94 n A) (hb : Fits 94 n B) (ht : Fits 94 n T)
    (ok : run w n u (packed w n A) (packed w n B) (packed w n T) = true)
    {i : ℕ} (hi : i < n) :
    if u then (A i : ℤ) - B i ≤ (T i : ℤ) - 2^89
    else (T i : ℤ) - 2^89 ≤ (A i : ℤ) - B i := by
  have wp : 0 < w := by omega
  have htop : 2^95 ≤ (2:ℕ)^(w-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hx : Fits (w-1) n (fun j => 2^89 + A j) := by
    intro j hj
    have := ha j hj
    exact lt_of_lt_of_le (by dsimp only; omega) htop
  have hy : Fits (w-1) n (fun j => T j + B j) := by
    intro j hj
    have := hb j hj
    have := ht j hj
    exact lt_of_lt_of_le (by dsimp only; omega) htop
  unfold run at ok
  simp only [Nat.shiftLeft_eq, beq_iff_eq] at ok
  rw [constant_eq w n (2^89) wp, pack_add, pack_add] at ok
  cases u
  · have h := tagged_le wp _ _ hy hx ok hi
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have h := tagged_le wp _ _ hx hy ok hi
    simp only [↓reduceIte]
    omega

theorem run_sound {w n : ℕ} (hw : 96 ≤ w) {u : Bool}
    {pos neg threshold : ℕ} {A B T : ℕ → ℕ}
    (hA : pos = packed w n A) (hB : neg = packed w n B)
    (hT : threshold = packed w n T)
    (ha : ∀ i < n, A i ≤ 1408 * rowCap) (hb : ∀ i < n, B i ≤ 1408 * rowCap)
    (ht : Fits 94 n T) (ok : run w n u pos neg threshold = true)
    {i : ℕ} (hi : i < n) :
    if u then (A i : ℤ) - B i ≤ (T i : ℤ) - 2^89
    else (T i : ℤ) - 2^89 ≤ (A i : ℤ) - B i := by
  have hcap : 1408 * rowCap < 2^94 := by decide
  rw [hA, hB, hT] at ok
  exact run_fits hw (fun j hj => lt_of_le_of_lt (ha j hj) hcap)
    (fun j hj => lt_of_le_of_lt (hb j hj) hcap) ht ok hi

private def all4 (f : ℕ → Bool → Bool) : Bool :=
  let pair := fun p => f p false && f p true
  pair 0 && pair 1 && pair 2 && pair 3

private theorem all4_sound (f : ℕ → Bool → Bool) (ok : all4 f = true) {p : ℕ}
    (hp : p < 4) (u : Bool) : f p u = true := by
  simp only [all4, Bool.and_eq_true_iff] at ok
  rcases ok with ⟨⟨⟨⟨h0,h1⟩,h2,h3⟩,h4,h5⟩,h6,h7⟩
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    cases u <;> assumption

def batch (w n : ℕ) (thr : ℕ → Bool → ℕ) (rows : ℕ → Bool → Bool → ℕ) : Bool :=
  all4 fun p u => run w n u (rows p u false) (rows p u true) (thr p u)

theorem batch_ok {w n : ℕ} {thr : ℕ → Bool → ℕ} {rows : ℕ → Bool → Bool → ℕ}
    (ok : batch w n thr rows = true) {p : ℕ} (hp : p < 4) (u : Bool) :
    run w n u (rows p u false) (rows p u true) (thr p u) = true :=
  all4_sound (fun r v => run w n v (rows r v false) (rows r v true) (thr r v)) ok hp u

end QuadAP.LaneCheck
