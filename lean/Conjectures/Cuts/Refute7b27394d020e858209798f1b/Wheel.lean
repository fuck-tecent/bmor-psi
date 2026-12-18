import Mathlib
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Upper

/-!
For indices from 20020 onwards, division by 5005 gives one of
the classes counted by the sieve. The initial interval and the
two exceptional primes in the reduction to residues modulo six
are charged separately.
-/

namespace GoldbachBoard

open Finset

private theorem large_prime {a d : ℕ} (hp : a.Prime) (ha : 13 < a)
    (h₁ : 2 ≤ d) (h₂ : d ≤ 13) : ¬d ∣ a :=
  fun hd => (ne_of_lt (h₂.trans_lt ha)) ((Nat.dvd_prime_two_le hp h₁).mp hd)

set_option maxHeartbeats 2000000 in
private theorem good {u i : ℕ} (hu : u < 5005) (hi : i < 143010)
    (hp : (value u i).Prime) (hq : (13679709952 - value u i).Prime) :
    eligible u = true := by
  have hlo : 13 < value u i := by unfold value; omega
  have hhi : 13 < 13679709952 - value u i := by unfold value; omega
  have hx (p : ℕ) (h₁ : 2 ≤ p) (h₂ : p ≤ 13) :=
    And.intro (large_prime hp hlo h₁ h₂) (large_prime hq hhi h₁ h₂)
  have ha := hx 5 (by decide) (by decide)
  have hb := hx 7 (by decide) (by decide)
  have hc := hx 11 (by decide) (by decide)
  have hd := hx 13 (by decide) (by decide)
  unfold value at ha hb hc hd
  simp only [eligible, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

def addr (u i : ℕ) := 20020 + u + 5005 * i

private theorem wheel_count (W : ℕ) (hw : W ≤ 715784192) :
    count 13679709952 5 0 W ≤ 20020 + mass 5005 := by
  let P := (range W).filter (fun j =>
    (6 * (0 + j) + 5).Prime ∧ (13679709952 - (6 * (0 + j) + 5)).Prime)
  let F := fun u => (points u).image (addr u)
  have cover (j : ℕ) (hj' : j < W)
      (hp : (6 * (0 + j) + 5).Prime ∧ (13679709952 - (6 * (0 + j) + 5)).Prime) :
      j < 20020 ∨ ∃ u < 5005, ∃ i ∈ points u, addr u i = j := by
    by_cases h : j < 20020
    · exact Or.inl h
    right
    let u := j % 5005
    let i := j / 5005 - 4
    have hu : u < 5005 := Nat.mod_lt _ (by decide)
    have hi : i < 143010 := by unfold i; omega
    have ha : addr u i = j := by unfold addr u i; omega
    have he : 6 * (0 + j) + 5 = value u i := by unfold addr at ha; unfold value; omega
    rw [he] at hp
    refine ⟨u, hu, i, ?_, ha⟩
    rw [points, ite_eq_left (good hu hi hp.1 hp.2)]
    exact mem_filter.mpr ⟨mem_range.mpr hi, hp⟩
  have hsub : P ⊆ range 20020 ∪ (range 5005).biUnion F := by
    intro j hj
    simp only [P, mem_filter, mem_range] at hj
    simp only [mem_union, mem_biUnion, F, mem_image, mem_range]
    exact cover j hj.1 hj.2
  have hc : ((range 5005).biUnion F).card ≤ mass 5005 := by
    unfold mass
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro u _
    exact card_image_le
  change P.card ≤ 20020 + mass 5005
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_of_eq (card_range _)) hc))

theorem board_cap {s : ℕ} (cert : Span 0 5005 s) :
    (board 13679709952 393216 10922).card ≤ s + 20022 := by
  cases cert with
  | mk h =>
    have h0 : mass 0 = 0 := by simp [mass]
    rw [h0, zero_add] at h
    have hu := (wheel_count 715784192 le_rfl).trans (Nat.add_le_add_left h 20020)
    have hb := board_bound (n := 13679709952) (w := 715784192) (r := 5) (B := 393216) (H := 10922)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hu
    rw [Nat.add_comm 20020, Nat.add_assoc] at hb
    exact hb

end GoldbachBoard
