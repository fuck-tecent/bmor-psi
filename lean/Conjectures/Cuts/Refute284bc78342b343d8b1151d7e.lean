import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset Matrix

private def wt51 (x : Fin 23 → ZMod 2) : ℕ := ∑ i, (x i).val

private theorem orth51 (x y : Fin 23 → ZMod 2)
    (hx : 4 ∣ wt51 x) (hy : 4 ∣ wt51 y) (hs : 4 ∣ wt51 (x + y)) :
    ∑ i, x i * y i = 0 := by
  let c := ∑ i, (x i * y i).val
  have h : wt51 x + wt51 y = wt51 (x + y) + 2 * c := by
    unfold wt51 c
    rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change (x i).val + (y i).val = (x i + y i).val + 2 * (x i * y i).val
    exact (show ∀ a b : ZMod 2, a.val + b.val = (a + b).val + 2 * (a * b).val
      from by decide) (x i) (y i)
  have hc : 2 ∣ c := by omega
  have hz := (ZMod.natCast_eq_zero_iff c 2).mpr hc
  simpa only [c, Nat.cast_sum, ZMod.natCast_zmod_val] using hz

private theorem rank51 {ι : Type} [Fintype ι] (M : Matrix (Fin 23) ι (ZMod 2))
    (h : ∀ v : ι → ZMod 2, v ≠ 0 → 0 < wt51 (M *ᵥ v) ∧ 4 ∣ wt51 (M *ᵥ v)) :
    Fintype.card ι ≤ 11 := by
  classical
  have hinj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    have hp := (h v hn).1
    rw [mulVecLin_apply] at hv
    simp [hv, wt51] at hp
  have hr : M.rank = Fintype.card ι := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have hd (v : ι → ZMod 2) : 4 ∣ wt51 (M *ᵥ v) := by
    by_cases hv : v = 0
    · simp [hv, wt51]
    exact (h v hv).2
  have ho : Mᵀ * M = 0 := by
    ext i j
    have h1 := hd (Pi.single i 1)
    have h2 := hd (Pi.single j 1)
    have h3 := hd (Pi.single i 1 + Pi.single j 1)
    rw [mulVec_add] at h3
    simp only [mulVec_single_one] at h1 h2 h3
    exact orth51 (M.col i) (M.col j) h1 h2 h3
  have hh := Matrix.rank_add_rank_le_card_of_mul_eq_zero ho
  rw [rank_transpose, hr, Fintype.card_fin] at hh
  omega

private def bit51 (p i : ℕ) : ℕ := p / 2^(i+1) % 2

private theorem bound51 (B : Finset ℕ) (hb : ∀ p ∈ B, 2*p < 2^24)
    (h : ∀ S : Finset ℕ, S ⊆ B → S.Nonempty →
      let w := ((range 24).filter (fun i => (∑ p ∈ S, bit51 p i) % 2 = 1)).card
      0 < w ∧ 4 ∣ w) : B.card ≤ 11 := by
  classical
  let M : Matrix (Fin 23) B (ZMod 2) := Matrix.of fun i p => (bit51 p.val i.val : ZMod 2)
  rw [← Fintype.card_coe B]
  apply rank51 M
  intro v hv
  let T := univ.filter (fun p : B => v p ≠ 0)
  let S := T.image (fun p : B => p.val)
  have hsub : S ⊆ B := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.property
  have hne : S.Nonempty := by
    have hex : ∃ p, v p ≠ 0 := by
      by_contra hn
      exact hv (funext fun p => by_contra fun hq => hn ⟨p,hq⟩)
    obtain ⟨p,hp⟩ := hex
    exact ⟨p.val, mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩⟩
  let f := fun i => ∑ p ∈ S, bit51 p i
  have hf : f 23 = 0 := by
    apply sum_eq_zero
    intro p hp
    have hp' : p < 2^24 := by have := hb p (hsub hp); omega
    unfold bit51
    rw [Nat.div_eq_of_lt hp', Nat.zero_mod]
  have he (i : Fin 23) : (M *ᵥ v) i = (f i.val : ZMod 2) := by
    change (∑ p : B, (bit51 p.val i.val : ZMod 2) * v p) = _
    unfold f S T
    rw [sum_image (fun _ _ _ _ heq => Subtype.ext heq), sum_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro p _
    by_cases hp : v p = 0
    · simp [hp]
    have hv1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 from by decide) _ hp
    simp [hv1]
  have hw : ((range 24).filter (fun i => f i % 2 = 1)).card = wt51 (M *ᵥ v) := by
    rw [card_filter, sum_range_succ, hf, ← Fin.sum_univ_eq_sum_range]
    simp only [Nat.zero_mod, zero_ne_one, if_false, add_zero]
    apply sum_congr rfl
    intro i _
    rw [he, ZMod.val_natCast]
    split <;> omega
  rw [← hw]
  exact h S hsub hne

theorem Conjectures.Cuts.Refute284bc78342b343d8b1151d7e : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let d := 8*(k/8)
      let H := fun (S : Finset ℕ) => ((Finset.range d).filter (fun i =>
        (∑ p ∈ S, p / 2^(i+1) % 2) % 2=1)).card
      ∃ B : Finset ℕ, B.card=d/2 ∧ (∀ p ∈ B, p ∈ P ∧ 2*p<n ∧ n-p ∈ P) ∧
        ∀ S : Finset ℕ, S ⊆ B → S.Nonempty → 0 < H S ∧ 4 ∣ H S) := by
  classical
  intro h
  specialize h (2^24) (by omega) ⟨2^23, by omega⟩
  rw [Nat.log_pow (by omega : 1 < 2)] at h
  obtain ⟨B, hc, hp, hw⟩ := h
  have hle := bound51 B (fun p hmem => (hp p hmem).2.1) hw
  change B.card = 12 at hc
  omega
