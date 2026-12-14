import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Basic.Real.Basic

theorem Conjectures.Goldbach.Turan1941ExtremalCliqueFreeGraph : (letI := Classical.propDecidable;
∀ (n r : ℕ), 1 ≤ r →
  ∀ (E : Fin n → Fin n → Prop),
    (∀ u, ¬ E u u) → (∀ u v, E u v → E v u) →
    (∀ s : Finset (Fin n), s.card = r + 1 → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ E u v) →
    ((((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      (fun p => E p.1 p.2)).card : ℝ) ≤
    (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) ^ 2) := by
  classical
  intro n r hr E hloop hsymm hfree
  let G : SimpleGraph (Fin n) :=
    { Adj := E
      symm := ⟨hsymm⟩
      loopless := ⟨hloop⟩ }
  have hcf : G.CliqueFree (r + 1) := by
    intro t ht
    rw [SimpleGraph.isNClique_iff] at ht
    obtain ⟨u, hu, v, hv, huv, hne⟩ := hfree t ht.2
    exact hne (ht.1 hu hv huv)
  let e : ℕ := G.edgeFinset.card
  have hle0 : e ≤ SimpleGraph.turanNumber (Fintype.card (Fin n)) r :=
    SimpleGraph.CliqueFree.card_edgeFinset_le hcf
  rw [Fintype.card_fin] at hle0
  have hle : e ≤ SimpleGraph.turanNumber n r := hle0
  have hnat : 2 * r * e ≤ (r - 1) * n ^ 2 :=
    (Nat.mul_le_mul_left (2 * r) hle).trans SimpleGraph.mul_turanNumber_le
  have hP : (Finset.univ ×ˢ Finset.univ).filter (fun p => E p.1 p.2) =
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2) := by
    ext p
    simp [G]
  have hcount :
      ((Finset.univ ×ˢ Finset.univ).filter (fun p => E p.1 p.2)).card = 2 * e := by
    rw [hP, ← G.two_mul_card_edgeFinset]
  have hcast : (2 * (r : ℝ) * (e : ℝ)) ≤ ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
    have h : ((2 * r * e : ℕ) : ℝ) ≤ (((r - 1) * n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hr,
      Nat.cast_one] using h
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [hcount, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_mul_eq_mul_div, le_div_iff₀ hrpos]
  have hcomm : (2 * (e : ℝ)) * (r : ℝ) = 2 * (r : ℝ) * (e : ℝ) := by
    simp only [mul_assoc, mul_comm (e : ℝ) (r : ℝ)]
  rw [hcomm]
  exact hcast
