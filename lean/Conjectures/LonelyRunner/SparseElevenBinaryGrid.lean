import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Step
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Grid
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Count
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Narrow
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Cross

theorem Conjectures.LonelyRunner.SparseElevenBinaryGrid : (by
  classical
  exact ∀ (h : ℕ) (a : Fin 11 → ℕ) (φ : Fin 11 → ℚ),
    0 < h → (∀ i, 150000 < h / Nat.gcd h (a i)) →
    let x : Fin 11 → ℕ → ℚ := fun i j =>
      Int.fract (φ i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
    let sparse : Prop := ∃ color : Fin 11 → Fin 3, Function.Surjective color ∧
      ∀ i j : Fin 11, color i ≠ color j → ∀ p q : ℤ,
        0 < p.natAbs → p.natAbs ≤ 378 → 0 < q.natAbs → q.natAbs ≤ 378 →
        ¬ ((h : ℤ) ∣ p * (a i : ℤ) + q * (a j : ℤ))
    let b := Nat.log 2 (h - 1) + 1
    let M := 2000000 * b
    let key : ℕ → Fin 11 → ℤ := fun j i => ⌊(M : ℚ) * x i j⌋
    let R : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) {0}
      (fun k A =>
        let C := A ∪ A.image (fun j => (j + 2 ^ k) % h)
        C.filter (fun j => ∀ t ∈ C, key t = key j → j ≤ t))
    sparse →
      h < 125000 * ((Finset.range h).filter (fun j =>
        ∀ i : Fin 11, (50001 : ℚ) / 1000000 < x i j ∧
          x i j < (949999 : ℚ) / 1000000)).card ∧
      (∀ k ≤ b, (R k).card ≤ M ^ 11 ∧ R k ⊆ Finset.range h) ∧
      ∃ j ∈ R b, ∀ i : Fin 11, (1 : ℚ) / 20 < x i j ∧ x i j < (19 : ℚ) / 20) := by
  classical
  intro h a φ hh ha x sparse b M key R hsp
  obtain ⟨color,hs,hc⟩ := hsp
  let : NeZero h := ⟨hh.ne'⟩
  have sep : ∀ i j, color i ≠ color j → SGrid.Sep (a i : ZMod h) (a j) :=
    fun i j e => SGrid.sep_of_sparse hh (ha i) (ha j) (hc i j e)
  obtain ⟨v,q,hv,hq,vz,qz,vb,sand⟩ := SGrid.narrow
  have bin (i : Fin 11) (l : ZMod h) : SGrid.mark a φ i l = 0 ∨ SGrid.mark a φ i l = 1 := by
    unfold SGrid.mark
    split <;> simp
  have save := SGrid.fullSavings bin hs (SGrid.step a φ v q hv hq vz qz vb sand color sep)
  have cnt := SGrid.countGood a φ hh ha (SGrid.mark a φ) (fun _ _ => rfl) save
  exact ⟨cnt,SGrid.grid h a φ hh cnt⟩
