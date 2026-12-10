import Mathlib

open scoped Pointwise

private theorem nathanson_lower (h k : ℕ) (_hh : 3 ≤ h) (hk : 3 ≤ k)
    (A : Finset ℤ) (hA : A.card = k) :
    h * k - h + 1 ≤ ((Fintype.piFinset (fun _ : Fin h => A)).image
      (fun f : Fin h → ℤ => ∑ i : Fin h, f i)).card := by
  classical
  let S (t : ℕ) : Finset ℤ :=
    (Fintype.piFinset (fun _ : Fin t => A)).image (fun f : Fin t → ℤ => ∑ i, f i)
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have nonempty (t : ℕ) : (S t).Nonempty :=
    (hne.piFinset_const (ι := Fin t)).image _
  have extend (t : ℕ) : A + S t ⊆ S (t+1) := by
    intro x hx
    obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨Fin.cons a f, Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using Fintype.mem_piFinset.mp hf j
    · simp [Fin.sum_univ_succ]
  have bound (t : ℕ) : t * (k - 1) + 1 ≤ (S t).card := by
    induction t with
    | zero => simpa using (Finset.card_pos.mpr (nonempty 0))
    | succ t ih =>
      have hstep := (cauchy_davenport_add_of_linearOrder_isCancelAdd hne (nonempty t)).trans
        (Finset.card_le_card (extend t))
      rw [hA] at hstep
      rw [Nat.succ_mul]
      omega
  simpa only [Nat.mul_sub, Nat.mul_one] using bound h

private theorem nathanson_upper (h k : ℕ) (_hh : 3 ≤ h) (_hk : 3 ≤ k)
    (A : Finset ℤ) (hA : A.card = k) :
    ((Fintype.piFinset (fun _ : Fin h => A)).image
      (fun f : Fin h → ℤ => ∑ i : Fin h, f i)).card ≤ Nat.choose (h + k - 1) h := by
  classical
  let total (m : Sym ↥A h) : ℤ := (m.1.map (fun a : ↥A => (a : ℤ))).sum
  have hsubset :
      (Fintype.piFinset (fun _ : Fin h => A)).image (fun f : Fin h → ℤ => ∑ i, f i) ⊆
        (Finset.univ : Finset (Sym ↥A h)).image total := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
    let g : Fin h → ↥A := fun i => ⟨f i, Fintype.mem_piFinset.mp hf i⟩
    let m : Sym ↥A h := ⟨(Finset.univ : Finset (Fin h)).val.map g, by simp⟩
    refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩
    change (((Finset.univ : Finset (Fin h)).val.map g).map (fun a : ↥A => (a : ℤ))).sum = _
    rw [Multiset.map_map]
    rfl
  calc
    _ ≤ ((Finset.univ : Finset (Sym ↥A h)).image total).card := Finset.card_le_card hsubset
    _ ≤ (Finset.univ : Finset (Sym ↥A h)).card := Finset.card_image_le
    _ = Nat.choose (h + k - 1) h := by
      rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe, hA, Nat.add_comm k h]

theorem Conjectures.Goldbach.R32NathansonSumsetRange : (by
    classical
    have hA : ℕ → Finset ℤ → Finset ℤ := fun h A =>
      (Fintype.piFinset (fun _ : Fin h => A)).image (fun f : Fin h → ℤ => ∑ i : Fin h, f i)
    exact ∀ (h k : ℕ), 3 ≤ h → 3 ≤ k → ∀ A : Finset ℤ, A.card = k →
      h * k - h + 1 ≤ (hA h A).card ∧ (hA h A).card ≤ Nat.choose (h + k - 1) h) := by
  intro sumset h k hh hk A hA
  exact ⟨nathanson_lower h k hh hk A hA, nathanson_upper h k hh hk A hA⟩
