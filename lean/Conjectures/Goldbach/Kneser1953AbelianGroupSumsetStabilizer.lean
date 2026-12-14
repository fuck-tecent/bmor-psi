import Conjectures.Erdos.P345

theorem Conjectures.Goldbach.Kneser1953AbelianGroupSumsetStabilizer : (letI := Classical.propDecidable;
∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G),
  A.Nonempty → B.Nonempty →
  let S : Finset G := Finset.image₂ (fun a b => a + b) A B
  let H : Finset G := (Finset.image₂ (fun s1 s2 => s1 - s2) S S).filter
    (fun g => S.image (fun s => g + s) = S)
  (Finset.image₂ (fun a h => a + h) A H).card +
    (Finset.image₂ (fun b h => b + h) B H).card ≤
    S.card + H.card) := by
  intro G _ _ A B _ _ S H
  have hH : H = Finset.addStab S := by
    ext g
    simp only [H, Finset.addStab, Finset.mem_filter]
    rfl
  rw [hH]
  exact Finset.add_kneser A B
