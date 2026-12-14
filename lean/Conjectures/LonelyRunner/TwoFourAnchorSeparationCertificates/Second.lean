import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.MaskProof
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Score

namespace LR
open TF
noncomputable section

private lemma fee_upper (f : ℕ → ℕ) (hf : ∀ x, f x ≤ 1) (a : ℕ) :
    fee f a ≤ 41 := by
  let g := fun k => f (Nat.mod (k*a) 401)
  change taMinWin g ≤ 41
  apply (Finset.inf'_le (taWin g) (Finset.mem_range.mpr (by decide : 0 < 401))).trans
  calc
    taWin g 0 ≤ ∑ _ ∈ Finset.range 41, (1 : ℕ) := Finset.sum_le_sum fun _ _ => hf _
    _ = 41 := by simp

private lemma second_check {w y : ℕ} {L : List (ℕ × ℕ)}
    (hc : flags4 w y L = taOnes (401*L.length))
    (z : ℕ) (hz : z<401*L.length) :
    512 ≤ cost4 y (m4 w (L.getD (z/401) (0,0)).1 (L.getD (z/401) (0,0)).2 (Nat.mod z 401)) := by
  let n := 401*L.length
  let f := fun (i : ℕ) => m4 w (L.getD (i/401) (0,0)).1 (L.getD (i/401) (0,0)).2 (Nat.mod i 401)
  have hf (i x : ℕ) : f i x ≤ 1 := by
    unfold f m4
    split <;> decide
  have hu : mask4 w L = fun x => taPack n (fun i => f i x) := by
    funext x
    exact mask4_eq w L x
  have hs : taSum (mask4 w L) 401 =
      taPack n (fun i => ∑ x ∈ Finset.range 401, f i x) := by
    rw [hu]
    exact taP_sum n 401 f
  have hm (a : ℕ) : taMinimum n (mask4 w L) a =
      taPack n (fun i => fee (f i) a) := by
    rw [hu]
    exact taMin_eq n a f hf
  have card (i : ℕ) (_ : i < n) : (∑ x ∈ Finset.range 401, f i x) ≤ 625 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range 401, (1:ℕ) := Finset.sum_le_sum fun _ _ => hf _ _
      _ ≤ 625 := by simp
  have small (i : ℕ) (_ : i < n) : cost4 y (f i) < 1024 := by
    have h := fee_upper (f i) (hf i)
    unfold cost4
    have := h 201
    have := h 134
    have := h 301
    have := h 321
    have := h 67
    have := h 351
    have := h y
    omega
  have mark : flags4 w y L = taPack n (fun i => cost4 y (f i) / 512) := by
    rw [← taMark_pack n _ small]
    dsimp only [flags4, n] at *
    rw [taP_const, hs, taP_sub _ (fun _ => 625) (fun i => ∑ x ∈ Finset.range 401, f i x) card]
    simp only [hm,taP_add,cost4]
  rw [mark,taOnes_eq] at hc
  have zz := taPack_inj n _ _ (fun i hi => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (small i hi))
    (fun _ _ => by decide) hc z hz
  change 512 ≤ cost4 y (f z)
  omega

lemma second {w y : ℕ} {v : Fin 11 → ZMod 401} {L : List (ℕ × ℕ)}
    (hc : flags4 w y L = taOnes (401*L.length))
    (hv : (v = v₁ ∧ w = 71 ∧ y = 234) ∨ (v = v₂ ∧ w = 150 ∧ y = 101))
    (s : Fin 11 → ZMod 401) (hs : s 6 = 0)
    (hl : ((s 8).val,(s 10).val) ∈ L) : 51 ≤ score v Q s := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hl
  have get : L.getD i (0,0) = ((s 8).val,(s 10).val) := by
    simpa [List.getD,List.getElem?_eq_getElem hi] using e
  have k := (s 0).val_lt
  have a := second_check hc (401*i+(s 0).val) (by omega)
  have d : (401*i+(s 0).val)/401 = i := by omega
  have m : Nat.mod (401*i+(s 0).val) 401 = (s 0).val := by
    change (401*i+(s 0).val) % 401 = _
    omega
  rw [d,m,get] at a
  exact score4 hv s hs a

end
end LR
