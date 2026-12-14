import Conjectures.Goldbach.PcSingleStepFourierMoments.NearCalc

namespace PCMom

def Covers (f : ℕ → ℕ → Prop) (l u : ℕ) :=
  ∀ x : ℝ, val l ≤ x → x ≤ val u → ∃ i j, f i j ∧ val i ≤ x ∧ x ≤ val j

theorem connect {f : ℕ → ℕ → Prop} {l m u : ℕ} (h : Covers f l m) (h' : Covers f m u) :
    Covers f l u := by
  intro x hx hy
  rcases le_total x (val m) with he|he
  · exact h x hx he
  · exact h' x he hy

theorem patch {f : ℕ → ℕ → Bool} {l u : ℕ} {us : List ℕ}
    (hc : mesh f u l us = true) : Covers (fun i j => f i j = true) l u :=
  mesh_ok hc (fun i j h _ h1 h2 => ⟨i,j,h,h1,h2⟩)

theorem vpatch {f : ℕ → ℕ → ℕ → ℕ → Bool} {l u : ℕ} {us : List (ℕ × ℕ × ℕ)}
    (hc : net f u l us = true) : Covers (fun i j => ∃ k t, f i j k t = true) l u :=
  net_ok hc (fun i j k t h _ h1 h2 => ⟨i,j,⟨k,t,h⟩,h1,h2⟩)

theorem half : val 5000000000 = 1/2 := by norm_num [val,D]
theorem fourth : val 2500000000 = 1/4 := by norm_num [val,D]
theorem covered {f : ℕ → ℕ → Prop} {x : ℝ} (h : Covers f 0 5000000000)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) : ∃ i j, f i j ∧ val i ≤ x ∧ x ≤ val j :=
  h x (by rwa [vz]) (by rwa [half])
theorem vcovered {f : ℕ → ℕ → Prop} {x : ℝ} (h : Covers f 0 2500000000)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) : ∃ i j, f i j ∧ val i ≤ x ∧ x ≤ val j :=
  h x (by rwa [vz]) (by rwa [fourth])

end PCMom
