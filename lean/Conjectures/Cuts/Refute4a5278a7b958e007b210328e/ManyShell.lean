import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Plan
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Lattice
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Shell

open Filter Set Real MeasureTheory
noncomputable section
namespace Shift18.Many

def Tuned (G : ℂ → ℂ) (N K : ℕ) (u d B δ ε : ℝ) : Prop :=
  100*N ≤ K ∧ (K:ℝ) ≤ B*N ∧ Real.log K ≤ l G K ∧ l G K ≤ 3*Real.log K ∧
  ∀ y c : ℝ, |y-N| ≤ δ*N → base K ≤ c → c ≤ base K + (K:ℝ)/10 →
    d*K ≤ y ∧ y ≤ K ∧ Real.log K/3 ≤ Real.log K - b y ∧
    |l G K - 4*(Real.log K - b y) + 2*u| ≤ ε ∧
    ∀ m ∈ Finset.Icc (2:ℕ) 4, |code G K c y m - scaleFreq K u m| ≤ ε

def Pick (G : ℂ → ℂ) (N K : ℕ) (s t u δ : ℝ) : Prop :=
  s ∈ Icc (N:ℝ) (N+δ/2*N) ∧ pressure N s 0 ≤ q N^104 ∧ stripe G K s ≤ q N^10 ∧
    t ∈ Icc s (s+q N) ∧ 1/q N^50 ≤ M (rho N) t ∧
    ∀ m ∈ Finset.Icc (2:ℕ) 4, ‖wave (rho N) t (scaleFreq K u m)‖ ≤ 89/100*M (rho N) t

private theorem high_freq {K j k : ℕ} (hK : 100 ≤ K)
    (hj : j ∈ Finset.Icc 3 4) (hk : k ∈ Finset.Icc 4 30) {u : ℝ} (hu : 10 ≤ u) :
    11/10 * Real.log K ≤ (k:ℝ)*scaleFreq K u j := by
  have hj' : (3:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have ht : 2/(j:ℝ) ≤ 2/3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hL : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hs : Real.log K/3 ≤ scaleFreq K u j := by
    unfold scaleFreq
    nlinarith
  exact (show 11/10 * Real.log K ≤ 4*(Real.log K/3) by linarith).trans
    (mul_le_mul hk' hs (by positivity) (by positivity))

theorem select (G : ℂ → ℂ) (n m : ℕ) (x B δ d ε : ℝ)
    (hu : ∀ i ∈ Finset.Icc (n+1) m, 10 ≤ (i:ℝ)*x)
    (hB : 1 ≤ B) (hd : 0 < δ) (hd' : δ ≤ 1) (ht : Transfer)
    (hs : ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, pressure N s 0 ≤ q N^104 →
      (∀ i ∈ Finset.Icc (n+1) m, ∀ j ∈ Finset.Icc (3:ℕ) 4, ∀ k ∈ Finset.Icc (4:ℕ) 30,
        (∫ t in Icc (s-1) (s+q N+1),
          ‖wave (rho N) t ((k:ℝ)*scaleFreq (scale N (i*x)) (i*x) j)‖) ≤ 2/q N^160) →
      ∃ i ∈ Finset.Icc (n+1) m, ∃ t ∈ Icc s (s+q N),
        1/q N^50 ≤ M (rho N) t ∧ ∀ j ∈ Finset.Icc (2:ℕ) 4,
          ‖wave (rho N) t (scaleFreq (scale N (i*x)) (i*x) j)‖ ≤ 89/100*M (rho N) t)
    (hT : ∀ᶠ N : ℕ in atTop, ∀ i ∈ Finset.Icc (n+1) m,
      Tuned G N (scale N (i*x)) (i*x) d B δ ε) :
    ∀ᶠ N : ℕ in atTop, ∃ (U : Finset ℕ) (r : ℝ), ∃ i ∈ Finset.Icc (n+1) m,
      (N:ℝ) ≤ U.card*q N^94 ∧ ∀ j ∈ U, 5 ≤ j ∧ (j:ℝ) ≤ N ∧
        ∃ s t : ℝ, Pick G N (scale N (i*x)) s t (i*x) δ ∧
          |r+(j:ℝ)*a-t| ≤ 1/q N^90 := by
  classical
  let I := ↥(Finset.Icc (n+1) m)
  let J := I × ↥(Finset.Icc (3:ℕ) 4) × ↥(Finset.Icc (4:ℕ) 30)
  have hS := shells J B (δ/2) hB (by positivity) (by linarith)
  filter_upwards [eventually_ge_atTop 100, hs, hT, ht B hB, hS, lattice I]
    with N hN hsc htune htr hsh hlat
  let u : I → ℝ := fun i => (i.val:ℝ)*x
  let K : I → ℕ := fun i => scale N (u i)
  let w : J → ℝ := fun j => (j.2.2.val:ℝ) * scaleFreq (K j.1) (u j.1) j.2.1.val
  have hK (i : I) : N ≤ K i ∧ (K i:ℝ) ≤ B*N := by
    have h := htune i.val i.property
    exact ⟨(show N ≤ 100*N by omega).trans h.1,h.2.1⟩
  obtain ⟨S,hcard,hS',hsep⟩ := hsh (fun j => K j.1) (fun j => l G (K j.1)) w (by
    intro j
    have h := htune j.1.val j.1.property
    exact ⟨(hK j.1).1,(hK j.1).2,h.2.2.1,h.2.2.2.1,
      high_freq (hN.trans (hK j.1).1) j.2.1.property j.2.2.property (hu _ j.1.property)⟩)
  have hwin (s : ℝ) (hs : s ∈ S) : (N:ℝ) ≤ s ∧ s ≤ 3/2*(N:ℝ) := by
    have h := (hS' s hs).1
    exact ⟨h.1,by nlinarith [h.2]⟩
  have hchoice : ∀ s ∈ S, ∃ i : I, ∃ t : ℝ, Pick G N (K i) s t (u i) δ := by
    intro s hs
    obtain ⟨h₀,h₁,h₂⟩ := hS' s hs
    obtain ⟨i,hi,t,ht,hM,hf⟩ := hsc s h₁ (by
      intro i hi j hj k hk
      let p : I := ⟨i,hi⟩
      let b : J := (p,⟨j,hj⟩,⟨k,hk⟩)
      exact htr (K p) s (hK p).1 (hK p).2 (hwin s hs).1 (hwin s hs).2 h₁ (w b) (h₂ b).2)
    let p : I := ⟨i,hi⟩
    let b : J := (p,⟨3,by decide⟩,⟨4,by decide⟩)
    exact ⟨p,t,h₀,h₁,(h₂ b).1,ht,hM,hf⟩
  have : Nonempty I := by
    have hne : S.Nonempty := by
      by_contra! h
      rw [h] at hcard
      simp at hcard
      omega
    obtain ⟨s,hs⟩ := hne
    exact ⟨(hchoice s hs).choose⟩
  choose! i t hit using hchoice
  obtain ⟨U,r,i₀,hU,hj⟩ := hlat S hcard hsep i t (by
    intro s hs
    have hw := hwin s hs
    exact ⟨hw.1, by linarith [hw.1,hw.2], (hit s hs).2.2.2.1⟩)
  refine ⟨U,r,i₀.val,i₀.property,hU,?_⟩
  intro j h
  obtain ⟨h₁,h₂,s,hs,he,h₃⟩ := hj j h
  have hh := hit s hs
  rw [he] at hh
  exact ⟨h₁,h₂,s,t s,hh,h₃⟩

end Shift18.Many
