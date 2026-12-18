import Conjectures.Goldbach.BuchstabD1aMultibandL1.Good
namespace ChenMass.Pack.Hybrid
open WangS1.Split
theorem opt10_0001133012 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3)) + (v (f 4)) + (v (f 8))) + ((v (f 9))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 5)) + (v (f 6))) + ((v (f 9))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 8)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,7]: List ℕ).map f,([3,4,8]: List ℕ).map f,([9]: List ℕ).map f,([5,6]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,7,3,4,8,9,5,6] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000000033 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 8)) + (v (f 9))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 8)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3,4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([8,9]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,4,5,6,7,8,9] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000000233 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 8)) + (v (f 9))) + ((v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 7)) + (v (f 8)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3,4,5,6]: List ℕ).map f,([]: List ℕ).map f,([7]: List ℕ).map f,([8,9]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,4,5,6,7,8,9] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000022222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3,4]: List ℕ).map f,([]: List ℕ).map f,([5,6,7,8,9]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,4,5,6,7,8,9] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000123300 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 8)) + (v (f 9)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 4))) + ((v (f 5))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 6)) + (v (f 7))) + ((v (f 5))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3,8,9]: List ℕ).map f,([4]: List ℕ).map f,([5]: List ℕ).map f,([6,7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,8,9,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000223000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 7)) + (v (f 8)) + (v (f 9)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 4)) + (v (f 5))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 6))) + ((v (f 4)) + (v (f 5))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 4)) + (v (f 5)) + (v (f 6)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3,7,8,9]: List ℕ).map f,([]: List ℕ).map f,([4,5]: List ℕ).map f,([6]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,7,8,9,4,5,6] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_3000000002 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 9))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + ((v (f 9))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([1,2,3,4,5,6,7,8]: List ℕ).map f,([]: List ℕ).map f,([9]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [1,2,3,4,5,6,7,8,9,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000001233 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 6))) + ((v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 8)) + (v (f 9))) + ((v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3,4,5]: List ℕ).map f,([6]: List ℕ).map f,([7]: List ℕ).map f,([8,9]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,4,5,6,7,8,9] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000022301 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 8)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 9))) + ((v (f 5)) + (v (f 6))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 7))) + ((v (f 5)) + (v (f 6))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3,4,8]: List ℕ).map f,([9]: List ℕ).map f,([5,6]: List ℕ).map f,([7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,4,8,9,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0001122003 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 7)) + (v (f 8)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3)) + (v (f 4))) + ((v (f 5)) + (v (f 6))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 9))) + ((v (f 5)) + (v (f 6))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,7,8]: List ℕ).map f,([3,4]: List ℕ).map f,([5,6]: List ℕ).map f,([9]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,7,8,3,4,5,6,9] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000331111 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 4)) + (v (f 5))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3]: List ℕ).map f,([6,7,8,9]: List ℕ).map f,([]: List ℕ).map f,([4,5]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,6,7,8,9,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_3000000000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([1,2,3,4,5,6,7,8,9]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [1,2,3,4,5,6,7,8,9,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0001122222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3)) + (v (f 4))) + ((v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2]: List ℕ).map f,([3,4]: List ℕ).map f,([5,6,7,8,9]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,4,5,6,7,8,9] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0000033012 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 8))) + ((v (f 9))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 5)) + (v (f 6))) + ((v (f 9))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 5)) + (v (f 6)) + (v (f 8)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,3,4,7]: List ℕ).map f,([8]: List ℕ).map f,([9]: List ℕ).map f,([5,6]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,3,4,7,8,9,5,6] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt10_0001222301 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 8)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3)) + (v (f 9))) + ((v (f 4)) + (v (f 5)) + (v (f 6))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 7))) + ((v (f 4)) + (v (f 5)) + (v (f 6))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 9)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  refine ⟨([0,1,2,8]: List ℕ).map f,([3,9]: List ℕ).map f,([4,5,6]: List ℕ).map f,([7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7,8,9] : List ℕ).Perm [0,1,2,8,3,9,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

end ChenMass.Pack.Hybrid
