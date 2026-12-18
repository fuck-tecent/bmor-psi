import Conjectures.Goldbach.BuchstabD1aMultibandL1.Good
namespace ChenMass.Pack.Hybrid
open WangS1.Split
theorem opt8_00001222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 4))) + ((v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2,3]: List ℕ).map f,([4]: List ℕ).map f,([5,6,7]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_30000002 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + ((v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([1,2,3,4,5,6]: List ℕ).map f,([]: List ℕ).map f,([7]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [1,2,3,4,5,6,7,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_30000000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([1,2,3,4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [1,2,3,4,5,6,7,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_02300000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 1))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 2))) + ((v (f 1))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 2)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,3,4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,([1]: List ℕ).map f,([2]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,3,4,5,6,7,1,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00230001 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 4)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 7))) + ((v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 3))) + ((v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 3)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,4,5,6]: List ℕ).map f,([7]: List ℕ).map f,([2]: List ℕ).map f,([3]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,4,5,6,7,2,3] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00000222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2,3,4]: List ℕ).map f,([]: List ℕ).map f,([5,6,7]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00000223 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 5)) + (v (f 6))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 7))) + ((v (f 5)) + (v (f 6))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2,3,4]: List ℕ).map f,([]: List ℕ).map f,([5,6]: List ℕ).map f,([7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00000033 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 6)) + (v (f 7))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2,3,4,5]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([6,7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00113000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 2)) + (v (f 3))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 4))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,5,6,7]: List ℕ).map f,([2,3]: List ℕ).map f,([]: List ℕ).map f,([4]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,5,6,7,2,3,4] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00011330 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3)) + (v (f 4))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 5)) + (v (f 6))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2,7]: List ℕ).map f,([3,4]: List ℕ).map f,([]: List ℕ).map f,([5,6]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,7,3,4,5,6] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00113300 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 6)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 2)) + (v (f 3))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 4)) + (v (f 5))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,6,7]: List ℕ).map f,([2,3]: List ℕ).map f,([]: List ℕ).map f,([4,5]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,6,7,2,3,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00012222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3))) + ((v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2]: List ℕ).map f,([3]: List ℕ).map f,([4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00112003 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 2)) + (v (f 3))) + ((v (f 4))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 7))) + ((v (f 4))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,5,6]: List ℕ).map f,([2,3]: List ℕ).map f,([4]: List ℕ).map f,([7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,5,6,2,3,4,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00002222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2,3]: List ℕ).map f,([]: List ℕ).map f,([4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00000003 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 7))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2,3,4,5,6]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00222201 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 7))) + ((v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,6]: List ℕ).map f,([7]: List ℕ).map f,([2,3,4,5]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,6,7,2,3,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00023002 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 3)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 4))) + ((v (f 3)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 3)) + (v (f 4)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,2,5,6]: List ℕ).map f,([]: List ℕ).map f,([3,7]: List ℕ).map f,([4]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,5,6,3,7,4] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00201222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 4))) + ((v (f 2)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 2)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1,3]: List ℕ).map f,([4]: List ℕ).map f,([2,5,6,7]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,3,4,2,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

end ChenMass.Pack.Hybrid
