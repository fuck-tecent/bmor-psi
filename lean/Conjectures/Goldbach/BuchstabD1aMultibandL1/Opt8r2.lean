import Conjectures.Goldbach.BuchstabD1aMultibandL1.Good
namespace ChenMass.Pack.Hybrid
open WangS1.Split
theorem opt8_01220003 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 4)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 1))) + ((v (f 2)) + (v (f 3))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 7))) + ((v (f 2)) + (v (f 3))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,4,5,6]: List ℕ).map f,([1]: List ℕ).map f,([2,3]: List ℕ).map f,([7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,4,5,6,1,2,3,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_10002223 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0))) + ((v (f 4)) + (v (f 5)) + (v (f 6))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 7))) + ((v (f 4)) + (v (f 5)) + (v (f 6))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([1,2,3]: List ℕ).map f,([0]: List ℕ).map f,([4,5,6]: List ℕ).map f,([7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [1,2,3,0,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_13300000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 1)) + (v (f 2))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([3,4,5,6,7]: List ℕ).map f,([0]: List ℕ).map f,([]: List ℕ).map f,([1,2]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [3,4,5,6,7,0,1,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00331111 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 2)) + (v (f 3))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1]: List ℕ).map f,([4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,([2,3]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,4,5,6,7,2,3] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_01122003 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 1)) + (v (f 2))) + ((v (f 3)) + (v (f 4))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 7))) + ((v (f 3)) + (v (f 4))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,5,6]: List ℕ).map f,([1,2]: List ℕ).map f,([3,4]: List ℕ).map f,([7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,5,6,1,2,3,4,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_10000233 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0))) + ((v (f 5))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 6)) + (v (f 7))) + ((v (f 5))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([1,2,3,4]: List ℕ).map f,([0]: List ℕ).map f,([5]: List ℕ).map f,([6,7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [1,2,3,4,0,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_01222301 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 1)) + (v (f 7))) + ((v (f 2)) + (v (f 3)) + (v (f 4))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 5))) + ((v (f 2)) + (v (f 3)) + (v (f 4))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,6]: List ℕ).map f,([1,7]: List ℕ).map f,([2,3,4]: List ℕ).map f,([5]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,6,1,7,2,3,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_00112233 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 2)) + (v (f 3))) + ((v (f 4)) + (v (f 5))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 6)) + (v (f 7))) + ((v (f 4)) + (v (f 5))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0,1]: List ℕ).map f,([2,3]: List ℕ).map f,([4,5]: List ℕ).map f,([6,7]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_02311122 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3)) + (v (f 4)) + (v (f 5))) + ((v (f 1)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 2))) + ((v (f 1)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0]: List ℕ).map f,([3,4,5]: List ℕ).map f,([1,6,7]: List ℕ).map f,([2]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,3,4,5,1,6,7,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_33000001 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 7))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0)) + (v (f 1))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([2,3,4,5,6]: List ℕ).map f,([7]: List ℕ).map f,([]: List ℕ).map f,([0,1]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [2,3,4,5,6,7,0,1] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_10033112 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0)) + (v (f 5)) + (v (f 6))) + ((v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 3)) + (v (f 4))) + ((v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([1,2]: List ℕ).map f,([0,5,6]: List ℕ).map f,([7]: List ℕ).map f,([3,4]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [1,2,0,5,6,7,3,4] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_10122222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0)) + (v (f 2))) + ((v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([1]: List ℕ).map f,([0,2]: List ℕ).map f,([3,4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [1,0,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_01222222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 1))) + ((v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0]: List ℕ).map f,([1]: List ℕ).map f,([2,3,4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_33000000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0)) + (v (f 1))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([2,3,4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([0,1]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [2,3,4,5,6,7,0,1] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt8_01122222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 1)) + (v (f 2))) + ((v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  refine ⟨([0]: List ℕ).map f,([1,2]: List ℕ).map f,([3,4,5,6,7]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5,6,7] : List ℕ).Perm [0,1,2,3,4,5,6,7] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

end ChenMass.Pack.Hybrid
