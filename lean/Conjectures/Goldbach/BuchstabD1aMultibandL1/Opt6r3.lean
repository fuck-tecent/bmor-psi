import Conjectures.Goldbach.BuchstabD1aMultibandL1.Good
namespace ChenMass.Pack.Hybrid
open WangS1.Split
theorem opt6_330011 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 2)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 4)) + (v (f 5))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0)) + (v (f 1))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([2,3]: List ℕ).map f,([4,5]: List ℕ).map f,([]: List ℕ).map f,([0,1]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [2,3,4,5,0,1] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_111233 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : (0 ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0)) + (v (f 1)) + (v (f 2))) + ((v (f 3))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 4)) + (v (f 5))) + ((v (f 3))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([]: List ℕ).map f,([0,1,2]: List ℕ).map f,([3]: List ℕ).map f,([4,5]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,1,2,3,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_331111 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : (0 ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0)) + (v (f 1))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([]: List ℕ).map f,([2,3,4,5]: List ℕ).map f,([]: List ℕ).map f,([0,1]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [2,3,4,5,0,1] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_222300 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 4)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 3))) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([4,5]: List ℕ).map f,([]: List ℕ).map f,([0,1,2]: List ℕ).map f,([3]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [4,5,0,1,2,3] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_222301 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 5))) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 3))) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([4]: List ℕ).map f,([5]: List ℕ).map f,([0,1,2]: List ℕ).map f,([3]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [4,5,0,1,2,3] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

end ChenMass.Pack.Hybrid
