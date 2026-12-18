import Conjectures.Goldbach.BuchstabD1aMultibandL1.Good
namespace ChenMass.Pack.Hybrid
open WangS1.Split
theorem opt4_1133 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : (0 ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0)) + (v (f 1))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 2)) + (v (f 3))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3].map f) m H ν := by
  refine ⟨([]: List ℕ).map f,([0,1]: List ℕ).map f,([]: List ℕ).map f,([2,3]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3] : List ℕ).Perm [0,1,2,3] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt4_2220 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3].map f) m H ν := by
  refine ⟨([3]: List ℕ).map f,([]: List ℕ).map f,([0,1,2]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3] : List ℕ).Perm [3,0,1,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt4_1312 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : (0 ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0)) + (v (f 2))) + ((v (f 3))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 1))) + ((v (f 3))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3].map f) m H ν := by
  refine ⟨([]: List ℕ).map f,([0,2]: List ℕ).map f,([3]: List ℕ).map f,([1]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3] : List ℕ).Perm [0,2,3,1] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt4_2221 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : (0 ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3))) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3].map f) m H ν := by
  refine ⟨([]: List ℕ).map f,([3]: List ℕ).map f,([0,1,2]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3] : List ℕ).Perm [3,0,1,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt4_0223 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 1)) + (v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 3))) + ((v (f 1)) + (v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3].map f) m H ν := by
  refine ⟨([0]: List ℕ).map f,([]: List ℕ).map f,([1,2]: List ℕ).map f,([3]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3] : List ℕ).Perm [0,1,2,3] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt4_1223 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : (0 ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0))) + ((v (f 1)) + (v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 3))) + ((v (f 1)) + (v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3].map f) m H ν := by
  refine ⟨([]: List ℕ).map f,([0]: List ℕ).map f,([1,2]: List ℕ).map f,([3]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3] : List ℕ).Perm [0,1,2,3] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

end ChenMass.Pack.Hybrid
