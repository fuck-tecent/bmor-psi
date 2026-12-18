import Conjectures.Goldbach.BuchstabD1aMultibandL1.Good
namespace ChenMass.Pack.Hybrid
open WangS1.Split
theorem opt6_030000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 1))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([0,2,3,4,5]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([1]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,2,3,4,5,1] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_000003 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 5))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([0,1,2,3,4]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([5]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,1,2,3,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_220000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 0)) + (v (f 1))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 0)) + (v (f 1))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([2,3,4,5]: List ℕ).map f,([]: List ℕ).map f,([0,1]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [2,3,4,5,0,1] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_120003 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0))) + ((v (f 1))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 5))) + ((v (f 1))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([2,3,4]: List ℕ).map f,([0]: List ℕ).map f,([1]: List ℕ).map f,([5]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [2,3,4,0,1,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_300110 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3)) + (v (f 4))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 3)) + (v (f 4)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([1,2,5]: List ℕ).map f,([3,4]: List ℕ).map f,([]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [1,2,5,3,4,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_300111 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 3)) + (v (f 4)) + (v (f 5))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([1,2]: List ℕ).map f,([3,4,5]: List ℕ).map f,([]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [1,2,3,4,5,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_000023 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 4))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 5))) + ((v (f 4))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([0,1,2,3]: List ℕ).map f,([]: List ℕ).map f,([4]: List ℕ).map f,([5]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,1,2,3,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_000222 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 3)) + (v (f 4)) + (v (f 5))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 3)) + (v (f 4)) + (v (f 5))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([0,1,2]: List ℕ).map f,([]: List ℕ).map f,([3,4,5]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,1,2,3,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_030001 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 5))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 1))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 1)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([0,2,3,4]: List ℕ).map f,([5]: List ℕ).map f,([]: List ℕ).map f,([1]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,2,3,4,5,1] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_300001 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 5))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([1,2,3,4]: List ℕ).map f,([5]: List ℕ).map f,([]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [1,2,3,4,5,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_003002 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 5))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 2))) + ((v (f 5))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([0,1,3,4]: List ℕ).map f,([]: List ℕ).map f,([5]: List ℕ).map f,([2]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,1,3,4,5,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_122000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 3)) + (v (f 4)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 0))) + ((v (f 1)) + (v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 1)) + (v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([3,4,5]: List ℕ).map f,([0]: List ℕ).map f,([1,2]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [3,4,5,0,1,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_003011 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 4)) + (v (f 5))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 2))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 2)) + (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([0,1,3]: List ℕ).map f,([4,5]: List ℕ).map f,([]: List ℕ).map f,([2]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,1,3,4,5,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_300002 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 5))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + ((v (f 5))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([1,2,3,4]: List ℕ).map f,([]: List ℕ).map f,([5]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [1,2,3,4,5,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_222000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 3)) + (v (f 4)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*(0) + ((v (f 0)) + (v (f 1)) + (v (f 2))) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 1)) + (v (f 2)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([3,4,5]: List ℕ).map f,([]: List ℕ).map f,([0,1,2]: List ℕ).map f,([]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [3,4,5,0,1,2] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_300011 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*((v (f 4)) + (v (f 5))) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) + (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([1,2,3]: List ℕ).map f,([4,5]: List ℕ).map f,([]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [1,2,3,4,5,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_300000 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 0))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 0)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([1,2,3,4,5]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([0]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [1,2,3,4,5,0] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

theorem opt6_000033 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (h : ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) ≤ ν - 135*(1/1000000) - m ∧ 2*(0) + (0) ≤ 2*(max 0 (0.49997-ν)) ∧ 2*((v (f 4)) + (v (f 5))) + (0) ≤ 2*(1248617*(1/1000000) - 2*H) ∧ (v (f 4)) + (v (f 5)) ≤ H + 135*(1/1000000) - ν)) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  refine ⟨([0,1,2,3]: List ℕ).map f,([]: List ℕ).map f,([]: List ℕ).map f,([4,5]: List ℕ).map f,?_,?_⟩
  · exact (show ([0,1,2,3,4,5] : List ℕ).Perm [0,1,2,3,4,5] by decide).map f
  rcases h with ⟨ha,hb,hc,hd⟩
  simp only [List.map_cons,List.map_nil,mass_cons,mass_nil]
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

end ChenMass.Pack.Hybrid
