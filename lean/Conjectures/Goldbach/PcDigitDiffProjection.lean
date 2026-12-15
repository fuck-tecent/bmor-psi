import Mathlib
import Conjectures.Goldbach.PcDigitDiffProjection.Stock

theorem Conjectures.Goldbach.PcDigitDiffProjection : (by
  classical
  exact let e_fn : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  ∃ κ : ℝ, 0 < κ ∧ ∀ (b dstep : ℕ), (100 ≤ b ∧ dstep = 1) ∨ (101 ≤ b ∧ Odd b ∧ dstep = 2) →
    ∀ B₀ : ℝ, 0 < B₀ → ∃ C : ℝ, ∃ h₀ : ℕ, 0 < C ∧ 20000 ≤ h₀ ∧
      ∀ (h : ℕ) (U : Finset (Fin h)) (x₀ x₀' s m : Fin h → ℕ) (F G : ℕ → ℂ),
        h₀ ≤ h → U.card ≤ h / 20000 →
        (∀ j : Fin h, j ∈ U → x₀ j < b ∧ x₀' j < b) →
        (∀ j : Fin h, j ∉ U → s j + m j ≤ b ∧
          ((dstep = 1 ∧ (m j = b - 2 ∨ m j = b - 1 ∨ m j = b)) ∨
           (dstep = 2 ∧ ((Odd b ∧ (m j = b - 2 ∨ m j = b)) ∨
             (4001 ≤ b ∧ Odd b ∧ Odd (m j) ∧ b - 2 * (b / 50) ≤ m j ∧ m j ≤ b))))) →
        let X : ℕ := b ^ h
        (∀ j ∈ Finset.range X,
          ‖((X : ℂ)⁻¹) * ∑ x ∈ Finset.range X, F x * e_fn ((j : ℝ) * (x : ℝ) / (X : ℝ))‖ ≤
            (X : ℝ) ^ (-(243 / 1000 : ℝ))) →
        (((X : ℝ)⁻¹) * ∑ x ∈ Finset.range X, ‖F x‖ ^ 2 ≤ B₀ * (X : ℝ) ^ ((1 / 50000 : ℝ))) →
        (∀ x ∈ Finset.range X, ‖G x‖ ≤ B₀ * (X : ℝ) ^ ((1 / 50000 : ℝ))) →
        let box₁ := Fintype.piFinset (fun j : Fin h => if j ∈ U then {x₀ j} else Finset.Ico (s j) (s j + m j))
        let box₂ := Fintype.piFinset (fun j : Fin h => if j ∈ U then {x₀' j} else Finset.Ico (s j) (s j + m j))
        let val : (Fin h → ℕ) → ℕ := fun d => ∑ j : Fin h, d j * b ^ (j : ℕ)
        let key : (Fin h → ℕ) × (Fin h → ℕ) → (Fin h → ℤ × ℕ × ℕ) := fun dd j =>
          if j ∈ U then (0, 0, 0) else ((dd.1 j : ℤ) - (dd.2 j : ℤ), Nat.mod (dd.1 j) dstep, Nat.mod (dd.2 j) dstep)
        let Ω := box₁ ×ˢ box₂
        (((Ω.card : ℝ)⁻¹) * ∑ z ∈ Ω.image key,
          let fiber := Ω.filter (fun dd => key dd = z)
          ((fiber.card : ℝ)⁻¹) * ‖∑ dd ∈ fiber, F (val dd.1) * starRingEnd ℂ (G (val dd.2))‖ ^ 2) ≤
          C * Real.exp (-κ * (h : ℝ))) := by
  classical
  intro e_fn
  refine ⟨1/20000, by norm_num, ?_⟩
  intro b d hd B hB
  refine ⟨(1+B)^3,20000,by positivity,le_rfl,?_⟩
  intro h U x₀ x₁ s m F G _ hu hpin hfree X hm h₂ hg R S v K Ω
  let p : DigitCover.Board h := fun j => ⟨decide (j ∈ U),x₀ j,x₁ j,s j,m j⟩
  have hb : 100 ≤ b := hd.elim And.left (fun h => Nat.le_trans (by decide) h.1)
  have hd' : d = 1 ∨ d = 2 := hd.elim (fun t => .inl t.2) (fun t => .inr t.2.2)
  have hf : ∀ j, (p j).pin = true ↔ j ∈ U := by simp [p]
  have hcop : b.Coprime d := by
    rcases hd with ⟨_,rfl⟩|⟨_,ho,rfl⟩
    · exact Nat.coprime_one_right _
    exact Nat.coprime_two_right.mpr ho
  have hres := DigitCover.sufficient (p:=p) (F:=F) (G:=G) hb hd'
    hcop hB U hf hpin hfree hu hm h₂ hg
    (DigitCover.Quartic.finish_all (p:=p) (F:=F) (G:=G)
      hd hB U hf hpin hfree hu hm h₂ hg)
  have he : DigitCover.box p = Ω := by
    simp [DigitCover.box,p,Ω,R,S,DigitCover.Site.left,DigitCover.Site.right]
  have hk : DigitCover.key p d = K := by
    funext r j
    simp [DigitCover.key,p,DigitCover.Site.lab,K]
  unfold DigitCover.output DigitCover.term DigitCover.fiber at hres
  rw [he,hk] at hres
  exact hres
