import Conjectures.Goldbach.PcSingleStepSpectralGap.Gap

/- Yanqi Chen, Prescribed Carry Goldbach, Lemma 14, as linked in the task.
   We reverse one copy of each diagonal chain, compare overlapping rows
   in blocks, and bound both endpoints using the total edge weight.
   The short-chain mass estimate uses the dependence of C on ζ. -/

open CarryGap


theorem Conjectures.Goldbach.PcSingleStepSpectralGap : (by
  classical
  exact (∀ (b dstep K : ℕ), (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
    (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
    (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50) →
    ∃ c_b : ℝ, 0 < c_b ∧ ∀ (ℓ r₀ : ℕ) (p : ℝ),
      ((dstep = 1 ∧ K = 1 → ℓ ≤ 1) ∧
       (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ = 0) ∧
       (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ + K ≤ b / 50)) →
      r₀ ≤ K → 0 < p → p ≤ 3 / 4 →
      let m_r : ℕ → ℕ := fun r => b - dstep * (ℓ + r)
      let m₀ : ℕ := m_r 0
      let prob : ℕ → ℝ := fun r => if r = r₀ then 1 - p else p / (K : ℝ)
      let Ω := Finset.range m₀ ×ˢ Finset.range m₀
      let μ : ℕ × ℕ → ℝ := fun z => ∑ r ∈ Finset.range (K + 1),
        if z.1 < m_r r ∧ z.2 < m_r r then prob r / ((m_r r : ℝ) ^ 2) else 0
      let K_op : (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) := fun G z =>
        if μ z = 0 then 0 else (μ z)⁻¹ * ∑ r ∈ Finset.range (K + 1),
          if z.1 < m_r r ∧ z.2 < m_r r then (prob r / ((m_r r : ℝ) ^ 2)) * G (m_r r - 1 - z.1, m_r r - 1 - z.2) else 0
      ∀ G : ℕ × ℕ → ℝ,
        (∀ z ∈ Ω, ∑ w ∈ Ω.filter (fun w => (w.1 : ℤ) - (w.2 : ℤ) = (z.1 : ℤ) - (z.2 : ℤ) ∧
          Nat.mod w.1 dstep = Nat.mod z.1 dstep), μ w * G w = 0) →
        ∑ z ∈ Ω, μ z * (K_op G z) ^ 2 ≤ Real.exp (-2 * c_b * p) * ∑ z ∈ Ω, μ z * (G z) ^ 2) ∧
  (∀ ζ : ℝ, 0 < ζ → ζ < 1 / 4 → ∃ C c_ζ : ℝ, 0 < C ∧ 0 < c_ζ ∧
    ∀ (b K ℓ r₀ : ℕ) (p : ℝ), 4001 ≤ b → Odd b → b / 100 ≤ K → K ≤ b / 50 →
      ℓ + K ≤ b / 50 → r₀ ≤ K → 0 < p → p ≤ 3 / 4 →
      let m_r : ℕ → ℕ := fun r => b - 2 * (ℓ + r)
      let m₀ : ℕ := m_r 0
      let prob : ℕ → ℝ := fun r => if r = r₀ then 1 - p else p / (K : ℝ)
      let Ω := Finset.range m₀ ×ˢ Finset.range m₀
      let μ : ℕ × ℕ → ℝ := fun z => ∑ r ∈ Finset.range (K + 1),
        if z.1 < m_r r ∧ z.2 < m_r r then prob r / ((m_r r : ℝ) ^ 2) else 0
      let chain : ℕ × ℕ → Finset (ℕ × ℕ) := fun z =>
        Ω.filter (fun w => (w.1 : ℤ) - (w.2 : ℤ) = (z.1 : ℤ) - (z.2 : ℤ) ∧ Nat.mod w.1 2 = Nat.mod z.1 2)
      let shortChain : ℕ × ℕ → Prop := fun z => ((chain z).card : ℝ) - 1 < ζ * (K : ℝ)
      let K_op : (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) := fun G z =>
        if μ z = 0 then 0 else (μ z)⁻¹ * ∑ r ∈ Finset.range (K + 1),
          if z.1 < m_r r ∧ z.2 < m_r r then (prob r / ((m_r r : ℝ) ^ 2)) * G (m_r r - 1 - z.1, m_r r - 1 - z.2) else 0
      (∑ z ∈ Ω.filter shortChain, μ z ≤ C * ζ ^ 2) ∧
      (∀ G : ℕ × ℕ → ℝ,
        (∀ z ∈ Ω, ∑ w ∈ chain z, μ w * G w = 0) →
        (∀ z ∈ Ω, shortChain z → G z = 0) →
        ∑ z ∈ Ω, μ z * (K_op G z) ^ 2 ≤ Real.exp (-2 * c_ζ * p) * ∑ z ∈ Ω, μ z * (G z) ^ 2))) := by
  classical
  constructor
  · intro b d K h
    refine ⟨rate b, rate_pos b, ?_⟩
    intro l r₀ p hl hr hp hq m m₀ prob Ω μ op G hz
    have hb : 100 ≤ b := by omega
    have hd : d = 1 ∨ d = 2 := by omega
    have hk : 1 ≤ K := by omega
    have hs : 2 * (d * (l + K)) ≤ b := by
      rcases h with ⟨_,hd',hk'⟩|h|⟨h₁,_,hd',hk',_⟩
      · have := hl.1 ⟨hd',hk'⟩
        rw [hd']
        omega
      · have := hl.2.1 h
        rw [h.2.2.1]
        omega
      · have := hl.2.2 ⟨h₁,hd',hk'⟩
        rw [hd']
        omega
    let s : Params := ⟨b,d,K,l,r₀,p,hb,hd,hk,hr,hp,hq,hs⟩
    exact s.fixed G hz
  · intro ζ hζ _
    obtain ⟨T,hT⟩ := exists_nat_gt (1/ζ)
    have ht : 1 ≤ T := by
      have : (0:ℝ) < T := lt_trans (by positivity) hT
      exact_mod_cast this
    have ht' : 1 ≤ (T:ℝ)*ζ := ((div_lt_iff₀ hζ).mp hT).le
    refine ⟨1/ζ^2,rate (600*T),by positivity,rate_pos _,?_⟩
    intro b K l r₀ p hb _ hk _ hl hr hp hq m m₀ prob Ω μ chain shortChain op
    let s : Params := ⟨b,2,K,l,r₀,p,by omega,Or.inr rfl,by omega,hr,hp,hq,by omega⟩
    constructor
    · exact s.short_mass hζ
    · intro G hz hs
      exact s.uniform ht ht' hk G hz hs
