import Conjectures.Vizing.CorrelatedSamplingOnLimitedSets.Residual
import Conjectures.Vizing.CorrelatedSamplingOnLimitedSets.Average

set_option maxHeartbeats 750000 in

theorem Conjectures.Vizing.CorrelatedSamplingOnLimitedSets : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    let n := (k : ℝ) * (l : ℝ)
    let M := (D.card : ℝ)
    let d := M / n
    let p := (u : ℝ) / (k : ℝ)
    let q := (v : ℝ) / (l : ℝ)
    let t := 3 * d - 2
    let A := fun h : W => Finset.univ.filter (fun g : V => (g,h) ∈ D)
    let T := fun g : V => Finset.univ.filter (fun h : W => (g,h) ∈ D)
    let x := fun h : W => ((A h).card : ℝ)
    let y := fun g : V => ((T g).card : ℝ)
    let U := fun h : W => Finset.univ \ (A h).biUnion NG
    let E := fun h : W => (∑ j ∈ NH h, x j) - (k : ℝ)
    let J := fun h : W => E h + x h - (k : ℝ) + (u : ℝ)
    let Est := fun g : V => (∑ i ∈ NG g, y i) - (l : ℝ)
    let Sst := fun g : V => 2 * Est g + y g - (l : ℝ) + (v : ℝ)
    ∀ (S : Finset V) (θ : ℝ), (∀ g : V, (S ∩ NG g).card ≤ 2) →
    1/2 ≤ θ → θ ≤ 1 →
    θ * (q - θ) * (S.card : ℝ) * (l : ℝ) +
      θ * (2 - θ) * (∑ g ∈ S, Est g) +
      (θ + min (θ ^ 2) (2 * (1 - θ) ^ 2)) * (∑ g ∈ S, y g) ≤
        (t+q) * n) := by
  classical
  intro V W _ _ _ _ G H D dom NG NH cg ch pg ph k l u v hk hl hu hv n M d _p q t A T _x y
    _U _E _J Est _Sst S θ hK hθ h1
  have hkn : (k : ℝ) ≠ 0 := by
    obtain ⟨R, hR, hcov⟩ := hk.1
    obtain ⟨i, hi, _⟩ := hcov (Classical.arbitrary V) (Finset.mem_univ _)
    rw [← hR]
    exact_mod_cast Finset.card_ne_zero.mpr ⟨i, hi⟩
  have hln : (l : ℝ) ≠ 0 := by
    obtain ⟨R, hR, hcov⟩ := hl.1
    obtain ⟨i, hi, _⟩ := hcov (Classical.arbitrary W) (Finset.mem_univ _)
    rw [← hR]
    exact_mod_cast Finset.card_ne_zero.mpr ⟨i, hi⟩
  have hn : ∀ i, i ∈ NG i :=
    fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have hs : ∀ i j, i ∈ NG j ↔ j ∈ NG i := by
    intro i j
    simp only [NG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr eq_comm (G.adj_comm _ _)
  have avg := LimitedRows.average NG hn hs y (fun i => Nat.cast_nonneg _) S hK hθ h1
    ((v : ℝ) - 2*l) (3 * (D.card : ℝ) + (k : ℝ) * ((v : ℝ) - 2*l))
    (LimitedRows.deterministic V W G H D dom k l u v hk hl hu hv)
  have hE : (∑ g ∈ S, Est g) = (∑ g ∈ S, ∑ i ∈ NG g, y i) - (S.card : ℝ) * l := by
    simp only [Est, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hq : q * (l : ℝ) = (v : ℝ) := div_mul_cancel₀ _ hln
  have rhs : (t + q) * n = 3 * (D.card : ℝ) + (k : ℝ) * ((v : ℝ) - 2*l) := by
    have hd : d * n = M := div_mul_cancel₀ _ (mul_ne_zero hkn hln)
    calc
      _ = 3 * (d * n) + (k : ℝ) * (q * (l : ℝ) - 2*l) := by
        dsimp only [t, n]
        ring
      _ = _ := by rw [hd, hq]
  rw [rhs, hE, ← hq]
  rw [← hq] at avg
  linarith only [avg]
