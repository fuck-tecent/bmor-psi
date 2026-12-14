import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.Label
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.TileFinal

/-! Pass from labelled prime tuples to each squarefree occupation class. -/

namespace OC

private theorem normalized_bound (h : brickReady) {d : ℕ} (hd : 2 ≤ d)
    (hr : d+1 ≤ 11) (v : List ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ((targets d v N).card : ℝ) / WangSieve.H N ≤
        (678273257 / 100000000 : ℝ) * mass (slot d v) / ((v.map Nat.factorial).prod : ℝ) + ε := by
  have hf : 0 < ((v.map Nat.factorial).prod : ℝ) := by
    apply Nat.cast_pos.mpr
    refine List.prod_pos fun a ha => ?_
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.factorial_pos n
  obtain ⟨N₀,hs⟩ := Filter.eventually_atTop.1
    (shell_bound h hd hr (slot_le v) (mul_pos he hf))
  refine ⟨N₀,fun N hN hEven => ?_⟩
  have hH : 0 ≤ WangSieve.H N :=
    div_nonneg (mul_nonneg (by linarith [WangSieve.sing_half N]) (Nat.cast_nonneg N))
      (sq_nonneg _)
  have hcount : ((targets d v N).card : ℝ) * ((v.map Nat.factorial).prod : ℝ) ≤
      (shell (slot d v) N).card := by exact_mod_cast label_bound_all d v N
  apply (mul_le_mul_iff_of_pos_right hf).mp
  rw [add_mul, div_mul_cancel₀ _ hf.ne', div_mul_eq_mul_div]
  rw [show (678273257 / 100000000 : ℝ) = 6.78273257 by norm_num]
  exact (div_le_div_of_nonneg_right hcount hH).trans (hs N hN hEven)

theorem result (h : OC.brickReady) : (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let factorClass : ℕ → ℕ → Fin 5 := fun N q =>
      if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
      else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
      else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
      else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
      else 4
    let occupation : ℕ → ℕ → List ℕ := fun N m =>
      let c := m.primeFactorsList.map (factorClass N)
      [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
    let applies : ℕ → ℕ → Prop := fun N p =>
      let m := N - p
      p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
        ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)
    let normalized : (ℕ × List ℕ) → ℕ → ℝ := fun c N =>
      ((Finset.range N).filter (fun p =>
        applies N p ∧ ((N - p).primeFactorsList.length, occupation N (N - p)) = c)).card / H N
    let compositions : ℕ → ℕ → List (List ℕ) := fun total width =>
      (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
        (fun t => if t = 0 then [[]] else [])
        (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
        width) total
    let cases : List (ℕ × List ℕ) :=
      (List.range 9).flatMap (fun k => (compositions (k + 3) 5).map (k + 3, ·))
    let endpoints : Array ℕ := #[2880, 4960, 6250, 7424, 9280, 32000]
    let mass : ℕ → List ℕ → ℝ := fun rank v =>
      let d := rank - 1
      let slots := ([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i)
      let slot : Fin (d + 1) → ℕ := fun i => slots[i.val]?.getD 0
      let band : ℕ → Set ℝ := fun g =>
        Set.Ico ((endpoints[g]?.getD 0 : ℝ) / 32000) ((endpoints[g + 1]?.getD 0 : ℝ) / 32000)
      let region : Set (Fin d → ℝ) :=
        {t | (∀ i : Fin d, t i ∈ band (slot i.castSucc)) ∧
          1 - (∑ i, t i) ∈ band (slot (Fin.last d))}
      ∫ t in region, (∏ i, 1 / t i) * (1 / (1 - ∑ i, t i))
    show Prop from
      ∀ c ∈ cases, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        normalized c N ≤
          (678273257 / 100000000 : ℝ) * mass c.1 c.2 / ((c.2.map Nat.factorial).prod : ℝ) + ε
  ) := by
  intro _ _ _ _ _ _ _ _ _ cases _ _ _ c hc ε he
  unfold cases at hc
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
  have hk' := List.mem_range.mp hk
  obtain ⟨N₀,hN₀⟩ := normalized_bound h (d := k+2) (by omega) (by omega) v ε he
  refine ⟨N₀,fun N hN hev => ?_⟩
  -- Only the decision procedures of the two filters differ.
  convert hN₀ N hN hev using 4
  · ext p
    simp only [targets, Finset.mem_filter]
    rfl
  · rfl
  · rfl

end OC
