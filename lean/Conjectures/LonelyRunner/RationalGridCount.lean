import Conjectures.LonelyRunner.RationalGridCount.Grid

open Finset GridCount

theorem Conjectures.LonelyRunner.RationalGridCount : (by
  classical
  exact ∀ (r m D L q : ℕ), 1 ≤ r → 0 < D → 0 < L → D ∣ L →
    3 ≤ q → 2 * m + 2 ≤ q →
    ∀ (C : Fin m → Fin r → ℤ) (k : Fin m → Fin r),
    (∀ i, C i (k i) ≠ 0 ∧ (C i (k i)).natAbs ∣ L) →
    let M := q * L - 1
    let g := (q - 2) * L
    let b := g ^ (r - 1) * (g - m * (2 * L - 1))
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let good : (Fin r → Fin M) → Prop := fun x =>
      (∀ j, (L : ℝ) / (M : ℝ) ≤ ρ ((D : ℝ) * ((x j).val : ℝ) / (M : ℝ))) ∧
      (∀ i, (L : ℝ) / (M : ℝ) ≤
        ρ ((∑ j, (C i j : ℝ) * ((x j).val : ℝ)) / (M : ℝ)))
    0 < b ∧ 1 / (q : ℝ) < (L : ℝ) / (M : ℝ) ∧
      b ≤ (Finset.univ.filter good).card) := by
  classical
  intro r m D L q hr _hD hL hDL hq hmq C k hk M g b ρ good
  have hqL : 3*L ≤ q*L := Nat.mul_le_mul_right L hq
  have hm : q*L = M+1 := by unfold M; omega
  have hl : 2*L ≤ M := by omega
  have hp : 0 < M := by omega
  let _ : NeZero M := ⟨hp.ne'⟩
  have hg : g = M+1 - 2*L := by
    unfold g
    rw [Nat.sub_mul,hm]
  have hpos : 0 < g := by omega
  have hdiff : 0 < g - m * (2*L-1) := by
    by_cases h : m = 0
    · simpa [h] using hpos
    have ht : m*(2*L) ≤ g := by
      rw [← Nat.mul_assoc,mul_comm m]
      exact Nat.mul_le_mul_right L (show 2*m ≤ q-2 by omega)
    rw [Nat.mul_sub,mul_one]
    omega
  refine ⟨Nat.mul_pos (pow_pos hpos _) hdiff,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (L:ℝ)]
    exact_mod_cast (show M < q*L by omega)
  let s := scaled D L M
  have hs : s.card = g := by
    rw [scaled_card hDL hm,window_card hL hl,hg]
  have hb : ((window L M)ᶜ).card = 2*L-1 := by
    rw [card_compl, Fintype.card_fin,window_card hL hl]
    omega
  have hu (i : Fin m) : IsUnit (C i (k i) : ZMod M) :=
    unit_of_lattice hm (hk i).2
  have hcard := survivors_card (L:=L) s (hs.symm ▸ hpos) hr C k hu
  rw [hs,hb] at hcard
  refine hcard.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hbox,hout⟩ := mem_sdiff.mp hx
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro j
    have hsx : x j ∈ scaled D L M := (Fintype.mem_piFinset.mp hbox) j
    have hw := (window_iff (L:=L) (M:=M) ((D:ℤ) * (x j).val)).mp (mem_filter.mp hsx).2
    simpa only [ρ,rho,Int.cast_mul,Int.cast_natCast] using hw
  · intro i
    have hw : residue M (score (C i) x) ∈ window L M := by
      by_contra hn
      exact hout (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hbox,hn⟩⟩)
    have he := (window_iff _).mp hw
    simpa only [ρ,rho,score,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using he
