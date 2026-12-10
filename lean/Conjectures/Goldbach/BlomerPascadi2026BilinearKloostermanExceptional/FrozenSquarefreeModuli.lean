import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeProjectivePackets
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.EvenSquarefreeMoment

section

open scoped BigOperators

namespace BlomerPascadiResearch

private theorem energy_on_injection {α β : Type*} [Fintype α] [Fintype β] (g : α → β)
    (hg : Function.Injective g) (v : β → ℂ) :
    (∑ i, ‖v (g i)‖ ^ 2) ≤ ∑ x, ‖v x‖ ^ 2 := by
  classical
  calc
    _ = ∑ x ∈ Finset.univ.image g, ‖v x‖ ^ 2 := (Finset.sum_image hg.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Spectral bound with exact factor c for Fourier synthesis along the unit inverse graph. -/
theorem frozen_operator_sq {c : ℕ} [NeZero c] (s t : Finset ℕ) (a b : ℕ → ℂ)
    (hs : Set.InjOn (fun m : ℕ => (m : ZMod c)) (s : Set ℕ))
    (ht : Set.InjOn (fun n : ℕ => (n : ZMod c)) (t : Set ℕ)) :
    ‖∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel c m n‖ ^ 2 ≤
      (c ^ 2 : ℝ) * (∑ m ∈ s, ‖a m‖ ^ 2) * ∑ n ∈ t, ‖b n‖ ^ 2 := by
  classical
  let A := packet s (fun m : ℕ => (m : ZMod c)) a
  let B := packet t (fun n : ℕ => (n : ZMod c)) b
  let l (u : (ZMod c)ˣ) := ‖A (u : ZMod c)‖
  let r (u : (ZMod c)ˣ) := ‖B ((u⁻¹ : (ZMod c)ˣ) : ZMod c)‖
  have hl : (∑ u, l u ^ 2) ≤ (c : ℝ) * ∑ m ∈ s, ‖a m‖ ^ 2 :=
    (energy_on_injection (fun u : (ZMod c)ˣ => (u : ZMod c)) Units.val_injective A).trans_eq
      (packet_parseval s _ a hs)
  have hr : (∑ u, r u ^ 2) ≤ (c : ℝ) * ∑ n ∈ t, ‖b n‖ ^ 2 :=
    (energy_on_injection (fun u : (ZMod c)ˣ => ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
      (Units.val_injective.comp inv_injective) B).trans_eq (packet_parseval t _ b ht)
  have hsum : ‖∑ u : (ZMod c)ˣ, A u * B ((u⁻¹ : (ZMod c)ˣ) : ZMod c)‖ ≤ ∑ u, l u * r u := by
    simpa only [l, r, norm_mul] using norm_sum_le Finset.univ
      (fun u : (ZMod c)ˣ => A u * B ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
  rw [frozen_as_reciprocal_packets]
  calc
    _ ≤ (∑ u, l u * r u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ (∑ u, l u ^ 2) * ∑ u, r u ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ l r
    _ ≤ ((c : ℝ) * ∑ m ∈ s, ‖a m‖ ^ 2) * ((c : ℝ) * ∑ n ∈ t, ‖b n‖ ^ 2) :=
      mul_le_mul hl hr (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem unitInterval_injective {c L : ℕ} (hc : 1 ≤ c) (hL : L ≤ ⌊Real.sqrt (c : ℝ)⌋₊) :
    Set.InjOn (fun m : ℕ => (m : ZMod c)) (unitInterval c L : Set ℕ) := by
  intro m hm n hn he
  have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  by_cases hc1 : c = 1
  · subst c
    norm_num at hL
    omega
  · have hc1' : (1 : ℝ) < c := by exact_mod_cast (by omega : 1 < c)
    have hLc : L < c := by
      exact_mod_cast ((Nat.cast_le.mpr hL).trans (Nat.floor_le (Real.sqrt_nonneg _))).trans_lt
        (Real.sqrt_lt_self_iff.mpr hc1')
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
      (hm'.2.trans_lt hLc) (hn'.2.trans_lt hLc)

private theorem box_energy_le (c L : ℕ) (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) :
    (∑ m ∈ unitInterval c L, ‖a m‖ ^ 2) ≤ L := by
  calc
    _ ≤ ∑ _m ∈ unitInterval c L, (1 : ℝ) := Finset.sum_le_sum fun m _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (ha m) 2).trans_eq (one_pow _)
    _ ≤ _ := by simpa using (show ((unitInterval c L).card : ℝ) ≤ L by exact_mod_cast card_unitInterval_le c L)

/-- The endpoint ε=1/32, with constant one and all moduli. -/
theorem frozen_three_halves (c M N : ℕ) (a b : ℕ → ℂ) (hc : 1 ≤ c)
    (hM : M ≤ ⌊Real.sqrt (c : ℝ)⌋₊) (hN : N ≤ ⌊Real.sqrt (c : ℝ)⌋₊)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ unitInterval c M, ∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n‖ ≤
      (c : ℝ) ^ (3 / 2 : ℝ) := by
  have : NeZero c := ⟨by omega⟩
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast hc
  have h := frozen_operator_sq (unitInterval c M) (unitInterval c N) a b
    (unitInterval_injective hc hM) (unitInterval_injective hc hN)
  have harea : (M : ℝ) * N ≤ c := by
    have hcM := (Nat.cast_le.mpr hM).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hcN := (Nat.cast_le.mpr hN).trans (Nat.floor_le (Real.sqrt_nonneg _))
    exact (mul_le_mul hcM hcN (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hc0.le)
  have hr : (∑ m ∈ unitInterval c M, ‖a m‖ ^ 2) * (∑ n ∈ unitInterval c N, ‖b n‖ ^ 2) ≤ c :=
    (mul_le_mul (box_energy_le c M a ha) (box_energy_le c N b hb)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)).trans harea
  rw [mul_assoc] at h
  have hsq := h.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg (c : ℝ)))
  apply (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hc0.le _)).mp
  convert hsq using 1
  rw [← Real.rpow_mul_natCast hc0.le]
  norm_num
  ring

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

noncomputable def restrictWeights (M : ℕ) (a : ℕ → ℂ) (i : ℕ) : ℂ := if i ≤ M then a i else 0

private theorem restricted_weight_le (M : ℕ) {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (i : ℕ) :
    ‖restrictWeights M a i‖ ≤ 1 := by
  by_cases hi : i ≤ M <;> simp [restrictWeights, hi, ha]

private theorem interval_as_filter {c M L : ℕ} (hM : M ≤ L) :
    unitInterval c M = (unitInterval c L).filter (fun i => i ≤ M) := by
  ext i
  simp only [unitInterval, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hi, hiM⟩, hp⟩
    exact ⟨⟨⟨hi, hiM.trans hM⟩, hp⟩, hiM⟩
  · rintro ⟨⟨⟨hi, _⟩, hp⟩, hiM⟩
    exact ⟨⟨hi, hiM⟩, hp⟩

theorem pad_frozen_box {c M N L : ℕ} (hM : M ≤ L) (hN : N ≤ L) (a b : ℕ → ℂ) :
    (∑ m ∈ unitInterval c M, ∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n) =
      ∑ m ∈ unitInterval c L, ∑ n ∈ unitInterval c L,
        restrictWeights M a m * restrictWeights N b n * frozenKernel c m n := by
  calc
    _ = ∑ m ∈ (unitInterval c L).filter (fun i => i ≤ M),
        ∑ n ∈ (unitInterval c L).filter (fun i => i ≤ N), a m * b n * frozenKernel c m n := by
      rw [← interval_as_filter hM, ← interval_as_filter hN]
    _ = _ := by
      simp_rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m ≤ M
      · simp only [ite_eq_left hm, restrictWeights]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hn : n ≤ N <;> simp [hn]
      · simp [restrictWeights, hm]

/-- The frozen theorem reduces to one square box per modulus and 0 < ε < 1/32. -/
theorem frozen_of_critical_square
    (hcore : ∀ ε : ℝ, 0 < ε → ε < 1 / 32 → ∃ C : ℝ, 0 < C ∧
      ∀ (c : ℕ) (a b : ℕ → ℂ), 1 ≤ c → (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      let L := ⌊Real.sqrt (c : ℝ)⌋₊
      ‖∑ m ∈ unitInterval c L, ∑ n ∈ unitInterval c L, a m * b n * frozenKernel c m n‖ ≤
        C * (c : ℝ) ^ ((47 : ℝ) / 32 + ε)) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (c M N : ℕ) (α β : ℕ → ℂ), 1 ≤ c → 1 ≤ M → M ≤ ⌊Real.sqrt (c : ℝ)⌋₊ → 1 ≤ N → N ≤ ⌊Real.sqrt (c : ℝ)⌋₊ → (∀ m : ℕ, ‖α m‖ ≤ 1) → (∀ n : ℕ, ‖β n‖ ≤ 1) → let S_kl : ℕ → ℕ → ℂ := fun m n => ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℂ) * (x : ℂ) + (n : ℂ) * ((ZMod.val ((x : ZMod c)⁻¹) : ℕ) : ℂ)) / (c : ℂ))); ‖∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m c), ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n c), α m * β n * S_kl m n‖ ≤ C * (c : ℝ) ^ ((47 : ℝ) / 32 + ε)) := by
  intro ε hε
  by_cases hsmall : ε < 1 / 32
  · obtain ⟨C, hC, hc⟩ := hcore ε hε hsmall
    refine ⟨C, hC, ?_⟩
    intro c M N a b hc0 _ hM _ hN ha hb
    change ‖∑ m ∈ unitInterval c M, ∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n‖ ≤ _
    rw [pad_frozen_box hM hN a b]
    exact hc c _ _ hc0 (restricted_weight_le M ha) (restricted_weight_le N hb)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro c M N a b hc0 _ hM _ hN ha hb
    change ‖∑ m ∈ unitInterval c M, ∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n‖ ≤ 1 * _
    rw [one_mul]
    exact (frozen_three_halves c M N a b hc0 hM hN ha hb).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc0) (by linarith))

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

theorem squarefree_window {p : ℕ} (hp : 2 ≤ p) :
    let L := p.sqrt
    let H := L / 8 + 1
    0 < H ∧ 2 * H ^ 2 ≤ p ∧ 6 * L * (H - 1) ≤ p ∧ L ≤ 8 * H := by
  let L := p.sqrt
  let H := L / 8 + 1
  have hpos : 1 ≤ L := Nat.le_sqrt'.mpr (by simpa only [one_pow] using (show 1 ≤ p by omega))
  have hsq : L ^ 2 ≤ p := Nat.sqrt_le' p
  refine ⟨Nat.succ_pos _, ?_, ?_, ?_⟩
  · change 2 * H ^ 2 ≤ p
    by_cases hL : L = 1
    · have h1 : H = 1 := by dsimp only [H]; rw [hL]
      simpa only [h1, one_pow, mul_one] using hp
    · have hx : 2 * H ≤ L := by dsimp only [H]; omega
      have hu := Nat.pow_le_pow_left hx 2
      nlinarith
  · change 6 * L * (L / 8 + 1 - 1) ≤ p
    calc
      _ = L * (6 * (L / 8)) := by simp; ring
      _ ≤ L * L := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.sqrt_le p
  · change L ≤ 8 * (L / 8 + 1); omega

theorem squarefree_shift_moment {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c H : ℕ), Squarefree c → 0 < H → 2 * H ^ 2 ≤ c →
      ‖productShiftMoment c H‖ ≤ C * (c : ℝ) ^ (15 / 8 + η) := by
  obtain ⟨C,hC,hest⟩ := all_squarefree_mixed_moment hη
  refine ⟨C,hC,?_⟩
  intro c H hc hH hs
  let w := normalizedBoxWeight H
  let a (t : ShiftTriple) := w t.1 * w t.2.1 * w t.2.2
  have ha (t : ShiftTriple) (_ : t ∈ tripleBox H) : ‖a t‖ ≤ 1 := by
    simp only [a, norm_mul]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 := by gcongr <;> exact box_weight_le_one hH _
      _ = _ := by norm_num
  have he : productShiftMoment c H = mixedProductMoment c H a w := by
    simp only [productShiftMoment, mixedProductMoment, shiftBox, Finset.sum_product, a, w, wordTriple]
  rw [he]
  exact hest c H hc hH hs a w ha (fun r _ => box_weight_le_one hH r)

/-- Uniform exponent 47/32 for all squarefree moduli, with the weights, unit
restrictions, kernel, interval starts and interval bounds in the frozen statement. -/
theorem frozen_squarefree_moduli {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p M N : ℕ) (a b : ℕ → ℂ), Squarefree p →
      M ≤ ⌊Real.sqrt (p : ℝ)⌋₊ → N ≤ ⌊Real.sqrt (p : ℝ)⌋₊ →
      (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ unitInterval p M, ∑ n ∈ unitInterval p N, a m * b n * frozenKernel p m n‖ ≤
        D * (p : ℝ) ^ ((47 : ℝ) / 32 + ε) := by
  obtain ⟨C, hC, hmom⟩ := squarefree_shift_moment (show 0 < 4 * ε by positivity)
  let D := max 2 ((32 : ℝ) ^ 4 * C)
  have hD : 2 ≤ D := le_max_left _ _
  have hD4 : (32 : ℝ) ^ 4 * C ≤ D ^ 4 := (le_max_right _ _).trans
    (le_self_pow₀ (by linarith : 1 ≤ D) (by decide : (4 : ℕ) ≠ 0))
  refine ⟨D, by linarith, ?_⟩
  intro p M N a b hp hM hN ha hb
  have hpN := Nat.pos_of_ne_zero hp.ne_zero
  by_cases he : p = 1
  · subst p
    have h := frozen_three_halves 1 M N a b (by decide) hM hN ha hb
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h ⊢
    exact h.trans (by linarith)
  have : NeZero p := ⟨hp.ne_zero⟩
  let L := p.sqrt
  let H := L / 8 + 1
  let s := unitInterval p M
  let t := unitInterval p N
  let S := ∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel p m n
  let R : ℝ := (p : ℝ) ^ ((47 : ℝ) / 32 + ε)
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpN
  obtain ⟨hH, hsq, hphase, hLH⟩ := squarefree_window (p := p) (by omega)
  change 0 < H at hH
  change 2 * H ^ 2 ≤ p at hsq
  change 6 * L * (H - 1) ≤ p at hphase
  change L ≤ 8 * H at hLH
  have hML : M ≤ L := by simpa [L] using hM
  have hNL : N ≤ L := by simpa [L] using hN
  have hfreq (K : ℕ) (hKL : K ≤ L) {m : ℕ} (hm : m ∈ unitInterval p K) : m ≤ L :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hKL
  have hunit (K : ℕ) {m : ℕ} (hm : m ∈ unitInterval p K) : IsUnit (m : ZMod p) := by
    rw [← ZMod.coe_unitOfCoprime m (Finset.mem_filter.mp hm).2]
    exact Units.isUnit _
  have hLp : L < p := by
    apply Nat.sqrt_lt'.mpr
    nlinarith [Nat.mul_le_mul_left p (show 2 ≤ p by omega)]
  have hinj (K : ℕ) (hKL : K ≤ L) : Set.InjOn (fun m : ℕ => (m : ZMod p)) (unitInterval p K : Set ℕ) := by
    intro m hm n hn heq
    exact ((ZMod.natCast_eq_natCast_iff ..).mp heq).eq_of_lt_of_lt
      ((hfreq _ hKL hm).trans_lt hLp) ((hfreq _ hKL hn).trans_lt hLp)
  have h4 := squarefree_packet_fourth hp hH hphase s t (fun _ hm => hfreq _ hML hm)
    (fun _ hn => hfreq _ hNL hn) (fun _ hm => hunit _ hm) (fun _ hn => hunit _ hn)
    (hinj M hML) (hinj N hNL) a b (fun m _ => ha m) (fun n _ => hb n)
  have hmoment := hmom p H hp hH hsq
  have hs : (s.card : ℝ) ≤ 8 * (H : ℝ) := by exact_mod_cast (card_unitInterval_le p M).trans (hML.trans hLH)
  have ht : (t.card : ℝ) ≤ 8 * (H : ℝ) := by exact_mod_cast (card_unitInterval_le p N).trans (hNL.trans hLH)
  have hexp : (p : ℝ) ^ 4 * (p : ℝ) ^ (15 / 8 + 4 * ε) = R ^ 4 := by
    dsimp only [R]
    rw [← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_add hp0, ← Real.rpow_mul_natCast hp0.le]
    congr 1; push_cast; ring
  have hscaled : (H : ℝ) ^ 8 * ‖S‖ ^ 4 ≤ (H : ℝ) ^ 8 * (D * R) ^ 4 := by
    calc
      _ ≤ _ := h4
      _ ≤ (4 * (p : ℝ) * (8 * H)) ^ 2 * (4 * (p : ℝ) * (8 * H)) ^ 2 * (H : ℝ) ^ 4 *
          (C * (p : ℝ) ^ (15 / 8 + 4 * ε)) := by gcongr
      _ = (H : ℝ) ^ 8 * (((32 : ℝ) ^ 4 * C) * ((p : ℝ) ^ 4 * (p : ℝ) ^ (15 / 8 + 4 * ε))) := by ring
      _ ≤ _ := by rw [hexp, mul_pow D R]; gcongr
  exact le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg (by linarith) hR)
    (le_of_mul_le_mul_left hscaled (pow_pos (by exact_mod_cast hH : 0 < (H : ℝ)) 8))

end BlomerPascadiResearch

end
