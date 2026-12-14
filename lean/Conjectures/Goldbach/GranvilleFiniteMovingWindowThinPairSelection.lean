import Mathlib

theorem Conjectures.Goldbach.GranvilleFiniteMovingWindowThinPairSelection : (by
  classical
  exact ∀ (N c d : ℝ) (H : ℕ) (f : ℕ → Bool),
    3 ≤ N → 0 < c → c ≤ 1 → 0 < d → 5 ≤ H →
    let Y : ℝ := 2 * (H : ℝ) * N / c
    let S := (Finset.Icc ⌈c * N / (3 * (H : ℝ))⌉₊
      ⌊c * N / (2 * (H : ℝ))⌋₊).filter (fun m : ℕ => f m = true)
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let R := (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun n : ℕ =>
      ρ (N ^ 2 / (n : ℝ)) ≤ c ^ 2 / (2 * (H : ℝ)))
    let A : ℕ → ℝ := fun n =>
      (∑ i ∈ Finset.Icc 1 H, if f (n+i) = true then (1 : ℝ) else 0) / (H : ℝ)
    let E : ℝ := ∑ n ∈ R, (A n - d) ^ 2
    ∃ P : Finset (ℕ × ℕ),
      Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧
      Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) ∧
      (∀ z ∈ P, z.1 ∈ S ∧ z.2 ∈ R ∧ f z.2 = true ∧
        N ^ 2 < (z.1 : ℝ) * (z.2 : ℝ) ∧
        (z.1 : ℝ) * (z.2 : ℝ) ≤ N ^ 2 + c * N) ∧
      (S.card : ℝ) - E / ((H : ℝ) * d ^ 2) ≤ (P.card : ℝ)) := by
  intro N c d H f hN hc0 hc1 hd hH Y S ρ R A E
  classical
  have hHr : (5:ℝ) ≤ (H:ℝ) := by exact_mod_cast hH
  have hHpos : (0:ℝ) < (H:ℝ) := by linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hSm : ∀ m : ℕ, m ∈ S → c * N ≤ 3 * H * m ∧ 2 * H * m ≤ c * N ∧ (0:ℝ) < m := by
    intro m hm
    have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have h1 : c * N / (3 * H) ≤ (m:ℝ) := Nat.ceil_le.mp hm'.1
    have h2 : (m:ℝ) ≤ c * N / (2 * H) := (Nat.le_floor_iff (by positivity)).mp hm'.2
    rw [div_le_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)] at h2
    refine ⟨by linarith, by linarith, ?_⟩
    by_contra hneg
    push_neg at hneg
    have : (m:ℝ) * (3 * H) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    have : (0:ℝ) < c * N := by positivity
    linarith
  have hYk : ∀ m k : ℕ, m ∈ S → (N:ℝ)^2 < m * k → 2 * H * N / c ≤ (k:ℝ) ∧ c * N < (k:ℝ) := by
    intro m k hm h1
    obtain ⟨_, hb, hmpos⟩ := hSm m hm
    have hk0 : (0:ℝ) ≤ k := by positivity
    have hA : N * (2 * H * N) < N * (k * c) := by
      nlinarith [mul_le_mul_of_nonneg_right hb hk0]
    have hB : 2 * H * N < k * c := lt_of_mul_lt_mul_left hA hNpos.le
    have hC : 2 * H * N / c ≤ (k:ℝ) := by rw [div_le_iff₀ hc0]; linarith
    refine ⟨hC, ?_⟩
    have hD : c * N < 2 * H * N / c := by
      rw [lt_div_iff₀ hc0]
      nlinarith [mul_le_mul_of_nonneg_left hc1 (mul_nonneg hc0.le hNpos.le)]
    linarith
  have hR : ∀ m k : ℕ, m ∈ S → (N:ℝ)^2 < m * k → (m:ℝ) * k ≤ N^2 + c * N → k ∈ R := by
    intro m k hm h1 h2
    obtain ⟨ha, hb, hmpos⟩ := hSm m hm
    obtain ⟨hY1, hY2⟩ := hYk m k hm h1
    have hk : (0:ℝ) < k := by
      have : (0:ℝ) < c * N := by positivity
      linarith
    have hk0 : (0:ℝ) ≤ k := hk.le
    have hck : 2 * H * N ≤ c * k := by rw [div_le_iff₀ hc0] at hY1; linarith
    have h2Y : (k:ℝ) ≤ 2 * Y := by
      show (k:ℝ) ≤ 2 * (2 * (H:ℝ) * N / c)
      have hE : c * N * k ≤ 3 * H * (N^2 + c * N) := by
        nlinarith [mul_le_mul_of_nonneg_right ha hk0, mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 3 * H)]
      have hF : 3 * H * (c * N) ≤ H * N * N := by
        have : 3 * c ≤ N := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ H * N)]
      have hG : N * (k * c) ≤ N * (4 * H * N) := by nlinarith
      have hG' : k * c ≤ 4 * H * N := le_of_mul_le_mul_left hG hNpos
      rw [show 2 * (2 * (H:ℝ) * N / c) = 4 * H * N / c by ring, le_div_iff₀ hc0]
      linarith
    have hx1 : (N:ℝ)^2 / k < m := by rw [div_lt_iff₀ hk]; linarith
    have hcN : c * N ≤ c^2 * k / (2 * H) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hck hc0.le]
    have hx2 : (m:ℝ) - c^2 / (2 * H) ≤ (N:ℝ)^2 / k := by
      rw [le_div_iff₀ hk]
      have e : ((m:ℝ) - c^2 / (2 * H)) * k = m * k - c^2 * k / (2 * H) := by ring
      rw [e]; linarith
    have hfl : Int.floor ((N:ℝ)^2 / k) < (m:ℤ) := by
      rw [Int.floor_lt]; exact_mod_cast hx1
    have hfl' : ((Int.floor ((N:ℝ)^2 / k) : ℤ) : ℝ) ≤ (m:ℝ) - 1 := by
      have : Int.floor ((N:ℝ)^2 / k) ≤ (m:ℤ) - 1 := by omega
      exact_mod_cast this
    have hρ : ρ ((N:ℝ)^2 / k) ≤ c^2 / (2 * H) := by
      show min (Int.fract ((N:ℝ)^2 / k)) (1 - Int.fract ((N:ℝ)^2 / k)) ≤ c^2 / (2 * H)
      refine le_trans (min_le_right _ _) ?_
      rw [Int.fract]
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hY1, Nat.le_floor h2Y⟩, hρ⟩
  have huniq : ∀ m m' k : ℕ, m ∈ S → (N:ℝ)^2 < m * k → (m':ℝ) * k ≤ N^2 + c * N → m' ≤ m := by
    intro m m' k hm h1 h2
    by_contra hlt
    push_neg at hlt
    have hmm : (m:ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    obtain ⟨_, hk⟩ := hYk m k hm h1
    have hk0 : (0:ℝ) ≤ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hmm hk0]
  have hwin : ∀ m : ℕ, m ∈ S → ∀ k : ℕ, Nat.floor ((N:ℝ)^2 / m) + 1 ≤ k →
      k ≤ Nat.floor ((N:ℝ)^2 / m) + 2 * H → (N:ℝ)^2 < m * k ∧ (m:ℝ) * k ≤ N^2 + c * N := by
    intro m hm k hk1 hk2
    obtain ⟨_, hb, hmpos⟩ := hSm m hm
    have hq0 : (0:ℝ) ≤ (N:ℝ)^2 / m := by positivity
    have hq1 := Nat.lt_floor_add_one ((N:ℝ)^2 / m)
    have hk1' : ((Nat.floor ((N:ℝ)^2 / m) + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
    have hk2' : (k:ℝ) ≤ ((Nat.floor ((N:ℝ)^2 / m) + 2 * H : ℕ) : ℝ) := by exact_mod_cast hk2
    push_cast at hk1' hk2'
    have hfl := Nat.floor_le hq0
    have hmq : (m:ℝ) * ((N:ℝ)^2 / m) = N^2 := by field_simp
    constructor
    · have : (N:ℝ)^2 / m < k := by linarith
      rw [div_lt_iff₀ hmpos] at this; linarith
    · have : (k:ℝ) ≤ (N:ℝ)^2 / m + 2 * H := by linarith
      have := mul_le_mul_of_nonneg_left this hmpos.le
      nlinarith
  let good : ℕ → Prop := fun m => ∃ k, k ∈ R ∧ f k = true ∧ (N:ℝ)^2 < m * k ∧ (m:ℝ) * k ≤ N^2 + c * N
  let g : ℕ → ℕ := fun m => if h : good m then h.choose else 0
  have hg : ∀ m, good m → (g m ∈ R ∧ f (g m) = true ∧ (N:ℝ)^2 < m * (g m) ∧ (m:ℝ) * (g m) ≤ N^2 + c * N) := by
    intro m h
    have e : g m = h.choose := dif_pos h
    rw [e]; exact h.choose_spec
  let G := S.filter good
  let B := S.filter (fun m => ¬ good m)
  refine ⟨G.image (fun m => (m, g m)), ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    simp only at hpq
    rw [hpq]
  · intro p hp q hq hpq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    simp only at hpq
    have hm1 := Finset.mem_filter.mp hm
    have hm2 := Finset.mem_filter.mp hm'
    obtain ⟨_, _, a1, a2⟩ := hg m hm1.2
    obtain ⟨_, _, b1, b2⟩ := hg m' hm2.2
    rw [hpq] at a1 a2
    have := huniq m m' (g m') hm1.1 a1 b2
    have := huniq m' m (g m') hm2.1 b1 a2
    have : m = m' := by omega
    rw [this]
  · intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    have hm1 := Finset.mem_filter.mp hm
    obtain ⟨a0, af, a1, a2⟩ := hg m hm1.2
    exact ⟨hm1.1, a0, af, a1, a2⟩
  · have hcardP : (G.image (fun m => (m, g m))).card = G.card :=
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
    have hsplit : G.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    let n0 : ℕ → ℕ := fun m => Nat.floor ((N:ℝ)^2 / m) + 1
    let T := B.biUnion (fun m => Finset.Ico (n0 m) (n0 m + H))
    have hTmem : ∀ k ∈ T, ∃ m ∈ B, Nat.floor ((N:ℝ)^2 / m) + 1 ≤ k ∧ k < Nat.floor ((N:ℝ)^2 / m) + 1 + H := by
      intro k hk
      obtain ⟨m, hm, hk'⟩ := Finset.mem_biUnion.mp hk
      exact ⟨m, hm, (Finset.mem_Ico.mp hk').1, (Finset.mem_Ico.mp hk').2⟩
    have hTR : T ⊆ R := by
      intro k hk
      obtain ⟨m, hm, h1, h2⟩ := hTmem k hk
      have hmS := (Finset.mem_filter.mp hm).1
      obtain ⟨w1, w2⟩ := hwin m hmS k h1 (by omega)
      exact hR m k hmS w1 w2
    have hTA : ∀ k ∈ T, A k = 0 := by
      intro k hk
      obtain ⟨m, hm, h1, h2⟩ := hTmem k hk
      have hmS := (Finset.mem_filter.mp hm).1
      have hbad := (Finset.mem_filter.mp hm).2
      show (∑ i ∈ Finset.Icc 1 H, if f (k+i) = true then (1 : ℝ) else 0) / (H : ℝ) = 0
      rw [Finset.sum_eq_zero, zero_div]
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      obtain ⟨w1, w2⟩ := hwin m hmS (k+i) (by omega) (by omega)
      have hkR := hR m (k+i) hmS w1 w2
      have hf : f (k+i) ≠ true := fun hft => hbad ⟨k+i, hkR, hft, w1, w2⟩
      simp [hf]
    have hTcard : T.card = B.card * H := by
      rw [Finset.card_biUnion]
      · simp
      · intro x hx y hy hxy
        show Disjoint (Finset.Ico (n0 x) (n0 x + H)) (Finset.Ico (n0 y) (n0 y + H))
        rw [Finset.disjoint_left]
        intro k hkx hky
        have hxS := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        have hyS := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
        have kx := Finset.mem_Ico.mp hkx
        have ky := Finset.mem_Ico.mp hky
        simp only [n0] at kx ky
        obtain ⟨x1, x2⟩ := hwin x hxS k kx.1 (by omega)
        obtain ⟨y1, y2⟩ := hwin y hyS k ky.1 (by omega)
        have := huniq x y k hxS x1 y2
        have := huniq y x k hyS y1 x2
        exact hxy (by omega)
    have hET : ∑ n ∈ T, (A n - d)^2 ≤ E := Finset.sum_le_sum_of_subset_of_nonneg hTR (fun _ _ _ => sq_nonneg _)
    have hTsum : ∑ n ∈ T, (A n - d)^2 = (T.card : ℝ) * d^2 := by
      rw [Finset.sum_congr rfl (fun n hn => by rw [hTA n hn]), Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hTsum, hTcard] at hET
    push_cast at hET
    have hBle : (B.card : ℝ) ≤ E / ((H:ℝ) * d^2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [hcardP]
    have : (G.card : ℝ) + B.card = S.card := by exact_mod_cast hsplit
    linarith
