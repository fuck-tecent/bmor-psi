import Mathlib
import Conjectures.Goldbach.KcTargetLem109AllCharactersV2

/-! Block (b), KTb: fork of `KcLem109V2.main` without the zero-free premise.
Copied verbatim from Conjectures/Goldbach/KcTargetLem109AllCharactersV2.lean (verified on
main, lines 258-426), itself adapted from KcTargetLem25SmallCharacters (see the attribution
there).  The premise was introduced and never used: the proof goes through the GRH of Main.
Only the statement header and the first `intro` are changed. -/

open Filter Asymptotics

namespace KcLem109V2

theorem mainNoZF :
∀ (δ C₀ A₀ A₁ ζ : ℝ), 0 < δ → 0 < C₀ → 0 < A₀ → 0 < A₁ → 0 < ζ → ζ < 1 →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
    let L := Real.log (N : ℝ);
    let z := Real.exp (L ^ ζ);
    ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
      ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
        ∀ v σ : ℝ, |v| ≤ (N : ℝ) ^ C₀ → 0 ≤ σ → σ ≤ 1 →
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) * L ^ A₀ → ∀ [NeZero q] (ξ : DirichletCharacter ℂ q),
            ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
              ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (ξ (m : ZMod q)) *
                  ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁) := by
  intro δ C₀ A₀ A₁ ζ hδ hC₀ hA₀ hA₁ hζ0 hζ1
  classical
  set eps : ℝ := min (1/16) (δ / (16 * (4 + C₀))) with heps_def
  have heps : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps1 : eps ≤ 1/16 := min_le_left _ _
  have heps2 : eps * (4 + C₀) ≤ δ / 16 := by
    have h : eps ≤ δ / (16 * (4 + C₀)) := min_le_right _ _
    have h3 : 0 < 4 + C₀ := by linarith
    calc eps * (4 + C₀) ≤ δ / (16 * (4 + C₀)) * (4 + C₀) := mul_le_mul_of_nonneg_right h h3.le
      _ = δ / 16 := by field_simp
  obtain ⟨C, hC1, hdec⟩ := ChowlaMajorArcRM.cm_qdp (Θ := (1/2:ℝ)) (eps := eps)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps
  obtain ⟨K, hK, hrk⟩ := ChowlaMajorArcRM.cm_rankin
  have hC0 : 0 < C := by linarith
  have hev := (ev_exp_logpow_ge ζ 8 hζ0).and ((ev_logpow_le A₀ 1 1 one_pos one_pos).and
     ((ev_logpow_le A₁ C₀ 1 hC₀ one_pos).and ((ev_rpow_ge C₀ 2 hC₀).and
     ((ev_rpow_ge (δ/16) 2 (by positivity)).and
     ((ev_logpow_le A₁ (δ/16) (1/(8*C)) (by positivity) (by positivity)).and
     ((ev_tail (6 + A₁) (δ/16) (1/(16*K)) ζ (by positivity) (by positivity) hζ1).and
      (ev_log_ge 1)))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, ?_⟩
  intro N hN hN3 L z M₁ hM₁lo hM₁hi u₁ v₁ hu₁ hv₁ huv₁ v σ hv hσ0 hσ1 q hq1 hqL _ ξ t ht u w huw hu hw
  obtain ⟨hz8, hA₀N, hA₁N, h2C₀, h2δ, hmainN, htailN, hL1⟩ := hN₀ N hN
  have hNr : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
  have hN0 : (0:ℝ) < (N:ℝ) := by linarith
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by linarith
  haveI : NeZero N := ⟨by omega⟩
  have hL0 : 0 < L := by show 0 < Real.log (N:ℝ); linarith
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  set Z : ℕ := ⌊z⌋₊ with hZdef
  have hZ8 : 8 ≤ Z := Nat.le_floor (show ((8:ℕ):ℝ) ≤ z by norm_num; exact hz8)
  set T : ℕ := ⌊(N:ℝ) ^ (δ/16)⌋₊ with hTdef
  have hT1 : 1 ≤ T := Nat.le_floor (show ((1:ℕ):ℝ) ≤ (N:ℝ) ^ (δ/16) by norm_num; linarith)
  have hM0 : 0 < M₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hM₁lo
  let c : ℕ → ℂ := fun n => (ξ (n : ZMod q) * if n.Coprime N then (1:ℂ) else 0) *
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z n *
        (n : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I)
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ)
  have hkey : ∀ X : ℕ, ⌊(N:ℝ) ^ δ⌋₊ ≤ X → (X:ℝ) ≤ 2 * M₁ →
      ‖∑ n ∈ Finset.Icc 1 X, c n‖ ≤ M₁ * L ^ (-A₁) / 2 := by
    intro X hXlo hXhi
    have hNδ1 : (1:ℝ) ≤ (N:ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
    have hX1 : 1 ≤ X := le_trans (Nat.le_floor (show ((1:ℕ):ℝ) ≤ (N:ℝ) ^ δ by norm_num; exact hNδ1)) hXlo
    have hTX : T ≤ X :=
      le_trans (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))) hXlo
    have hR := hrk Z T X hZ8 hT1
    have hb := hdec q N X Z T hX1 hT1 hTX ξ (v + t) _ hR
    have hq0a : GoldbachQuasiRh.q0a (1/2) = 3/4 := by unfold GoldbachQuasiRh.q0a; norm_num
    rw [hq0a] at hb
    have hQ : (q:ℝ) * (N:ℝ) * (2 + |v + t|) ≤ (N:ℝ) ^ (4 + C₀) := by
      have hqN : (q:ℝ) ≤ (N:ℝ) * (N:ℝ) := by
        have hlog : L ^ A₀ ≤ (N:ℝ) := by
          simpa only [one_mul, Real.rpow_one] using hA₀N
        exact hqL.trans (mul_le_mul_of_nonneg_left hlog hN0.le)
      have hτb : |v + t| ≤ 2 * (N:ℝ) ^ C₀ := by
        have h1 : |v + t| ≤ |v| + |t| := abs_add_le v t
        have h2 : |t| ≤ (N:ℝ) ^ C₀ := by
          calc |t| ≤ L ^ A₁ := ht
            _ ≤ 1 * (N:ℝ) ^ C₀ := hA₁N
            _ = _ := one_mul _
        linarith
      have h2τ : 2 + |v + t| ≤ 3 * (N:ℝ) ^ C₀ := by linarith
      have hsplit : (N:ℝ) ^ (4 + C₀) = (N:ℝ) ^ 4 * (N:ℝ) ^ C₀ := by
        rw [Real.rpow_add hN0]; norm_num
      rw [hsplit]
      have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
      have hNC : 0 ≤ (N:ℝ) ^ C₀ := Real.rpow_nonneg hN0.le _
      calc (q:ℝ) * (N:ℝ) * (2 + |v + t|) ≤ ((N:ℝ) * (N:ℝ)) * (N:ℝ) * (3 * (N:ℝ) ^ C₀) := by
            gcongr
        _ ≤ ((N:ℝ) * (N:ℝ)) * (N:ℝ) * ((N:ℝ) * (N:ℝ) ^ C₀) := by
            gcongr
        _ = (N:ℝ) ^ 4 * (N:ℝ) ^ C₀ := by ring
    have hmain := main_term C eps δ C₀ A₁ (N:ℝ) L M₁ ((q:ℝ) * (N:ℝ) * (2 + |v + t|)) (T:ℝ) (X:ℝ)
      hC0 heps heps1 heps2 hδ hC₀ hN1 hL0 (by positivity) hQ (Nat.cast_nonneg _)
      (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) hXhi hM₁lo hmainN
    have hZr8 : (8:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hZ8
    have hZz : (Z:ℝ) ≤ Real.exp (L ^ ζ) := Nat.floor_le hz0
    have hTr1 : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT1
    have hTlog : δ / 16 * L - Real.log 2 ≤ Real.log (T:ℝ) := by
      have hP2 : (2:ℝ) ≤ (N:ℝ) ^ (δ/16) := h2δ
      have hTge : (N:ℝ) ^ (δ/16) / 2 ≤ (T:ℝ) := by
        have := Nat.lt_floor_add_one ((N:ℝ) ^ (δ/16))
        linarith
      have hlog := Real.log_le_log (by positivity) hTge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hN0] at hlog
      exact hlog
    have htail := tail_term K δ ζ A₁ L M₁ (X:ℝ) (Z:ℝ) (T:ℝ) hK hδ hζ0 hζ1 hL1 hZr8 hZz hTr1 hTlog
      (Nat.cast_nonneg _) hXhi hM0 htailN
    calc ‖∑ n ∈ Finset.Icc 1 X, c n‖ ≤ _ := hb
      _ ≤ M₁ * L ^ (-A₁) / 4 + M₁ * L ^ (-A₁) / 4 := add_le_add hmain htail
      _ = M₁ * L ^ (-A₁) / 2 := by ring
  set a : ℕ := max u u₁ with hadef
  set b : ℕ := min w v₁ with hbdef
  have hu1 : 1 ≤ u := by
    have h : (0:ℝ) < (u:ℝ) := lt_trans hM0 hu
    have : 0 < u := by exact_mod_cast h
    omega
  have hset : (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)) =
      (Finset.Icc a b).filter (fun m : ℕ => Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, hadef, hbdef, max_le_iff, le_min_iff]
    tauto
  have hsum : (∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (ξ (m : ZMod q)) *
                  ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I)))
      = ∑ n ∈ Finset.Icc a b, c n * (f n : ℂ) := by
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := by
      have h1 := (Finset.mem_Icc.mp hm).1
      have h2 : u ≤ a := le_max_left u u₁
      omega
    rw [cpow_split m hm1 σ (v + t)]
    have hiff : (∀ p ∈ m.primeFactors, Z < p) ↔ (∀ p ∈ m.primeFactors, z < (p:ℝ)) := by
      constructor
      · intro h p hp; exact (Nat.floor_lt hz0).mp (h p hp)
      · intro h p hp; exact (Nat.floor_lt hz0).mpr (h p hp)
    simp only [c, f, GoldbachQuasiRh.q25]
    by_cases hc : m.Coprime N
    · by_cases hr : ∀ p ∈ m.primeFactors, z < (p:ℝ)
      · rw [if_pos ⟨hc, hr⟩, if_pos hc, if_pos (hiff.mpr hr)]; ring
      · rw [if_neg (fun h => hr h.2), if_pos hc, if_neg (fun h => hr (hiff.mp h))]; ring
    · rw [if_neg (fun h => hc h.1), if_neg hc]; ring
  rw [hsum]
  have hB0 : 0 ≤ M₁ * L ^ (-A₁) := mul_nonneg hM0.le (Real.rpow_nonneg hL0.le _)
  have ha1 : 1 ≤ a := le_trans hu1 (le_max_left _ _)
  apply abel_bound c f a b (M₁ * L ^ (-A₁)) hB0
  · intro n _; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · show (a:ℝ) ^ (-σ) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ha1) (by linarith)
  · intro n hn
    have hn1 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    show ((n+1 : ℕ):ℝ) ^ (-σ) ≤ (n:ℝ) ^ (-σ)
    exact Real.rpow_le_rpow_of_nonpos hn1 (by push_cast; linarith) (by linarith)
  · intro i hai hib
    rw [Icc_split c a i ha1 (by omega)]
    have hfl : ⌊(N:ℝ) ^ δ⌋₊ ≤ a - 1 := by
      have hua : (u:ℝ) ≤ (a:ℝ) := by exact_mod_cast le_max_left u u₁
      have h1 : (N:ℝ) ^ δ < (a:ℝ) := lt_of_le_of_lt hM₁lo (lt_of_lt_of_le hu hua)
      have h2 : ⌊(N:ℝ) ^ δ⌋₊ < a := (Nat.floor_lt (by positivity)).mpr h1
      omega
    have hbw : b ≤ w := min_le_left _ _
    have hi2 : (i:ℝ) ≤ 2 * M₁ := le_trans (by exact_mod_cast le_trans hib hbw) hw
    have ha2 : ((a - 1 : ℕ):ℝ) ≤ 2 * M₁ :=
      le_trans (by exact_mod_cast (show a - 1 ≤ w by omega)) hw
    have h1 := hkey i (le_trans hfl (by omega)) hi2
    have h2 := hkey (a-1) hfl ha2
    calc ‖∑ n ∈ Finset.Icc 1 i, c n - ∑ n ∈ Finset.Icc 1 (a - 1), c n‖
        ≤ ‖∑ n ∈ Finset.Icc 1 i, c n‖ + ‖∑ n ∈ Finset.Icc 1 (a - 1), c n‖ := norm_sub_le _ _
      _ ≤ M₁ * L ^ (-A₁) / 2 + M₁ * L ^ (-A₁) / 2 := add_le_add h1 h2
      _ = M₁ * L ^ (-A₁) := by ring


end KcLem109V2
