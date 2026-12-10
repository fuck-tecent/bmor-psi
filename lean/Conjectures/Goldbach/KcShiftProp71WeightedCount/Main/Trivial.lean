import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Struct

/-!
# The trivial case of Proposition 7.1 (H1)

`KcShiftP71.trivialCase : TrivialCaseStmt`: both `lhs71` and `main71` are `O(x log x)`.

* For a fixed `a ∈ A` and `q`, at most one `p` satisfies `p - N = a q`, and then `log p ≤ log x`,
  `q ≥ 1`, `a q ≤ x + |N|`; so the `a`-term of `lhs71` is at most `log x · (x + |N|) / a`.
* `|S_a(N)| ≤ |𝔖(N)| 2^k` since every factor `(p-1)/(p-2)` lies in `[0, 2]`.
* `∑_(a ∈ A) 1/a ≤ V` (Struct.sum_inv_le_V) and `V ≤ c^k` with `c = log 2 + 2 C / log 2`,
  from Mertens' second theorem (BinaryShiftOrderTail, ErdosStraus.PrimeEstimates.Mertens).
-/

namespace KcShiftP71

open Finset

/-- The number of `q` with `1 ≤ q` and `a q ≤ T` is at most `T / a`. -/
theorem card_q_le (a : ℕ) (ha : 1 ≤ a) (T : ℝ) (hT : 0 ≤ T) (s : Finset ℕ) :
    ((s.filter (fun q : ℕ => 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T)).card : ℝ) ≤ T / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hsub : s.filter (fun q : ℕ => 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T) ⊆ Icc 1 (Nat.floor (T / a)) := by
    intro q hq
    rw [mem_filter] at hq
    rw [mem_Icc]
    refine ⟨hq.2.1, Nat.le_floor ?_⟩
    rw [le_div_iff₀ ha']
    linarith [hq.2.2]
  have h1 := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  calc ((s.filter (fun q : ℕ => 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T)).card : ℝ)
      ≤ (Nat.floor (T / a) : ℝ) := by exact_mod_cast h1
    _ ≤ T / a := Nat.floor_le (div_nonneg hT ha'.le)

/-- One mark interval: `V_i ≤ log 2 + 2 C / log 2`. -/
theorem markSum_le (C : ℝ) (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊x⌋₊ -
        (Real.log (Real.log x) + ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant)| ≤
        C / Real.log x)
    (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) (hlam : Real.log 2 ≤ lam ((i : ℕ) + 1)) :
    ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ) ≤ Real.log 2 + 2 * C / Real.log 2 := by
  set y := Real.exp (lam ((i : ℕ) + 1)) with hy
  have hy2 : (2 : ℝ) ≤ y := by
    rw [hy, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hlam
  have hyy : Real.exp (2 * lam ((i : ℕ) + 1)) = y ^ 2 := by
    rw [hy, sq, ← Real.exp_add]; ring_nf
  have hy0 : 0 < y := by linarith
  have hy2le : y ≤ y ^ 2 := by nlinarith
  have hsub : markSet71 k lam i ⊆
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y ^ 2⌋₊ \
        ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y⌋₊ := by
    intro ℓ hℓ
    simp only [markSet71, mem_filter] at hℓ
    obtain ⟨_, hp, hlo, hhi⟩ := hℓ
    rw [hyy] at hhi
    rw [mem_sdiff, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
      ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    refine ⟨⟨hp, Nat.le_floor hhi⟩, fun h => ?_⟩
    have h1 : (ℓ : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h.2
    have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
    linarith
  have hsubP : ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y⌋₊ ⊆
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y ^ 2⌋₊ := by
    intro p hp
    rw [ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, le_trans hp.2 (Nat.floor_le_floor hy2le)⟩
  have hle1 : ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ) ≤
      ∑ ℓ ∈ ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y ^ 2⌋₊ \
        ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y⌋₊, (1 : ℝ) / (ℓ : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [sum_sdiff_eq_sub hsubP] at hle1
  have hA := hM (y ^ 2) (by nlinarith)
  have hB := hM y hy2
  unfold ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum at hA hB
  have hlogy : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogy0 : 0 < Real.log y := by linarith
  have hlog2y : Real.log (y ^ 2) = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log (y ^ 2)) = Real.log 2 + Real.log (Real.log y) := by
    rw [hlog2y, Real.log_mul (by norm_num) hlogy0.ne']
  rw [hll, hlog2y] at hA
  have hc1 : C / (2 * Real.log y) ≤ C / Real.log 2 := by
    apply div_le_div_of_nonneg_left hC.le hl2; linarith
  have hc2 : C / Real.log y ≤ C / Real.log 2 := div_le_div_of_nonneg_left hC.le hl2 hlogy
  have hA' := (abs_le.mp hA).2
  have hB' := (abs_le.mp hB).1
  have h2C : 2 * C / Real.log 2 = C / Real.log 2 + C / Real.log 2 := by ring
  linarith

/-- `V ≤ c^k`. -/
theorem Vmass_le (C : ℝ) (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊x⌋₊ -
        (Real.log (Real.log x) + ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant)| ≤
        C / Real.log x)
    (k : ℕ) (lam : ℕ → ℝ) (hlam : ∀ i : Fin k, Real.log 2 ≤ lam ((i : ℕ) + 1)) :
    Vmass71 k lam ≤ (Real.log 2 + 2 * C / Real.log 2) ^ k := by
  unfold Vmass71
  calc ∏ i : Fin k, ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ)
      ≤ ∏ _i : Fin k, (Real.log 2 + 2 * C / Real.log 2) :=
        prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => by positivity))
          (fun i _ => markSum_le C hC hM k lam i (hlam i))
    _ = (Real.log 2 + 2 * C / Real.log 2) ^ k := by
        rw [prod_const, card_univ, Fintype.card_fin]

/-- `|S_a(N)| ≤ |𝔖(N)| 2^k` for `a` with `k` prime factors. -/
theorem abs_Sa_le (N : ℤ) (a : ℕ) :
    |Sa N a| ≤ |Ser N| * 2 ^ a.primeFactors.card := by
  unfold Sa
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hf : ∀ p ∈ a.primeFactors,
      0 ≤ (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ∧
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤ 2 := by
    intro p _
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      refine ⟨div_nonneg (by linarith) hp2.le, ?_⟩
      rw [div_le_iff₀ hp2]; linarith
    · norm_num
  rw [abs_of_nonneg (prod_nonneg (fun p hp => (hf p hp).1))]
  calc ∏ p ∈ a.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) :=
        prod_le_prod₀ (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)
    _ = 2 ^ a.primeFactors.card := prod_const _

/-- The `(a, q)` term of `lhs71`. -/
theorem lhs_aq_le (x : ℝ) (hx : 1 ≤ x) (N : ℤ) (a q : ℕ) (W : ℝ → ℝ)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ 1) (u v : ℕ → ℝ) (hv : v a ≤ x) (s : Finset ℕ) :
    ∑ p ∈ s, (if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) ≤
      Real.log x * (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ x + (N.natAbs : ℝ) then 1 else 0) := by
  classical
  rw [← sum_filter]
  set F := s.filter (fun p => Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ)) with hF
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  rcases F.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · rw [hE, sum_empty]
    split_ifs <;> simp [hlx]
  · have hp0' := (mem_filter.mp hp0).2
    obtain ⟨hp0p, hq, _, hp0v, hp0e⟩ := hp0'
    have hcond : 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ x + (N.natAbs : ℝ) := by
      refine ⟨hq.one_lt.le, ?_⟩
      have he : ((a : ℝ) * (q : ℝ)) = (p0 : ℝ) - (N : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hp0e
        push_cast at this
        linarith
      have hN : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have : |(N : ℝ)| = (N.natAbs : ℝ) := by
          rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← this]; exact neg_le_abs _
      linarith
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), mul_one]
    have hone : F.card ≤ 1 := by
      rw [card_le_one]
      intro p hp p' hp'
      have e1 := (mem_filter.mp hp).2.2.2.2.2
      have e2 := (mem_filter.mp hp').2.2.2.2.2
      have : (p : ℤ) = (p' : ℤ) := by linarith
      exact_mod_cast this
    have hterm : ∀ p ∈ F, Real.log (p : ℝ) * W (q : ℝ) ≤ Real.log x := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.1.one_lt.le
      have hlp : Real.log (p : ℝ) ≤ Real.log x :=
        Real.log_le_log (by linarith) (le_trans hpp.2.2.2.1 hv)
      have hl0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have := hW (q : ℝ)
      nlinarith
    calc ∑ p ∈ F, Real.log (p : ℝ) * W (q : ℝ) ≤ F.card • Real.log x := sum_le_card_nsmul _ _ _ hterm
      _ ≤ 1 • Real.log x := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hone) hlx
      _ = Real.log x := one_smul _ _

/-- The `(a, q)` term of `main71` (without `S_a`). -/
theorem main_aq_le (x : ℝ) (N : ℤ) (a q : ℕ) (W : ℝ → ℝ)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ 1) (u v : ℕ → ℝ) (hv : v a ≤ x) :
    0 ≤ (if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
        then W (q : ℝ) else 0) ∧
    (if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
        then W (q : ℝ) else 0) ≤
      (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ x + (N.natAbs : ℝ) then 1 else 0) := by
  split_ifs with h1 h2 h2
  · exact hW _
  · exfalso
    apply h2
    refine ⟨h1.1.one_lt.le, ?_⟩
    have hN : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
      have : |(N : ℝ)| = (N.natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← this]; exact neg_le_abs _
    linarith [h1.2.2]
  · norm_num
  · norm_num

theorem trivialCase : TrivialCaseStmt := by
  classical
  intro θ₂ k hθ₂ _ hk B₀ hB₀ N hN _
  obtain ⟨Cm, hCm, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set c := Real.log 2 + 2 * Cm / Real.log 2 with hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨2 * (1 + |Ser N| * 2 ^ k) * c ^ k + 1, by positivity,
    max (Real.exp (Real.exp 1)) (max (N.natAbs : ℝ) 3), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro x hx lam hfam W u v hWJ
  obtain ⟨hWb, _, hJ⟩ := hWJ
  obtain ⟨hl1, _, hsep⟩ := hfam
  have hxe : Real.exp (Real.exp 1) ≤ x := le_trans (le_max_left _ _) hx
  have hxN : (N.natAbs : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hlx : 1 ≤ Real.log (Real.log x) := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxe
    rw [Real.le_log_iff_exp_le (by linarith [Real.add_one_le_exp (1 : ℝ)])]; exact h1
  have hLx : 1 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxe
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlam1 : 2 ≤ lam 1 := by nlinarith
  have hadm : KcShiftP71.TypeI.Adm k lam := ⟨by linarith, hsep⟩
  have hlamI : ∀ i : Fin k, Real.log 2 ≤ lam ((i : ℕ) + 1) := by
    intro i
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [h0]; linarith
    · have := KcShiftP71.TypeI.lam_mono hadm 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega)
      linarith
  have hV := Vmass_le Cm hCm hM k lam hlamI
  have hA : ∀ a ∈ Aset71 k lam, InA71 k lam a := fun a ha => (mem_filter.mp ha).2
  have hA1 : ∀ a ∈ Aset71 k lam, 1 ≤ a := fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).1
  have hinv := KcShiftP71.TypeI.sum_inv_le_V hadm (Aset71 k lam) hA
  set T := x + (N.natAbs : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  -- the count of q for a given a
  have hcnt : ∀ a ∈ Aset71 k lam,
      ∑ q ∈ rng x N, (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T then (1 : ℝ) else 0) ≤ T * (1 / (a : ℝ)) := by
    intro a ha
    rw [sum_boole]
    have := card_q_le a (hA1 a ha) T hT0 (rng x N)
    rw [mul_one_div]; exact this
  -- lhs
  have hlhs0 : 0 ≤ lhs71 x N k lam W u v := by
    unfold lhs71
    refine sum_nonneg fun a _ => sum_nonneg fun p _ => sum_nonneg fun q _ => ?_
    split_ifs with h
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)) (hWb _).1
    · exact le_rfl
  have hlhs : lhs71 x N k lam W u v ≤ Real.log x * (T * Vmass71 k lam) := by
    unfold lhs71
    calc ∑ a ∈ Aset71 k lam, ∑ p ∈ rng x N, ∑ q ∈ rng x N, _
        = ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N, ∑ p ∈ rng x N,
            (if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧
              (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) :=
          sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
            Real.log x * (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T then (1 : ℝ) else 0) :=
          sum_le_sum fun a ha => sum_le_sum fun q _ =>
            lhs_aq_le x (by linarith) N a q W hWb u v (hJ a ha).2.2 _
      _ = Real.log x * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
            (if 1 ≤ q ∧ (a : ℝ) * (q : ℝ) ≤ T then (1 : ℝ) else 0) := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [mul_sum]
      _ ≤ Real.log x * ∑ a ∈ Aset71 k lam, T * (1 / (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hcnt) (by linarith)
      _ ≤ Real.log x * (T * Vmass71 k lam) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hT0) (by linarith)
  -- main
  have hmain : |main71 x N k lam W u v| ≤ (|Ser N| * 2 ^ k) * (T * Vmass71 k lam) := by
    unfold main71
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc ∑ a ∈ Aset71 k lam, |Sa N a * ∑ q ∈ rng x N, _|
        ≤ ∑ a ∈ Aset71 k lam, (|Ser N| * 2 ^ k) * (T * (1 / (a : ℝ))) := by
          refine sum_le_sum fun a ha => ?_
          rw [abs_mul]
          have hcard : a.primeFactors.card = k := (hA a ha).2.1
          have hS := abs_Sa_le N a
          rw [hcard] at hS
          have hbd := fun q => main_aq_le x N a q W hWb u v (hJ a ha).2.2
          have hsum0 : 0 ≤ ∑ q ∈ rng x N,
              (if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
                (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0) :=
            sum_nonneg fun q _ => (hbd q).1
          rw [abs_of_nonneg hsum0]
          apply mul_le_mul hS _ hsum0 (by positivity)
          exact le_trans (sum_le_sum fun q _ => (hbd q).2) (hcnt a ha)
      _ = (|Ser N| * 2 ^ k) * (T * ∑ a ∈ Aset71 k lam, 1 / (a : ℝ)) := by
          rw [mul_sum, mul_sum]
      _ ≤ (|Ser N| * 2 ^ k) * (T * Vmass71 k lam) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hT0) (by positivity)
  have hVn : 0 ≤ Vmass71 k lam := prod_nonneg fun i _ => sum_nonneg fun _ _ => by positivity
  have hT2 : T ≤ 2 * x := by rw [hT]; linarith
  have hTV : T * Vmass71 k lam ≤ 2 * x * c ^ k :=
    mul_le_mul hT2 hV hVn (by positivity)
  have hS0 : 0 ≤ |Ser N| * 2 ^ k := by positivity
  calc |lhs71 x N k lam W u v - main71 x N k lam W u v|
      ≤ |lhs71 x N k lam W u v| + |main71 x N k lam W u v| := abs_sub _ _
    _ ≤ Real.log x * (T * Vmass71 k lam) + (|Ser N| * 2 ^ k) * (T * Vmass71 k lam) := by
        rw [abs_of_nonneg hlhs0]; linarith
    _ ≤ Real.log x * (2 * x * c ^ k) + (|Ser N| * 2 ^ k) * (2 * x * c ^ k) := by
        have h1 := mul_le_mul_of_nonneg_left hTV (by linarith : (0 : ℝ) ≤ Real.log x)
        have h2 := mul_le_mul_of_nonneg_left hTV hS0
        linarith
    _ ≤ (2 * (1 + |Ser N| * 2 ^ k) * c ^ k + 1) * x * Real.log x := by
        have hxc : 0 ≤ x * c ^ k := by positivity
        have h3 : (|Ser N| * 2 ^ k) * (2 * x * c ^ k) ≤
            (|Ser N| * 2 ^ k) * (2 * x * c ^ k) * Real.log x := by
          have : 0 ≤ (|Ser N| * 2 ^ k) * (2 * x * c ^ k) := by positivity
          nlinarith
        have h4 : 0 ≤ x * Real.log x := by positivity
        nlinarith

end KcShiftP71
