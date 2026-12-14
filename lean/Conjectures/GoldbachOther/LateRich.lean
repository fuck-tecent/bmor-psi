import Mathlib
import Conjectures.GoldbachOther.ForceWindow
import Conjectures.GoldbachOther.ClassSum
import Conjectures.GoldbachOther.PrimeColumn

open Filter
set_option maxHeartbeats 1000000 in

private theorem localResidueBias : (by
  classical
  exact let R : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter (fun a => Nat.Prime (n - 2 * a ^ 2))).card
    ∀ q r : ℕ, 0 < q → r < q →
      let G := ((Finset.range q).filter (fun u =>
        Nat.Coprime (r + q - ((2 * u ^ 2) % q)) q)).card
      Filter.Tendsto (fun H : ℕ =>
        ((∑ n ∈ Finset.Icc 1 (2 * H ^ 2), if Odd n ∧ Nat.ModEq q n r then R n else 0) : ℝ) * Real.log H / (H : ℝ) ^ 3)
        Filter.atTop (nhds (2 * (G : ℝ) / (3 * (q : ℝ) * Nat.totient q)))) := by
  have cs := Conjectures.GoldbachOther.ClassSum
  have pc := Conjectures.GoldbachOther.PrimeColumn
  classical
  dsimp only at cs ⊢
  intro q r hq hr
  let d (u : ℕ) := r + q - ((2 * u ^ 2) % q)
  let b (u : ℕ) := d u % q
  let C (u H a : ℕ) := ((Finset.Icc 3 (2 * (H ^ 2 - a ^ 2))).filter
    (fun p => Nat.Prime p ∧ Nat.ModEq q p (b u))).card
  let F (u H : ℕ) := ∑ a ∈ Finset.Icc 1 H, if Nat.ModEq q a u then C u H a else 0
  let L := 2 / (3 * (q : ℝ) * Nat.totient q)
  have col (u : ℕ) (hu : u ∈ Finset.range q) :
      Tendsto (fun H : ℕ => (F u H : ℝ) * Real.log H / (H : ℝ)^3)
        atTop (nhds (if Nat.Coprime (d u) q then L else 0)) := by
    have hb : Nat.ModEq q (b u) (d u) := Nat.mod_modEq _ _
    split_ifs with h
    · exact pc q (b u) u hq (Nat.mod_lt _ hq) (Finset.mem_range.mp hu)
        (by rw [Nat.coprime_iff_gcd_eq_one, hb.gcd_eq]; exact h)
    have bd (H : ℕ) : F u H ≤ H * q := by
      calc
        _ ≤ ∑ _a ∈ Finset.Icc 1 H, q := by
          apply Finset.sum_le_sum
          intro a _
          split_ifs
          · have sub : ((Finset.Icc 3 (2 * (H ^ 2 - a ^ 2))).filter
                (fun p => Nat.Prime p ∧ Nat.ModEq q p (b u))) ⊆ Finset.Icc 1 q := by
              intro p hp
              obtain ⟨_,pp,hp'⟩ := Finset.mem_filter.mp hp
              have hn : ¬ Nat.Coprime p q := by
                rw [Nat.coprime_iff_gcd_eq_one, (hp'.trans hb).gcd_eq]
                exact h
              exact Finset.mem_Icc.mpr ⟨pp.pos, Nat.le_of_dvd hq
                (by by_contra hnd; exact hn (pp.coprime_iff_not_dvd.mpr hnd))⟩
            simpa [C, Nat.card_Icc] using Finset.card_le_card sub
          · exact Nat.zero_le _
        _ = H * q := by simp [Nat.card_Icc]
    have up : Tendsto (fun H : ℕ => (q : ℝ) / H) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with H hH
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg (F u H)) (Real.log_nonneg (by exact_mod_cast hH))) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with H hH
      have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H from hH)
      calc
        _ ≤ ((H : ℝ) * q) * H / (H : ℝ)^3 :=
          div_le_div_of_nonneg_right (mul_le_mul (show (F u H : ℝ) ≤ (H : ℝ) * q by exact_mod_cast bd H)
            (Real.log_le_self hpos.le) (Real.log_nonneg (by exact_mod_cast hH)) (by positivity)) (by positivity)
        _ = _ := by field_simp
  have eqcount (H : ℕ) :
      (∑ u ∈ Finset.range q, F u H) =
        ∑ a ∈ Finset.Icc 1 H, ((Finset.Icc 3 (2 * (H ^ 2 - a ^ 2))).filter
          (fun p => Nat.Prime p ∧ Nat.ModEq q (p + 2 * a ^ 2) r)).card := by
    unfold F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single_of_mem (a % q) (Finset.mem_range.mpr (Nat.mod_lt _ hq))
      (by
        intro u hu hne
        exact if_neg (fun h => hne (by
          change a % q = u % q at h
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hu)] at h
          exact h.symm)))]
    rw [if_pos (Nat.mod_modEq a q).symm]
    have hd : Nat.ModEq q (b (a % q) + 2 * a ^ 2) r := by
      have e : Nat.ModEq q (2 * a ^ 2) ((2 * (a % q) ^ 2) % q) :=
        (((Nat.mod_modEq a q).symm.pow 2).mul_left 2).trans (Nat.mod_modEq _ _).symm
      apply ((Nat.mod_modEq (d (a % q)) q).add e).trans
      unfold d
      rw [Nat.sub_add_cancel (by have := Nat.mod_lt (2 * (a % q)^2) hq; omega)]
      exact Nat.add_modEq_right
    unfold C
    congr 1
    apply Finset.filter_congr
    intro p _
    exact and_congr_right fun _ => ⟨fun h => (h.add_right _).trans hd,
      fun h => Nat.ModEq.add_right_cancel' _ (h.trans hd.symm)⟩
  have lim := tendsto_finsetSum (Finset.range q) col
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at lim
  dsimp only [L] at lim
  rw [← mul_div_assoc, mul_comm _ (2 : ℝ)] at lim
  refine lim.congr' (Eventually.of_forall fun H => ?_)
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← Nat.cast_sum, eqcount, ← cs H q r hq hr]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]


set_option maxHeartbeats 1800000 in

theorem Conjectures.GoldbachOther.LateRich : (by
  classical
  exact let R : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter (fun a => Nat.Prime (n - 2 * a ^ 2))).card
    ∀ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      c * (H : ℝ) ^ 2 / Real.log H ≤
        (((Finset.Icc 1 (2 * H ^ 2)).filter (fun n => (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ K → 1 < n - 2 * i ^ 2 ∧ ¬ Nat.Prime (n - 2 * i ^ 2)) ∧
          c * (H : ℝ) / Real.log H ≤ (R n : ℝ))).card : ℝ)) := by
  have cs := Conjectures.GoldbachOther.ForceWindow
  have pc := localResidueBias
  classical
  intro R K
  obtain ⟨q,r,B,hq,_,hr,_,hcop,hforce⟩ := cs (K+1) (K+1) (by omega) le_rfl
  let D := (Finset.range q).filter fun u => Nat.Coprime (r + q - ((2 * u ^ 2) % q)) q
  have hd : 0 < D.card := by
    apply Finset.card_pos.mpr
    refine ⟨(K+1) % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩⟩
    have e : Nat.ModEq q (2 * ((K+1) % q) ^ 2) (2 * (K+1)^2) :=
      ((Nat.mod_modEq _ _).pow 2).mul_left 2
    change (2 * ((K+1) % q) ^ 2) % q = _ at e
    rw [e]
    exact hcop
  let L := 2 * (D.card : ℝ) / (3 * (q : ℝ) * Nat.totient q)
  have ht := Nat.totient_pos.mpr hq
  have hL : 0 < L := by unfold L; positivity
  let c := L / 5
  have hc : 0 < c := by unfold c; positivity
  let I (H : ℕ) := Finset.Icc 1 (2 * H ^ 2)
  let f (n : ℕ) : ℝ := if Odd n ∧ Nat.ModEq q n r then (R n : ℝ) else 0
  have limit : Tendsto (fun H : ℕ => (∑ n ∈ I H, f n) * Real.log H / (H : ℝ)^3)
      atTop (nhds L) := pc q r hq hr
  refine ⟨c,hc, eventually_atTop.1 ?_⟩
  have hb : Tendsto (fun H : ℕ => (B : ℝ) / H) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [limit.eventually (lt_mem_nhds (show 4*c < L by unfold c; linarith)),
    hb.eventually (gt_mem_nhds hc), eventually_ge_atTop 2] with H hmass hB hH
  have h1 : (1 : ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hp : (0 : ℝ) < H := by linarith
  have hl := Real.log_pos h1
  have hsmall := (div_lt_iff₀ hp).mp hB
  have lower := (lt_div_iff₀ (pow_pos hp 3)).mp hmass
  let P (n : ℕ) := (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ K → 1 < n - 2 * i ^ 2 ∧ ¬ Nat.Prime (n - 2 * i ^ 2)) ∧
    c * (H : ℝ) / Real.log H ≤ (R n : ℝ)
  let T := (I H).filter P
  have point (n : ℕ) (hn : n ∈ I H) :
      f n * Real.log H ≤ c * H + (if n ≤ B then (H : ℝ)^2 else 0) +
        (if P n then (H : ℝ) * Real.log H else 0) := by
    have hR : (R n : ℝ) ≤ H := by
      have sub : ((Finset.Icc 1 n).filter (fun a => Nat.Prime (n - 2 * a ^ 2))) ⊆ Finset.Icc 1 H := by
        intro a ha
        obtain ⟨ha,hpr⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, ?_⟩
        have hn' := (Finset.mem_Icc.mp hn).2
        have := hpr.pos
        by_contra! hg
        have : H^2 < a^2 := Nat.pow_lt_pow_left hg (by decide)
        omega
      have hnat : R n ≤ H := by simpa [R, Nat.card_Icc] using Finset.card_le_card sub
      exact_mod_cast hnat
    have top := mul_le_mul_of_nonneg_right hR hl.le
    have a0 : 0 ≤ c * (H : ℝ) := mul_nonneg hc.le hp.le
    have a1 : 0 ≤ (if n ≤ B then (H : ℝ)^2 else 0) := by split <;> positivity
    have a2 : 0 ≤ (if P n then (H : ℝ) * Real.log H else 0) := by split <;> positivity
    unfold f
    by_cases h : Odd n ∧ Nat.ModEq q n r
    · rw [if_pos h]
      by_cases hE : n ≤ B
      · rw [if_pos hE]
        have hsq : (H : ℝ) * Real.log H ≤ (H : ℝ)^2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (Real.log_le_self hp.le) hp.le
        exact ((top.trans hsq).trans (le_add_of_nonneg_left a0)).trans (le_add_of_nonneg_right a2)
      by_cases hP : P n
      · rw [if_pos hP]
        exact le_add_of_nonneg_of_le (add_nonneg a0 a1) top
      obtain ⟨h1',h2'⟩ := hforce n (by omega) h.2
      have hlow : (R n : ℝ) < c * H / Real.log H := lt_of_not_ge fun hh =>
        hP ⟨h1',fun i hi hi' => h2' i hi (by omega) (by omega),hh⟩
      exact (((lt_div_iff₀ hl).mp hlow).le.trans (le_add_of_nonneg_right a1)).trans (le_add_of_nonneg_right a2)
    · rw [if_neg h, zero_mul]
      exact add_nonneg (add_nonneg a0 a1) a2
  have upper := Finset.sum_le_sum point
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter (fun n : ℕ => n ≤ B), ← Finset.sum_filter P, Finset.sum_const, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at upper
  have hearly : (((I H).filter fun n => n ≤ B).card : ℝ) ≤ c * H := by
    have sub : ((I H).filter fun n => n ≤ B) ⊆ Finset.Icc 1 B := by
      intro n hn
      obtain ⟨hi,hb'⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,hb'⟩
    have hn : ((I H).filter fun n => n ≤ B).card ≤ B := by
      simpa [Nat.card_Icc] using Finset.card_le_card sub
    exact (Nat.cast_le.mpr hn).trans hsmall.le
  have hcard : ((I H).card : ℝ) = 2 * (H : ℝ)^2 := by simp [I,Nat.card_Icc]
  rw [hcard] at upper
  change c * (H : ℝ)^2 / Real.log H ≤ (T.card : ℝ)
  apply (div_le_iff₀ hl).mpr
  apply le_of_mul_le_mul_right _ hp
  have aux := mul_le_mul_of_nonneg_right hearly (sq_nonneg (H : ℝ))
  unfold T
  linarith only [lower, upper, aux]
