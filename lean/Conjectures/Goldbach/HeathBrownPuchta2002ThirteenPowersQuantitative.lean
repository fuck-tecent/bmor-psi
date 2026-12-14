import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

namespace ThirteenPowerCounts

noncomputable def count (k N : ℕ) : ℝ :=
  ∑ p₁ ∈ (Finset.Icc 2 N).filter Nat.Prime,
    ∑ p₂ ∈ (Finset.Icc 2 N).filter Nat.Prime,
      Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
        (((Finset.univ : Finset (Fin k → Fin (Nat.log 2 N + 1))).filter
          (fun v => p₁ + p₂ + ∑ i : Fin k, 2 ^ (v i : ℕ) = N)).card : ℝ)

end ThirteenPowerCounts

namespace ThirteenPowerCounts

private def reps (k N p q : ℕ) :=
  (Finset.univ : Finset (Fin k → Fin (Nat.log 2 N + 1))).filter
    (fun v => p + q + ∑ i : Fin k, 2 ^ (v i : ℕ) = N)

private def primesTo (N : ℕ) := (Finset.Icc 2 N).filter Nat.Prime

private theorem append_fibers (k N p q : ℕ) (hN : 16 ≤ N) :
    ∑ e ∈ Finset.Icc 1 (Nat.log 2 N - 2), (reps k (N-2^e) p q).card ≤
      (reps (k+1) N p q).card := by
  classical
  let large := reps (k+1) N p q
  let E := Finset.Icc 1 (Nat.log 2 N - 2)
  let lastExp : (Fin (k+1) → Fin (Nat.log 2 N+1)) → ℕ := fun v => v (Fin.last k)
  calc
    _ ≤ ∑ e ∈ E, (large.filter (fun v => lastExp v = e)).card := by
      apply Finset.sum_le_sum
      intro e he
      have heL : e ≤ Nat.log 2 N := (Finset.mem_Icc.mp he).2.trans (Nat.sub_le _ _)
      have heN := Nat.pow_le_of_le_log (show N ≠ 0 by omega) heL
      have hlogs : Nat.log 2 (N-2^e)+1 ≤ Nat.log 2 N+1 :=
        Nat.succ_le_succ (Nat.log_mono_right (Nat.sub_le _ _))
      let addExp (v : Fin k → Fin (Nat.log 2 (N-2^e)+1)) : Fin (k+1) → Fin (Nat.log 2 N+1) :=
        Fin.snoc (fun i => (v i).castLE hlogs) ⟨e, by omega⟩
      apply Finset.card_le_card_of_injOn addExp
      · intro v hv
        obtain ⟨_, h⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [addExp, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castLE]
          change p + q + ∑ i : Fin k, 2 ^ (v i : ℕ) = N - 2 ^ e at h
          omega
        · simp [lastExp, addExp]
      · intro v _ u _ h
        funext i
        have hx := congrFun h i.castSucc
        simpa [addExp, Fin.ext_iff] using hx
    _ = (large.filter (fun v => lastExp v ∈ E)).card :=
      Finset.sum_card_fiberwise_eq_card_filter large E lastExp
    _ ≤ _ := Finset.card_le_card (Finset.filter_subset _ _)

private theorem enlarge (k M N : ℕ) (hMN : M ≤ N) :
    count k M ≤ ∑ p ∈ primesTo N, ∑ q ∈ primesTo N,
      Real.log (p : ℝ) * Real.log (q : ℝ) * ((reps k M p q).card : ℝ) := by
  classical
  have hsub : primesTo M ⊆ primesTo N := by
    intro p hp
    obtain ⟨hpm, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpM⟩ := Finset.mem_Icc.mp hpm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpM.trans hMN⟩, hpr⟩
  change (∑ p ∈ primesTo M, ∑ q ∈ primesTo M, _) ≤ _
  apply le_trans (Finset.sum_le_sum (s := primesTo M) (g := fun p : ℕ => ∑ q ∈ primesTo N,
      Real.log (p : ℝ) * Real.log (q : ℝ) * ((reps k M p q).card : ℝ)) ?_) ?_
  · intro p hp
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    positivity
  · apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    apply Finset.sum_nonneg
    intro q hq
    positivity

theorem sum_count_sub_le (k N : ℕ) (hN : 16 ≤ N) :
    (∑ e ∈ Finset.Icc 1 (Nat.log 2 N-2), count k (N-2^e)) ≤ count (k+1) N := by
  classical
  let E := Finset.Icc 1 (Nat.log 2 N-2)
  let P := primesTo N
  let a := fun (p q e : ℕ) => Real.log (p : ℝ) * Real.log (q : ℝ) * ((reps k (N-2^e) p q).card : ℝ)
  calc
    _ ≤ ∑ e ∈ E, ∑ p ∈ P, ∑ q ∈ P, a p q e := by
      exact Finset.sum_le_sum fun e _ => enlarge k _ _ (Nat.sub_le N (2^e))
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ e ∈ E, a p q e := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      simp only [a, ← Finset.mul_sum, ← Nat.cast_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast append_fibers k N p q hN

end ThirteenPowerCounts

namespace ThirteenPowerCounts

def Lower (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    c * (N : ℝ) * (Nat.log 2 N : ℝ)^k ≤ count k N

private theorem step_lower {k : ℕ} (base : Lower k)
    (lift : ∀ (N : ℕ), 16 ≤ N →
      (∑ e ∈ Finset.Icc 1 (Nat.log 2 N - 2), count k (N - 2 ^ e)) ≤ count (k+1) N) :
    Lower (k+1) := by
  obtain ⟨c,hc,T,hT⟩ := base
  refine ⟨c / (2 ^ (k+2)), by positivity, max 256 (2*T), ?_⟩
  intro N hN heven
  have hN8 : 256 ≤ N := (le_max_left ..).trans hN
  have hNT : 2*T ≤ N := (le_max_right ..).trans hN
  let L := Nat.log 2 N
  have hL : 8 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hN8)
  have hpow : 2^L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hsplit : 2^(L-1)*2 = 2^L := by
    rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L)]
  let E := Finset.Icc 1 (L-2)
  have hcard : E.card = L-2 := by simp [E, Nat.card_Icc]
  have hcardR : (L : ℝ) ≤ 2 * E.card := by
    exact_mod_cast (by omega : L ≤ 2 * E.card)
  let b : ℝ := c / (2^(k+1)) * N * (L : ℝ)^k
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hall (e : ℕ) (he : e ∈ E) : b ≤ count k (N-2^e) := by
    obtain ⟨he1,he2⟩ := Finset.mem_Icc.mp he
    have hd := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ L-1 by omega)
    have hhalf : N ≤ 2*(N-2^e) := by omega
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^(L-1) ≤ N-2^e by omega)
    have hlogR : (L : ℝ) ≤ 2*(Nat.log 2 (N-2^e) : ℝ) := by
      exact_mod_cast (by omega : L ≤ 2 * Nat.log 2 (N-2^e))
    have hNR : (N : ℝ) ≤ 2*((N-2^e : ℕ) : ℝ) := by exact_mod_cast hhalf
    have heven' : Even (N-2^e) := by
      obtain ⟨a,ha⟩ := heven
      cases e with
      | zero => omega
      | succ e =>
        refine ⟨a-2^e, ?_⟩
        rw [pow_succ]
        omega
    apply le_trans _ (hT _ (by omega) heven')
    dsimp only [b]
    calc
      _ ≤ c / (2^(k+1)) * (2*((N-2^e : ℕ) : ℝ)) * (2*(Nat.log 2 (N-2^e) : ℝ))^k := by gcongr
      _ = _ := by rw [mul_pow, pow_succ]; field_simp
  calc
    c / 2 ^ (k + 2) * N * (Nat.log 2 N : ℝ) ^ (k + 1) = (L : ℝ) * b / 2 := by
      dsimp [b,L]
      rw [pow_succ (Nat.log 2 N : ℝ), pow_succ (2:ℝ) (k+1)]
      ring
    _ ≤ E.card * b := by nlinarith [mul_le_mul_of_nonneg_right hcardR hb]
    _ = ∑ _e ∈ E, b := by simp
    _ ≤ ∑ e ∈ E, count k (N-2^e) := Finset.sum_le_sum hall
    _ ≤ count (k+1) N := lift N (by omega)

end ThirteenPowerCounts

open Finset Goldbach.Linnik

namespace ThirteenPowerCounts

private noncomputable def pairWeight (N s : ℕ) : ℝ :=
  ∑ p ∈ (Icc 2 N).filter Nat.Prime, ∑ q ∈ (Icc 2 N).filter Nat.Prime,
    if p + q + s = N then Real.log p * Real.log q else 0

private lemma pairWeight_nonneg (N s : ℕ) : 0 ≤ pairWeight N s := by
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  have hp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hq' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  split
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
  · exact le_rfl

private lemma frozen_count (k N : ℕ) : count k N =
    ∑ v : Fin k → Fin (Nat.log 2 N + 1), pairWeight N (∑ i, 2 ^ (v i : ℕ)) := by
  classical
  let P := (Icc 2 N).filter Nat.Prime
  have hterm (p q : ℕ) :
      Real.log p * Real.log q *
        (((univ : Finset (Fin k → Fin (Nat.log 2 N + 1))).filter
          (fun v => p+q+∑ i, 2 ^ (v i : ℕ) = N)).card : ℝ) =
      ∑ v : Fin k → Fin (Nat.log 2 N + 1),
        if p+q+∑ i, 2 ^ (v i : ℕ) = N then Real.log p * Real.log q else 0 := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  unfold count
  simp_rw [hterm]
  change (∑ p ∈ P, ∑ q ∈ P, ∑ v : Fin k → Fin (Nat.log 2 N + 1), _) = _
  calc
    _ = ∑ p ∈ P, ∑ v : Fin k → Fin (Nat.log 2 N + 1), ∑ q ∈ P,
          if p+q+∑ i, 2 ^ (v i : ℕ) = N then Real.log p * Real.log q else 0 := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

private lemma primeWeight_le_pairWeight (N s : ℕ) : primeWeight (N - s) ≤ pairWeight N s := by
  classical
  let F := (Icc 1 (N-s-1)).filter (fun p => p.Prime ∧ (N-s-p).Prime)
  let P := (Icc 2 N).filter Nat.Prime
  have sub : F ⊆ P := by
    intro p hp
    obtain ⟨hI,hp',_⟩ := mem_filter.mp hp
    have hpN := (mem_Icc.mp hI).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le, by omega⟩,hp'⟩
  let f := fun p q : ℕ => if p+q+s=N then Real.log p * Real.log q else 0
  have hnonneg (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) : 0 ≤ f p q := by
    have hp' := (mem_filter.mp hp).2.two_le
    have hq' := (mem_filter.mp hq).2.two_le
    unfold f
    split
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
    · exact le_rfl
  change (∑ p ∈ F, Real.log p * Real.log (N - s - p : ℕ)) ≤ ∑ p ∈ P, ∑ q ∈ P, f p q
  calc
    _ ≤ ∑ p ∈ F, ∑ q ∈ P, f p q := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hI,hp',hq'⟩ := mem_filter.mp hp
      have hpos := hq'.two_le
      have hq : N-s-p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, by omega⟩, hq'⟩
      have heq : p+(N-s-p)+s=N := by omega
      simpa [f, heq] using
        (Finset.single_le_sum (f := f p) (fun q h => hnonneg p q (sub hp) h) hq)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => sum_nonneg (fun q hq => hnonneg p q hp hq))

private lemma primeCount_le_count (k N : ℕ) (hL : ell N ≤ Nat.log 2 N) :
    primeCount N k ≤ count k N := by
  classical
  let emb : (Fin k → Fin (ell N)) ↪ (Fin k → Fin (Nat.log 2 N + 1)) :=
    ⟨fun t i => ⟨(t i).val+1, by have := (t i).isLt; omega⟩,
      by
        intro t u h
        funext i
        apply Fin.ext
        simpa using congrArg Fin.val (congrFun h i)⟩
  let f := fun v : Fin k → Fin (Nat.log 2 N+1) => pairWeight N (∑ i, 2 ^ (v i : ℕ))
  rw [frozen_count]
  calc
    primeCount N k ≤ ∑ t : Fin k → Fin (ell N), f (emb t) :=
      Finset.sum_le_sum (fun t _ => primeWeight_le_pairWeight N (powSum t))
    _ = ∑ v ∈ Finset.univ.map emb, f v := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
      pairWeight_nonneg N _)

end ThirteenPowerCounts
open Real Filter
open scoped Topology

namespace ThirteenPowerCounts

private lemma five_lower_of_bounds
    (hell : ∀ N : ℕ, 3 ≤ N → (ell N : ℝ) ≤ Real.log N / Real.log 2)
    (hratio : Tendsto (fun N : ℕ => (ell N : ℝ) / Real.log N) atTop (𝓝 (1 / Real.log 2)))
    (hfive : ∃ M : ℕ, ∀ N ≥ M, Even N →
      (1 / 2 : ℝ) * ((N : ℝ) * (ell N : ℝ)^5) ≤ primeCount N 5) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      c * (N : ℝ) * (Nat.log 2 N : ℝ)^5 ≤ count 5 N := by
  obtain ⟨M,hM⟩ := hfive
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1 / Real.log 2) / 2 < 1 / Real.log 2 := by
    have hpos : 0 < 1 / Real.log 2 := by positivity
    linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hratio.eventually_const_lt hhalf)
  refine ⟨1/64, by norm_num, max 3 (max K M), ?_⟩
  intro N hN he
  have hN3 : 3 ≤ N := by omega
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have lower := (lt_div_iff₀ hlog).mp (hK N (by omega))
  have hL : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb N 2
  have hsmall : (Nat.log 2 N : ℝ) ≤ 2 * (ell N : ℝ) := by
    calc
      _ ≤ Real.log N / Real.log 2 := hL
      _ = 2 * (((1 / Real.log 2) / 2) * Real.log N) := by ring
      _ ≤ 2 * (ell N : ℝ) := by linarith only [lower]
  have hupper : ell N ≤ Nat.log 2 N := by
    rw [← Real.natFloor_logb_natCast 2 N]
    apply Nat.le_floor
    simpa [Real.logb] using hell N hN3
  have hpow : (Nat.log 2 N : ℝ)^5 ≤ 32 * (ell N : ℝ)^5 := by
    have h := pow_le_pow_left₀ (by positivity) hsmall 5
    norm_num [mul_pow] at h
    exact h
  calc
    (1/64 : ℝ) * N * (Nat.log 2 N : ℝ)^5 ≤ (1/64 : ℝ) * N * (32 * (ell N : ℝ)^5) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (1/2 : ℝ) * ((N : ℝ) * (ell N : ℝ)^5) := by ring
    _ ≤ primeCount N 5 := hM N (by omega) he
    _ ≤ count 5 N := primeCount_le_count 5 N hupper

end ThirteenPowerCounts

namespace ThirteenPowerCounts

theorem five_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      c * (N : ℝ) * (Nat.log 2 N : ℝ)^5 ≤ count 5 N := by
  obtain ⟨hh,hp,hs,ht⟩ := Goldbach.lk5_inputs
  exact five_lower_of_bounds
    Goldbach.Linnik.Deviation.ell_le
    Goldbach.Linnik.Deviation.ratio_tendsto
    (Goldbach.lk5_quantitative_of hh hp hs ht LFunction_eq_zero_re).2

end ThirteenPowerCounts

namespace ThirteenPowerCounts
theorem lower_of_five_le {k : ℕ} (hk : 5 ≤ k) : Lower k := by
  induction k, hk using Nat.le_induction with
  | base => exact five_lower
  | succ n hn ih => exact step_lower (k := n) ih (sum_count_sub_le n)
end ThirteenPowerCounts

private theorem normalized_power_result (k : ℕ) (base : ThirteenPowerCounts.Lower k) : (letI := Classical.propDecidable;
∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 16 ≤ N₀ ∧
  ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
    let L : ℕ := Nat.log 2 N;
    c * (N : ℝ) * ((L : ℝ) ^ k) ≤
      ∑ p₁ ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ p₂ ∈ (Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
            (((Finset.univ : Finset (Fin k → Fin (L + 1))).filter
                (fun v => p₁ + p₂ + ∑ i : Fin k, 2 ^ (v i : ℕ) = N)).card : ℝ)) := by
  classical
  obtain ⟨c,hc,T,hT⟩ := base
  refine ⟨c,max 16 T,hc,le_max_left ..,?_⟩
  intro N hN he
  have h := hT N ((le_max_right ..).trans hN) (even_iff_two_dvd.mpr he)
  dsimp only at *
  unfold ThirteenPowerCounts.count at h
  convert h using 1
  apply Finset.sum_congr (Finset.filter_congr_decidable ..)
  intro p hp
  apply Finset.sum_congr (Finset.filter_congr_decidable ..)
  intro q hq
  congr 1
  apply congrArg
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem Conjectures.Goldbach.HeathBrownPuchta2002ThirteenPowersQuantitative : (letI := Classical.propDecidable;
∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 16 ≤ N₀ ∧
  ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
    let L : ℕ := Nat.log 2 N;
    c * (N : ℝ) * ((L : ℝ) ^ 13) ≤
      ∑ p₁ ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ p₂ ∈ (Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
            (((Finset.univ : Finset (Fin 13 → Fin (L + 1))).filter
                (fun v => p₁ + p₂ + ∑ i : Fin 13, 2 ^ (v i : ℕ) = N)).card : ℝ)) := by
  exact normalized_power_result 13 (ThirteenPowerCounts.lower_of_five_le (by decide))
