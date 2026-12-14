import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

private theorem sparse_survivors {J : Type} [DecidableEq J] {V : Type}
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (ev : J → V →ₗ[ℝ] ℝ) (B : Finset J) (q : J → ℝ)
    (hq : ∀ j, 0 ≤ q j)
    (hm : 0 < ∑ j ∈ B, q j)
    (hbudget : 2 * (∑ i ∈ range (Module.finrank ℝ V),
      sInf {t : ℝ | i < Module.finrank ℝ
        (Submodule.span ℝ {v : V | (∑ j ∈ B.filter (fun j => ev j v ≠ 0), q j) ≤ t})})
      ≤ ∑ j ∈ B, q j) :
    ∃ S ⊆ B, (∑ j ∈ B, q j) / 4 ≤ ∑ j ∈ S, q j ∧ ∀ j ∈ S, ∀ v, ev j v = 0 := by
  classical
  let h : V → ℝ := fun v => ∑ j ∈ B.filter (fun j => ev j v ≠ 0), q j
  let R : ℝ → ℕ := fun t => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
  let μ : ℕ → ℝ := fun i => sInf {t : ℝ | i < R t}
  let D := Module.finrank ℝ V
  let W := ∑ j ∈ B, q j
  let ε := W / (4 * ((D : ℝ) + 1))
  change 2 * (∑ i ∈ range D, μ i) ≤ W at hbudget
  have hpos : 0 < ε := div_pos hm (by positivity)
  have hn (v : V) : 0 ≤ h v := sum_nonneg (fun j _ => hq j)
  have hupper (v : V) : h v ≤ W :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hq j)
  have htop : R W = D := by
    change Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ W}) = D
    rw [show {v : V | h v ≤ W} = Set.univ by ext v; simp [hupper],
      Submodule.span_univ, finrank_top]
  have step : ∀ k ≤ D, ∃ (F : Submodule ℝ V) (S : Finset J),
      Module.finrank ℝ F = k ∧ S ⊆ B ∧
      W - (∑ i ∈ range k, (μ i + ε)) ≤ ∑ j ∈ S, q j ∧
      ∀ j ∈ S, ∀ v ∈ F, ev j v = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⊥, B, by simp, Subset.rfl, by simp [W], ?_⟩
      intro j hj v hv
      have hv' : v = 0 := (Submodule.mem_bot ℝ).mp hv
      simp [hv']
    | succ k ih =>
      intro hk
      obtain ⟨F, S, hF, hSB, hS, hvanish⟩ := ih (by omega)
      have hne : {t : ℝ | k < R t}.Nonempty := ⟨W, by change k < R W; rw [htop]; omega⟩
      obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne (show μ k < μ k + ε by linarith)
      have hv : ∃ v : V, h v ≤ t ∧ v ∉ F := by
        by_contra! hh
        have hle : Submodule.span ℝ {v : V | h v ≤ t} ≤ F :=
          Submodule.span_le.mpr hh
        have hdim := Submodule.finrank_mono hle
        change R t ≤ Module.finrank ℝ F at hdim
        change k < R t at ht
        omega
      obtain ⟨v, hvt, hvF⟩ := hv
      refine ⟨F ⊔ Submodule.span ℝ {v}, S.filter (fun j => ev j v = 0),
        by rw [Submodule.finrank_sup_span_singleton hvF,hF],
        (filter_subset _ _).trans hSB, ?_, ?_⟩
      · have hsplit := sum_filter_add_sum_filter_not S (fun j => ev j v = 0) q
        have hsmall : (∑ j ∈ S.filter (fun j => ev j v ≠ 0), q j) ≤ h v :=
          sum_le_sum_of_subset_of_nonneg (by
            intro j hj
            simp only [mem_filter] at hj ⊢
            exact ⟨hSB hj.1, hj.2⟩) (fun j _ _ => hq j)
        change k < R t at ht
        rw [sum_range_succ]
        linarith
      · intro j hj w hw
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
        rw [map_add, map_smul, hvanish j (mem_filter.mp hj).1 a ha, (mem_filter.mp hj).2]
        simp
  obtain ⟨F, S, hF, hSB, hS, hv⟩ := step D (le_refl D)
  have hFt : F = ⊤ := Submodule.eq_top_of_finrank_eq hF
  refine ⟨S, hSB, ?_, fun j hj v => hv j hj v (hFt ▸ Submodule.mem_top)⟩
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hS
  have herr : (D : ℝ) * ε ≤ W / 4 := by
    dsimp [ε]
    have hh : 0 < 4 * ((D : ℝ) + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hh]
    nlinarith only [show 0 ≤ W by linarith [hm]]
  linarith

theorem Conjectures.LogRank.SzQuarterTransfer : (
by
  classical
  exact
    (∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(C * Real.rpow (M.rank : ℝ) (1/4 : ℝ) * (Real.log (2*(M.rank : ℝ)))^7)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ x ∈ A,
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    2*(∑ i ∈ Finset.range D, μ i) ≤ ∑ j ∈ B, q j)
    → (∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(C * Real.rpow (M.rank : ℝ) (1/4 : ℝ) * (Real.log (2*(M.rank : ℝ)))^7)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = a)
) := by
  classical
  intro hex
  obtain ⟨C,hC,hCgood⟩ := hex
  let d : ℝ := (Real.log 2)^7
  have hd : 0 < d := pow_pos (Real.log_pos (by norm_num)) _
  let K : ℝ := Real.log 8 / d
  have hK : 0 < K := div_pos (Real.log_pos (by norm_num)) hd
  refine ⟨C+K, add_pos hC hK, ?_⟩
  intro m n M hm hn h01 hr p q hp hq hp1 hq1
  obtain ⟨A,B,hAB,x,hx,hbudget⟩ := hCgood m n M hm hn h01 hr p q hp hq hp1 hq1
  let r := (M.rank : ℝ)
  let T : ℝ := Real.rpow r (1/4 : ℝ) * (Real.log (2*r))^7
  have hr' : 1 ≤ r := by dsimp [r]; exact_mod_cast hr
  have hlog : Real.log 2 ≤ Real.log (2*r) :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) (by show 0 < 2*r; linarith) (by linarith)
  have hT : d ≤ T := by
    have hpow : 1 ≤ Real.rpow r (1/4 : ℝ) := Real.one_le_rpow hr' (by norm_num)
    have hlogpos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hlogpow : (Real.log 2)^7 ≤ (Real.log (2*r))^7 :=
      pow_le_pow_left₀ hlogpos hlog 7
    exact hlogpow.trans (by
      dsimp [T]
      exact le_mul_of_one_le_left (pow_nonneg (hlogpos.trans hlog) 7) hpow)
  have hKT : Real.log 8 ≤ K*T := by
    calc
      Real.log 8 = K*d := by dsimp [K]; exact (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ K*T := mul_le_mul_of_nonneg_left hT hK.le
  have hgain : Real.exp (-(C+K)*T) ≤ Real.exp (-C*T) / 8 := by
    rw [show -(C+K)*T = -C*T + -(K*T) by ring, Real.exp_add]
    calc
      _ ≤ Real.exp (-C*T) * Real.exp (-(Real.log 8)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hKT)) (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8), div_eq_mul_inv]
  let pm := ∑ i ∈ A, p i
  let qm := ∑ j ∈ B, q j
  change Real.exp (-(C * Real.rpow r (1/4 : ℝ) * (Real.log (2*r))^7)) ≤ pm * qm at hAB
  rw [mul_assoc] at hAB
  change Real.exp (-(C*T)) ≤ pm*qm at hAB
  have hpm : 0 ≤ pm := sum_nonneg (fun i _ => hp i)
  have hqm : 0 < qm := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hpm h).trans' hAB)) (Real.exp_pos _)
  let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
  let ev (j : Fin n) : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.val j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨S,hSB,hSQ,hS⟩ := sparse_survivors ev B q hq hqm hbudget
  have hrows (i : Fin m) (hi : i ∈ A) (j : Fin n) (hj : j ∈ S) : M i j = M x j := by
    let v : V := ⟨fun j => M i j - M x j, Submodule.subset_span ⟨i,hi,rfl⟩⟩
    exact sub_eq_zero.mp (hS j hj v)
  let S₀ := S.filter (fun j => M x j = 0)
  let S₁ := S.filter (fun j => M x j ≠ 0)
  have hsplit : (∑ j ∈ S₀,q j) + ∑ j ∈ S₁,q j = ∑ j ∈ S,q j :=
    sum_filter_add_sum_filter_not S (fun j => M x j = 0) q
  change ∃ A' B', Real.exp ( -((C+K) * Real.rpow r (1/4 : ℝ) * (Real.log (2*r))^7)) ≤
    (∑ i ∈ A', p i) * (∑ j ∈ B', q j) ∧ ∃ a : ℝ, ∀ i ∈ A', ∀ j ∈ B', M i j = a
  rw [mul_assoc, ← neg_mul]
  have hbase : Real.exp (-(C+K)*T) ≤ pm*(qm/8) := by
    apply hgain.trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa [neg_mul] using hAB) (by norm_num)
  by_cases hs : (qm/8) ≤ ∑ j ∈ S₀, q j
  · refine ⟨A, S₀, hbase.trans (mul_le_mul_of_nonneg_left hs hpm), 0, ?_⟩
    intro i hi j hj
    exact (hrows i hi j (mem_filter.mp hj).1).trans (mem_filter.mp hj).2
  · have hs' : (qm/8) ≤ ∑ j ∈ S₁, q j := by linarith
    refine ⟨A, S₁, hbase.trans (mul_le_mul_of_nonneg_left hs' hpm), 1, ?_⟩
    intro i hi j hj
    exact (hrows i hi j (mem_filter.mp hj).1).trans
      ((h01 x j).resolve_left (mem_filter.mp hj).2)

