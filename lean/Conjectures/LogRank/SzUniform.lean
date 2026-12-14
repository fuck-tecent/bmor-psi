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
private theorem sz_rank_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (h : M.rank = 0) : M = 0 := by
  have hr := Submodule.finrank_eq_zero.mp h
  have hv : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp hr
  ext i j
  have ht := LinearMap.congr_fun hv (Pi.single j 1)
  have hj := congrFun ht i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hj

private lemma uniform_mass {α : Type} (S : Finset α) (r : ℝ) :
    (∑ _i ∈ S, (1 : ℝ) / r) = S.card / r := by
  simp [nsmul_eq_mul, div_eq_mul_inv]

theorem Conjectures.LogRank.SzUniform :
  (by
  classical
  exact
    (∃ d : ℕ, 0 < d ∧ ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(C * (Real.log (2*(M.rank : ℝ)))^d)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ x ∈ A,
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    2*(∑ i ∈ Finset.range D, μ i) ≤ ∑ j ∈ B, q j)
    → (by
      classical
      exact
        ∃ C d : ℕ, 0 < C ∧ 0 < d ∧
        ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
        ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
        ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v)) := by
  classical
  intro h
  obtain ⟨d, hd, C, hC, h⟩ := h
  let K : ℝ := C * 2^d + 3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨E, hE⟩ := exists_nat_gt (K / Real.log 2)
  have hK : K ≤ E * Real.log 2 := ((div_lt_iff₀ hl2).mp hE).le
  have hEpos : 0 < E := by
    by_contra! hx
    have he0 : E = 0 := by omega
    rw [he0, Nat.cast_zero, zero_mul] at hK
    have : 0 < K := by dsimp [K]; positivity
    linarith
  refine ⟨E, d, hEpos, hd, ?_⟩
  intro m n M hm hn hM
  by_cases hr : 1 ≤ M.rank
  swap
  · have he : M.rank = 0 := by omega
    have hz := sz_rank_zero M he
    refine ⟨univ, univ, ?_, 0, ?_⟩
    · simpa using Nat.le_mul_of_pos_right (m*n) (by positivity : 0 < 2 ^ (E * (1 + Nat.log 2 M.rank)^d))
    · intro i _ j _
      simp [hz]
  let p : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  let q : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp (i : Fin m) : 0 ≤ p i := by dsimp [p]; positivity
  have hq (j : Fin n) : 0 ≤ q j := by dsimp [q]; positivity
  have hp' : ∑ i, p i = 1 := by
    unfold p
    rw [uniform_mass, card_univ, Fintype.card_fin, div_self hm0.ne']
  have hq' : ∑ j, q j = 1 := by
    unfold q
    rw [uniform_mass, card_univ, Fintype.card_fin, div_self hn0.ne']
  obtain ⟨A, B, hAB, x, hx, hbudget⟩ := h m n M hm hn hM hr p q hp hq hp' hq'
  let pm := ∑ i ∈ A, p i
  let qm := ∑ j ∈ B, q j
  have hpm : 0 ≤ pm := sum_nonneg (fun i _ => hp i)
  have hqm : 0 < qm := by
    by_contra! hh
    exact (not_lt_of_ge (hAB.trans (mul_nonpos_of_nonneg_of_nonpos hpm hh))) (Real.exp_pos _)
  let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
  let ev (j : Fin n) : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.val j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨S, hSB, hSQ, hS⟩ := sparse_survivors ev B q hq hqm hbudget
  have hrows (i : Fin m) (hi : i ∈ A) (j : Fin n) (hj : j ∈ S) : M i j = M x j := by
    let v : V := ⟨fun j => M i j - M x j, Submodule.subset_span ⟨i,hi,rfl⟩⟩
    exact sub_eq_zero.mp (hS j hj v)
  let S₀ := S.filter (fun j => M x j = 0)
  let S₁ := S.filter (fun j => M x j ≠ 0)
  have hsplit : (∑ j ∈ S₀,q j) + ∑ j ∈ S₁,q j = ∑ j ∈ S,q j :=
    sum_filter_add_sum_filter_not S (fun j => M x j = 0) q
  have hmono : ∃ T : Finset (Fin n), qm/8 ≤ (∑ j ∈ T, q j) ∧
      ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ T, M i j = a := by
    by_cases hs : qm/8 ≤ ∑ j ∈ S₀, q j
    · refine ⟨S₀, hs, 0, ?_⟩
      intro i hi j hj
      exact (hrows i hi j (mem_filter.mp hj).1).trans (mem_filter.mp hj).2
    · refine ⟨S₁, by linarith only [hSQ, hs, hsplit], 1, ?_⟩
      intro i hi j hj
      exact (hrows i hi j (mem_filter.mp hj).1).trans
        ((hM x j).resolve_left (mem_filter.mp hj).2)
  obtain ⟨T, hT, a, ha⟩ := hmono
  refine ⟨A, T, ?_, a, ha⟩
  let L : ℕ := 1 + Nat.log 2 M.rank
  let Q : ℝ := Real.log (2*(M.rank : ℝ))
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hL1r : 1 ≤ (L : ℝ) := by exact_mod_cast hL1
  have hLpos : 0 < (L:ℝ) := by linarith
  have hrp : 0 < (M.rank : ℝ) := by exact_mod_cast hr
  have hlogr : Real.log (M.rank : ℝ) ≤ (L:ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.strictMonoOn_log.monotoneOn hrp (by change 0 < (2:ℝ)^L; positivity)
    have hv : M.rank < 2^L := by
      dsimp [L]
      rw [Nat.add_comm]
      exact Nat.lt_pow_succ_log_self (by decide) _
    exact_mod_cast hv.le
  have hl21 : Real.log 2 ≤ 1 := by
    have hx := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hQ : Q ≤ 2 * (L:ℝ) := by
    dsimp [Q]
    rw [Real.log_mul (by norm_num) hrp.ne']
    have h₁ : (L:ℝ) * Real.log 2 ≤ L := by nlinarith only [hL1r, hl21]
    linarith
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    apply Real.log_nonneg
    have hv : 1 ≤ (M.rank : ℝ) := by exact_mod_cast hr
    linarith
  have hexp : C * Q^d + 3 * Real.log 2 ≤ ((E * L^d : ℕ) : ℝ) * Real.log 2 := by
    have hpow : Q^d ≤ (2*(L:ℝ))^d := pow_le_pow_left₀ hQ0 hQ d
    rw [mul_pow] at hpow
    have he₁ : C * Q^d ≤ (C * 2^d) * (L:ℝ)^d := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow hC.le
    have he₂ : (3:ℝ) * Real.log 2 ≤ 3 * (L:ℝ)^d := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hl21.trans (one_le_pow₀ hL1r)
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_comm ((L:ℝ)^d), ← mul_assoc]
    calc
      _ ≤ K * (L:ℝ)^d := by dsimp [K]; rw [add_mul]; exact add_le_add he₁ he₂
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  have hexp' : ((2 ^ (E * L^d) : ℕ) : ℝ)⁻¹ ≤ Real.exp (-(C*Q^d))/8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have e : (2:ℝ) ^ (E*L^d) = Real.exp (((E*L^d:ℕ):ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2:ℝ))]
    rw [e, ← Real.exp_neg]
    have h8 : Real.exp (3*Real.log 2) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2:ℝ))]
      norm_num
    rw [← h8, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [hexp])
  have hbound : ((2 ^ (E * L^d) : ℕ) : ℝ)⁻¹ ≤
      (A.card / (m:ℝ)) * (T.card / (n:ℝ)) := by
    calc
      _ ≤ Real.exp (-(C*Q^d))/8 := hexp'
      _ ≤ pm*qm/8 := div_le_div_of_nonneg_right hAB (by norm_num)
      _ ≤ pm * (∑ j ∈ T, q j) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hT hpm
      _ = _ := by simp only [pm, p, q, uniform_mass]
  have hd0 : 0 < ((2^(E * L^d) : ℕ) : ℝ) := by positivity
  rw [← one_div, div_mul_div_comm] at hbound
  have hc := (div_le_div_iff₀ hd0 (mul_pos hm0 hn0)).mp hbound
  change m*n ≤ A.card*T.card*2^(E*L^d)
  have hcast : (m:ℝ)*(n:ℝ) ≤ (A.card:ℝ)*(T.card:ℝ)*((2^(E*L^d):ℕ):ℝ) := by simpa only [one_mul] using hc
  exact_mod_cast hcast

