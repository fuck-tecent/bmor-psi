import Mathlib
import Conjectures.BenGreen.U4Lower.Ball
import Conjectures.BenGreen.U4Lower.PolyDeg
import Conjectures.BenGreen.U4Lower.EncodeNorm
import Conjectures.BenGreen.U4Lower.EncodeCorr

open Finset

namespace U4LowerAux

open Classical
open Conjectures.BenGreen.U4Lower

noncomputable section

/-- Transport the `foldr` Gowers differencing operator along an additive equivalence. -/
lemma foldr_gowers_comp_addEquiv {V1 V2 : Type*} [AddCommGroup V1] [AddCommGroup V2]
    (e : V1 ≃+ V2) (F : V2 → ℂ) :
    ∀ (k : ℕ) (h : Fin k → V1) (v : V1),
      (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) (fun x => F (e x)) v =
      (List.ofFn (fun j => e (h j))).foldr (fun u g x => g x * star (g (x + u))) F (e v)
  | 0, h, v => by simp
  | k + 1, h, v => by
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons]
    rw [foldr_gowers_comp_addEquiv e F k (fun j => h j.succ) v,
        foldr_gowers_comp_addEquiv e F k (fun j => h j.succ) (v + h 0),
        map_add]

/-- Transport the total Gowers `U^{s+1}` sum along an additive equivalence. -/
lemma gowers_sum_comp_addEquiv {V1 V2 : Type*} [AddCommGroup V1] [AddCommGroup V2]
    [Fintype V1] [Fintype V2] (e : V1 ≃+ V2) (s : ℕ) (F : V2 → ℂ)
    [Fintype (Fin (s + 1) → V1)] [Fintype (Fin (s + 1) → V2)] :
    (∑ x : V1, ∑ h : Fin (s + 1) → V1,
        (List.ofFn h).foldr (fun u g z => g z * star (g (z + u))) (fun z => F (e z)) x) =
      ∑ y : V2, ∑ h : Fin (s + 1) → V2,
        (List.ofFn h).foldr (fun u g z => g z * star (g (z + u))) F y := by
  have hterm : ∀ x : V1,
      (∑ h : Fin (s + 1) → V1,
        (List.ofFn h).foldr (fun u g z => g z * star (g (z + u))) (fun z => F (e z)) x) =
      ∑ h : Fin (s + 1) → V2,
        (List.ofFn h).foldr (fun u g z => g z * star (g (z + u))) F (e x) := by
    intro x
    let eH : (Fin (s + 1) → V1) ≃ (Fin (s + 1) → V2) := Equiv.piCongrRight fun _ => e.toEquiv
    rw [← Equiv.sum_comp eH]
    refine Finset.sum_congr rfl fun h _ => foldr_gowers_comp_addEquiv e F (s + 1) h x
  simp_rw [hterm]
  exact Equiv.sum_comp e.toEquiv (fun y : V2 =>
    ∑ h : Fin (s + 1) → V2, (List.ofFn h).foldr (fun u g z => g z * star (g (z + u))) F y)

/-- Explicit `ZMod p`-linear equivalence between `Fin (n + (s - 1) * n * R) → ZMod p`
and `EncX p n × EncZ p s n R`. -/
def encLinearEquiv (p s n R : ℕ) :
    (Fin (n + (s - 1) * n * R) → ZMod p) ≃ₗ[ZMod p] (EncX p n × EncZ p s n R) :=
  let eZidx : (Fin (s - 1) × Fin n) × Fin R ≃ Fin ((s - 1) * n * R) :=
    ((finProdFinEquiv (m := s - 1) (n := n)).prodCongr (Equiv.refl (Fin R))).trans
      (finProdFinEquiv (m := (s - 1) * n) (n := R))
  let eIdx : Fin n ⊕ ((Fin (s - 1) × Fin n) × Fin R) ≃ Fin (n + (s - 1) * n * R) :=
    ((Equiv.refl (Fin n)).sumCongr eZidx).trans finSumFinEquiv
  { toFun := fun v =>
      (fun i => v (eIdx (Sum.inl i)), fun j i r => v (eIdx (Sum.inr ((j, i), r))))
    invFun := fun xy k =>
      match eIdx.symm k with
      | Sum.inl i => xy.1 i
      | Sum.inr ((j, i), r) => xy.2 j i r
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun v => by
      funext k
      dsimp only
      cases h : eIdx.symm k with
      | inl i =>
        dsimp only
        have hk : eIdx (Sum.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
        rw [hk]
      | inr jir =>
        rcases jir with ⟨⟨j, i⟩, r⟩
        dsimp only
        have hk : eIdx (Sum.inr ((j, i), r)) = k := by rw [← h, Equiv.apply_symm_apply]
        rw [hk]
    right_inv := fun ⟨x, y⟩ => by
      refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => funext fun r => ?_)
      · simp [Equiv.symm_apply_apply]
      · simp [Equiv.symm_apply_apply] }

end
end U4LowerAux

theorem Conjectures.BenGreen.U4Lower : (by
  classical
  exact
    ∀ s : ℕ, 2 ≤ s → ∀ A : ℝ, 0 < A →
    A < (2 : ℝ)^s / Real.log (((s : ℝ)+2)^(s+2) / 4^(s+1)) →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → s < p → ∀ c : ℝ, 0 < c →
    ∃ (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (δ : ℝ), (∀ x, ‖f x‖ ≤ 1) ∧ 0 < δ ∧ δ ≤ 1 ∧
    let V := Fin n → ZMod p
    let D := fun h : Fin (s+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(s+1) : ℕ) ≤ ((((p : ℂ)^(n))^(s+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (s+1) → V, D h x).re ∧
    ∀ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s →
    ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ < c * δ^(A * Real.log p)) := by
  classical
  open Conjectures.BenGreen.U4Lower in
  intro s hs A_exp hA_pos hA_lt
  -- Step 1: Parameter setup: choose `q ∈ (0, 4^(s+1) / (s+2)^(s+2))` with `A * log(1/q) / 2^(s+1) < 1/2`.
  let Q_max : ℝ := (4 : ℝ) ^ (s + 1) / ((s : ℝ) + 2) ^ (s + 2)
  have hs2_ge4 : (4 : ℝ) ≤ (s : ℝ) + 2 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hQ_pos : 0 < Q_max := by positivity
  have hinvQ_ge4 : (4 : ℝ) ≤ ((s : ℝ) + 2) ^ (s + 2) / (4 : ℝ) ^ (s + 1) := by
    have hpow : (4 : ℝ) ^ (s + 1) ≤ ((s : ℝ) + 2) ^ (s + 1) :=
      pow_le_pow_left₀ (by norm_num) hs2_ge4 (s + 1)
    have hmul : (4 : ℝ) * (4 : ℝ) ^ (s + 1) ≤ ((s : ℝ) + 2) ^ (s + 2) := by
      conv_rhs => rw [pow_succ']
      exact mul_le_mul hs2_ge4 hpow (by positivity) (by positivity)
    exact (le_div_iff₀ (by positivity)).mpr hmul
  have hQ_lt1 : Q_max < 1 := by
    have h1 : Q_max ≤ 1 / 4 := by
      simp only [Q_max]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (s + 1))).mp hinvQ_ge4
      linarith
    linarith
  have hinvQ_eq : 1 / Q_max = ((s : ℝ) + 2) ^ (s + 2) / (4 : ℝ) ^ (s + 1) := by
    simp only [Q_max, one_div_div]
  have hlog_invQ_pos : 0 < Real.log (1 / Q_max) := by
    rw [hinvQ_eq]
    exact Real.log_pos (by linarith)
  have h2s1_pos : (0 : ℝ) < (2 : ℝ) ^ (s + 1) := by positivity
  have hA_mul_lt : A_exp * Real.log (1 / Q_max) / (2 : ℝ) ^ (s + 1) < 1 / 2 := by
    rw [hinvQ_eq] at hlog_invQ_pos ⊢
    have h1 : A_exp * Real.log (((s : ℝ) + 2) ^ (s + 2) / (4 : ℝ) ^ (s + 1)) < (2 : ℝ) ^ s :=
      (lt_div_iff₀ hlog_invQ_pos).mp hA_lt
    rw [div_lt_iff₀ h2s1_pos]
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ s := by rw [pow_succ]; ring
    linarith
  let gap : ℝ := 1 / 2 - A_exp * Real.log (1 / Q_max) / (2 : ℝ) ^ (s + 1)
  have hgap_pos : 0 < gap := by simp only [gap]; linarith
  let η : ℝ := gap * (2 : ℝ) ^ (s + 1) / (2 * A_exp)
  have hη_pos : 0 < η := by positivity
  let q : ℝ := Q_max * Real.exp (-η)
  have hq_pos : 0 < q := by positivity
  have hq_lt_Q : q < Q_max := by
    have hexp_lt1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc q = Q_max * Real.exp (-η) := rfl
      _ < Q_max * 1 := mul_lt_mul_of_pos_left hexp_lt1 hQ_pos
      _ = Q_max := mul_one _
  have hq_lt1 : q < 1 := lt_trans hq_lt_Q hQ_lt1
  have hlog_q : Real.log (1 / q) = Real.log (1 / Q_max) + η := by
    have h1 : 1 / q = (1 / Q_max) * Real.exp η := by
      simp only [q, one_div, mul_inv, Real.exp_neg, inv_inv]
    rw [h1, Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
  let θ : ℝ := 1 / 2 - A_exp * Real.log (1 / q) / (2 : ℝ) ^ (s + 1)
  have hθ_pos : 0 < θ := by
    have hcalc : A_exp * Real.log (1 / q) / (2 : ℝ) ^ (s + 1) =
        A_exp * Real.log (1 / Q_max) / (2 : ℝ) ^ (s + 1) + gap / 2 := by
      rw [hlog_q, mul_add, add_div]
      congr 1
      simp only [η]
      field_simp [hA_pos.ne', h2s1_pos.ne']
    simp only [θ, gap] at hcalc ⊢
    linarith
  -- Step 2: Obtain `p₀_ball` from `exists_good_graph (s + 1)` and pick `p₀` large enough that `8 ≤ p^θ`.
  have hq_ball : q < (4 : ℝ) ^ (s + 1) / (((s + 1 : ℕ) : ℝ) + 1) ^ ((s + 1) + 1) := by
    have heq : (((s + 1 : ℕ) : ℝ) + 1) = (s : ℝ) + 2 := by push_cast; ring
    rw [heq]
    exact hq_lt_Q
  obtain ⟨p₀_ball, hp₀_ball⟩ := exists_good_graph (s + 1) (by omega) q hq_pos hq_ball
  let p₀ : ℕ := max p₀_ball (Nat.ceil (Real.exp (Real.log 8 / θ)) + 2)
  refine ⟨p₀, fun p hp_prime hp_ge hsp c hc_pos => ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.out.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.out.two_le
  have hp_ball : p₀_ball ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_theta : (8 : ℝ) ≤ (p : ℝ) ^ θ := by
    have h1 : Real.exp (Real.log 8 / θ) ≤ (p : ℝ) := by
      have h2 : Nat.ceil (Real.exp (Real.log 8 / θ)) ≤ p := by
        have := le_trans (le_max_right _ _) hp_ge; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
    have h2 : Real.log 8 / θ ≤ Real.log (p : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 : Real.log 8 ≤ Real.log (p : ℝ) * θ := by
      have := (div_le_iff₀ hθ_pos).mp h2
      linarith
    rw [Real.rpow_def_of_pos hp_pos]
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (p : ℝ) * θ) := Real.exp_le_exp.mpr h3
  -- Step 3: Choose `n ≥ max n₀ 1` large enough that `3 * (1 / 2)^n < c`.
  obtain ⟨n₀, hn₀⟩ := hp₀_ball p hp_ball
  have htend_half : Filter.Tendsto (fun k : ℕ => (3 : ℝ) * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (3 : ℝ)
  have hev_n := (htend_half.eventually (Iio_mem_nhds hc_pos)).and (Filter.eventually_ge_atTop (max n₀ 1))
  rw [Filter.eventually_atTop] at hev_n
  obtain ⟨n, hn_spec⟩ := hev_n
  obtain ⟨hc_n, hn_ge⟩ := hn_spec n le_rfl
  have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn_ge
  obtain ⟨A_set, g, hcubes, hinter⟩ := hn₀ n hn_n0
  -- Step 4: Obtain `R ≥ 1` and the correlation bound for `s = 2` vs `s ≥ 3`.
  obtain ⟨R, _hR1, hcorr_enc⟩ : ∃ R : ℕ, 1 ≤ R ∧
      ∀ (ψ' : EncX p n × EncZ p s n R → ZMod p), IsPolyDeg s ψ' →
        ‖(Fintype.card (EncX p n × EncZ p s n R) : ℂ)⁻¹ *
          ∑ xy : EncX p n × EncZ p s n R, encFun s n R A_set g xy * eChar (-(ψ' xy))‖ ≤
          (3 : ℝ) * (4 / Real.sqrt (p : ℝ)) ^ n := by
    by_cases hs2 : s = 2
    · subst hs2
      refine ⟨1, le_rfl, fun ψ' hψ' => ?_⟩
      have h1 := encFun_corr_s2 hn1 A_set g hinter ψ' hψ'
      linarith [show (0 : ℝ) ≤ (4 / Real.sqrt (p : ℝ)) ^ n by positivity]
    · have hs3 : 3 ≤ s := by omega
      obtain ⟨R, hR1, hcorr⟩ := encFun_corr_s_ge3 (p := p) (s := s) (n := n) hs3 hsp hn1
      refine ⟨R, hR1, fun ψ' hψ' => ?_⟩
      have h1 := hcorr A_set g hinter ψ' hψ'
      have h2 : (2 : ℝ) / (p : ℝ) ^ n ≤ 2 * (4 / Real.sqrt (p : ℝ)) ^ n := by
        have hsqrt_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
          have : Real.sqrt (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
            rw [Real.sq_sqrt hp_pos.le]; nlinarith
          nlinarith [Real.sqrt_nonneg (p : ℝ)]
        have hbase : (1 : ℝ) / (p : ℝ) ≤ 4 / Real.sqrt (p : ℝ) := by
          rw [div_le_div_iff₀ hp_pos (Real.sqrt_pos.mpr hp_pos)]
          linarith
        have hpow : (1 / (p : ℝ)) ^ n ≤ (4 / Real.sqrt (p : ℝ)) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
        rw [one_div, inv_pow] at hpow
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      linarith
  -- Step 5: Assemble `(N, f, δ)` on `Fin N → ZMod p` via `encLinearEquiv p s n R`!
  let N : ℕ := n + (s - 1) * n * R
  let e : (Fin N → ZMod p) ≃ₗ[ZMod p] (EncX p n × EncZ p s n R) := U4LowerAux.encLinearEquiv p s n R
  let f : (Fin N → ZMod p) → ℂ := fun v => encFun s n R A_set g (e v)
  let δ : ℝ := (q ^ n) ^ (((2 ^ (s + 1) : ℕ) : ℝ)⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (pow_pos hq_pos n) _
  have hδ_le1 : δ ≤ 1 := by
    have hqn_le1 : q ^ n ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
    exact Real.rpow_le_one (pow_nonneg hq_pos.le n) hqn_le1 (by positivity)
  have hδ_pow : δ ^ (2 ^ (s + 1) : ℕ) = q ^ n := by
    simp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (pow_nonneg hq_pos.le n),
      inv_mul_cancel₀ (by positivity : ((2 ^ (s + 1) : ℕ) : ℝ) ≠ 0), Real.rpow_one]
  have hcard_eq : Fintype.card (EncX p n × EncZ p s n R) = p ^ N := by
    rw [← Fintype.card_congr e.toEquiv]
    simp [ZMod.card]
  refine ⟨N, f, δ, fun v => encFun_norm_le_one s n R A_set g (e v), hδ_pos, hδ_le1, ?_, ?_⟩
  · -- Gowers `U^{s+1}` norm lower bound: `δ^(2^(s+1)) = q^n ≤ ...`
    dsimp only
    rw [hδ_pow]
    have hf_eq : f = fun z => encFun s n R A_set g (e.toAddEquiv z) := rfl
    have hsum_eq := U4LowerAux.gowers_sum_comp_addEquiv e.toAddEquiv s (encFun s n R A_set g)
    rw [hf_eq, hsum_eq]
    have hcard_c : (Fintype.card (EncX p n × EncZ p s n R) : ℂ) = (p : ℂ) ^ N := by
      exact_mod_cast hcard_eq
    rw [← hcard_c]
    exact encFun_gowers_norm_ge hs A_set g q hcubes
  · -- Degree-`≤ s` polynomial correlation upper bound: `< c * δ^(A * log p)`
    intro ψ hψ_deg
    let ψ' : EncX p n × EncZ p s n R → ZMod p := fun xy => MvPolynomial.eval (e.symm xy) ψ
    have hψ'_deg : IsPolyDeg s ψ' :=
      isPolyDeg_comp_linear e.symm.toLinearMap
        (isPolyDeg_mono hψ_deg (isPolyDeg_mvPolynomial_eval ψ))
    have hcorr_eq : ((p : ℂ) ^ N)⁻¹ * ∑ x : Fin N → ZMod p, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ)) =
        (Fintype.card (EncX p n × EncZ p s n R) : ℂ)⁻¹ *
          ∑ xy : EncX p n × EncZ p s n R, encFun s n R A_set g xy * eChar (-(ψ' xy)) := by
      have hcard_c : (Fintype.card (EncX p n × EncZ p s n R) : ℂ) = (p : ℂ) ^ N := by
        exact_mod_cast hcard_eq
      rw [hcard_c]; congr 1
      rw [← Equiv.sum_comp e.toEquiv.symm]
      refine Finset.sum_congr rfl fun xy _ => ?_
      change encFun s n R A_set g (e (e.symm xy)) * ZMod.stdAddChar (-(MvPolynomial.eval (e.symm xy) ψ)) =
        encFun s n R A_set g xy * eChar (-(ψ' xy))
      rw [e.apply_symm_apply]
    rw [hcorr_eq]
    have hcorr_le := hcorr_enc ψ' hψ'_deg
    -- Compare `3 * (4 / √p)^n` with `c * δ^(A_exp * log p)`!
    have hδ_rpow : δ ^ (A_exp * Real.log (p : ℝ)) = ((p : ℝ) ^ (-(1 / 2 - θ))) ^ n := by
      have hlog_δ : Real.log δ = -((n : ℝ) * Real.log (1 / q) / (2 : ℝ) ^ (s + 1)) := by
        simp only [δ]
        rw [Real.log_rpow (pow_pos hq_pos n), Real.log_pow]
        have hq_inv : Real.log q = -Real.log (1 / q) := by
          rw [one_div, Real.log_inv, neg_neg]
        rw [hq_inv, Nat.cast_pow, Nat.cast_ofNat]
        ring
      have h1 : Real.log δ * (A_exp * Real.log (p : ℝ)) =
          (n : ℝ) * (Real.log (p : ℝ) * (-(1 / 2 - θ))) := by
        rw [hlog_δ]
        have hθ_eq : 1 / 2 - θ = A_exp * Real.log (1 / q) / (2 : ℝ) ^ (s + 1) := by
          simp only [θ]; ring
        rw [hθ_eq]; ring
      rw [Real.rpow_def_of_pos hδ_pos, h1, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (Real.rpow_pos_of_pos hp_pos _), Real.log_rpow hp_pos]
      congr 1; ring
    have hbase_le : 4 / Real.sqrt (p : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 - θ)) := by
      have hsqrt_eq : Real.sqrt (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (p : ℝ)
      rw [hsqrt_eq, div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
      have hsplit : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (p : ℝ) ^ (-θ) * (p : ℝ) ^ (-(1 / 2 - θ)) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      have h4le : (4 : ℝ) * (p : ℝ) ^ (-θ) ≤ 1 / 2 := by
        rw [Real.rpow_neg hp_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hp_pos θ)]
        linarith
      exact mul_le_mul_of_nonneg_right h4le (Real.rpow_pos_of_pos hp_pos _).le
    have hδ_rpow_pos : 0 < δ ^ (A_exp * Real.log (p : ℝ)) := Real.rpow_pos_of_pos hδ_pos _
    calc ‖(Fintype.card (EncX p n × EncZ p s n R) : ℂ)⁻¹ *
            ∑ xy : EncX p n × EncZ p s n R, encFun s n R A_set g xy * eChar (-(ψ' xy))‖
        ≤ (3 : ℝ) * (4 / Real.sqrt (p : ℝ)) ^ n := hcorr_le
      _ ≤ (3 : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 - θ))) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le n) (by norm_num)
      _ = ((3 : ℝ) * (1 / 2 : ℝ) ^ n) * δ ^ (A_exp * Real.log (p : ℝ)) := by
          rw [mul_pow, hδ_rpow]; ring
      _ < c * δ ^ (A_exp * Real.log (p : ℝ)) := mul_lt_mul_of_pos_right hc_n hδ_rpow_pos
