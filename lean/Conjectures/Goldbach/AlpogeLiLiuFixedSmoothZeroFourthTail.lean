import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmDirichletZeroCount

namespace ZFT4
open Complex Filter Set DirichletCharacter GoldbachR581
open scoped Topology
noncomputable section

def eulerF {d : ℕ} (χ : DirichletCharacter ℂ d) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ)^(-s))

theorem eulerF_ne_zero {d N : ℕ} (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 0 < s.re) :
    eulerF χ N s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have ht : ‖(p : ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (by simpa)
  have hh := (mul_le_of_le_one_left (norm_nonneg ((p : ℂ)^(-s))) (χ.norm_le_one p)).trans_lt ht
  intro he
  rw [← norm_mul, ← sub_eq_zero.mp he, norm_one] at hh
  exact lt_irrefl _ hh

theorem eulerF_analytic {d N : ℕ} (χ : DirichletCharacter ℂ d) (s : ℂ) :
    AnalyticAt ℂ (eulerF χ N) s := by
  apply Differentiable.analyticAt
  intro t
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  fun_prop

theorem transfer {d N : ℕ} [NeZero d] [NeZero N] (hd : d ∣ N)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hr : 0 < s.re) (hs : s ≠ 1) :
    ((changeLevel hd χ).LFunction s = 0 ↔ χ.LFunction s = 0) ∧
    analyticOrderNatAt (changeLevel hd χ).LFunction s = analyticOrderNatAt χ.LFunction s := by
  have he := eulerF_ne_zero (N := N) χ hr
  constructor
  · rw [LFunction_changeLevel hd χ (.inr hs), mul_eq_zero]
    exact or_iff_left he
  · have hg : (changeLevel hd χ).LFunction =ᶠ[𝓝 s] χ.LFunction * eulerF χ N := by
      filter_upwards [eventually_ne_nhds hs] with z hz
      exact LFunction_changeLevel hd χ (.inr hz)
    simp only [analyticOrderNatAt, analyticOrderAt_congr hg,
      analyticOrderAt_mul (analyticAt_dirichletL_of_regular_parameter (.inl hs))
        (eulerF_analytic χ s), analyticOrderAt_eq_zero.mpr (Or.inr he), add_zero]

theorem count_le {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (hψ : ψ.IsPrimitive)
    {t : ℝ} (ht : 12 ≤ t) :
    ∃ Z : Finset ℂ, (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ t ∧ ψ.LFunction s = 0) ∧
      (((∑ ρ ∈ Z, analyticOrderNatAt ψ.LFunction ρ : ℕ) : ℝ)) ≤ t * Real.log (d * t) := by
  obtain ⟨Z, hZ, hb⟩ := Conjectures.Goldbach.GmDirichletZeroCount d ψ hψ t (by linarith)
  refine ⟨Z, hZ, ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hdt : 12 ≤ (d : ℝ) * t := by nlinarith
  have hℓ : 1 ≤ Real.log (d * t) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hpi := Real.pi_gt_three
  have he1 : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have hlog : Real.log (d * t / (2 * Real.pi * Real.exp 1)) ≤ Real.log (d * t) :=
    Real.log_le_log (by positivity) (div_le_self (by linarith) he1)
  have h1 := (abs_le.mp hb).2
  have htpi : t / Real.pi ≤ t / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hpi.le
  have hl0 : 0 ≤ Real.log (d * t / (2 * Real.pi * Real.exp 1)) ∨
      Real.log (d * t / (2 * Real.pi * Real.exp 1)) < 0 := le_or_gt _ _
  have hA : t / Real.pi * Real.log (d * t / (2 * Real.pi * Real.exp 1)) ≤
      t / 3 * Real.log (d * t) := by
    rcases hl0 with h | h
    · exact mul_le_mul htpi hlog h (by positivity)
    · have : t / Real.pi * Real.log (d * t / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
      have : 0 ≤ t / 3 * Real.log (d * t) := by positivity
      linarith
  nlinarith

theorem term_le {d : ℝ} (hd : 1 ≤ d) {T : ℝ} (hT : 1 ≤ T) (k : ℕ) :
    (2^(k+1)*T) * Real.log (d * (2^(k+1)*T)) / (2^k*T)^4 ≤
      2*(Real.log (d*T)+1)/T^3 * (1/4)^k := by
  set x : ℝ := 2^k with hxdef
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hL0 : 0 ≤ Real.log (d*T) := Real.log_nonneg (by nlinarith)
  have hsplit : Real.log (d * (2^(k+1)*T)) = Real.log (d*T) + (k+1) * Real.log 2 := by
    rw [show d * (2^(k+1)*T) = (d*T) * 2^(k+1) by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast; ring
  have hk : ((k:ℝ)+1) ≤ x := by
    have := Nat.lt_two_pow_self (n := k)
    have h2 : k + 1 ≤ 2^k := this
    rw [hxdef]; exact_mod_cast h2
  have hl2 := Real.log_two_lt_d9
  have hl2p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hℓ : Real.log (d * (2^(k+1)*T)) ≤ x * (Real.log (d*T) + 1) := by
    rw [hsplit]
    have : ((k:ℝ)+1) * Real.log 2 ≤ (k+1) := by
      have : 0 ≤ (k:ℝ)+1 := by positivity
      nlinarith
    nlinarith
  have h4 : (1/4:ℝ)^k = 1/x^2 := by
    rw [show x^2 = 4^k by rw [hxdef, ← pow_mul, mul_comm, pow_mul]; norm_num, one_div_pow]
  rw [h4, show (2:ℝ)^(k+1) = 2*x by rw [hxdef, pow_succ]; ring]
  rw [div_le_iff₀ (by positivity)]
  have : 2*(Real.log (d*T)+1)/T^3 * (1/x^2) * (x*T)^4 = 2*(Real.log (d*T)+1)*x^2*T := by
    field_simp
  rw [this]
  have hpos : 0 ≤ 2*x*T := by positivity
  calc 2*x*T * Real.log (d * (2*x*T)) ≤ 2*x*T * (x * (Real.log (d*T) + 1)) := by
        rw [← show (2:ℝ)^(k+1) = 2*x by rw [hxdef, pow_succ]; ring]
        rw [← show (2:ℝ)^(k+1) = 2*x by rw [hxdef, pow_succ]; ring] at hpos
        exact mul_le_mul_of_nonneg_left hℓ hpos
    _ = 2*(Real.log (d*T)+1)*x^2*T := by ring

theorem geom_le (n : ℕ) : ∑ k ∈ Finset.range n, (1/4:ℝ)^k ≤ 4/3 := by
  rw [geom_sum_eq (by norm_num) n]
  have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) n
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

theorem budget {N d : ℕ} (hN : 625001627654 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    8/3 * (Real.log ((d:ℝ) * (Real.log N)^4) + 1) / ((Real.log N)^4)^3 ≤
      1/((2 : ℝ)^36 * 128 * (1+Real.log (N : ℝ))) := by
  set L := Real.log (N:ℝ) with hLdef
  have hL : 27 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 27 = Real.exp 1 ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
    have hN' : (625001627654:ℝ) ≤ N := by exact_mod_cast hN
    have h3 : Real.exp 1 ^ 27 ≤ (2.7182818286:ℝ)^27 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 27
    have h4 : (2.7182818286:ℝ)^27 ≤ 625001627654 := by norm_num
    linarith
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hdNR : (d:ℝ) ≤ N := by exact_mod_cast hdN
  have hLp : 0 < L := by linarith
  have hlogd : Real.log ((d:ℝ) * L^4) ≤ L + 4 * Real.log L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_log (by positivity) hdNR
    push_cast; linarith
  have hlogL := Real.log_le_sub_one_of_pos hLp
  have hA : Real.log ((d:ℝ) * L^4) + 1 ≤ 5 * L := by linarith
  have hA0 : 0 ≤ Real.log ((d:ℝ) * L^4) + 1 := by
    have : 0 ≤ Real.log ((d:ℝ) * L^4) := Real.log_nonneg (by
      have : (1:ℝ) ≤ L^4 := one_le_pow₀ (by linarith)
      nlinarith)
    linarith
  have hP : (2:ℝ)^36 * 128 * (40/3) * (28/27) ≤ 27^10 := by norm_num
  have hL10 : (27:ℝ)^10 ≤ L^10 := pow_le_pow_left₀ (by norm_num) hL 10
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hB : 8/3 * (Real.log ((d:ℝ) * L^4) + 1) * ((2 : ℝ)^36 * 128 * (1+L)) ≤
      8/3 * (5*L) * ((2 : ℝ)^36 * 128 * (1+L)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hC : 8/3 * (5*L) * ((2 : ℝ)^36 * 128 * (1+L)) ≤ ((2:ℝ)^36 * 128 * (40/3) * (28/27)) * L^2 := by
    nlinarith
  have hD : ((2:ℝ)^36 * 128 * (40/3) * (28/27)) * L^2 ≤ L^10 * L^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hE : L^10 * L^2 = 1 * (L^4)^3 := by ring
  linarith

theorem finset_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {T : ℝ} (hT : 6 ≤ T)
    (S : Finset {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}) :
    ∑ z ∈ S, (if T < |z.val.im| then
      (analyticOrderNatAt χ.LFunction z.val : ℝ) / |z.val.im|^4 else 0)
      ≤ 8/3 * (Real.log ((χ.conductor : ℝ) * T) + 1) / T^3 := by
  classical
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set ψ := χ.primitiveCharacter
  have hψ : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have htr : ∀ z : {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0},
      ψ.LFunction z.val = 0 ∧
      analyticOrderNatAt χ.LFunction z.val = analyticOrderNatAt ψ.LFunction z.val := by
    intro z
    have hr : 0 < z.val.re := by rw [z.2.1]; norm_num
    have hs : z.val ≠ 1 := by
      intro h; have := z.2.1; rw [h] at this; norm_num at this
    have := transfer χ.conductor_dvd_level ψ hr hs
    rw [χ.changeLevel_primitiveCharacter] at this
    exact ⟨this.1.mp z.2.2, this.2⟩
  set m : {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0} → ℝ :=
    fun z => (analyticOrderNatAt χ.LFunction z.val : ℝ) with hm
  have hm0 : ∀ z, 0 ≤ m z := fun z => by positivity
  have hT0 : 0 < T := by linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((∑ z ∈ S, |z.val.im|) / T) (by norm_num : (1:ℝ) < 2)
  have hKz : ∀ z ∈ S, |z.val.im| ≤ 2^(K+1) * T := by
    intro z hz
    have h1 : |z.val.im| ≤ ∑ z ∈ S, |z.val.im| :=
      Finset.single_le_sum (f := fun z : {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0} => |z.val.im|)
        (fun _ _ => abs_nonneg _) hz
    rw [div_lt_iff₀ hT0] at hK
    have : (2:ℝ)^K * T ≤ 2^(K+1) * T := by
      apply mul_le_mul_of_nonneg_right _ hT0.le
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  -- pointwise bound
  have hpt : ∀ z ∈ S, (if T < |z.val.im| then m z / |z.val.im|^4 else 0) ≤
      ∑ k ∈ Finset.range (K+1), (if |z.val.im| ≤ 2^(k+1) * T then m z else 0) / (2^k*T)^4 := by
    intro z hz
    have hnn : ∀ k ∈ Finset.range (K+1),
        0 ≤ (if |z.val.im| ≤ 2^(k+1) * T then m z else 0) / (2^k*T)^4 := by
      intro k _; split_ifs <;> positivity
    split_ifs with hzT
    · have hex : ∃ k, |z.val.im| ≤ 2^(k+1) * T := ⟨K, hKz z hz⟩
      let k0 := Nat.find hex
      have hk0 : |z.val.im| ≤ 2^(k0+1) * T := Nat.find_spec hex
      have hk0K : k0 ≤ K := Nat.find_min' hex (hKz z hz)
      have hlow : 2^k0 * T ≤ |z.val.im| := by
        rcases Nat.eq_zero_or_eq_succ_pred k0 with h0 | h0
        · rw [h0]; simp; exact hzT.le
        · have hlt : k0 - 1 < k0 := by omega
          have := Nat.find_min hex hlt
          push_neg at this
          rw [show k0 - 1 + 1 = k0 by omega] at this
          exact this.le
      have hmem : k0 ∈ Finset.range (K+1) := Finset.mem_range.mpr (by omega)
      refine le_trans ?_ (Finset.single_le_sum hnn hmem)
      rw [if_pos hk0]
      apply div_le_div_of_nonneg_left (hm0 z) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hlow 4
    · exact Finset.sum_nonneg hnn
  calc ∑ z ∈ S, (if T < |z.val.im| then
          (analyticOrderNatAt χ.LFunction z.val : ℝ) / |z.val.im|^4 else 0)
        = ∑ z ∈ S, (if T < |z.val.im| then m z / |z.val.im|^4 else 0) := rfl
    _ ≤ ∑ z ∈ S, ∑ k ∈ Finset.range (K+1),
          (if |z.val.im| ≤ 2^(k+1) * T then m z else 0) / (2^k*T)^4 := Finset.sum_le_sum hpt
    _ = ∑ k ∈ Finset.range (K+1), ∑ z ∈ S,
          (if |z.val.im| ≤ 2^(k+1) * T then m z else 0) / (2^k*T)^4 := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range (K+1),
          2*(Real.log ((χ.conductor : ℝ)*T)+1)/T^3 * (1/4)^k := by
        apply Finset.sum_le_sum
        intro k _
        rw [← Finset.sum_div]
        have ht12 : 12 ≤ (2:ℝ)^(k+1) * T := by
          have : (2:ℝ) ≤ 2^(k+1) := by
            calc (2:ℝ) = 2^1 := by norm_num
              _ ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        obtain ⟨Z, hZ, hcount⟩ := count_le ψ hψ ht12
        have hinner : ∑ z ∈ S, (if |z.val.im| ≤ 2^(k+1) * T then m z else 0) ≤
            (2^(k+1)*T) * Real.log ((χ.conductor : ℝ) * (2^(k+1)*T)) := by
          refine le_trans ?_ hcount
          rw [← Finset.sum_filter, Nat.cast_sum]
          have hcongr : ∑ z ∈ S.filter (fun z => |z.val.im| ≤ 2^(k+1) * T), m z =
              ∑ z ∈ S.filter (fun z => |z.val.im| ≤ 2^(k+1) * T),
                ((analyticOrderNatAt ψ.LFunction z.val : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro z _
            rw [hm]; simp only; rw [(htr z).2]
          rw [hcongr]
          rw [show (∑ z ∈ S.filter (fun z => |z.val.im| ≤ 2^(k+1) * T),
                ((analyticOrderNatAt ψ.LFunction z.val : ℕ) : ℝ)) =
              ∑ ρ ∈ (S.filter (fun z => |z.val.im| ≤ 2^(k+1) * T)).map
                (Function.Embedding.subtype _), ((analyticOrderNatAt ψ.LFunction ρ : ℕ) : ℝ) by
            rw [Finset.sum_map]; rfl]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ρ hρ
            rw [Finset.mem_map] at hρ
            obtain ⟨z, hz, rfl⟩ := hρ
            rw [Finset.mem_filter] at hz
            rw [hZ]
            simp only [Function.Embedding.coe_subtype]
            refine ⟨by rw [z.2.1]; norm_num, by rw [z.2.1]; norm_num, hz.2, (htr z).1⟩
          · intro _ _ _; positivity
        have hdR : (1:ℝ) ≤ χ.conductor := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
        refine le_trans (div_le_div_of_nonneg_right hinner (by positivity)) ?_
        exact term_le hdR (by linarith) k
    _ = 2*(Real.log ((χ.conductor : ℝ)*T)+1)/T^3 * ∑ k ∈ Finset.range (K+1), (1/4:ℝ)^k := by
        rw [Finset.mul_sum]
    _ ≤ 2*(Real.log ((χ.conductor : ℝ)*T)+1)/T^3 * (4/3) := by
        apply mul_le_mul_of_nonneg_left (geom_le _)
        have hdR : (1:ℝ) ≤ χ.conductor := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
        have : 0 ≤ Real.log ((χ.conductor : ℝ)*T) := Real.log_nonneg (by nlinarith)
        positivity
    _ = 8/3 * (Real.log ((χ.conductor : ℝ) * T) + 1) / T^3 := by ring

end
end ZFT4

theorem Conjectures.Goldbach.AlpogeLiLiuFixedSmoothZeroFourthTail : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          let Z := {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
          let weight : Z → ℝ := fun z =>
            if (Real.log N)^4 < |z.val.im| then
              (analyticOrderNatAt χ.LFunction z.val : ℝ) / |z.val.im|^4 else 0
          Summable weight ∧
            (∑' z : Z, weight z) ≤ 1/((2 : ℝ)^36 * 128 * (1+Real.log (N : ℝ)))) := by
  intro localGRH N hN hEven hloc inst χ hodd Z weight
  have hN0 : 0 < N := by omega
  have hL : (1:ℝ) ≤ Real.log (N:ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have hN' : (625001627654:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hT : 6 ≤ (Real.log (N:ℝ))^4 := by
    have h1 : (2:ℝ) ≤ Real.log (N:ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.exp_one_lt_d9
      have hN' : (625001627654:ℝ) ≤ N := by exact_mod_cast hN
      have h3 : Real.exp 1 ^ 2 ≤ (2.7182818286:ℝ)^2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le this.le 2
      nlinarith
    have : (2:ℝ)^4 ≤ (Real.log (N:ℝ))^4 := pow_le_pow_left₀ (by norm_num) h1 4
    nlinarith
  have hd1 : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hdN : χ.conductor ≤ N := Nat.le_of_dvd hN0 χ.conductor_dvd_level
  have hbud := ZFT4.budget hN hd1 hdN
  have hS : ∀ S : Finset Z, ∑ z ∈ S, weight z ≤
      1/((2 : ℝ)^36 * 128 * (1+Real.log (N : ℝ))) := by
    intro S
    exact le_trans (ZFT4.finset_bound χ hT S) hbud
  have hnn : ∀ z : Z, 0 ≤ weight z := by
    intro z
    show 0 ≤ (if (Real.log N)^4 < |z.val.im| then
      (analyticOrderNatAt χ.LFunction z.val : ℝ) / |z.val.im|^4 else 0)
    split_ifs <;> positivity
  exact ⟨summable_of_sum_le hnn hS, Real.tsum_le_of_sum_le hnn hS⟩
