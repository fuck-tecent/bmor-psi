import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A2U

/-!
# Parts (c) and (e) of Step 4 of Proposition 11.10 (KOP)

* `Vset_spec`: the sets `V_i` of (11.19) satisfy (11.13), consist of marks, and the marks of
  `V_i` and `V_{i+1}` lie in intervals whose indices differ by at least `3`.
* `flawed_bound`: the integers `n ∈ I` with `Ω(n) = j` whose `e_n` is square-marked contribute
  `o(H⋆ L)` to `Σ r•(n)`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOP2L

open KOP2U

/-! ## (e) square-marked `e_n` -/

lemma rSel_le_SNe' (flat : Bool) (N n : ℕ) : rSel flat N n ≤ SNe N n := by
  unfold rSel
  have h := SNe_nonneg N n
  cases flat
  · simp
  · simp only [if_true]
    split_ifs <;> simp [h]

lemma Pplus_dvd_self (n : ℕ) : Pplus n ∣ n := by
  unfold Pplus
  split_ifs with h
  · exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ h)
  · exact one_dvd n

theorem flawed_bound (R : ℝ) (hR : 0 < R) (η : ℝ) (hη : 0 < η) :
    ∃ Bs0 : ℝ, 4 ≤ Bs0 ∧ ∀ Bs : ℝ, Bs0 ≤ Bs → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool) (j : ℕ), 1 ≤ j - 1 - varpi N →
      ((j:ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      (∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => η * (N:ℝ) ≤ (n:ℝ) ∧
          (n:ℝ) ≤ (1 - η) * (N:ℝ) ∧ ArithmeticFunction.cardFactors n = j),
        (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ BOf Bs N ∧ ∃ p ∈ markP (lam0Of Bs N) N h, p ^ 2 ∣ n / Pplus n
          then rSel flat N n else 0))
      ≤ ε * HL N (j - 1 - varpi N) := by
  set κ : ℝ := R * Real.log (2 * R + 2) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  refine ⟨max 4 (κ + 3), le_max_left _ _, fun Bs hBs ε hε => ?_⟩
  have hBs4 : 4 ≤ Bs := le_trans (le_max_left _ _) hBs
  have hBsκ : κ + 3 ≤ Bs := le_trans (le_max_right _ _) hBs
  obtain ⟨N1, hN1⟩ := sN_small (1/2) (by norm_num)
  obtain ⟨N2, hN2⟩ := rho_le_log
  obtain ⟨N3, hN3⟩ := KOP.ev_log_ge (max 1 (4 / ε))
  refine ⟨max (max N1 N2) (max N3 1), ?_⟩
  intro N hN flat j hj1 hj2
  have hN1' : N1 ≤ N := by omega
  have hN2' : N2 ≤ N := by omega
  have hN3' : N3 ≤ N := by omega
  have hNone : 1 ≤ N := by omega
  obtain ⟨hL2one, hsN, -⟩ := hN1 N hN1'
  have hLbig := hN3 N hN3'
  have hL1 : 1 ≤ Real.log (N:ℝ) := le_trans (le_max_left _ _) hLbig
  have hLε : 4 / ε ≤ Real.log (N:ℝ) := le_trans (le_max_right _ _) hLbig
  have hL0 : 0 < Real.log (N:ℝ) := by linarith
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlam0 : lam0Of Bs N = Bs * Real.log (Real.log (N:ℝ)) := rfl
  have hlam04 : 4 ≤ lam0Of Bs N := by rw [hlam0]; nlinarith
  set r' := j - 1 - varpi N with hr'
  have hr1 : 1 ≤ r' := hj1
  have hj2' : 2 ≤ j := by omega
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (N:ℝ)) := by
    have := KOP.rp_cast j (varpi N) hj1
    rw [this]; exact hj2
  have hm : Real.log (Real.log (N:ℝ)) / 2 ≤ mN N := by unfold mN; linarith
  have hHL := HL_lower R hR N r' hL0 hr1 hr'R hm
  have hS0 := Sstar_nonneg' N
  -- the threshold `Y`
  set Y : ℕ := Nat.floor (Real.exp (lam0Of Bs N)) with hYdef
  have hexp1 : 2 ≤ Real.exp (lam0Of Bs N) := by
    have := Real.add_one_le_exp (lam0Of Bs N); linarith
  have hY1 : 1 ≤ Y := Nat.le_floor (by push_cast; linarith)
  have hYle : (Y:ℝ) ≤ Real.exp (lam0Of Bs N) := Nat.floor_le (Real.exp_pos _).le
  have hYge : Real.exp (lam0Of Bs N) / 2 ≤ (Y:ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp (lam0Of Bs N)); linarith
  -- pointwise
  set C := (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n) with hC
  have hpt : ∀ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => η * (N:ℝ) ≤ (n:ℝ) ∧
      (n:ℝ) ≤ (1 - η) * (N:ℝ) ∧ ArithmeticFunction.cardFactors n = j),
      (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ BOf Bs N ∧ ∃ p ∈ markP (lam0Of Bs N) N h, p ^ 2 ∣ n / Pplus n
        then rSel flat N n else 0) ≤
      (if n ∈ C then Sstar N * Real.log (N:ℝ) else 0) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, -, -, hΩ⟩ := hn
    have hn0 : n ≠ 0 := by
      rintro rfl; simp at hΩ; omega
    split_ifs with h1 h2
    · refine le_trans (rSel_le_SNe' flat N n) (le_trans (SNe_le_rho N n) ?_)
      exact mul_le_mul_of_nonneg_left (hN2 N hN2' n (by omega) (by omega)) hS0
    · exfalso
      apply h2
      obtain ⟨h, hh1, -, p, hp, hp2⟩ := h1
      have hpm := (Bridge.mem_markP _ _ _ _).mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn0, p, hpm.1, ?_,
        dvd_trans hp2 (Nat.div_dvd_of_dvd (Pplus_dvd_self n))⟩
      have hpow : (1:ℝ) ≤ 2 ^ (h - 1) := one_le_pow₀ (by norm_num)
      have h3 : Real.exp (lam0Of Bs N) ≤ Real.exp (2 ^ (h - 1) * lam0Of Bs N) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have : (Y:ℝ) < (p:ℝ) := by linarith [hpm.2.1]
      exact_mod_cast this
    · exact mul_nonneg hS0 hL0.le
    · exact le_refl _
  have hsum : (∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => η * (N:ℝ) ≤ (n:ℝ) ∧
        (n:ℝ) ≤ (1 - η) * (N:ℝ) ∧ ArithmeticFunction.cardFactors n = j),
        (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ BOf Bs N ∧ ∃ p ∈ markP (lam0Of Bs N) N h, p ^ 2 ∣ n / Pplus n
          then rSel flat N n else 0)) ≤ Sstar N * Real.log (N:ℝ) * (C.card : ℝ) := by
    refine le_trans (Finset.sum_le_sum hpt) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) ?_
    · intro n _ _; split_ifs
      · exact mul_nonneg hS0 hL0.le
      · exact le_refl _
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfc : (Finset.range (N + 1)).filter (fun n => n ∈ C) = C :=
        Finset.ext fun n => by
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [hfc, mul_comm]
  have hCb := bad_count N Y hY1
  -- the final comparison
  set V : ℝ := Real.log (N:ℝ) ^ (κ + 3) with hV
  have hV0 : 0 < V := Real.rpow_pos_of_pos hL0 _
  set P : ℝ := Real.log (N:ℝ) ^ (-κ) with hP
  have hPV : P * V = Real.log (N:ℝ) ^ 3 := by
    rw [hP, hV, ← Real.rpow_add hL0, show -κ + (κ + 3) = ((3:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hexpV : V ≤ Real.exp (lam0Of Bs N) := by
    have h1 : Real.exp (lam0Of Bs N) = Real.log (N:ℝ) ^ Bs := by
      rw [Real.rpow_def_of_pos hL0, hlam0]; ring_nf
    rw [h1, hV]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hBsκ
  have hc : (C.card : ℝ) ≤ 2 * Real.log (N:ℝ) * ((N:ℝ) / (4 * V / ε)) + (N:ℝ) / (Y:ℝ) := by
    have : 0 ≤ 2 * Real.log (N:ℝ) * ((N:ℝ) / (4 * V / ε)) := by positivity
    linarith
  have hfin := final_ineq hS0 hL0 hNpos.le hV0 hPV le_rfl (by linarith) hε hLε hc
  have h3 : ε * (Sstar N * (N:ℝ) * P / Real.log (N:ℝ)) ≤ ε * HL N r' :=
    mul_le_mul_of_nonneg_left hHL hε.le
  linarith

/-! ## (c) the sets `V_i` of (11.19) -/

/-- `θ0 / (2k+1)` with `θ0 = 1/100` -/
def cK (k : ℕ) : ℝ := 1 / (100 * (2 * (k:ℝ) + 1))

/-- `V_i = {p ∤ N : exp(L^((2i-1)c)) < p ≤ exp(L^(2ic))}` -/
def Vset (k N i : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (Real.log (N:ℝ) ^ (2 * (i:ℝ) * cK k))) + 1)).filter
    (fun p => p.Prime ∧ Real.exp (Real.log (N:ℝ) ^ ((2 * (i:ℝ) - 1) * cK k)) < (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (Real.log (N:ℝ) ^ (2 * (i:ℝ) * cK k)) ∧ ¬ p ∣ N)

lemma mem_Vset (k N i p : ℕ) : p ∈ Vset k N i ↔ p.Prime ∧
    Real.exp (Real.log (N:ℝ) ^ ((2 * (i:ℝ) - 1) * cK k)) < (p:ℝ) ∧
    (p:ℝ) ≤ Real.exp (Real.log (N:ℝ) ^ (2 * (i:ℝ) * cK k)) ∧ ¬ p ∣ N := by
  unfold Vset
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    have := Nat.le_floor h.2.2.1
    omega

lemma cK_pos (k : ℕ) : 0 < cK k := by unfold cK; positivity

/-- every prime in `(e^{λ0}, e^{2^B λ0}]` prime to `N` is a mark -/
lemma exists_mark (lam0 : ℝ) (hl : 0 ≤ lam0) (B N p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (h1 : Real.exp lam0 < (p:ℝ)) (h2 : (p:ℝ) ≤ Real.exp (2 ^ B * lam0)) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ p ∈ markP lam0 N h := by
  have hex : ∃ h : ℕ, (p:ℝ) ≤ Real.exp (2 ^ h * lam0) := ⟨B, h2⟩
  set h0 := Nat.find hex with hh0
  have hspec : (p:ℝ) ≤ Real.exp (2 ^ h0 * lam0) := Nat.find_spec hex
  have hle : h0 ≤ B := Nat.find_min' hex h2
  have hpos : 1 ≤ h0 := by
    by_contra hc
    have : h0 = 0 := by omega
    rw [this, pow_zero, one_mul] at hspec
    linarith
  have hprev : ¬ (p:ℝ) ≤ Real.exp (2 ^ (h0 - 1) * lam0) := Nat.find_min hex (by omega)
  refine ⟨h0, hpos, hle, (Bridge.mem_markP _ _ _ _).mpr ⟨hp, ?_, hspec, hpN⟩⟩
  push Not at hprev
  exact hprev

lemma log_of_mark (lam0 : ℝ) (N h p : ℕ) (hp : p ∈ markP lam0 N h) :
    2 ^ (h - 1) * lam0 < Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ 2 ^ h * lam0 := by
  obtain ⟨hpr, h1, h2, -⟩ := (Bridge.mem_markP _ _ _ _).mp hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
  constructor
  · rw [Real.lt_log_iff_exp_lt hp0]; exact h1
  · rw [Real.log_le_iff_le_exp hp0]; exact h2

/-- `L^(a c) = (L^c)^a` for natural `a` -/
lemma rpow_nat_mul (L c : ℝ) (hL : 0 < L) (a : ℕ) : L ^ ((a:ℝ) * c) = (L ^ c) ^ a := by
  rw [mul_comm, Real.rpow_mul hL.le, Real.rpow_natCast]

/-- the eventual conditions on `L = log N` -/
lemma ev_V (k : ℕ) (Bs C : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      1 ≤ Real.log (N:ℝ) ∧ 16 ≤ Real.log (N:ℝ) ^ cK k ∧
      Bs * Real.log (Real.log (N:ℝ)) ≤ Real.log (N:ℝ) ^ cK k ∧
      Real.log 2 + Real.log (Real.log (N:ℝ)) ≤ Real.log (N:ℝ) ^ cK k ∧
      2 / (100 * (2 * (k:ℝ) + 2)) + 2 * C + 1 ≤
        (cK k - 1 / (100 * (2 * (k:ℝ) + 2))) * Real.log (Real.log (N:ℝ)) := by
  have hc := cK_pos k
  have hd : 0 < cK k - 1 / (100 * (2 * (k:ℝ) + 2)) := by
    unfold cK
    rw [sub_pos]
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  have hlo := isLittleO_log_rpow_atTop hc
  have h1 := hlo.bound (by norm_num : (0:ℝ) < 1 / 2)
  have h2 := hlo.bound (by positivity : (0:ℝ) < 1 / (2 * (|Bs| + 1)))
  have h3 := (tendsto_rpow_atTop hc).eventually (eventually_ge_atTop (max 16 (2 * Real.log 2)))
  have h4 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop
    ((2 / (100 * (2 * (k:ℝ) + 2)) + 2 * C + 1) / (cK k - 1 / (100 * (2 * (k:ℝ) + 2)))))
  have hev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 16 ≤ L ^ cK k ∧ Bs * Real.log L ≤ L ^ cK k ∧
      Real.log 2 + Real.log L ≤ L ^ cK k ∧
      2 / (100 * (2 * (k:ℝ) + 2)) + 2 * C + 1 ≤ (cK k - 1 / (100 * (2 * (k:ℝ) + 2))) * Real.log L := by
    filter_upwards [eventually_ge_atTop (1:ℝ), h1, h2, h3, h4] with L hL1 hb1 hb2 hb3 hb4
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hLc0 : 0 ≤ L ^ cK k := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hLc0] at hb1 hb2
    have hm1 := le_max_left (16:ℝ) (2 * Real.log 2)
    have hm2 := le_max_right (16:ℝ) (2 * Real.log 2)
    refine ⟨hL1, le_trans hm1 hb3, ?_, ?_, ?_⟩
    · have hB : Bs * Real.log L ≤ (|Bs| + 1) * Real.log L :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self Bs]) hlog0
      have : (|Bs| + 1) * Real.log L ≤ (|Bs| + 1) * (1 / (2 * (|Bs| + 1)) * L ^ cK k) :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
      have h5 : (|Bs| + 1) * (1 / (2 * (|Bs| + 1)) * L ^ cK k) = L ^ cK k / 2 := by
        field_simp
      linarith
    · linarith
    · rw [div_le_iff₀ hd] at hb4; linarith
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hlog.eventually hev)
  exact ⟨N0, fun N hN => hN0 N hN⟩

/-- `k ≤ B` and `L^(2kc) ≤ 2^B λ0` -/
lemma B_facts (k : ℕ) (hk : 1 ≤ k) (Bs : ℝ) (N : ℕ) (hL1 : 1 ≤ Real.log (N:ℝ))
    (hu : 16 ≤ Real.log (N:ℝ) ^ cK k) (hlam1 : 1 ≤ lam0Of Bs N)
    (hlamu : lam0Of Bs N ≤ Real.log (N:ℝ) ^ cK k) :
    k ≤ BOf Bs N ∧ Real.log (N:ℝ) ^ ((2 * k : ℕ) * cK k) ≤ 2 ^ BOf Bs N * lam0Of Bs N := by
  set L := Real.log (N:ℝ) with hL
  set u := L ^ cK k with hu'
  set lam0 := lam0Of Bs N
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ ((1:ℝ) / 100) = L ^ (((2 * k : ℕ):ℝ) * cK k) * u := by
    rw [hu', ← Real.rpow_add hL0]
    congr 1
    unfold cK; push_cast; field_simp
  have hpow : L ^ (((2 * k : ℕ):ℝ) * cK k) = u ^ (2 * k) := rpow_nat_mul L (cK k) hL0 (2 * k)
  have hu2k : (16:ℝ) ^ (2 * k) ≤ u ^ (2 * k) := pow_le_pow_left₀ (by norm_num) hu _
  have h2k : (2:ℝ) ^ (k + 1) ≤ (16:ℝ) ^ (2 * k) := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlam0 : 0 < lam0 := by linarith
  have hratio : L ^ (((2 * k : ℕ):ℝ) * cK k) ≤ L ^ ((1:ℝ) / 100) / lam0 := by
    rw [le_div_iff₀ hlam0, hsplit]
    exact mul_le_mul_of_nonneg_left hlamu (by rw [hpow]; positivity)
  set x := Real.log (L ^ ((1:ℝ) / 100) / lam0) / Real.log 2 with hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < L ^ ((1:ℝ) / 100) / lam0 := div_pos (Real.rpow_pos_of_pos hL0 _) hlam0
  have hk2 : (2:ℝ) ^ (k + 1) ≤ L ^ ((1:ℝ) / 100) / lam0 := by
    rw [hpow] at hratio; linarith
  have hxk : (k:ℝ) + 1 ≤ x := by
    rw [hx, le_div_iff₀ hl2]
    have := Real.log_le_log (by positivity) hk2
    rw [Real.log_pow] at this
    push_cast at this; linarith
  have hBk : k ≤ BOf Bs N := by
    unfold BOf
    exact Nat.le_floor (by linarith)
  refine ⟨hBk, ?_⟩
  have hBx : x < (BOf Bs N : ℝ) + 1 := Nat.lt_floor_add_one x
  have h3 : L ^ ((1:ℝ) / 100) / lam0 < 2 ^ (BOf Bs N + 1) := by
    rw [← Real.log_lt_log_iff hpos (by positivity), Real.log_pow]
    rw [hx, div_lt_iff₀ hl2] at hBx
    push_cast; linarith
  have h4 : L ^ ((1:ℝ) / 100) < 2 ^ (BOf Bs N + 1) * lam0 := by
    rwa [div_lt_iff₀ hlam0] at h3
  rw [pow_succ, hsplit] at h4
  have h5 : L ^ (((2 * k : ℕ):ℝ) * cK k) * 2 ≤ L ^ (((2 * k : ℕ):ℝ) * cK k) * u :=
    mul_le_mul_of_nonneg_left (by linarith) (by rw [hpow]; positivity)
  push_cast at h4 h5 ⊢
  nlinarith [Real.rpow_nonneg hL0.le ((2 * (k:ℝ)) * cK k)]

end KOP2L

end

end KcSatheTarget
