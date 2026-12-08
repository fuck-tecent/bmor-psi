import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Goldbach.KcOmegaWeightTail

namespace KcSS
noncomputable section

open scoped BigOperators
open Classical

lemma twin_C2_ge_half :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_pos : ∀ p, 0 < f p := fun p => by
    dsimp [f]; split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · norm_num
  have hf_le1 : ∀ p, f p ≤ 1 := fun p => by
    dsimp [f]; split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · exact le_rfl
  have hpart_ge : ∀ s : Finset ℕ, (1 / 2 : ℝ) ≤ ∏ p ∈ s, f p := by
    intro s
    let N := max 3 (s.sup id + 1)
    have hsub : s ⊆ Finset.range N := fun p hp =>
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hp) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
    have hmono : ∏ p ∈ Finset.range N, f p ≤ ∏ p ∈ s, f p := by
      have hsplit := Finset.prod_sdiff hsub (f := f)
      have hle : ∏ p ∈ Finset.range N \ s, f p ≤ 1 := by
        have h1 : (1 : ℝ) = ∏ _p ∈ Finset.range N \ s, (1 : ℝ) := by simp
        rw [h1]
        exact Finset.prod_le_prod₀ (fun p _ => (hf_pos p).le) (fun p _ => hf_le1 p)
      have hnn : 0 ≤ ∏ p ∈ s, f p := Finset.prod_nonneg fun p _ => (hf_pos p).le
      rw [← hsplit]; exact mul_le_of_le_one_left hnn hle
    have hge_full : ∀ n : ℕ, 3 ≤ n → (1 / 2 : ℝ) ≤ ∏ p ∈ Finset.range n, f p := by
      intro n hn
      have htele2 : ∀ m : ℕ, 3 ≤ m →
          (((m : ℝ) - 1) / (2 * ((m : ℝ) - 2))) = ∏ p ∈ Finset.Ico 3 m, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ih =>
          have hIco : Finset.Ico 3 (k + 1) = insert k (Finset.Ico 3 k) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : k ∉ Finset.Ico 3 k := by simp
          rw [hIco, Finset.prod_insert hnot, ← ih]
          have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          push_cast
          field_simp [show (k : ℝ) - 1 ≠ 0 by linarith, show (k : ℝ) - 2 ≠ 0 by linarith, show (k : ℝ) + 1 - 2 ≠ 0 by linarith]
          ring
      have hge12 : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / (2 * ((n : ℝ) - 2)) := by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hprod_eq : ∏ p ∈ Finset.range n, f p = ∏ p ∈ Finset.Ico 3 n, f p := by
        have hsp : Finset.range n = Finset.range 3 ∪ Finset.Ico 3 n := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hd : Disjoint (Finset.range 3) (Finset.Ico 3 n) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hsp, Finset.prod_union hd]
        have h012 : ∏ p ∈ Finset.range 3, f p = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          have hp3 : p < 3 := Finset.mem_range.mp hp
          dsimp [f]; rw [ite_eq_right (fun h => by omega)]
        rw [h012, one_mul]
      rw [hprod_eq]
      have hle_pt : ∏ p ∈ Finset.Ico 3 n, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ ∏ p ∈ Finset.Ico 3 n, f p := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hp).1
          have : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        · dsimp [f]; split_ifs with h
          · exact le_rfl
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hp).1
            have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
            linarith
      exact hge12.trans ((htele2 n hn).le.trans hle_pt)
    exact (hge_full N (le_max_left _ _)).trans hmono
  have hmp : Multipliable f := by
    have hlog_summable : Summable (fun p : ℕ => Real.log (f p)) := by
      have hbd : ∀ p : ℕ, ‖Real.log (f p)‖ ≤ 2 / ((p : ℝ) - 1) ^ 2 := fun p => by
        dsimp [f]; split_ifs with h
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
          have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
          let t : ℝ := 1 / ((p : ℝ) - 1) ^ 2
          have ht0 : 0 < t := div_pos one_pos (pow_pos hp1_pos 2)
          have ht4 : t ≤ 1 / 4 := by
            dsimp [t]; rw [div_le_div_iff₀ (pow_pos hp1_pos 2) (by norm_num)]; nlinarith
          have h1t_pos : 0 < 1 - t := by linarith
          have hneg : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t_pos.le (by linarith)
          have hlo : -2 * t ≤ Real.log (1 - t) := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1t_pos)
            rw [Real.log_div one_ne_zero h1t_pos.ne', Real.log_one, zero_sub] at h1
            have h2 : 1 / (1 - t) - 1 ≤ 2 * t := by
              rw [sub_le_iff_le_add, div_le_iff₀ h1t_pos]; nlinarith
            linarith
          rw [abs_of_nonpos hneg]; dsimp [t] at hlo
          linarith [show (2 : ℝ) * (1 / ((p : ℝ) - 1) ^ 2) = 2 / ((p : ℝ) - 1) ^ 2 by ring]
        · rw [Real.log_one, abs_zero]; positivity
      have hsum_inv : Summable (fun p : ℕ => (2 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
        have h1 : Summable (fun n : ℕ => (2 : ℝ) * (1 / (n : ℝ) ^ 2)) :=
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2
        refine (summable_nat_add_iff 1).mp ?_
        refine h1.congr fun n => ?_
        push_cast; ring
      exact Summable.of_norm_bounded hsum_inv hbd
    have h1 := hlog_summable.hasSum.rexp
    have heq : (Real.exp ∘ fun p => Real.log (f p)) = f := funext fun p => Real.exp_log (hf_pos p)
    rw [heq] at h1
    exact ⟨_, h1⟩
  exact ge_of_tendsto' hmp.hasProd hpart_ge
lemma Sstar_ge_one (b : ℤ) :
    let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let Sstar : ℝ := 2 * C2 * ∏ p ∈ b.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    1 ≤ Sstar := by
  intro C2 Sstar
  have hC2 : 1 / 2 ≤ C2 := twin_C2_ge_half
  have hprod : (1 : ℝ) ≤ ∏ p ∈ b.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have h1 : (1 : ℝ) = ∏ _p ∈ b.natAbs.primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by simp
    rw [h1]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [one_le_div (by linarith)]; linarith
  dsimp [Sstar]; nlinarith

lemma least_nondiv_primes {b : ℤ} (hb0 : b ≠ 0) (hbe : Even b) :
    let P : ℕ := sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let P' : ℕ := sInf {p : ℕ | Nat.Prime p ∧ P < p ∧ ¬ ((p : ℤ) ∣ b)}
    Nat.Prime P ∧ 2 < P ∧ ¬ ((P : ℤ) ∣ b) ∧
    Nat.Prime P' ∧ P < P' ∧ ¬ ((P' : ℤ) ∣ b) ∧
    (∀ p : ℕ, Nat.Prime p → p < P' → p ≠ P → (p : ℤ) ∣ b) := by
  intro P P'
  have hne1 : {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}.Nonempty := by
    obtain ⟨p, hge, hpr⟩ := Nat.exists_infinite_primes (b.natAbs + 1)
    refine ⟨p, hpr, fun hdvd => ?_⟩
    have h1 : p ≤ b.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hb0) (Int.ofNat_dvd_left.mp hdvd)
    omega
  have hP_mem := Nat.sInf_mem hne1
  have hP_ne2 : P ≠ 2 := fun h => by
    obtain ⟨t, ht⟩ := hbe
    exact hP_mem.2 ⟨t, by have hP2 : (P : ℤ) = 2 := (by exact_mod_cast h); rw [hP2]; omega⟩
  have hP_gt2 : 2 < P := by have := hP_mem.1.two_le; omega
  have hne2 : {p : ℕ | Nat.Prime p ∧ P < p ∧ ¬ ((p : ℤ) ∣ b)}.Nonempty := by
    obtain ⟨p, hge, hpr⟩ := Nat.exists_infinite_primes (max P b.natAbs + 1)
    refine ⟨p, hpr, by omega, fun hdvd => ?_⟩
    have h1 : p ≤ b.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hb0) (Int.ofNat_dvd_left.mp hdvd)
    omega
  have hP'_mem := Nat.sInf_mem hne2
  refine ⟨hP_mem.1, hP_gt2, hP_mem.2, hP'_mem.1, hP'_mem.2.1, hP'_mem.2.2, ?_⟩
  intro p hpr hlt hne
  by_contra hndvd
  have hgeP : P ≤ p := Nat.sInf_le ⟨hpr, hndvd⟩
  have hgtP : P < p := lt_of_le_of_ne hgeP hne.symm
  have hgeP' : P' ≤ p := Nat.sInf_le ⟨hpr, hgtP, hndvd⟩
  omega

lemma rho_mul_pow_coprime {P h d' : ℕ} (hP : Nat.Prime P) (hP2 : 2 < P) (hd'1 : 1 ≤ d')
    (hcop : Nat.Coprime d' P) :
    let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let wh : ℝ := if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)
    rho (P ^ h * d') = wh * rho d' := by
  intro rho wh
  by_cases hh : h = 0
  · subst hh; simp [wh]
  · have hPh_ne : P ^ h ≠ 0 := pow_ne_zero h hP.ne_zero
    have hcop' : Nat.Coprime (P ^ h) d' := (Nat.Coprime.pow_left h hcop.symm)
    dsimp only [rho, wh]
    rw [ite_eq_right hh, Nat.primeFactors_mul hPh_ne (by omega), Nat.primeFactors_pow P hh,
      hP.primeFactors, Finset.filter_union,
      Finset.prod_union (hcop'.disjoint_primeFactors.mono
        (by rw [Nat.primeFactors_pow P hh, hP.primeFactors]; exact Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
    congr 1
    rw [Finset.filter_singleton, ite_eq_left hP2, Finset.prod_singleton]

lemma sb_mul_prime {b : ℤ} {P : ℕ} (hb0 : b ≠ 0) (hP : Nat.Prime P) (hP2 : 2 < P) (hndvd : ¬ ((P : ℤ) ∣ b)) :
    (∑ p ∈ (b.natAbs * P).primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ b.natAbs.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ)) + 1 / (P : ℝ) := by
  have hb_ne : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
  have hP_not : P ∉ b.natAbs.primeFactors := fun h => hndvd (Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors h))
  rw [Nat.primeFactors_mul hb_ne hP.ne_zero, hP.primeFactors, Finset.filter_union,
    Finset.filter_singleton, ite_eq_left hP2]
  have hdisj : Disjoint (b.natAbs.primeFactors.filter (fun p => 2 < p)) {P} :=
    Finset.disjoint_singleton_right.mpr fun h => hP_not (Finset.mem_filter.mp h).1
  rw [Finset.sum_union hdisj, Finset.sum_singleton]

lemma inner_q_sum_le {b : ℤ} {P h i d' : ℕ} {x X1 X0_s X0_sieve_raw u0 : ℝ}
    (hb0 : b ≠ 0) (hbe : Even b) (hP_pr : Nat.Prime P) (hP_gt2 : 2 < P) (hP_ndvd : ¬ ((P : ℤ) ∣ b))
    (hL_pos : 0 < Real.log x) (hX1_pos : 0 < X1) (hX0_ge10 : 10 ≤ X0_s) (hX0_raw : X0_sieve_raw ≤ X0_s)
    (hlogX1'_lo : 2 * Real.log x / 3 ≤ Real.log (X1 / (P : ℝ) ^ h))
    (hu0_2 : 2 ≤ u0) (hu0_hi : u0 ≤ (Real.log x) ^ (1 / 2 : ℝ))
    (hL_X0 : (3 * Real.log X0_s) ^ 2 ≤ Real.log x)
    (hd'1 : 1 ≤ d') (hcop : Nat.Coprime d' (b.natAbs * P))
    (hTLS : ∀ X : ℝ, X0_sieve_raw ≤ X →
      ∀ (e : ℕ) (b0 : ℤ) (σ : ℤ), 1 ≤ e → b0 ≠ 0 → Nat.Coprime e b0.natAbs → Even (b0 * (e : ℤ)) → (σ = 1 ∨ σ = -1) →
        (((Finset.range (Nat.floor X + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b0 + σ * (e : ℤ) * (q : ℤ))))).card : ℝ) ≤
          (4 + 1 : ℝ) * (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
            ∏ p ∈ b0.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * X / (Real.log X) ^ 2) :
    let L := Real.log x
    let X1' := X1 / (P : ℝ) ^ h
    let v' := fun d : ℕ => Real.log X1' / Real.log (X1' / (d : ℝ))
    let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (b.natAbs * P) then rho d else 0
    let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let Sstar : ℝ := 2 * C2 * ∏ p ∈ b.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let wh : ℝ := if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)
    let coef : ℝ := wh * X1 / ((P : ℝ) ^ h * L ^ 2)
    let C_small : ℝ := 9 * (Real.log X0_s) ^ 2 / 4
    (∑ q ∈ Finset.range (Nat.floor X1 + 1),
      if Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
        Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) ≤
    (if (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d' then
      coef * (20 * Sstar * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) +
        if u0 ≤ v' d' then C_small * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) else 0) else 0) := by
  intro L X1' v' rho rfun C2 Sstar wh coef C_small
  have hPh_pos : 0 < (P : ℝ) ^ h := pow_pos (by exact_mod_cast hP_pr.pos) h
  have hX1'_pos : 0 < X1' := div_pos hX1_pos hPh_pos
  have hlogX1'_pos : 0 < Real.log X1' := by linarith
  have hlogX0_pos : 0 < Real.log X0_s := Real.log_pos (by linarith)
  have hSstar_ge1 : 1 ≤ Sstar := Sstar_ge_one b
  have hwh_ge1 : 1 ≤ wh := by
    dsimp [wh]; split_ifs
    · exact le_rfl
    · have hp3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_gt2
      rw [one_le_div (by linarith)]; linarith
  have hcoef_pos : 0 < coef := by dsimp [coef]; positivity
  have hCsmall_pos : 0 < C_small := by positivity
  let Qset := (Finset.range (Nat.floor X1 + 1)).filter (fun q =>
    Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
      Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))))
  rw [← Finset.sum_filter]
  by_cases hne : Qset.Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    obtain ⟨_, hq0_pr, hq0_ge, hq0_le, _⟩ := Finset.mem_filter.mp hq0
    have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (show 0 < d' by omega)
    have hq0_le_X : (q0 : ℝ) ≤ X1' / (d' : ℝ) := by
      dsimp [X1']; rw [le_div_iff₀ hd'_pos, le_div_iff₀ hPh_pos]; linarith
    have hX_ge2 : 2 ≤ X1' / (d' : ℝ) := le_trans (by exact_mod_cast hq0_pr.two_le) hq0_le_X
    have hsup_le_q0 : ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ (q0 : ℝ) := by
      exact_mod_cast (Finset.sup_le fun p hp => hq0_ge p hp)
    have hd'P_le : (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' := by
      have h1 := (le_div_iff₀ hd'_pos).mp hq0_le_X
      nlinarith
    have hlog_div_pos : 0 < Real.log (X1' / (d' : ℝ)) := Real.log_pos (by linarith)
    have hlog_div_le : Real.log (X1' / (d' : ℝ)) ≤ Real.log X1' :=
      Real.log_le_log (by linarith) (div_le_self hX1'_pos.le (by exact_mod_cast hd'1))
    have hv'_ge1 : 1 ≤ v' d' := by dsimp [v']; rw [one_le_div hlog_div_pos]; exact hlog_div_le
    rw [ite_eq_left ⟨hd'P_le, hv'_ge1⟩]
    have hrf_eq : rfun d' = rho d' := by dsimp [rfun]; rw [ite_eq_left hcop]
    have hrho_ge1 : 1 ≤ rho d' := by
      dsimp [rho]
      have h1 : (1 : ℝ) = ∏ _p ∈ d'.primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by simp
      rw [h1]; refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      rw [one_le_div (by linarith)]; linarith
    have hsum_eq_card : (∑ _q ∈ Qset, (1 : ℝ)) = (Qset.card : ℝ) := by simp
    rw [hsum_eq_card]
    let X : ℝ := X1' / (d' : ℝ)
    have hQ_sub : Qset ⊆ (Finset.range (Nat.floor X + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + 1 * ((P ^ h * d' : ℕ) : ℤ) * (q : ℤ)))) := by
      intro q hq
      obtain ⟨_, hq_pr, _, hq_le, hq_pb⟩ := Finset.mem_filter.mp hq
      have hq_le_X : (q : ℝ) ≤ X := by
        dsimp [X, X1']; rw [le_div_iff₀ hd'_pos, le_div_iff₀ hPh_pos]; linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_floor hq_le_X; omega), hq_pr, ?_⟩
      convert hq_pb using 2; push_cast; ring
    have hcard_le : (Qset.card : ℝ) ≤ (((Finset.range (Nat.floor X + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + 1 * ((P ^ h * d' : ℕ) : ℤ) * (q : ℤ))))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hQ_sub
    by_cases hXbig : X0_s ≤ X
    · have he1 : 1 ≤ P ^ h * d' := Nat.mul_pos (pow_pos hP_pr.pos h) (by omega)
      have hcop_P_b : Nat.Coprime P b.natAbs := hP_pr.coprime_iff_not_dvd.mpr fun hd => hP_ndvd (Int.ofNat_dvd_left.mpr hd)
      have hcop_d_b : Nat.Coprime d' b.natAbs := (Nat.coprime_mul_iff_right.mp hcop).1
      have hcop_d_P : Nat.Coprime d' P := (Nat.coprime_mul_iff_right.mp hcop).2
      have hcop_e_b : Nat.Coprime (P ^ h * d') b.natAbs := (hcop_P_b.pow_left h).mul_left hcop_d_b
      have hev_be : Even (b * ((P ^ h * d' : ℕ) : ℤ)) := hbe.mul_right _
      have hsieve := hTLS X (hX0_raw.trans hXbig) (P ^ h * d') b 1 he1 hb0 hcop_e_b hev_be (Or.inl rfl)
      have hrho_e : rho (P ^ h * d') = wh * rho d' := rho_mul_pow_coprime hP_pr hP_gt2 hd'1 hcop_d_P
      have hL_ratio : (L / Real.log X1') ^ 2 ≤ 9 / 4 := by
        have h1 : L / Real.log X1' ≤ 3 / 2 := by rw [div_le_iff₀ hlogX1'_pos]; linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        norm_num at h2; exact h2
      have hkey : (4 + 1 : ℝ) * Sstar * (wh * rho d') * X / (Real.log X) ^ 2 ≤
          coef * (20 * Sstar * (rfun d' * (v' d') ^ 2 / (d' : ℝ))) := by
        rw [hrf_eq]
        have hld : Real.log (X1 / (P : ℝ) ^ h / (d' : ℝ)) ≠ 0 := hlog_div_pos.ne'
        have hl1 : Real.log (X1 / (P : ℝ) ^ h) ≠ 0 := hlogX1'_pos.ne'
        have heq1 : (4 + 1 : ℝ) * Sstar * (wh * rho d') * X / (Real.log X) ^ 2 =
            coef * (5 * Sstar * (L / Real.log X1') ^ 2 * (rho d' * (v' d') ^ 2 / (d' : ℝ))) := by
          dsimp [coef, X, X1', v', L]
          field_simp [hPh_pos.ne', hL_pos.ne', hd'_pos.ne', hl1, hld]; ring
        rw [heq1]
        have hnn : 0 ≤ rho d' * (v' d') ^ 2 / (d' : ℝ) := by positivity
        have h5 : 5 * Sstar * (L / Real.log X1') ^ 2 ≤ 20 * Sstar := by nlinarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hnn) hcoef_pos.le
      have htail_nn : 0 ≤ (if u0 ≤ v' d' then C_small * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) else 0) := by
        split_ifs
        · rw [hrf_eq]; positivity
        · exact le_rfl
      have hsieve' : (((Finset.range (Nat.floor X + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + 1 * ((P ^ h * d' : ℕ) : ℤ) * (q : ℤ))))).card : ℝ) ≤
          (4 + 1 : ℝ) * Sstar * rho (P ^ h * d') * X / (Real.log X) ^ 2 := hsieve
      rw [hrho_e] at hsieve'
      have hcomb := (hcard_le.trans hsieve').trans hkey
      exact hcomb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nn) hcoef_pos.le)
    · push Not at hXbig
      have hv_ge_u0 : u0 ≤ v' d' := by
        have hlog_lt : Real.log X ≤ Real.log X0_s := Real.log_le_log (by linarith) hXbig.le
        have h1 : 3 * Real.log X0_s ≤ L ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hL_pos.le]; exact hL_X0
        have hLsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
          rw [← Real.rpow_add hL_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        dsimp [v']; rw [le_div_iff₀ hlog_div_pos]
        have h2 : u0 * Real.log X ≤ L ^ (1 / 2 : ℝ) * Real.log X0_s :=
          mul_le_mul hu0_hi hlog_lt hlog_div_pos.le (by positivity)
        have h3 : L ^ (1 / 2 : ℝ) * Real.log X0_s ≤ L / 3 := by
          have hm := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL_pos.le (1 / 2 : ℝ)); linarith
        linarith
      rw [ite_eq_left hv_ge_u0, hrf_eq]
      have hcard_triv : (Qset.card : ℝ) ≤ X := by
        have hsub : Qset ⊆ Finset.Icc 1 (Nat.floor X) := fun q hq => by
          obtain ⟨_, hq_pr, _, hq_le, _⟩ := Finset.mem_filter.mp hq
          have hq_le_X : (q : ℝ) ≤ X := by
            dsimp [X, X1']; rw [le_div_iff₀ hd'_pos, le_div_iff₀ hPh_pos]; linarith
          exact Finset.mem_Icc.mpr ⟨hq_pr.one_le, Nat.le_floor hq_le_X⟩
        have hc : Qset.card ≤ Nat.floor X := (Finset.card_le_card hsub).trans (by simp)
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
      have hlogX_le : Real.log X ≤ Real.log X0_s := Real.log_le_log (by linarith) hXbig.le
      have hX_le_cs : X ≤ coef * (C_small * (rho d' * (v' d') ^ 2 / (d' : ℝ))) := by
        have h1 : (Real.log X) ^ 2 ≤ (Real.log X0_s) ^ 2 := pow_le_pow_left₀ hlog_div_pos.le hlogX_le 2
        have h2 : (2 / 3 : ℝ) * L ≤ Real.log X1' := by linarith
        have h3 : (4 / 9 : ℝ) * L ^ 2 ≤ (Real.log X1') ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h2 2; linarith
        have h4 : (Real.log X) ^ 2 * L ^ 2 ≤ C_small * (Real.log X1') ^ 2 := by
          dsimp [C_small]; nlinarith
        have hcoef_eq : coef * (C_small * (rho d' * (v' d') ^ 2 / (d' : ℝ))) =
            X * (wh * rho d' * (C_small * (Real.log X1') ^ 2 / ((Real.log X) ^ 2 * L ^ 2))) := by
          dsimp [coef, X, X1', v']
          have hld : Real.log (X1 / (P : ℝ) ^ h / (d' : ℝ)) ≠ 0 := hlog_div_pos.ne'
          field_simp [hPh_pos.ne', hL_pos.ne', hd'_pos.ne', hld]
        rw [hcoef_eq]
        have hge1a : 1 ≤ wh * rho d' := one_le_mul_of_one_le_of_one_le hwh_ge1 hrho_ge1
        have hge1b : 1 ≤ C_small * (Real.log X1') ^ 2 / ((Real.log X) ^ 2 * L ^ 2) := by
          rw [one_le_div (mul_pos (pow_pos hlog_div_pos 2) (pow_pos hL_pos 2))]; exact h4
        exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hge1a hge1b)
      have h20_nn : 0 ≤ coef * (20 * Sstar * (rho d' * (v' d') ^ 2 / (d' : ℝ))) := by positivity
      rw [mul_add]; linarith
  · change (∑ _q ∈ Qset, (1 : ℝ)) ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hrf_nn : 0 ≤ rfun d' := by
      dsimp [rfun, rho]; rw [ite_eq_left hcop]
      exact Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        exact div_nonneg (by linarith) (by linarith)
    have hcf0 : 0 ≤ coef := hcoef_pos.le
    have hcs0 : 0 ≤ C_small := hCsmall_pos.le
    split_ifs <;> positivity

lemma sum_part1_combine {b : ℤ} {P h i : ℕ} {X1 X1' coef Sstar C_small u0 : ℝ}
    {v' rfun : ℕ → ℝ} {S : ℕ → Prop}
    (hPh_pos : 0 < (P : ℝ) ^ h) (hX1_pos : 0 < X1) (hPh_ge1 : 1 ≤ (P : ℝ) ^ h)
    (hX1'_eq : X1' = X1 / (P : ℝ) ^ h) (hcoef_pos : 0 < coef) (hSstar_pos : 0 < Sstar) (hCsmall_pos : 0 < C_small)
    (hrf_nn : ∀ d, 0 ≤ rfun d)
    (hinner : ∀ d' : ℕ, 1 ≤ d' → ArithmeticFunction.cardFactors d' = i → Nat.Coprime d' (b.natAbs * P) →
      (∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
          Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) ≤
      (if (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d' then
        coef * (20 * Sstar * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) +
          if u0 ≤ v' d' then C_small * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) else 0) else 0)) :
    (∑ d' ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1),
      if 1 ≤ d' ∧ S d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧
        (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
        Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) ≤
    coef * (20 * Sstar * (∑ d' ∈ Finset.range (Nat.floor X1' + 1),
      if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d'
      then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0) +
    C_small * (∑ d' ∈ Finset.range (Nat.floor X1' + 1),
      if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
      then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0)) := by
  have hsub_rng : Finset.range (Nat.floor X1' + 1) ⊆ Finset.range (Nat.floor X1 + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono (by rw [hX1'_eq]; exact div_le_self hX1_pos.le hPh_ge1)))
  have hrhs_nn : ∀ d' : ℕ, 0 ≤ coef *
      (20 * Sstar * (if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d'
        then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0) +
      C_small * (if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
        then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0)) := fun d' => by
    have h0 := hrf_nn d'
    refine mul_nonneg hcoef_pos.le (add_nonneg ?_ ?_)
    · refine mul_nonneg (by positivity) ?_; split_ifs <;> positivity
    · refine mul_nonneg hCsmall_pos.le ?_; split_ifs <;> positivity
  have hterm_d : ∀ d' ∈ Finset.range (Nat.floor X1 + 1),
      (∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d' ∧ S d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧
          (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
          Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) ≤
      (if d' ∈ Finset.range (Nat.floor X1' + 1) then
        coef * (20 * Sstar * (if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d'
          then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0) +
        C_small * (if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
          then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0)) else 0) := by
    intro d' _
    by_cases hbase : 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P)
    · have hrew : (∑ q ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d' ∧ S d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧
            (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
            Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) =
          ∑ q ∈ Finset.range (Nat.floor X1 + 1),
            if Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
              Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun q _ => if_congr
          ⟨fun ⟨_, _, hq, _, _, h5, h6, h7⟩ => ⟨hq, h5, h6, h7⟩,
           fun ⟨hq, h5, h6, h7⟩ => ⟨hbase.1, hbase.2.1, hq, hbase.2.2.1, hbase.2.2.2, h5, h6, h7⟩⟩ rfl rfl
      rw [hrew]
      by_cases hd'mem : d' ∈ Finset.range (Nat.floor X1' + 1)
      · rw [ite_eq_left hd'mem]
        have hb := hinner d' hbase.1 hbase.2.2.1 hbase.2.2.2
        refine hb.trans ?_
        by_cases h1 : (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d'
        · rw [ite_eq_left h1]
          by_cases h2 : u0 ≤ v' d'
          · rw [ite_eq_left h2, ite_eq_left ⟨hbase.1, hbase.2.1, hbase.2.2.1, h1.1, h1.2⟩,
              ite_eq_left ⟨hbase.1, hbase.2.1, hbase.2.2.1, h1.1, h2⟩]
          · rw [ite_eq_right h2, ite_eq_left ⟨hbase.1, hbase.2.1, hbase.2.2.1, h1.1, h1.2⟩,
              ite_eq_right (fun h => h2 h.2.2.2.2), mul_zero]
        · rw [ite_eq_right h1]; exact hrhs_nn d'
      · rw [ite_eq_right hd'mem]
        have hzero : ∀ q ∈ Finset.range (Nat.floor X1 + 1),
            (if Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
              Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) = 0 := fun q _ => by
          rw [ite_eq_right]; rintro ⟨hq_pr, _, hle, _⟩
          have hd'_le : (d' : ℝ) ≤ X1' := by
            rw [hX1'_eq, le_div_iff₀ hPh_pos, mul_comm]
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.one_le
            exact (le_mul_of_one_le_right (mul_nonneg hPh_pos.le (Nat.cast_nonneg d')) hq1).trans hle
          exact hd'mem (Finset.mem_range.mpr (by have := Nat.le_floor hd'_le; omega))
        rw [Finset.sum_eq_zero hzero]
    · have hzero : ∀ q ∈ Finset.range (Nat.floor X1 + 1),
          (if 1 ≤ d' ∧ S d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧
            (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
            Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) = 0 := fun q _ => by
        rw [ite_eq_right]; rintro ⟨h1, h2, _, h3, h4, _⟩; exact hbase ⟨h1, h2, h3, h4⟩
      rw [Finset.sum_eq_zero hzero]
      by_cases hd'mem : d' ∈ Finset.range (Nat.floor X1' + 1)
      · rw [ite_eq_left hd'mem]; exact hrhs_nn d'
      · rw [ite_eq_right hd'mem]
  have h1 := Finset.sum_le_sum hterm_d
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_rng] at h1
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact h1

lemma sum_part2_combine {b : ℤ} {P h i : ℕ} {X1 X1' coef Sstar C_small u0 : ℝ}
    {rfun : ℕ → ℝ}
    (hPh_pos : 0 < (P : ℝ) ^ h) (hX1_pos : 0 < X1) (hPh_ge1 : 1 ≤ (P : ℝ) ^ h)
    (hX1'_eq : X1' = X1 / (P : ℝ) ^ h) (hlogX1'_pos : 0 < Real.log X1')
    (hu0_pos : 0 < u0) (hcoef_pos : 0 < coef) (hSstar_pos : 0 < Sstar) (hCsmall_pos : 0 < C_small)
    (hrf_nn : ∀ d, 0 ≤ rfun d)
    (hinner : ∀ d' : ℕ, 1 ≤ d' → ArithmeticFunction.cardFactors d' = i → Nat.Coprime d' (b.natAbs * P) →
      let v' := fun d : ℕ => Real.log X1' / Real.log (X1' / (d : ℝ))
      (∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
          Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) ≤
      (if (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d' then
        coef * (20 * Sstar * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) +
          if u0 ≤ v' d' then C_small * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) else 0) else 0)) :
    let v' := fun d : ℕ => Real.log X1' / Real.log (X1' / (d : ℝ))
    (∑ d' ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1),
      if 1 ≤ d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧
        (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
        Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) ∧ X1' ^ (1 - 1 / u0) < (d' : ℝ)
      then (1 : ℝ) else 0) ≤
    coef * ((20 * Sstar + C_small) * (∑ d' ∈ Finset.range (Nat.floor X1' + 1),
      if 1 ≤ d' ∧ True ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
      then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0)) := by
  intro v'
  have hX1'_pos : 0 < X1' := by rw [hX1'_eq]; exact div_pos hX1_pos hPh_pos
  have hsub_rng : Finset.range (Nat.floor X1' + 1) ⊆ Finset.range (Nat.floor X1 + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono (by rw [hX1'_eq]; exact div_le_self hX1_pos.le hPh_ge1)))
  have hrhs_nn : ∀ d' : ℕ, 0 ≤ coef * ((20 * Sstar + C_small) *
      (if 1 ≤ d' ∧ True ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
        then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0)) := fun d' => by
    have h0 := hrf_nn d'
    refine mul_nonneg hcoef_pos.le (mul_nonneg (by positivity) ?_)
    split_ifs <;> positivity
  have hterm_d : ∀ d' ∈ Finset.range (Nat.floor X1 + 1),
      (∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧
          (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
          Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) ∧ X1' ^ (1 - 1 / u0) < (d' : ℝ)
        then (1 : ℝ) else 0) ≤
      (if d' ∈ Finset.range (Nat.floor X1' + 1) then
        coef * ((20 * Sstar + C_small) * (if 1 ≤ d' ∧ True ∧ ArithmeticFunction.cardFactors d' = i ∧
          (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
          then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0)) else 0) := by
    intro d' _
    by_cases hbase : 1 ≤ d' ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧ X1' ^ (1 - 1 / u0) < (d' : ℝ)
    · have hrew : (∑ q ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧
            (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
            Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) ∧ X1' ^ (1 - 1 / u0) < (d' : ℝ)
          then (1 : ℝ) else 0) =
          ∑ q ∈ Finset.range (Nat.floor X1 + 1),
            if Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
              Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun q _ => if_congr
          ⟨fun ⟨_, hq, _, _, h5, h6, h7, _⟩ => ⟨hq, h5, h6, h7⟩,
           fun ⟨hq, h5, h6, h7⟩ => ⟨hbase.1, hq, hbase.2.1, hbase.2.2.1, h5, h6, h7, hbase.2.2.2⟩⟩ rfl rfl
      rw [hrew]
      by_cases hd'mem : d' ∈ Finset.range (Nat.floor X1' + 1)
      · rw [ite_eq_left hd'mem]
        have hb := hinner d' hbase.1 hbase.2.1 hbase.2.2.1
        dsimp only at hb
        refine hb.trans ?_
        by_cases h1 : (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d'
        · rw [ite_eq_left h1]
          have hvu0 : u0 ≤ v' d' := by
            have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (show 0 < d' by omega)
            have hX1'_div_gt1 : 1 < X1' / (d' : ℝ) := by
              by_contra hle; push Not at hle
              have hlog_np : Real.log (X1' / (d' : ℝ)) ≤ 0 := Real.log_nonpos (by positivity) hle
              have hv_np : v' d' ≤ 0 := div_nonpos_of_nonneg_of_nonpos hlogX1'_pos.le hlog_np
              linarith [h1.2]
            have hlog_pos : 0 < Real.log (X1' / (d' : ℝ)) := Real.log_pos hX1'_div_gt1
            have hdiv_lt : X1' / (d' : ℝ) < X1' ^ (1 / u0) := by
              rw [div_lt_iff₀ hd'_pos]
              have hsp : X1' ^ (1 / u0) * X1' ^ (1 - 1 / u0) = X1' := by
                rw [← Real.rpow_add hX1'_pos, add_sub_cancel, Real.rpow_one]
              have hgt := mul_lt_mul_of_pos_left hbase.2.2.2 (Real.rpow_pos_of_pos hX1'_pos (1 / u0))
              linarith
            have hlog_lt : Real.log (X1' / (d' : ℝ)) < Real.log X1' / u0 := by
              have h := Real.log_lt_log (by linarith) hdiv_lt
              rw [Real.log_rpow hX1'_pos] at h
              linarith [show 1 / u0 * Real.log X1' = Real.log X1' / u0 by ring]
            dsimp [v']; rw [le_div_iff₀ hlog_pos]
            have := (lt_div_iff₀ hu0_pos).mp hlog_lt
            linarith
          rw [ite_eq_left hvu0, ite_eq_left ⟨hbase.1, trivial, hbase.2.1, h1.1, hvu0⟩]
          linarith [show coef * ((20 * Sstar + C_small) * (rfun d' * v' d' ^ 2 / (d' : ℝ))) =
            coef * (20 * Sstar * (rfun d' * v' d' ^ 2 / (d' : ℝ)) + C_small * (rfun d' * v' d' ^ 2 / (d' : ℝ))) by ring]
        · rw [ite_eq_right h1]; exact hrhs_nn d'
      · rw [ite_eq_right hd'mem]
        have hzero : ∀ q ∈ Finset.range (Nat.floor X1 + 1),
            (if Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
              Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) = 0 := fun q _ => by
          rw [ite_eq_right]; rintro ⟨hq_pr, _, hle, _⟩
          have hd'_le : (d' : ℝ) ≤ X1' := by
            rw [hX1'_eq, le_div_iff₀ hPh_pos, mul_comm]
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.one_le
            exact (le_mul_of_one_le_right (mul_nonneg hPh_pos.le (Nat.cast_nonneg d')) hq1).trans hle
          exact hd'mem (Finset.mem_range.mpr (by have := Nat.le_floor hd'_le; omega))
        rw [Finset.sum_eq_zero hzero]
    · have hzero : ∀ q ∈ Finset.range (Nat.floor X1 + 1),
          (if 1 ≤ d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' (b.natAbs * P) ∧
            (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
            Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) ∧ X1' ^ (1 - 1 / u0) < (d' : ℝ)
          then (1 : ℝ) else 0) = 0 := fun q _ => by
        rw [ite_eq_right]; rintro ⟨h1, _, h2, h3, _, _, _, h4⟩; exact hbase ⟨h1, h2, h3, h4⟩
      rw [Finset.sum_eq_zero hzero]
      by_cases hd'mem : d' ∈ Finset.range (Nat.floor X1' + 1)
      · rw [ite_eq_left hd'mem]; exact hrhs_nn d'
      · rw [ite_eq_right hd'mem]
  have h1 := Finset.sum_le_sum hterm_d
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_rng] at h1
  simp_rw [← Finset.mul_sum] at h1
  exact h1

lemma main_slice_sieve :
    ∀ (b : ℤ) (C R : ℝ), b ≠ 0 → Even b → 1 ≤ C →
      let P : ℕ := sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
      let P' : ℕ := sInf {p : ℕ | Nat.Prime p ∧ P < p ∧ ¬ ((p : ℤ) ∣ b)}
      (P : ℝ) < R → R < (P' : ℝ) →
      ∃ K3 : ℝ, 1 ≤ K3 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        let L : ℝ := Real.log x
        let L2 : ℝ := Real.log L
        let bP : ℕ := Int.natAbs b * P
        let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
        let R' : ℝ := (R + (pR : ℝ)) / 2
        let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)
        let m' : ℝ := L2 - sb - 1 / (P : ℝ)
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d bP then rho d else 0
        let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
        let Sstar : ℝ := 2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ∀ h i : ℕ, (h : ℝ) ≤ C * L2 + 1 → (i : ℝ) ≤ R' * m' →
          let wh : ℝ := if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)
          let Ti : ℝ := m' ^ i / (Nat.factorial i : ℝ)
          let Mi : (ℕ → Prop) → ℝ := fun S => ∑ d ∈ Finset.range (Nat.floor (x ^ (i : ℝ)) + 1), if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = i ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x) then rfun d / (d : ℝ) else 0
          ∀ X1 : ℝ, x ^ ((3 : ℝ) / 4) ≤ X1 → X1 ≤ 3 * x →
          ∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ L ^ (1 / 2 : ℝ) →
            let coef : ℝ := wh * X1 / ((P : ℝ) ^ h * L ^ 2)
            let cnt : (ℕ → Prop) → ℝ := fun S => ∑ d' ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1), if 1 ≤ d' ∧ S d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' bP ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧ Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0
            (∀ S : ℕ → Prop, cnt S ≤ coef * (20 * Sstar * u0 ^ 2 * Mi S + 7 * K3 * u0 ^ 2 * Real.exp (-u0) * Ti)) ∧
            (∑ d' ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1), if 1 ≤ d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' bP ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧ Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) ∧ (X1 / (P : ℝ) ^ h) ^ (1 - 1 / u0) < (d' : ℝ) then (1 : ℝ) else 0) ≤ coef * (140 * K3 * Sstar * u0 ^ 2 * Real.exp (-u0) * Ti) := by
  intro b C R hb0 hbe hC P P' hPR hRP'
  obtain ⟨hP_pr, hP_gt2, hP_ndvd, hP'_pr, hP_lt_P', hP'_ndvd, hP'_min⟩ := least_nondiv_primes hb0 hbe
  let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
  let R' : ℝ := (R + (pR : ℝ)) / 2
  have hpR_le_P' : pR ≤ P' := Nat.sInf_le ⟨hP'_pr, hRP'⟩
  have hne_pR : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := ⟨P', hP'_pr, hRP'⟩
  have hpR_mem := Nat.sInf_mem hne_pR
  have hR'_pos : 0 < R' := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pr.pos
    dsimp [R']; linarith [hpR_mem.2]
  have hR'_lt_P' : R' < (P' : ℝ) := by
    have h1 : (pR : ℝ) ≤ (P' : ℝ) := by exact_mod_cast hpR_le_P'
    dsimp [R']; linarith [hpR_mem.2]
  -- Two-linear sieve with ε = 1
  obtain ⟨X0_sieve_raw, hTLS⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve 1 zero_lt_one
  let X0_s : ℝ := max 10 X0_sieve_raw
  have hX0_ge10 : 10 ≤ X0_s := le_max_left _ _
  have hlogX0_pos : 0 < Real.log X0_s := Real.log_pos (by linarith)
  -- Weight tail with R := R'
  obtain ⟨K4, hK4_ge1, x0_wt, hWT⟩ := Conjectures.Goldbach.KcOmegaWeightTail R' hR'_pos
  let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let Sstar : ℝ := 2 * C2 * ∏ p ∈ b.natAbs.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hSstar_ge1 : 1 ≤ Sstar := Sstar_ge_one b
  let C_small : ℝ := 9 * (Real.log X0_s) ^ 2 / 4
  have hCsmall_pos : 0 < C_small := by positivity
  let K3 : ℝ := max 1 ((20 * Sstar + C_small) * K4)
  have hK3_ge1 : 1 ≤ K3 := le_max_left _ _
  -- Large x0 threshold
  let L0 : ℝ := max 10000 (max ((100 * C * Real.log (P : ℝ) + 100 * Real.log (P : ℝ) + 100) ^ 2)
    (max ((3 * Real.log X0_s) ^ 2 + 100) (Real.log ((b.natAbs * P : ℕ) : ℝ) + 100)))
  let x0 : ℝ := max x0_wt (Real.exp L0)
  refine ⟨K3, hK3_ge1, x0, ?_⟩
  intro x hx L L2 bP _pR _R' sb m' rho rfun _C2 _Sstar h i hh hi wh Ti Mi X1 hX1_lo hX1_hi u0 hu0_2 hu0_hi coef cnt
  have hx_wt : x0_wt ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp L0 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L0) hx_exp
  have hL_ge : L0 ≤ L := by simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos L0) hx_exp
  have hL_10000 : 10000 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < P by omega))
  -- b' = b * P setup for WeightTail
  let b' : ℤ := b * (P : ℤ)
  have hb'0 : b' ≠ 0 := mul_ne_zero hb0 (by exact_mod_cast hP_pr.ne_zero)
  have hb'e : Even b' := hbe.mul_right (P : ℤ)
  have hb'abs : b'.natAbs = bP := by dsimp [b', bP]; rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hb'le_x : (b'.natAbs : ℝ) ≤ x := by
    rw [hb'abs]
    have hbP_pos : (0 : ℝ) < (bP : ℝ) := by exact_mod_cast (Nat.mul_pos (Int.natAbs_pos.mpr hb0) hP_pr.pos)
    have h1 : Real.log (bP : ℝ) ≤ L := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)))
      dsimp [bP]; linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hbP_pos, Real.exp_log hx_pos] at h2
  have hsb' : (∑ p ∈ b'.natAbs.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ)) = sb + 1 / (P : ℝ) := by
    rw [hb'abs]; exact sb_mul_prime hb0 hP_pr hP_gt2 hP_ndvd
  have hm'_eq : L2 - (∑ p ∈ b'.natAbs.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ)) = m' := by
    rw [hsb']; dsimp [m']; ring
  have hsmall_b' : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b' := by
    intro p hpr hpR'
    by_cases hpP : p = P
    · subst hpP; exact dvd_mul_left (P : ℤ) b
    · have hltP' : p < P' := by exact_mod_cast lt_of_le_of_lt hpR' hR'_lt_P'
      exact (hP'_min p hpr hltP' hpP).mul_right (P : ℤ)
  -- Scale estimates for X1' = X1 / P^h
  let X1' : ℝ := X1 / (P : ℝ) ^ h
  have hPh_pos : 0 < (P : ℝ) ^ h := pow_pos (by exact_mod_cast hP_pr.pos) h
  have hPh_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP_pr.one_le)
  have hX1_pos : 0 < X1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hX1_lo
  have hX1'_pos : 0 < X1' := div_pos hX1_pos hPh_pos
  have hX1'_hi : X1' ≤ 3 * x := (div_le_self hX1_pos.le hPh_ge1).trans hX1_hi
  have hhlogP_le : (h : ℝ) * Real.log (P : ℝ) ≤ L / 12 := by
    have hL2_le : L2 ≤ 2 * L ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hL_pos] at h1
      dsimp [L2]; linarith
    have hA : 100 * C * Real.log (P : ℝ) + 100 * Real.log (P : ℝ) + 100 ≤ L ^ (1 / 2 : ℝ) := by
      have h1 : (100 * C * Real.log (P : ℝ) + 100 * Real.log (P : ℝ) + 100) ^ 2 ≤ L :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hL_pos.le]; exact h1
    have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
      rw [← Real.rpow_add hL_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hL12_1 : (1 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hL_pos.le]; linarith
    have h1 : (h : ℝ) * Real.log (P : ℝ) ≤ (C * L2 + 1) * Real.log (P : ℝ) :=
      mul_le_mul_of_nonneg_right hh hlogP_pos.le
    have h2 : (C * L2 + 1) * Real.log (P : ℝ) ≤ (2 * C * Real.log (P : ℝ) + Real.log (P : ℝ)) * L ^ (1 / 2 : ℝ) := by
      have hCL : C * L2 ≤ 2 * C * L ^ (1 / 2 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hL2_le (by linarith : 0 ≤ C); linarith
      have hm := mul_le_mul_of_nonneg_right (show C * L2 + 1 ≤ (2 * C + 1) * L ^ (1 / 2 : ℝ) by linarith) hlogP_pos.le
      linarith
    have h3 : (2 * C * Real.log (P : ℝ) + Real.log (P : ℝ)) * L ^ (1 / 2 : ℝ) ≤ L / 12 := by
      have hcoef : 12 * (2 * C * Real.log (P : ℝ) + Real.log (P : ℝ)) ≤ L ^ (1 / 2 : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL_pos.le (1 / 2 : ℝ))
      linarith
    linarith
  have hlogX1'_lo : 2 * L / 3 ≤ Real.log X1' := by
    dsimp [X1']; rw [Real.log_div hX1_pos.ne' hPh_pos.ne', Real.log_pow]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hX1_lo
    rw [Real.log_rpow hx_pos] at h1
    dsimp [L]; linarith
  have hlogX1'_pos : 0 < Real.log X1' := by linarith
  have hX1'_lo : x ^ (1 / 2 : ℝ) ≤ X1' := by
    have h1 : Real.log (x ^ (1 / 2 : ℝ)) ≤ Real.log X1' := by
      rw [Real.log_rpow hx_pos]; dsimp [L] at hlogX1'_lo; linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (Real.rpow_pos_of_pos hx_pos _), Real.exp_log hX1'_pos] at h2
  have hwh_ge1 : 1 ≤ wh := by
    dsimp [wh]; split_ifs
    · exact le_rfl
    · have hp3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_gt2
      rw [one_le_div (by linarith)]; linarith
  have hcoef_pos : 0 < coef := by dsimp [coef]; positivity
  -- Apply WeightTail to b' = b * P, r' = i, X1' = X1 / P^h, u0 = u0, l = 2
  have hWT_app := hWT x hx_wt b' hb'0 hb'le_x i (by rw [hm'_eq]; exact hi) X1' u0 hX1'_lo hX1'_hi hu0_2 hu0_hi
  -- Note varpi(b') = 0, so r(b') = i, and rfun(b') = rfun!
  have hvarpi0 : (if Even b' then 0 else 1) = 0 := ite_eq_left hb'e
  -- Pointwise inner q-sum bound for any d'
  let v' : ℕ → ℝ := fun d => Real.log X1' / Real.log (X1' / (d : ℝ))
  have hL_X0 : (3 * Real.log X0_s) ^ 2 ≤ L := by
    have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
    linarith
  have hinner_bd : ∀ d' : ℕ, 1 ≤ d' → ArithmeticFunction.cardFactors d' = i → Nat.Coprime d' bP →
      (∑ q ∈ Finset.range (Nat.floor X1 + 1),
        if Nat.Prime q ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P : ℝ) ^ h * (d' : ℝ) * (q : ℝ) ≤ X1 ∧
          Nat.Prime (Int.toNat (b + (P : ℤ) ^ h * (d' : ℤ) * (q : ℤ))) then (1 : ℝ) else 0) ≤
      (if (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d' then
        coef * (20 * Sstar * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) +
          if u0 ≤ v' d' then C_small * (rfun d' * (v' d') ^ 2 / (d' : ℝ)) else 0) else 0) :=
    fun d' hd'1 _ hcop => inner_q_sum_le (i := i) hb0 hbe hP_pr hP_gt2 hP_ndvd hL_pos hX1_pos hX0_ge10
      (le_max_right 10 X0_sieve_raw) hlogX1'_lo hu0_2 hu0_hi hL_X0 hd'1 hcop hTLS
  -- Helper: connect our Yl/Mx on X1' to hWT_app
  have hWT_rfun : ∀ S : ℕ → Prop,
      (∑ d' ∈ Finset.range (Nat.floor X1' + 1),
        if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
        then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0) ≤ K4 * u0 ^ 2 * Real.exp (-u0) * Ti ∧
      (∑ d' ∈ Finset.range (Nat.floor X1' + 1),
        if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d'
        then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0) ≤ u0 ^ 2 * Mi S + K4 * u0 ^ 2 * Real.exp (-u0) * Ti := by
    intro S
    obtain ⟨hYu0, hY1⟩ := (hWT_app S 2 (Or.inr rfl)).2 hsmall_b'
    have hrf_congr : ∀ d, (if Nat.Coprime d b'.natAbs ∧ Even (b' * (d : ℤ)) then rho d else 0) = rfun d := fun d => by
      dsimp only [rfun]; rw [hb'abs]
      have : Even (b' * (d : ℤ)) := hb'e.mul_right (d : ℤ)
      simp [this]
    dsimp only at hYu0 hY1
    rw [hvarpi0, add_zero, hm'_eq] at hYu0 hY1
    have hsum_u0 : (∑ d' ∈ Finset.range (Nat.floor X1' + 1),
        if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
        then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0) =
        ∑ d' ∈ Finset.range (Nat.floor X1' + 1),
        if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ u0 ≤ v' d'
        then (if Nat.Coprime d' b'.natAbs ∧ Even (b' * (d' : ℤ)) then rho d' else 0) * (v' d') ^ 2 / (d' : ℝ) else 0 :=
      Finset.sum_congr rfl fun d _ => by rw [hrf_congr]
    have hsum_1 : (∑ d' ∈ Finset.range (Nat.floor X1' + 1),
        if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d'
        then rfun d' * (v' d') ^ 2 / (d' : ℝ) else 0) =
        ∑ d' ∈ Finset.range (Nat.floor X1' + 1),
        if 1 ≤ d' ∧ S d' ∧ ArithmeticFunction.cardFactors d' = i ∧ (d' : ℝ) * ((d'.primeFactors.sup id : ℕ) : ℝ) ≤ X1' ∧ 1 ≤ v' d'
        then (if Nat.Coprime d' b'.natAbs ∧ Even (b' * (d' : ℤ)) then rho d' else 0) * (v' d') ^ 2 / (d' : ℝ) else 0 :=
      Finset.sum_congr rfl fun d _ => by rw [hrf_congr]
    have hsum_Mi : (∑ d ∈ Finset.range (Nat.floor (x ^ (i : ℝ)) + 1),
        if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = i ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        then (if Nat.Coprime d b'.natAbs ∧ Even (b' * (d : ℤ)) then rho d else 0) / (d : ℝ) else 0) = Mi S :=
      Finset.sum_congr rfl fun d _ => by rw [hrf_congr]
    constructor
    · exact hsum_u0.trans_le hYu0
    · exact hsum_1.trans_le (hY1.trans_eq (by rw [hsum_Mi]))
  have hTi_nn : 0 ≤ Ti := by
    by_cases hi0 : i = 0
    · dsimp [Ti]; rw [hi0]; norm_num
    · have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
      have hm'_nn : 0 ≤ m' := by nlinarith
      dsimp [Ti]; positivity
  -- Prove both conclusions!
  have hrf_nn : ∀ d, 0 ≤ rfun d := fun d => by
    dsimp [rfun, rho]; split_ifs
    · exact Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  constructor
  · intro S
    obtain ⟨hYu0, hY1⟩ := hWT_rfun S
    have hcnt_le := sum_part1_combine (b := b) (P := P) (h := h) (i := i) (X1 := X1) (X1' := X1')
      (coef := coef) (Sstar := Sstar) (C_small := C_small) (u0 := u0) (v' := v') (rfun := rfun) (S := S)
      hPh_pos hX1_pos hPh_ge1 rfl hcoef_pos (by linarith) hCsmall_pos hrf_nn hinner_bd
    have hK_le : (20 * Sstar + C_small) * K4 ≤ 7 * K3 := by
      have : (20 * Sstar + C_small) * K4 ≤ K3 := le_max_right _ _
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hY1 (by positivity : 0 ≤ 20 * Sstar)
    have hm2 := mul_le_mul_of_nonneg_left hYu0 hCsmall_pos.le
    have hm3 := mul_le_mul_of_nonneg_right hK_le (show 0 ≤ u0 ^ 2 * Real.exp (-u0) * Ti by positivity)
    refine hcnt_le.trans (mul_le_mul_of_nonneg_left ?_ hcoef_pos.le)
    linarith [
      show 20 * Sstar * (u0 ^ 2 * Mi S + K4 * u0 ^ 2 * Real.exp (-u0) * Ti) + C_small * (K4 * u0 ^ 2 * Real.exp (-u0) * Ti) =
        20 * Sstar * u0 ^ 2 * Mi S + (20 * Sstar + C_small) * K4 * (u0 ^ 2 * Real.exp (-u0) * Ti) by ring,
      show 7 * K3 * (u0 ^ 2 * Real.exp (-u0) * Ti) = 7 * K3 * u0 ^ 2 * Real.exp (-u0) * Ti by ring]
  · obtain ⟨hYu0, _⟩ := hWT_rfun (fun _ => True)
    have hcnt_le := sum_part2_combine (b := b) (P := P) (h := h) (i := i) (X1 := X1) (X1' := X1')
      (coef := coef) (Sstar := Sstar) (C_small := C_small) (u0 := u0) (rfun := rfun)
      hPh_pos hX1_pos hPh_ge1 rfl hlogX1'_pos (by linarith) hcoef_pos (by linarith) hCsmall_pos hrf_nn hinner_bd
    dsimp only at hcnt_le
    have hK_le : (20 * Sstar + C_small) * K4 ≤ 140 * K3 * Sstar := by
      have h1' : (20 * Sstar + C_small) * K4 ≤ K3 := le_max_right _ _
      have h2' : K3 ≤ K3 * Sstar := le_mul_of_one_le_right (by linarith : 0 ≤ K3) hSstar_ge1
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hYu0 (show 0 ≤ 20 * Sstar + C_small by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hK_le (show 0 ≤ u0 ^ 2 * Real.exp (-u0) * Ti by positivity)
    refine hcnt_le.trans (mul_le_mul_of_nonneg_left ?_ hcoef_pos.le)
    change _ ≤ 140 * K3 * Sstar * u0 ^ 2 * Real.exp (-u0) * Ti
    have heq1 : (20 * Sstar + C_small) * (K4 * u0 ^ 2 * Real.exp (-u0) * Ti) =
        (20 * Sstar + C_small) * K4 * (u0 ^ 2 * Real.exp (-u0) * Ti) := by ring
    have heq2 : 140 * K3 * Sstar * (u0 ^ 2 * Real.exp (-u0) * Ti) =
        140 * K3 * Sstar * u0 ^ 2 * Real.exp (-u0) * Ti := by ring
    convert (hm1.trans_eq heq1).trans (hm2.trans_eq heq2) using 2
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
end
end KcSS

theorem Conjectures.Goldbach.KcOmegaSliceSieve : (by
  classical
  exact
    ∀ (b : ℤ) (C R : ℝ), b ≠ 0 → Even b → 1 ≤ C →
      let P : ℕ := sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p:ℤ) ∣ b)}
      let P' : ℕ := sInf {p : ℕ | Nat.Prime p ∧ P < p ∧ ¬ ((p:ℤ) ∣ b)}
      (P:ℝ) < R → R < (P' : ℝ) →
      ∃ K3 : ℝ, 1 ≤ K3 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        let L : ℝ := Real.log x
        let L2 : ℝ := Real.log L
        let bP : ℕ := Int.natAbs b * P
        let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p:ℝ)}
        let R' : ℝ := (R + (pR:ℝ)) / 2
        let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
        let m' : ℝ := L2 - sb - 1/(P:ℝ)
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d bP then rho d else 0
        let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
        let Sstar : ℝ := 2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        ∀ h i : ℕ, (h:ℝ) ≤ C * L2 + 1 → (i:ℝ) ≤ R' * m' →
          let wh : ℝ := if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)
          let Ti : ℝ := m'^i / (Nat.factorial i : ℝ)
          let Mi : (ℕ → Prop) → ℝ := fun S => ∑ d ∈ Finset.range (Nat.floor (x^(i:ℝ)) + 1), if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = i ∧ (∀ p ∈ d.primeFactors, (p:ℝ) ≤ x) then rfun d / (d:ℝ) else 0
          ∀ X1 : ℝ, x^((3:ℝ)/4) ≤ X1 → X1 ≤ 3 * x →
          ∀ u0 : ℝ, 2 ≤ u0 → u0 ≤ L^(1/2:ℝ) →
            let coef : ℝ := wh * X1 / ((P:ℝ)^h * L^2)
            let cnt : (ℕ → Prop) → ℝ := fun S => ∑ d' ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1), if 1 ≤ d' ∧ S d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' bP ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P:ℝ)^h * (d':ℝ) * (q:ℝ) ≤ X1 ∧ Nat.Prime (Int.toNat (b + (P:ℤ)^h * (d':ℤ) * (q:ℤ))) then (1:ℝ) else 0
            (∀ S : ℕ → Prop, cnt S ≤ coef * (20 * Sstar * u0^2 * Mi S + 7 * K3 * u0^2 * Real.exp (-u0) * Ti)) ∧
            (∑ d' ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1), if 1 ≤ d' ∧ Nat.Prime q ∧ ArithmeticFunction.cardFactors d' = i ∧ Nat.Coprime d' bP ∧ (∀ p ∈ d'.primeFactors, p ≤ q) ∧ (P:ℝ)^h * (d':ℝ) * (q:ℝ) ≤ X1 ∧ Nat.Prime (Int.toNat (b + (P:ℤ)^h * (d':ℤ) * (q:ℤ))) ∧ (X1 / (P:ℝ)^h)^(1 - 1/u0) < (d':ℝ) then (1:ℝ) else 0) ≤ coef * (140 * K3 * Sstar * u0^2 * Real.exp (-u0) * Ti)) := by
  exact KcSS.main_slice_sieve
