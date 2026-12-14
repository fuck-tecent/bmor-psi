import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFullIntegral
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuPwr
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuGcdWave
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuParseval
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHybrid

/-! Frequency-integrated major-arc sums. The split by gcd and the support
arguments are adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaTypicalLiouvilleCancellation, major_arc_chowla_bound. -/

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU.MA

private lemma reduced_coprime {q h g N : ℕ} {β : ℕ → ℂ}
    (hβ : ∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h)
    (hg : g ∣ q) (hg0 : 0 < g) {n : ℕ} (hn : g * n ∈ Ioc N (2*N))
    (hgn : (g * n).gcd q = g) (hnz : β (g * n) ≠ 0) :
    n.Coprime ((q / g) * h) := by
  have hc : n.Coprime h := (hβ _ hn hnz).coprime_dvd_left (dvd_mul_left n g)
  have hq : n.Coprime (q / g) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hg0
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hg, hgn, mul_one]
  exact hq.mul_right hc

private lemma full_at {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV : ∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p)
    {h q M N Z : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q) (hM : 1 ≤ M) (hNq : q ≤ N)
    {L A U Y T B : ℝ} (hL : 8 ≤ L) (hql : (q : ℝ) ≤ L^A) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime (q*h))
    (hcop_m : ∀ m ∈ Ioc M (2*M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime (q*h))
    (β : ℕ → ℂ) (j a : ℤ) (ω : ℝ)
    (hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ B)
    (hβ_cop : ∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h)
    (hc : ∀ s : ℕ, s ∣ q → ∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → ∀ b : ℕ → ℂ,
      (∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ B) →
      on (fun t => BChar P h (s*h) M n Z j q a ω t b) T ≤ L^U * Y / ((M:ℝ)*n)) :
    on (fun t => Pwr P h (q*h) M N Z j q a ω t β) T ≤
      (((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)) * L^(U + A + 10) * Y := by
  let E := (2:ℝ)^j * (∏ i : Fin k, P.V i)
  let K := E^2 * ((M:ℝ)*N)
  have hK : 0 ≤ K := by unfold K; positivity
  let b₁ (g n : ℕ) : ℂ :=
    if n ∈ Ioc (N / g) (2 * (N / g)) ∧ g * n ∈ Ioc N (2 * N) ∧ (g * n).gcd q = g
    then β (g * n) else 0
  let b₂ (g n : ℕ) : ℂ :=
    if n = 2 * (N / g) + 1 ∧ g * n ∈ Ioc N (2 * N) ∧ (g * n).gcd q = g
    then β (g * n) else 0
  let W (s n : ℕ) (b : ℕ → ℂ) := fun t => UnitPwr P h (s*h) M n Z j q a ω t b
  have hW (s n : ℕ) (b : ℕ → ℂ) : Continuous (W s n b) := by
    unfold W UnitPwr
    exact continuous_finsetSum _ fun r _ => (wave_continuous P h (s*h) M n Z j q a ω b r).norm.pow 2
  have hub (s : ℕ) (hs : s ∣ q) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2*N) (b : ℕ → ℂ)
      (hbn : ∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ B)
      (hbc : ∀ i ∈ Ioc n (2*n), b i ≠ 0 → i.Coprime (s*h)) :
      on (W s n b) T ≤ 2 * K * (L^U * Y) := by
    have hsh : s*h ∣ q*h := Nat.mul_dvd_mul_right hs h
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs hq
    let _ : NeZero (s*h) := ⟨by positivity⟩
    refine on_normalized_bound (E := E) (M := M) (N := N) (n := n)
      (by positivity) (by positivity) (by exact_mod_cast hnN)
      (by positivity) ?_ (hc s hs n hn hnN b hbn)
    intro t
    exact parseval P hV hM hn j a ω t hB hbn
      (fun i hi => (hcop_b i hi).coprime_dvd_right hsh)
      (fun m hm hmh hz => (hcop_m m hm hmh hz).coprime_dvd_right hsh) hbc
  refine le_trans ?_ (on_divisor_cost (U := U) hL hq hql hK hY)
  refine on_reduced_bound
    (G₁ := fun g => W (q/g) (N/g) (b₁ g))
    (G₂ := fun g => W (q/g) (N/g+1) (b₂ g))
    (pwr_continuous P h (q*h) M N Z j q a ω β)
    (fun _ _ => hW _ _ _) (fun _ _ => hW _ _ _)
    (fun t => dyadic_gcd_reduction P hq hh hM hNq j a ω t hcop_b hcop_m hβ_cop) ?_
  intro g hg
  have hgd := (Nat.mem_divisors.mp hg).1
  have hgp : 0 < g := Nat.pos_of_mem_divisors hg
  have hgN : g ≤ N := (Nat.le_of_dvd hq hgd).trans hNq
  have hNp : 1 ≤ N / g := Nat.div_pos hgN hgp
  have hu := Nat.div_le_self N g
  have hu' := Nat.div_dvd_of_dvd hgd
  constructor
  · refine hub _ hu' _ hNp (by omega) _ ?_ ?_
    · intro i _
      unfold b₁
      split
      · rename_i hi; exact hβ _ hi.2.1
      · exact (norm_zero.le.trans hB)
    · intro i _ hi
      unfold b₁ at hi
      split at hi
      · rename_i hp; exact reduced_coprime hβ_cop hgd hgp hp.2.1 hp.2.2 hi
      · exact absurd rfl hi
  · refine hub _ hu' _ (by omega) (by omega) _ ?_ ?_
    · intro i _
      unfold b₂
      split
      · rename_i hi; exact hβ _ hi.2.1
      · exact (norm_zero.le.trans hB)
    · intro i _ hi
      unfold b₂ at hi
      split at hi
      · rename_i hp; exact reduced_coprime hβ_cop hgd hgp hp.2.1 hp.2.2 hi
      · exact absurd rfl hi

private lemma fit {M N n h q s H : ℕ} {R : ℝ} (hh : 1 ≤ h) (hq : 1 ≤ q)
    (hMN : M*N ≤ H) (hs : s ∣ q) (hn : n ≤ 2*N) (hR : 1 ≤ R)
    (he : R = (M:ℝ)*N/h) :
    M*n ≤ 2*H ∧ R ≤ (H:ℝ) ∧ (M:ℝ)*n ≤ 2*R*((s*h:ℕ):ℝ) := by
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs hq
  have hhl : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hle : M*n ≤ 2*(M*N) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hn
  refine ⟨hle.trans (Nat.mul_le_mul_left 2 hMN), ?_, ?_⟩
  · rw [he]
    exact (div_le_self (by positivity) hhl).trans (by exact_mod_cast hMN)
  · have hm : (M:ℝ)*N = R*h := by rw [he, div_mul_cancel₀ _ (by positivity)]
    calc
      _ ≤ 2*((M:ℝ)*N) := by exact_mod_cast hle
      _ = 2*R*h := by rw [hm, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hs0))
        (by positivity)

theorem full (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ))
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q M N Z : ℕ), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → q ≤ N →
    1 ≤ M → 1 ≤ N → Real.exp (L/100) ≤ (M:ℝ) → M*N ≤ H →
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1/2 - ε/16)) →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (∃ j₀, P.pool ⟨0,hk⟩ = ChowlaPoolTypeI.poolH ε H j₀) →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*H) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    (∀ b ∈ prodSet P, b.Coprime (q*h)) →
    (∀ m ∈ Ioc M (2*M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime (q*h)) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R = (M:ℝ)*N/h →
    let F := fun t => Pwr P h (q*h) M N Z j q a ω t β
    let K := ((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)
    (∀ T : ℝ, R ≤ T → on F T ≤ K * L^(2*C_beta+A0+20)*T) ∧
    on F (R * L^A1) ≤ K * L^(-D)*R := by
  have hhy := hybrid hGRH hε hε' hA hCb
    (by linarith : 1 ≤ D + A0 + 10) hA1 hk
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhy, ht.eventually_ge_atTop 8] with H hb hL
  intro L h q M N Z hhH hh hq hql hNq hM _ hMe hMN hZ hZ' P hV hv hp hp' hcop_b hcop_m
    β j a ω R hβ hβ_cop hω hR he
  have hl : 8 ≤ L := hL
  have hw (s : ℕ) (hs : s ∣ q) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2*N) (b : ℕ → ℂ)
      (hbn : ∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ L^C_beta) :
      let f := fun t => BChar P h (s*h) M n Z j q a ω t b
      (∀ T : ℝ, R ≤ T → on f T ≤ L^(2*C_beta+10)*T/((M:ℝ)*n)) ∧
      on f (R * L^A1) ≤ L^(-(D + A0 + 10))*R/((M:ℝ)*n) := by
    obtain ⟨hmn, hRH, hsq⟩ := fit hh hq hMN hs hnN hR he
    exact hb h q s M n Z hhH hh hq hql hs hM hn hMe hmn hZ hZ'
      P hV hv hp hp' b j a ω R hbn hω hR hRH hsq
  constructor
  · intro T hT
    have ht' : 0 ≤ T := by linarith
    rw [show 2*C_beta+A0+20 = (2*C_beta+10)+A0+10 by ring]
    exact full_at P hV hh hq hM hNq hl hql ht' (by positivity) hcop_b hcop_m
      β j a ω hβ hβ_cop (fun s hs n hn hnN b hbn => (hw s hs n hn hnN b hbn).1 T hT)
  · rw [show -D = (-(D + A0 + 10))+A0+10 by ring]
    exact full_at P hV hh hq hM hNq hl hql (zero_le_one.trans hR) (by positivity)
      hcop_b hcop_m β j a ω hβ hβ_cop (fun s hs n hn hnN b hbn => (hw s hs n hn hnN b hbn).2)

end CU.MA
end
