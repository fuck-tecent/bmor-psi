import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.BudgetDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPhysical

/-!
A finite descent for the amplified pair.  Each partner keeps P R and
both angular budgets fixed, while dividing the second length by at least L.
This bounds the original sum by the number of remaining steps times
a uniform bound for the average of the two partners.
-/

noncomputable section
namespace Dwork.FKM
open Dwork.Tau Finset

variable {p : ℕ} [Fact p.Prime]

theorem tapered3_eq (a : ZMod p) (P R T : ℝ) (x y z : ℤ) :
    tapered3 a P R T x y z =
      ampTriple a P R T (-(x:ℝ)/p) (-(y:ℝ)/p) (-(z:ℝ)/p) := by
  simp only [tapered3, ampTriple, ampPair, mul_sum, wave]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have he (u v : ℤ) : -(u:ℝ) / p * v = -(v:ℝ) * u / p := by ring
  rw [he x i, he y j, he z k,
    show a * (k:ZMod p) * (i:ZMod p) * (j:ZMod p) =
      a * (i:ZMod p) * (j:ZMod p) * (k:ZMod p) by ring]
  ring

private lemma small_partner (a : ZMod p) {P R T α β γ : ℝ} (hr : R < 1/2) :
    ampTriple a P R T α β γ = 0 := by
  have hR : ⌊2*R⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have he : bandNZ R = ∅ := by simp [bandNZ, band, hR]
  simp [ampTriple, ampPair, he]

private lemma partner_bound {Ls : Finset ℕ} (hne : Ls.Nonempty)
    {z : ℂ} {f : ℕ → ℂ} {U V : ℝ}
    (h : ‖∑ l ∈ Ls, (z + f l)‖ ≤ (Ls.card:ℝ) * U)
    (hf : ∀ l ∈ Ls, ‖f l‖ ≤ V) :
    ‖z‖ ≤ U + V := by
  have hc : 0 < (Ls.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  apply le_of_mul_le_mul_left _ hc
  have hb : ‖∑ l ∈ Ls, f l‖ ≤ (Ls.card:ℝ) * V := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hf
  rw [mul_add]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add h hb))
  rw [sum_add_distrib, add_sub_cancel_right, sum_const, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast]

theorem amp_recur {a : ZMod p} {Ls : Finset ℕ} {L P R M T α β γ B U : ℝ}
    (hU : 0 ≤ U) (hL : 1 ≤ L) (hne : Ls.Nonempty) (hl : ∀ l ∈ Ls, L ≤ (l:ℝ))
    (hexit : 2*R < L^4) (hP : 1/2 ≤ P) (hm : P*R=M)
    (hα : |α| * P ≤ B) (hβ : |β| * R ≤ B)
    (hstep : ∀ P' R' α' β' : ℝ, 1/2 ≤ P' → 1/2 ≤ R' → P'*R'=M →
      |α'| * P' ≤ B → |β'| * R' ≤ B →
      ‖∑ l ∈ Ls, (ampTriple a P' R' T α' β' γ +
        ampTriple a (P'*l) (R'/l) T (α'/l) (β'*l) γ)‖ ≤ (Ls.card:ℝ)*U) :
    ‖ampTriple a P R T α β γ‖ ≤ 4 * U := by
  have hL0 : 0 < L := by linarith
  have aux (n : ℕ) (P R α β : ℝ) (he : 2 * R < L ^ n) (hp : 1/2 ≤ P)
      (hM : P * R = M) (hA : |α| * P ≤ B) (hB : |β| * R ≤ B) :
      ‖ampTriple a P R T α β γ‖ ≤ (n:ℝ) * U := by
    induction n generalizing P R α β with
    | zero =>
      rw [pow_zero] at he
      rw [small_partner a (by linarith : R < 1/2), norm_zero, Nat.cast_zero, zero_mul]
    | succ n ih =>
      by_cases hR : 1/2 ≤ R
      · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
        refine partner_bound hne (hstep P R α β hp hR hM hA hB) ?_
        intro l hmem
        have hl' := hl l hmem
        have hl0 := hL0.trans_le hl'
        have hp0 : 0 < P := by linarith
        apply ih
        · rw [← mul_div_assoc, div_lt_iff₀ hl0]
          rw [pow_succ] at he
          exact he.trans_le (mul_le_mul_of_nonneg_left hl' (by positivity))
        · exact hp.trans (le_mul_of_one_le_right hp0.le (hL.trans hl'))
        · rw [← hM]
          field_simp
        · rw [abs_div, abs_of_pos hl0]
          exact le_trans (le_of_eq (by field_simp : |α| / l * (P*l) = |α| * P)) hA
        · rw [abs_mul, abs_of_pos hl0]
          exact le_trans (le_of_eq (by field_simp : |β| * l * (R/l) = |β| * R)) hB
      · rw [small_partner a (lt_of_not_ge hR), norm_zero]
        positivity
  simpa only [Nat.cast_ofNat] using aux 4 P R α β hexit hP hm hα hβ

theorem freqAngle_bound {X U : ℕ} (hu : 0 < U) {x : ℤ} (hx : |x| ≤ 5 * (U:ℤ)) :
    |-(x:ℝ)/p| * freqScale X p U ≤ 5 * (X:ℝ)^(4/10000:ℝ) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu0 : (0:ℝ) < U := by exact_mod_cast hu
  have hx' : |(x:ℝ)| ≤ 5 * (U:ℝ) := by exact_mod_cast hx
  rw [freqScale, abs_div, abs_neg, abs_of_pos hp, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 5 * (U:ℝ) / p * (p / (U:ℝ)) := by gcongr
    _ = _ := by field_simp

lemma amp_recur_scales {P R M L C : ℝ} (hL : 1 ≤ L)
    (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hm : P*R=M) (h32 : 32 * M * L < C) :
    2*P*L ≤ p*C ∧ R ≤ p*C := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : 0 < P := by linarith
  have hr0 : 0 < R := by linarith
  have hm0 : 0 < M := by rw [← hm]; positivity
  have hl0 : 0 < L := by linarith
  have hc0 : 0 < C := lt_trans (by positivity) h32
  have hc := h32.le.trans (le_mul_of_one_le_left hc0.le hp)
  have hi : 2*P ≤ 32*M := by nlinarith
  have hj : R ≤ 32*M := by nlinarith
  exact ⟨(mul_le_mul_of_nonneg_right hi hl0.le).trans hc,
    hj.trans ((le_mul_of_one_le_right (by positivity) hL).trans hc)⟩

private lemma recur_allowance {K Z B E L M T : ℝ}
    (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hB : 1 ≤ B) (hE : 1 ≤ E)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hT : 1 ≤ T) (p : ℕ) :
    0 ≤ K*Z^3*B^4*E^4*ampCost p L M T + 10^8*(p:ℝ)*M*T/L ∧
    4*(K*Z^3*B^4*E^4*ampCost p L M T + 10^8*(p:ℝ)*M*T/L) ≤
      (4*(K+10^8))*Z^3*B^4*E^4*ampCost p L M T := by
  have hL0 := zero_lt_one.trans_le hL
  have hM0 := zero_lt_one.trans_le hM
  have hT0 := zero_lt_one.trans_le hT
  have hK0 := zero_lt_one.trans_le hK
  have hZ0 := zero_lt_one.trans_le hZ
  have hA : (p:ℝ)*M*T/L ≤ ampCost p L M T := by
    unfold ampCost
    exact le_add_of_nonneg_left (by positivity)
  have hF : 1 ≤ Z^3*B^4*E^4 := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hZ) (one_le_pow₀ hB))
      (one_le_pow₀ hE)
  have hA0 := le_trans (by positivity) hA
  constructor
  · positivity
  · have hpay := hA.trans (le_mul_of_one_le_left hA0 hF)
    calc
      _ = 4*(K*Z^3*B^4*E^4*ampCost p L M T + 10^8*((p:ℝ)*M*T/L)) := by ring
      _ ≤ 4*(K*Z^3*B^4*E^4*ampCost p L M T + 10^8*(Z^3*B^4*E^4*ampCost p L M T)) := by
        gcongr
      _ = _ := by ring

theorem amp_paid {a : ZMod p} {Ls : Finset ℕ} {X D : ℕ}
    {P R T C L Z E B K α β γ : ℝ}
    (h : OuterBudget.Paid X p P R T L C Z E D B (4*(K+10^8)))
    (hK : 1 ≤ K) (hne : Ls.Nonempty) (hl : ∀ l ∈ Ls, L ≤ (l:ℝ))
    (hα : |α| * P ≤ B) (hβ : |β| * R ≤ B)
    (hstep : ∀ P' R' α' β' : ℝ, 1/2 ≤ P' → 1/2 ≤ R' → P'*R'=P*R →
      2*P'*L ≤ p*C → R' ≤ p*C → |α'| * P' ≤ B → |β'| * R' ≤ B →
      ‖∑ l ∈ Ls, (ampTriple a P' R' T α' β' γ +
        ampTriple a (P'*l) (R'/l) T (α'/l) (β'*l) γ)‖ ≤
          (Ls.card:ℝ) * (K*Z^3*B^4*E^4*ampCost p L (P*R) T + 10^8*(p:ℝ)*(P*R)*T/L)) :
    ‖ampTriple a P R T α β γ‖ ≤ (p:ℝ)^2*(X:ℝ)^(-(1/1000:ℝ)) := by
  obtain ⟨h₁,h₂⟩ := recur_allowance hK h.hZ h.hB h.hE h.hL h.hM h.hT p
  refine le_trans (amp_recur h₁ h.hL hne hl (by linarith only [h.exit])
    (by linarith only [h.hP]) rfl hα hβ ?_) (h₂.trans h.bound)
  intro P' R' α' β' hP hR hm
  obtain ⟨hp,hr⟩ := amp_recur_scales (p := p) h.hL hP hR hm h.hML
  exact hstep P' R' α' β' hP hR hm hp hr

end Dwork.FKM
