import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSum
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.BudgetDefs

/-! Normalize the grouped Fourier bound by the two amplifier sizes. -/
noncomputable section
namespace Dwork.FKM
open Finset

private theorem amp_sqrt_cost {G E X Y : ℝ}
    (hG : 1 ≤ G) (hE : 1 ≤ E) (hY : 0 ≤ Y) (h : X ≤ Y^2) :
    Real.sqrt (10^20 * G * E^3 * X) ≤ 10^10 * G * E^2 * Y := by
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hG2 : G ≤ G^2 := le_self_pow₀ hG (by decide)
  have hE4 : E^3 ≤ E^4 := pow_le_pow_right₀ hE (by decide)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 10^20 * G * E^3 * Y^2 := by gcongr
    _ ≤ 10^20 * G^2 * E^4 * Y^2 := by gcongr
    _ = _ := by ring

private theorem amp_cost_L1 {p D : ℕ} {C L M T G : ℝ}
    (hG : 1 ≤ G) (hC : 0 ≤ C) (hL : 0 < L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hE : 1 ≤ 1 + Real.log ((p:ℝ)*(2*C)^2 + D)) :
    ampL1 G p C L M T D ≤
      10^10 * G * (1 + Real.log ((p:ℝ)*(2*C)^2 + D))^2 *
        (C*L*(p*Real.sqrt (Real.sqrt p)*T*Real.sqrt (M+p) +
         p*Real.sqrt p*Real.sqrt (M*T/L))) := by
  let x := (p:ℝ)*Real.sqrt (Real.sqrt p)*T*Real.sqrt (M+p)
  let y := (p:ℝ)*Real.sqrt p*Real.sqrt (M*T/L)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  apply amp_sqrt_cost hG hE (by positivity)
  have hx2 : (p:ℝ)*Real.sqrt p * C * (L*T)^2 * (p*C) * (M+p) = (C*L*x)^2 := by
    unfold x
    simp only [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (show (0:ℝ) ≤ M+p by positivity)]
    ring
  have hy2 : (p:ℝ)^2 * C * (L*T) * (p*C) * M = (C*L*y)^2 := by
    unfold y
    simp only [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ p by positivity),
      Real.sq_sqrt (show 0 ≤ M*T/L by positivity)]
    field_simp
  rw [hx2, hy2, mul_add (C*L), add_sq]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

private theorem amp_cost_L2 {p D : ℕ} {C L M T G : ℝ}
    (hG : 1 ≤ G) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hE : 1 ≤ 1 + Real.log ((p:ℝ)*(2*C)^2 + D)) :
    ampL2 G p C L M T D ≤
      10^10 * G * (1 + Real.log ((p:ℝ)*(2*C)^2 + D))^2 *
      (p*Real.sqrt (Real.sqrt p)*C^2*(L*T)*(M+p)) := by
  apply amp_sqrt_cost hG hE (by positivity)
  apply le_of_eq
  simp only [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  ring

private theorem amp_cost_pr {P R L M : ℝ}
    (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hL : 0 ≤ L) (hm : M = P*R) :
    2*P*L+R ≤ 2*(2*M*L+M) ∧ Real.sqrt (2*P*L*R) ≤ 2*Real.sqrt (M*L) := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  subst M
  constructor
  · have hp : P ≤ 2*(P*R) := by linarith only [mul_le_mul_of_nonneg_left hR hP0.le]
    have hr : R ≤ 2*(P*R) := by linarith only [mul_le_mul_of_nonneg_right hP hR0.le]
    rw [mul_add 2 (2*(P*R)*L)]
    exact add_le_add (by linarith only [mul_le_mul_of_nonneg_right hp hL]) hr
  · rw [show 2*P*L*R = 2*(P*R*L) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
    norm_num [Real.sqrt_le_iff]

private theorem amp_axis_cost {G E e B Z X F U : ℝ}
    (hG : 1 ≤ G) (hE : 1 ≤ E) (he : 1 ≤ e) (heE : e ≤ E)
    (hB : 1 ≤ B) (hZ : 1 ≤ Z) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hX : X ≤ 4 * 10^14 * B^2 * e^2 * F * U) :
    X ≤ 4 * 10^23 * G * Z * B^4 * E^4 * F * U := by
  have hb4 : B^2 ≤ B^4 := pow_le_pow_right₀ hB (by decide)
  have he4 : e^2 ≤ E^4 :=
    (pow_le_pow_left₀ (zero_le_one.trans he) heE 2).trans (pow_le_pow_right₀ hE (by decide))
  have hgz : (4:ℝ)*10^14 ≤ 4*10^23*G*Z := by
    calc
      _ ≤ 4*10^23*(1:ℝ)*1 := by norm_num
      _ ≤ _ := by gcongr
  exact hX.trans (by gcongr)

private theorem amp_quad_cost {G E e B Z X F U : ℝ}
    (hG : 1 ≤ G) (he : 1 ≤ e) (heE : e ≤ E)
    (hB : 1 ≤ B) (hZ : 1 ≤ Z) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hX : X ≤ 4 * 10^10 * G * E^2 * F * U) :
    10^13*Z*B^4*e^2*X ≤ 4 * 10^23 * G * Z * B^4 * E^4 * F * U := by
  have hG0 := zero_lt_one.trans_le hG
  have hZ0 := zero_lt_one.trans_le hZ
  have he0 := zero_lt_one.trans_le he
  calc
    _ ≤ 10^13*Z*B^4*e^2*(4 * 10^10 * G * E^2 * F * U) := by gcongr
    _ ≤ 10^13*Z*B^4*E^2*(4 * 10^10 * G * E^2 * F * U) := by gcongr
    _ = _ := by ring

private theorem amp_cost_normalize {p C L M T P R E : ℝ}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hE : 0 ≤ E) (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hm : M = P*R) (B : ℝ) :
    10^8*B^2*E*(2*P*L+R)*(2*p*C)*(10^6*Real.sqrt p*C*L*T*p*C*E) ≤
      4*10^14*B^2*E^2*(C^3*L*p^2)*((2*M*L+M)*T*Real.sqrt p) := by
  calc
    _ ≤ 10^8*B^2*E*(2*(2*M*L+M))*(2*p*C)*(10^6*Real.sqrt p*C*L*T*p*C*E) := by
      gcongr
      exact (amp_cost_pr hP hR hL hm).1
    _ = _ := by ring

private theorem amp_cost_mix {p C L M T P R G E W V : ℝ}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hG : 0 ≤ G) (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hm : M = P*R)
    (hw : W ≤ 10^10 * G * E^2 *
        (C*L*(p*Real.sqrt (Real.sqrt p)*T*Real.sqrt (M+p) +
         p*Real.sqrt p*Real.sqrt (M*T/L))))
    (hv : V ≤ 10^10 * G * E^2 *
      (p*Real.sqrt (Real.sqrt p)*C^2*(L*T)*(M+p))) :
    W*(2*p*C)^2 + V*(2*p*C)*Real.sqrt (2*P*L*R) ≤
      4 * 10^10 * G * E^2 * (C^3*L*p^2) *
        (p*Real.sqrt (Real.sqrt p)*T*Real.sqrt (M+p) +
         p*Real.sqrt p*Real.sqrt (M*T/L) +
         Real.sqrt (Real.sqrt p)*T*(M+p)*Real.sqrt (M*L)) := by
  have ht := (amp_cost_pr hP hR hL hm).2
  calc
    _ ≤ (10^10 * G * E^2 *
        (C*L*(p*Real.sqrt (Real.sqrt p)*T*Real.sqrt (M+p) +
         p*Real.sqrt p*Real.sqrt (M*T/L)))) * (2*p*C)^2 +
        (10^10 * G * E^2 *
          (p*Real.sqrt (Real.sqrt p)*C^2*(L*T)*(M+p))) * (2*p*C) *
          (2*Real.sqrt (M*L)) := by
      apply add_le_add (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
      exact mul_le_mul (mul_le_mul_of_nonneg_right hv (by positivity)) ht
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

private theorem amp_cost_split {X Y F U V W S R : ℝ} (hF : 0 ≤ F) (hR : 0 ≤ R)
    (hx : X ≤ F*U) (hy : Y ≤ F*(V+W+S)) :
    X+Y ≤ F*(U+V+W+S+R) := by
  calc
    _ ≤ F*U+F*(V+W+S) := add_le_add hx hy
    _ = F*(U+V+W+S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) hF

private theorem amp_cost_card {C L p G B E Z c l U : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 2 ≤ p) (hG : 0 ≤ G)
    (hZ : 0 < Z) (hU : 0 ≤ U) (hc : C/Z ≤ c) (hl : L/Z ≤ l) :
    4*10^23*G*Z*B^4*E^4*(C^3*L*p^2)*U ≤
      (c*l)*(C^2*p*(p-1))*(8*10^23*G*Z^3*B^4*E^4*U) := by
  have hpc : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  have hl0 : 0 ≤ l := le_trans (by positivity) hl
  have hc' := (div_le_iff₀ hZ).mp hc
  have hl' := (div_le_iff₀ hZ).mp hl
  have hp' : p ≤ 2*(p-1) := by linarith only [hp]
  have hcard : C^3*L*p^2 ≤ (c*l)*(C^2*p*(p-1))*(2*Z^2) := by
    calc
      _ = C*L*p*(C^2*p) := by ring
      _ ≤ (c*Z)*(l*Z)*(2*(p-1))*(C^2*p) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 4*10^23*G*Z*B^4*E^4*((c*l)*(C^2*p*(p-1))*(2*Z^2))*U := by gcongr
    _ = _ := by ring

private theorem amp_cost_all {p D : ℕ} {C L M T P R B Z G c l : ℝ}
    (hp : 2 ≤ (p:ℝ)) (hD : 1 ≤ D)
    (hG : 1 ≤ G) (hC : 0 ≤ C) (hL : 0 < L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hm : M = P*R)
    (hB : 1 ≤ B) (hZ : 1 ≤ Z) (hc : C/Z ≤ c) (hl : L/Z ≤ l) :
    10^8*B^2*(1+Real.log D)*(2*P*L+R)*(2*(p:ℝ)*C)*ampH p C L T D +
      10^13*Z*B^4*(1+Real.log D)^2*
        (ampL1 G p C L M T D *(2*(p:ℝ)*C)^2 +
          ampL2 G p C L M T D *(2*(p:ℝ)*C)*Real.sqrt (2*P*L*R)) ≤
      (c*l)*(C^2*p*((p:ℝ)-1))*
        (8*10^23*G*Z^3*B^4*(1 + Real.log ((p:ℝ)*(2*C)^2 + D))^4*ampCost p L M T) := by
  have hD' : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have he : 1 ≤ 1+Real.log D := le_add_of_nonneg_right (Real.log_nonneg hD')
  have heE : 1+Real.log D ≤ 1+Real.log ((p:ℝ)*(2*C)^2 + D) :=
    (add_le_add_right (Real.log_le_log (by positivity) (le_add_of_nonneg_left (by positivity))) _)
  have hE := he.trans heE
  have hG' := zero_lt_one.trans_le hG
  have hZ' := zero_lt_one.trans_le hZ
  have hF : 0 ≤ C^3*L*(p:ℝ)^2 := by positivity
  have hp0 : 0 ≤ (p:ℝ) := by positivity
  apply le_trans _ (amp_cost_card hC hL.le hp hG'.le hZ' (by unfold ampCost; positivity) hc hl)
  unfold ampCost
  apply amp_cost_split (by positivity) (by positivity)
  · exact amp_axis_cost hG hE he heE hB hZ hF (by positivity)
      (amp_cost_normalize hp0 hC hL.le hT (zero_le_one.trans he) hP hR hm B)
  · exact amp_quad_cost hG he heE hB hZ hF (by positivity)
      (amp_cost_mix hp0 hC hL.le hT hM hG'.le hP hR hm
        (amp_cost_L1 hG hC hL hM hT hE) (amp_cost_L2 hG hL.le hM hT hE))

theorem ampSum_simple (hc : CorrBound) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
      {C L M T : ℝ} {D : ℕ} {a : ZMod p} {P R α β γ B Z : ℝ},
      AmpRange p Cs Ls C L M T D → a ≠ 0 →
      1/2 ≤ P → 1/2 ≤ R → 2*P*L ≤ p*C → R ≤ p*C →
      1 ≤ B → |α| * P ≤ B → |β| * R ≤ B → 1 ≤ Z →
      (∀ n ∈ Icc 1 (D^2), (n.divisors.card : ℝ) ≤ Z) →
      C/Z ≤ (Cs.card:ℝ) → L/Z ≤ (Ls.card:ℝ) → M = P*R →
      ‖ampSum a Cs Ls C P R M T α β γ D‖ ≤
        ((Cs.card:ℝ)*Ls.card)*(C^2*p*((p:ℝ)-1))*
        (K*Z^3*B^4*(1 + Real.log ((p:ℝ)*(2*C)^2 + D))^4*ampCost p L M T) := by
  obtain ⟨G, hG, hbound⟩ := ampSum_bound hc
  refine ⟨8*10^23*G, one_le_mul_of_one_le_of_one_le (by norm_num) hG, ?_⟩
  intro p hp Cs Ls C L M T D a P R α β γ B Z h ha hP hR hPL hRp hB hα hβ hZ hd hCs hLs hm
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  apply (hbound (γ := γ) h ha hP hR hPL hRp hB hα hβ hZ hd).trans
  exact amp_cost_all hp2 h.hDp hG (zero_le_one.trans h.hC) (zero_lt_one.trans_le h.hL)
    (zero_le_one.trans h.hM) (zero_le_one.trans h.hT) hP hR hm hB hZ hCs hLs

end Dwork.FKM
