import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.VaughanBox
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.VaughanDyadic
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.PrimeWeight
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Filter Classical Complex KcSec10 KcShiftP71 KcShiftP71.T2
noncomputable section

lemma mu_budget {x l X L d : ℝ} (hx : 0 < x) (hX : 0 < X) (hXx : X ≤ x)
    (hL : 1 ≤ L) (hd : 0 ≤ d) (hl : x*L^(-d) ≤ l) :
    L^(-(2*d))*x ≤ min 1 (l/X)*l := by
  have hL0 : 0 < L := by linarith
  have hr : 0 ≤ L^(-d) := by positivity
  have h1 : L^(-d) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show -d ≤ 0 by linarith)
  have h2 : L^(-d) ≤ l/X := (le_div_iff₀ hX).mpr
    ((mul_le_mul_of_nonneg_left hXx hr).trans (by linarith))
  have hm := le_min h1 h2
  have h := mul_le_mul hm hl (by positivity : 0 ≤ x*L^(-d))
    (le_min zero_le_one (div_nonneg ((by positivity : 0 ≤ x*L^(-d)).trans hl) hX.le))
  have he : L^(-(2*d))*x = L^(-d)*(x*L^(-d)) := by
    rw [show L^(-d)*(x*L^(-d)) = (L^(-d)*L^(-d))*x by ring,← Real.rpow_add hL0]
    congr 2
    ring
  exact he ▸ h

def BoxInput (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (x l δ ζ C E P K sc : ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ)
    (T : ℕ → ℝ × ℝ) (b : ℝ) : Prop :=
  let L := Real.log (H:ℝ)
  let V := (H:ℝ)^((1:ℝ)/10)
  let z := Real.exp (L^ζ)
  ∀ M₁ M₂ : ℕ, (H:ℝ)^δ ≤ M₁ → (H:ℝ)^δ ≤ M₂ →
    max b (4*(H:ℝ)^((3:ℝ)/4))/4 ≤ (M₁:ℝ)*M₂ → (M₁:ℝ)*M₂ ≤ x →
      ‖(1/(KcThm26.Vmass H k lam:ℂ))*
        cutCellBilinear H N k lam (Ioc M₁ (2*M₁)) (Ioc M₂ (2*M₂)) (roughMu (H:ℝ) ζ)
          (betaR (H:ℝ) N z V L C M₂) (fun _ => 1) (cP W) T u v‖ ≤
        K*(nScales H k lam:ℝ)*(x*l)^((1:ℝ)/4)*Real.sqrt ((M₁:ℝ)*M₂)*
        (min 1 (l/((M₁:ℝ)*M₂)))^((1:ℝ)/4)*L^(-E/2)*sc*Real.log L +
        ((M₁:ℝ)*M₂)*L^(-P)

set_option maxHeartbeats 1800000 in
theorem vaughan_bound (H : ℕ) (hH : 2 ≤ H) (N : ℤ) (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ)
    (x l ζ C E P K sc b : ℝ) (hx : 0 < x) (hl : 0 < l) (hL : 110 ≤ Real.log (H:ℝ))
    (hLs : 0 ≤ Real.log (Real.log (H:ℝ))) (hK : 0 ≤ K) (hsc : 0 ≤ sc)
    (W : ℝ → ℝ) (u v : ℕ → ℝ) (T : ℕ → ℝ × ℝ)
    (hWJ : WJ71 (H:ℝ) k lam W u v) (hu : ∀ a ∈ Aset71 k lam, b ≤ u a)
    (hv : ∀ a ∈ Aset71 k lam, v a ≤ x)
    (hA : KcShiftTII.Aset (H:ℝ) N k lam = Aset71 k lam)
    (hA' : KcShiftTII.Aset (H:ℝ) N k lam = KcThm114.Aset H k lam)
    (hV : KcShiftTII.Vmass (H:ℝ) N k lam = Vmass71 k lam)
    (hV' : KcShiftTII.Vmass (H:ℝ) N k lam = KcThm26.Vmass H k lam)
    (hT : ∀ a ∈ Aset71 k lam, (T a).1 ≤ u a ∧ v a ≤ (T a).2)
    (hz : (N.natAbs:ℝ) < Real.exp (Real.log (H:ℝ)^ζ))
    (hBox : BoxInput H N k lam x l (1/11) ζ C E P K sc W u v T b) :
    let L := Real.log (H:ℝ)
    let J := Nat.log 2 H+1
    let V := (H:ℝ)^((1:ℝ)/10)
    let z := Real.exp (L^ζ)
    |T3 H z V V (F71 (H:ℝ) N k lam W u v)| ≤
      (12*K)*(nScales H k lam:ℝ)*(J:ℝ)*Real.sqrt (x*l)*L^(1-C-E/2)*sc*Real.log L +
      (J:ℝ)^2*x*L^(1-C-P) := by
  dsimp only
  let L := Real.log (H:ℝ)
  let J := Nat.log 2 H+1
  let V := (H:ℝ)^((1:ℝ)/10)
  let z := Real.exp (L^ζ)
  let M := ⌊V⌋₊
  let F := F71 (H:ℝ) N k lam W u v
  let G := fun m n => nuz z m*cV V n*Rz z n*F (m*n)
  let b' := max b (4*(H:ℝ)^((3:ℝ)/4))
  have hL0 : 0 < L := by unfold L; linarith
  have hMh : (H:ℝ)^((1:ℝ)/11) ≤ M := cutoff_floor H (by omega) hL
  have hM : 1 ≤ M := by
    have hh : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
    exact_mod_cast (Real.one_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/11)).trans hMh
  have hHJ : H ≤ M*2^J := (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) H).le.trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hF0 : ∀ n : ℕ, H < n → F n = 0 := fun n h => F71_zero_of_lt hWJ (by exact_mod_cast h)
  have hF' : ∀ n : ℕ, (n:ℝ) < b' ∨ x < (n:ℝ) → F n = 0 :=
    F71_outside (fun a ha => max_le (hu a ha) (hWJ.2.2 a ha).1) hv
  have hdecomp := vaughan_dyadic H z V M J (by unfold V; positivity) rfl hM hHJ F hF0
  change |T3 H z V V F| ≤ _
  rw [hdecomp]
  let A := K*(nScales H k lam:ℝ)*x^((1:ℝ)/4)*l^((1:ℝ)/2)*
    L^(1-C-E/2)*sc*Real.log L
  let D := x*L^(1-C-P)
  have hA0 : 0 ≤ A := by unfold A; positivity
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hpair : ∀ i j, i < J → j < J →
      |vBox G (M*2^i) (M*2^j)| ≤ A*
        (if ((M:ℝ)*2^i)*((M:ℝ)*2^j) ≤ x then
          (((M:ℝ)*2^i)*((M:ℝ)*2^j))^((1:ℝ)/4) else 0)+D := by
    intro i j _ _
    let M₁ := M*2^i
    let M₂ := M*2^j
    let X := (M₁:ℝ)*M₂
    have he : ((M:ℝ)*2^i)*((M:ℝ)*2^j) = X := by unfold X M₁ M₂; push_cast; ring
    rw [he]
    change |vBox G M₁ M₂| ≤ _
    have hge₁ : (H:ℝ)^((1:ℝ)/11) ≤ M₁ := hMh.trans (by unfold M₁; push_cast; exact M_ge M i)
    have hge₂ : (H:ℝ)^((1:ℝ)/11) ≤ M₂ := hMh.trans (by unfold M₂; push_cast; exact M_ge M j)
    by_cases hX : X ≤ x
    swap
    · have hz : vBox G M₁ M₂ = 0 := by
        unfold vBox
        refine sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
        have hb := (box_bounds hm hn).1
        unfold G
        rw [hF' _ (Or.inr ((lt_of_not_ge hX).trans hb)),mul_zero]
      rw [hz,abs_zero,if_neg hX,mul_zero,zero_add]
      exact hD0
    rw [if_pos hX]
    by_cases hY : b'/4 ≤ X
    swap
    · have hz : vBox G M₁ M₂ = 0 := by
        unfold vBox
        refine sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
        have hb := (box_bounds hm hn).2
        unfold G
        rw [hF' _ (Or.inl (lt_of_le_of_lt hb (by linarith [lt_of_not_ge hY]))),mul_zero]
      rw [hz,abs_zero]
      positivity
    have h' := hBox M₁ M₂ hge₁ hge₂ hY hX
    rw [box_eq_cut H N hN k lam ζ V C M₁ M₂ W u v T hWJ hA hA' hV hV' hT hz,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at h'
    change L^(C-1)*|vBox G M₁ M₂| ≤ _ at h'
    have hXp : 0 < X := by unfold X M₁ M₂; positivity
    have hprof := quarter_profile hx.le hl.le hXp
    have hprod : L^(1-C)*L^(C-1) = 1 := by rw [← Real.rpow_add hL0,show 1-C+(C-1)=0 by ring,Real.rpow_zero]
    have hh := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hL0.le (1-C))
    rw [← mul_assoc,hprod,one_mul] at hh
    refine hh.trans ?_
    have p1 : L^(1-C)*L^(-E/2) = L^(1-C-E/2) := by rw [← Real.rpow_add hL0]; congr 1; ring
    have p2 : L^(1-C)*L^(-P) = L^(1-C-P) := by rw [← Real.rpow_add hL0]; congr 1
    have hs : X*L^(1-C-P) ≤ D := mul_le_mul_of_nonneg_right hX (by positivity)
    have q := mul_le_mul_of_nonneg_left hprof
      (show 0 ≤ K*(nScales H k lam:ℝ)*L^(1-C-E/2)*sc*Real.log L by positivity)
    unfold A
    rw [mul_add]
    refine add_le_add ?_ ?_
    · calc
        _ = (K*(nScales H k lam:ℝ)*L^(1-C-E/2)*sc*Real.log L)*
          ((x*l)^((1:ℝ)/4)*Real.sqrt X*(min 1 (l/X))^((1:ℝ)/4)) := by rw [← p1]; ring
        _ ≤ _ := q.trans_eq (by ring)
    · calc _ = X*(L^(1-C)*L^(-P)) := by unfold X; ring
      _ ≤ _ := by rw [p2]; exact hs
  have hsum := dyadic_sum_abs J M x A D hx.le hA0 hD0 G hpair
  refine hsum.trans_eq ?_
  have hsqrt : x^((1:ℝ)/4)*x^((1:ℝ)/4)*l^((1:ℝ)/2) = Real.sqrt (x*l) := by
    rw [← Real.rpow_add hx,Real.sqrt_eq_rpow,Real.mul_rpow hx.le hl.le]
    norm_num
  change A*((J:ℝ)*12*x^((1:ℝ)/4))+(J:ℝ)^2*D =
    (12*K)*(nScales H k lam:ℝ)*(J:ℝ)*Real.sqrt (x*l)*L^(1-C-E/2)*sc*Real.log L +
    (J:ℝ)^2*x*L^(1-C-P)
  unfold A D
  rw [← hsqrt]
  ring
end
end KcShift95.Bilinear
