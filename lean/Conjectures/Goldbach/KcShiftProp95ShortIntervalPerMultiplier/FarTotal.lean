import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.FarBound
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Filter Classical KcSec10 KcShiftP71
noncomputable section

set_option maxHeartbeats 1800000 in
theorem far_total (H : ℕ) (hH : 4 ≤ H) (N : ℤ) (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ)
    (x l b ζ C E G K S J W KC T : ℝ)
    (hx : 0 < x) (hl : 0 < l) (hxH : x ≤ H) (hHx : (H:ℝ) ≤ 4*x) (hxl : b ≤ x-l)
    (hb : 4*(H:ℝ)^((3:ℝ)/4) ≤ b) (hNcap : (N.natAbs:ℝ) ≤ (H:ℝ)^((3:ℝ)/4))
    (hL : 110 ≤ Real.log (H:ℝ)) (hLL : 1 ≤ Real.log (Real.log (H:ℝ)))
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hS : 0 ≤ S) (hJ : 0 ≤ J) (hW : 0 ≤ W) (hKC : 0 ≤ KC)
    (hSc : (nScales H k lam:ℝ) ≤ S*Real.log (Real.log (H:ℝ)))
    (hJ' : ((Nat.log 2 H+1:ℕ):ℝ) ≤ J*Real.log (H:ℝ))
    (hA : KcShiftTII.Aset (H:ℝ) N k lam = Aset71 k lam)
    (hA' : KcShiftTII.Aset (H:ℝ) N k lam = KcThm114.Aset H k lam)
    (hV : KcShiftTII.Vmass (H:ℝ) N k lam = Vmass71 k lam)
    (hV' : KcShiftTII.Vmass (H:ℝ) N k lam = KcThm26.Vmass H k lam)
    (hz : (N.natAbs:ℝ) < Real.exp (Real.log (H:ℝ)^ζ)) (hbc : Cut b)
    (ha : ∀ a ∈ Aset71 k lam, 1 ≤ a ∧ (a:ℝ) ≤ (H:ℝ)^((1:ℝ)/4) ∧ a.primeFactors.card=k)
    (hT : 1 ≤ T) (hTH : T ≤ (H:ℝ)^((1:ℝ)/2))
    (ht : ∀ y : ℝ, T ≤ y → |PNT.theta y-y| ≤ y^((2:ℝ)/3))
    (hResidual : (H:ℝ)^((11:ℝ)/12) ≤ (H:ℝ)*Real.log (H:ℝ)^(2-G))
    (hBox : ∀ u v : ℕ → ℝ, (∀ a, b ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l) →
      ∀ Tc : ℕ → ℝ × ℝ, Wide.Born.IsCells x l Tc → (∀ a, b ≤ (Tc a).1) →
      BoxInput H N k lam x l (1/11) ζ C E (G+3) K
        (W*Real.log (H:ℝ)^(-(1:ℝ)/2)) (logWeight H) u v Tc b)
    (hcount : ∀ u v, WJ71 (H:ℝ) k lam (logWeight H) u v →
      let L := Real.log (H:ℝ)
      let V₀ := (H:ℝ)^((1:ℝ)/10)
      let z := Real.exp (L^ζ)
      ∀ R : ℝ, |T3 H z V₀ V₀ (F71 (H:ℝ) N k lam (logWeight H) u v)| ≤ R →
        |lhs71 (H:ℝ) N k lam (logWeight H) u v-main71 (H:ℝ) N k lam (logWeight H) u v| ≤
          KC*(R+(H:ℝ)*L^(-G))) :
    let L := Real.log (H:ℝ)
    let c := 2*(2*KC*(12*K*S*J*W+J^2+4)+32*|Ser N| * 2^k)
    ∀ u v : ℕ → ℝ, (∀ a, b ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l) →
      ∑ a ∈ Aset71 k lam,|err x N a (u a) (v a)| ≤
        c*(Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2 + x*L^(2-G)) := by
  dsimp only
  let L := Real.log (H:ℝ)
  let c := 2*KC*(12*K*S*J*W+J^2+4)+32*|Ser N| * 2^k
  let U := Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2
  let V := x*L^(2-G)
  have hL0 : 0 < L := by unfold L; linarith
  have hL1 : 1 ≤ L := by unfold L; linarith
  have hLL0 : 0 ≤ Real.log L := by unfold L; linarith
  have hb0 : 0 ≤ b := (by positivity : 0 ≤ 4*(H:ℝ)^((3:ℝ)/4)).trans hb
  have hbX : b ≤ x := by linarith
  have hH1 : 1 ≤ H := by omega
  have hHC : (1:ℝ) ≤ H := by exact_mod_cast hH1
  have hN' : (N.natAbs:ℝ) ≤ H := hNcap.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hHC (by norm_num : (3:ℝ)/4≤1))
  have hL5 : Real.log 5 ≤ L := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num), hL]
  obtain ⟨hLs0,hLs⟩ := weight_log_bound hH1 hL5
  change ∀ u v : ℕ → ℝ, _ → _ ≤ (2*c)*(U+V)
  have hsigned : ∀ u v : ℕ → ℝ, (∀ a, b ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l) →
      |∑ a ∈ Aset71 k lam,err x N a (u a) (v a)| ≤ c*(U+V) := by
    intro u v huv
    obtain ⟨Tc,hTc,hTv⟩ := cells_contain hl hxl hb0 u v huv
    have hWJ : WJ71 (H:ℝ) k lam (logWeight H) u v :=
      ⟨logWeight_range hH1,logWeight_mono hH1,fun a _ => ⟨hb.trans (huv a).1,(huv a).2.1,(huv a).2.2.1.trans hxH⟩⟩
    have hbox := hBox u v huv Tc hTc (fun a => (hTv a).1)
    have hσ : 0 ≤ W*L^(-(1:ℝ)/2) := by positivity
    have hR := vaughan_bound H (by omega) N hN k lam x l ζ C E (G+3) K _ b hx hl hL hLL0 hK hσ
      (logWeight H) u v Tc hWJ (fun a _ => (huv a).1) (fun a _ => (huv a).2.2.1)
      hA hA' hV hV' (fun a _ => (hTv a).2) hz hbox
    have hRR := vaughan_cleanup hL0 hL1 hLL0 hC hx.le hK hS hJ hW hSc hJ' hR
    let A := 12*K*S*J*W
    let D := J^2+4
    let Y := A*Real.sqrt (x*l)*L^(3/2-C-E/2)*(Real.log L)^2 + D*x*L^(-G)
    have hY : 0 ≤ Y := by unfold Y A D; positivity
    have hR4 : (H:ℝ)*L^(-G) ≤ 4*x*L^(-G) := mul_le_mul_of_nonneg_right hHx (by positivity)
    have hCnt := hcount u v hWJ _ hRR
    have hCnt' : |lhs71 (H:ℝ) N k lam (logWeight H) u v-main71 (H:ℝ) N k lam (logWeight H) u v| ≤ KC*Y := by
      refine hCnt.trans (mul_le_mul_of_nonneg_left ?_ hKC)
      unfold Y A D
      linarith only [hR4]
    have hPnt := main_error hH1 N hNcap lam u v ha hWJ.2.2 T hT hTH ht
    have hPnt' := hPnt.trans (mul_le_mul_of_nonneg_left
      (hResidual.trans (mul_le_mul_of_nonneg_right hHx (by positivity))) (by positivity : 0 ≤ 8*|Ser N| * 2^k))
    have hWtd := mul_le_mul hLs hCnt' (abs_nonneg _) (by positivity : 0 ≤ 2*L)
    let Lg := Real.log (5*(H:ℝ))
    let F := lhs71 (H:ℝ) N k lam (logWeight H) u v
    let M := main71 (H:ℝ) N k lam (logWeight H) u v
    have hWtd0 : Lg*|F-M| ≤ (2*KC)*(L*Y) := hWtd.trans_eq (by ring)
    have hWtd' := hWtd0.trans (mul_le_mul_of_nonneg_left (scaled_error hx.le hL0 hL1
      (show 0 ≤ A by unfold A; positivity) (show 0 ≤ D by unfold D; positivity)) (show 0 ≤ 2*KC by positivity))
    let Vm := ∑ a ∈ Aset71 k lam,Sa N a*(v a-u a)/(a:ℝ)
    have hEq : (∑ a ∈ Aset71 k lam,err x N a (u a) (v a)) = Lg*(F-M)+(Lg*M-Vm) := by
      have hE := lhs_scaled hx.le hH1 hxH N hN' lam u v (fun a ha' => (ha a ha').1) (fun a _ => (huv a).2.2.1)
      change Lg*F = _ at hE
      simp only [err,sum_sub_distrib]
      change _ - Vm = _
      rw [← hE]
      ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hLs0]
    have hU : 0 ≤ U := by unfold U; positivity
    have hV0 : 0 ≤ V := by unfold V; positivity
    have hAW : 0 ≤ A := by unfold A; positivity
    have hDW : 0 ≤ D := by unfold D; positivity
    change Lg*|F-M|+|Lg*M-Vm| ≤ c*(U+V)
    have hWs : Lg*|F-M| ≤ 2*KC*(A*U+D*V) := by
      exact hWtd'.trans_eq (by unfold U V; ring)
    have hPs : |Lg*M-Vm| ≤ (32*|Ser N| * 2^k)*V :=
      hPnt'.trans_eq (by unfold V; ring)
    have hNon : 0 ≤ (32*|Ser N| * 2^k) := by positivity
    unfold c
    have hAD : A+D = 12*K*S*J*W+J^2+4 := by unfold A D; ring
    rw [← hAD]
    nlinarith [mul_nonneg hKC (mul_nonneg hAW hV0),mul_nonneg hKC (mul_nonneg hDW hU),
      mul_nonneg hNon hU]
  intro u v huv
  refine (abs_sum_from_subset (Aset71 k lam) (fun a => err x N a (u a) (v a)) (c*(U+V)) ?_).trans_eq (by ring)
  intro s hs
  let u' := fun a => if a ∈ s then u a else b
  let v' := fun a => if a ∈ s then v a else b
  have huv' : ∀ a, b ≤ u' a ∧ u' a ≤ v' a ∧ v' a ≤ x ∧ v' a-u' a ≤ l := by
    intro a
    by_cases ha : a ∈ s
    · simpa [u',v',ha] using huv a
    · simp [u',v',ha,hbX,hl.le]
  have he : (∑ a ∈ s,err x N a (u a) (v a)) =
      ∑ a ∈ Aset71 k lam,err x N a (u' a) (v' a) := by
    calc
      _ = ∑ a ∈ s,err x N a (u' a) (v' a) := sum_congr rfl fun a ha => by simp [u',v',ha]
      _ = _ := sum_subset hs (fun a _ h => by simp [u',v',h,err_zero x N a hbc])
  rw [he]
  exact hsigned u' v' huv'
end
end KcShift95.Bilinear
