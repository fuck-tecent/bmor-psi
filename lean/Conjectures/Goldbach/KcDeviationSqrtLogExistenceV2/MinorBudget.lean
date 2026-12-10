import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Lemma33
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.MomentOrder

open Filter Real MeasureTheory

namespace KcSqrtLogArcs

private theorem holder_budget {s : ℕ} {p v W B R I J : ℝ} (hs : 0 < s)
    (hW : 0 < W) (hB : 0 < B) (hR : 0 ≤ R) (hI : 0 ≤ I)
    (hJ : 0 < J) (hv : (v-1)*(1/p) = 1 + 1/(s:ℝ))
    (hbound : I ≤ B^s*R) :
    (J*W^(v-1))^(1/p)*I^(1/(s:ℝ)) ≤
      J^(1/p)*B*W*(W*R)^(1/(s:ℝ)) := by
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hi := rpow_le_rpow hI hbound (by positivity : 0 ≤ 1/(s:ℝ))
  rw [mul_rpow (by positivity) hR,← rpow_natCast B,← rpow_mul hB.le,
    show (s:ℝ)*(1/(s:ℝ))=1 by field_simp,rpow_one] at hi
  grw [hi]
  rw [mul_rpow hJ.le (rpow_nonneg hW.le _),← rpow_mul hW.le,hv,rpow_add hW,
    rpow_one,mul_rpow hW.le hR]
  ring_nf
  exact le_rfl

theorem minor_budget {d : ℕ} (hd : 2 ≤ d)
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ s : ℕ, 32 ≤ s ∧
      let p := (s:ℝ)/(s-1)
      let v := 2*(s:ℝ)/(s-1)
      1 < p ∧ 2 < v ∧ v = 2*p ∧ p.HolderConjugate (s:ℝ) ∧
      ∀ J : ℝ, 0 < J → ∀ᶠ P : ℝ in atTop, ∀ᶠ Y : ℝ in atTop,
        let W := P*Y^d
        (J*W^(v-1))^(1/p) *
          (∫ x in Set.Icc (0:ℝ) 1 \ major (Y^d) P, ‖primeSum Y d x‖^s)^(1/(s:ℝ)) ≤
          W*(Y/log Y)/128 := by
  obtain ⟨c,θ,K,hc,hθ,hK,H⟩ := lemma33 hd hGRH
  obtain ⟨s,hs,hdc,hts⟩ := moment_order d hc hθ
  let p := (s:ℝ)/(s-1)
  let v := 2*(s:ℝ)/(s-1)
  have hsR : (32:ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (0:ℝ) < s-1 := by linarith
  have hs0 : (0:ℝ) < s := by linarith
  have hp : 1 < p := (one_lt_div hs1).mpr (by linarith)
  have hv : v = 2*p := by dsimp [p,v]; ring
  have hpq : p.HolderConjugate (s:ℝ) := by
    refine Real.holderConjugate_iff.mpr ⟨hp,?_⟩
    dsimp [p]
    field_simp [hs1.ne',hs0.ne']
    ring
  have he : (v-1)*(1/p) = 1 + 1/(s:ℝ) := by
    dsimp [v,p]
    field_simp [hs1.ne',hs0.ne']
    ring
  refine ⟨s,hs,hp,by linarith,hv,hpq,?_⟩
  intro J hJ
  let A := J^(1/p)*(2*K)
  have hA : 0 < A := by dsimp [A]; positivity
  let t := 1/(128*A)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall := moment_budget (d:=d) (c:=c) (θ:=θ) (s:=s)
    (by linarith [show (0:ℝ) ≤ d by positivity]) hts (pow_pos ht s)
  filter_upwards [hsmall,eventually_gt_atTop (0:ℝ)] with P hP hP0
  filter_upwards [H,hP,eventually_gt_atTop (1:ℝ)] with Y hY hYsmall hY1
  let W := P*Y^d
  let R := (Y^(-c))^s + 512*P^(2-θ*s)/Y^d
  let B := 2*K*(Y/log Y)
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < log Y := log_pos hY1
  have hW : 0 < W := by dsimp [W]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hI : 0 ≤ ∫ x in Set.Icc (0:ℝ) 1 \ major (Y^d) P, ‖primeSum Y d x‖^s :=
    integral_nonneg fun x => pow_nonneg (norm_nonneg _) _
  have h := holder_budget (by omega : 0 < s) hW hB hR hI hJ he
    (hY P s hP0 hts.le)
  have hr := Real.rpow_le_rpow (mul_nonneg hW.le hR) (show W*R ≤ t^s from hYsmall)
    (by positivity : 0 ≤ 1/(s:ℝ))
  rw [← rpow_natCast t,← rpow_mul ht.le,show (s:ℝ)*(1/(s:ℝ))=1 by field_simp,rpow_one] at hr
  calc
    _ ≤ _ := h
    _ ≤ J^(1/p)*B*W*t := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by dsimp [B,t,A]; field_simp; ring

end KcSqrtLogArcs
