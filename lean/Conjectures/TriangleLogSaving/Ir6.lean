import Mathlib
import Conjectures.TriangleLogSaving.Ir6.Morse
import Conjectures.TriangleLogSaving.Ir6.NonStationary
import Conjectures.TriangleLogSaving.Ir6.Magnitude
import Conjectures.TriangleLogSaving.Ir6.Normalize

/- The analytic bounds adapt SI10V3 by yxydw98 (9959581cb24288677a08c394bed8693e57f2c22e)
to the whole scan. Compare the unnormalized weights on the central interval
and sum the uniform error from the nonstationary range before normalization. -/
open Real Finset MeasureTheory FullWindow TriangleLogSavingSI10V3

set_option maxHeartbeats 2200000 in

theorem Conjectures.TriangleLogSaving.Ir6 : (
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ P : ℝ, 1 < P →
∀ (w : ℝ → ℝ) (D : ℕ → ℝ), (∀ order : ℕ, ContDiff ℝ order w) → w (1/2) = 1 →
 (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
 MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
 (∀ j, 0 < D j) →
∀ δ : ℝ, 0 < δ → δ < 1/2 →
∃ C X₀ : ℝ, 0 < C ∧ 10 ≤ X₀ ∧ ∀ (X u T : ℝ) (K : ℕ) (B : ℝ → ℝ),
 X₀ ≤ X → 0 < T → 4*X ≤ (K:ℝ) → (K:ℝ) ≤ X^P →
let J := Set.Icc u (u+T)
let W : ℝ → ℝ := fun y => w ((y-u)/T)
let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
(∀ order : ℕ, ContDiff ℝ order B) → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
(∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((1:ℤ)-(j:ℤ))) →
X/2 ≤ Y u → Y (u+T) ≤ 2*X →
(∀ y ∈ J, 1/4 ≤ W y ↔ X ≤ Y y ∧ Y y ≤ (1+δ)*X) →
let A : ℝ := ∫ u : ℝ, W u
let I : ℕ → ℂ := fun k => ∫ u : ℝ, (W u:ℂ)*e (B u+u*Real.log k)
let ρ : ℕ → ℝ := fun k => ‖I k‖/(A*Real.sqrt k)
let R := Finset.Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊
let Z := ∑ k ∈ Finset.Icc 1 K, ρ k
0 < Z ∧ ∀ k ∈ R, 1/(C*X) ≤ ρ k/Z ∧ ρ k/Z ≤ C/X) := by
  intro e P hP w D hw hmid hpos hout hinc hdec hD δ hd hd'
  obtain ⟨C,hC,stationary⟩ := stationary_phase_inW w D hw hout hD
  obtain ⟨N,hN,nonstat⟩ := nonstationary_integral_bound P hP w D hw hout hD (1/4)
    (by norm_num) (by norm_num)
  obtain ⟨X₀,hX₀,largeX⟩ := large hd hC
  refine ⟨16*(68+100*N)+1088/δ,X₀,by positivity,hX₀,?_⟩
  intro X u T K B hX hT hK hK' J W Y s hB hs hD' hu hv hcore A I ρ R Z
  have hx := hX₀.trans hX
  have xp : 0 < X := by linarith
  have h2 : 2 ≤ X := by linarith
  obtain ⟨mono,_,curv,gap⟩ := scan_deriv_bounds hB xp hT hs hu hv
  have h0 : u ∈ J := ⟨le_rfl,by linarith⟩
  have h1 : u+T ∈ J := ⟨by linarith,le_rfl⟩
  have hm : u+T/2 ∈ J := ⟨by linarith,by linarith⟩
  have hmc : X ≤ Y (u+T/2) ∧ Y (u+T/2) ≤ (1+δ)*X := by
    apply (hcore _ hm).mp
    unfold W
    rw [show (u+T/2-u)/T = 1/2 by field_simp; ring,hmid]
    norm_num
  have edge₁ : Y u ≤ X := by
    have hlow : Y u ≤ Y (u+T/2) := mono.monotoneOn h0 hm (by linarith)
    by_contra! h
    have h' := (hcore u h0).mpr ⟨h.le,hlow.trans hmc.2⟩
    unfold W at h'
    rw [sub_self,zero_div,hout 0 (by simp)] at h'
    norm_num at h'
  have edge₂ : (1+δ)*X ≤ Y (u+T) := by
    have hhigh : Y (u+T/2) ≤ Y (u+T) := mono.monotoneOn hm h1 (by linarith)
    by_contra! h
    have h' := (hcore _ h1).mpr ⟨hmc.1.trans hhigh,h.le⟩
    unfold W at h'
    rw [add_sub_cancel_left,div_self hT.ne',hout 1 (by simp)] at h'
    norm_num at h'
  have hlen : δ*X ≤ T := by
    have hy : Y (u+T)-Y u ≤ T := Y_range_le_T hB hT hs
    linarith only [edge₁,edge₂,hy]
  have cap : T ≤ 100*X := by
    have hg := (gap u h0 (u+T) h1 (by linarith)).1
    rw [add_sub_cancel_left] at hg
    exact length_cap xp hu hv hg
  obtain ⟨hδ,hT',he,he'⟩ := largeX X T hX hlen
  have hw1 (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases h : x ∈ Set.Ioo (0:ℝ) 1
    · refine ⟨(hpos x h).le,?_⟩
      rcases le_total x (1/2) with hl|hl
      · exact (hinc ⟨h.1.le,hl⟩ ⟨by norm_num,le_rfl⟩ hl).trans_eq hmid
      · exact (hdec ⟨le_rfl,by norm_num⟩ ⟨hl,h.2.le⟩ hl).trans_eq hmid
    rw [hout _ h]
    norm_num
  have cont : Continuous Y := Real.continuous_exp.comp ((hB 2).continuous_deriv (by norm_num)).neg
  let b := fun k : ℕ => ‖I k‖ / √(k:ℝ)
  have interior (k : ℕ) (hku : Y u ≤ k) (hkv : (k:ℝ) ≤ Y (u+T)) :
      b k ≤ 34 ∧ (X ≤ (k:ℝ) → (k:ℝ) ≤ (1+δ)*X → 1/16 ≤ b k) := by
    obtain ⟨y,hy,hky⟩ := intermediate_value_Icc (show u ≤ u+T by linarith)
      cont.continuousOn (show (k:ℝ) ∈ Set.Icc (Y u) (Y (u+T)) from ⟨hku,hkv⟩)
    have hst := stationary X u T B k y h2 hT he hB hs hD' hu hv hy hky hku hkv
    let z := e (B y + y*Real.log k - π/4)
    have hz : ‖z‖ = 1 := by
      unfold z e
      rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
    obtain ⟨hl,hh⟩ := curv y hy
    obtain ⟨hw₀,hw₁⟩ : 0 ≤ W y ∧ W y ≤ 1 := hw1 _
    obtain ⟨h₁,h₂⟩ := magnitude (I := I k) xp (hu.trans hku) (hkv.trans hv) hl hh hw₀ hw₁ hz he'
      (hst.trans_eq (by ring))
    refine ⟨h₁,fun h h' => h₂ ((hcore y hy).mpr ?_)⟩
    rw [hky]
    exact ⟨h,h'⟩
  have tail (k : ℕ) (hk : 1 ≤ k) (ho : (k:ℝ) < Y u ∨ Y (u+T) < k) :
      b k ≤ 100*N*X^(-P) := by
    have hn : ‖I k‖ ≤ N*T*X^(-(P+1)) :=
      nonstat X u T B k h2 hT' hB hs hD' hu hv hk ho
    have hs1 : 1 ≤ √(k:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
    apply (div_le_self (norm_nonneg _) hs1).trans
    apply hn.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap hN.le)
      (Real.rpow_nonneg xp.le (-(P+1)))).trans
    rw [show N*(100*X)*X^(-(P+1)) = 100*N*(X^((1:ℝ))*X^(-(P+1))) by
      rw [Real.rpow_one]; ring,←Real.rpow_add xp,show (1:ℝ) + -(P+1) = -P by ring]
  have ht (k : ℕ) (hk : 1 ≤ k) :
      b k ≤ (if (k:ℝ) ≤ 2*X then 34 else 0) + 100*N*X^(-P) := by
    by_cases h : Y u ≤ (k:ℝ) ∧ (k:ℝ) ≤ Y (u+T)
    · rw [ite_eq_left (h.2.trans hv)]
      exact (interior k h.1 h.2).1.trans (le_add_of_nonneg_right (by positivity))
    have ho : (k:ℝ) < Y u ∨ Y (u+T) < k := by
      by_contra! hn
      exact h hn
    exact (tail k hk ho).trans (le_add_of_nonneg_left (by split <;> norm_num))
  have hb (k : ℕ) (hl : X ≤ (k:ℝ)) (hh : (k:ℝ) ≤ (1+δ)*X) : 1/16 ≤ b k ∧ b k ≤ 34 := by
    have h := interior k (edge₁.trans hl) (hh.trans edge₂)
    exact ⟨h.2 hl hh,h.1⟩
  have ha : 0 < A := by
    have hA : A = T * ∫ x : ℝ, w x := scaled_w_integral hT
    rw [hA]
    exact mul_pos hT (w_integral_pos hw hpos hout).1
  have eq : ρ = fun k => b k / A := by
    funext k
    unfold ρ b
    rw [div_div, mul_comm A]
  unfold Z
  rw [eq]
  exact normalize hd hd' hx hδ ha (by positivity : 0 < 100*N) hK hK'
    (by intro k; unfold b; positivity) ht hb
