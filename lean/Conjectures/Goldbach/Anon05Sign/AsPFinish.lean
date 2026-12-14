import Conjectures.Goldbach.Anon05Sign.AsAReduce
import Conjectures.Goldbach.Ogp05DiskAll.Data

open GaussDisk Finset Filter Real
open scoped Classical
noncomputable section
namespace As05

def AsDiskAll : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X Q M T : ℝ) (f g : Fn) (j : ℕ) (β : G),
    3 ≤ X → B f → B g → U f j →
    let l := log X
    let d := D X Q M T f j
    let L := min (l^(1/200000 : ℝ)) (exp (d/40))
    l^(4/200000 : ℝ) ≤ Q → 4*l^(30/200000 : ℝ)*√X + 20*l ≤ min M T →
    ∀ η q : G, 1 ≤ N η → N η ≤ L^(1/100 : ℝ) → q ≠ 0 →
    let R := ‖∑' z : G, if N z ≤ X ∧ q ∣ z-β then f z*g (z+η) else 0‖/(π*X)
    R ≤ C*L^(-b)

theorem shift_size {X : ℝ} (hx : 3 ≤ X) (hl : 24 ≤ log X)
    (hs : log X ^ (2:ℕ) ≤ √X) :
    4*(log X)^(30/200000 : ℝ)*√X + 20*log X ≤ min X X := by
  have hl1 : 1 ≤ log X := by linarith
  have hx1 : 1 ≤ √X := by
    simpa using (sqrt_le_sqrt (by linarith : 1 ≤ X))
  have hm := Real.rpow_le_self_of_one_le hl1 (by norm_num : (30:ℝ)/200000 ≤ 1)
  have hl2 : 24*log X ≤ √X := by nlinarith
  rw [min_self]
  calc
    _ ≤ 24*log X*√X := by
      nlinarith [mul_le_mul_of_nonneg_right hm (sqrt_nonneg X)]
    _ ≤ √X * √X := mul_le_mul_of_nonneg_right hl2 (sqrt_nonneg X)
    _ = _ := mul_self_sqrt (by linarith)

theorem shift_loss {d c l : ℝ} (hl : 1 ≤ l) (hd : c * log l ≤ d) :
    l ^ min (1/200000:ℝ) (c/40) ≤ min (l^(1/200000:ℝ)) (exp (d/40)) := by
  refine le_min (Real.rpow_le_rpow_of_exponent_le hl (min_le_left _ _)) ?_
  refine (Real.rpow_le_rpow_of_exponent_le hl (min_le_right _ _)).trans ?_
  rw [Real.rpow_def_of_pos (show 0 < l by linarith)]
  apply exp_le_exp.mpr
  linarith

theorem shift_decay {l X R K L α : ℝ} (hx : 0 < X) (hk : 0 < K) (hl : 1 ≤ l)
    (_ha : 0 < α) (hlL : l ^ α ≤ L) (h : R / (π*X) ≤ K*L^(-b)) :
    R ≤ (K*π) * X / l^(α*b) := by
  have hl0 : 0 < l := by linarith
  have hL : 0 < l^α := by positivity
  have hm := Real.rpow_le_rpow hL.le hlL b_pos.le
  have hL0 := hL.trans_le hlL
  rw [Real.rpow_neg hL0.le,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < π*X)] at h
  rw [Real.rpow_mul hl0.le]
  calc
    _ ≤ K / L^b * (π*X) := h
    _ ≤ K / (l ^ α)^b * (π*X) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hk.le (by positivity) hm) (by positivity)
    _ = _ := by ring

theorem finish (prior : AsDiskAll)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * log (log X) ≤ GaussDisk.D X (log X) X X Lf 0) : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let _U := fun X : ℕ => Real.log (Real.log X)
    let Z := fun z : ℤ × ℤ => (⟨z.1,z.2⟩ : GaussianInt)
    let l := fun z : GaussianInt => (-1 : ℤ)^(UniqueFactorizationMonoid.factors z).card
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let T := S X
    ∀ s t : ℤ, |s| = 1 → |t| = 1 → |((T.filter (fun z => l (Z z) = s ∧ l (Z z+1) = t)).card : ℝ)/T.card - 1/4| ≤ C / (Real.log X)^γ) := by
  obtain ⟨c,hc,hsep⟩ := hc
  obtain ⟨K,hk,hd⟩ := prior
  let α := min (1/200000:ℝ) (c/40)
  have ha : 0 < α := lt_min (by norm_num) (by positivity)
  have hb := b_pos
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.eventually hsep).and
      ((tendsto_natCast_atTop_atTop.eventually
        (tendsto_log_atTop.eventually (eventually_ge_atTop 24))).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3:ℝ))).and (log_bound 2))))
  refine As05.reduce (K*π) (α*b) (by positivity) (by positivity) n ?_
  intro X hx
  obtain ⟨hsep',hl,hx3,hs⟩ := hn X hx
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  let l := log X
  let L := min (l^(1/200000 : ℝ)) (exp (D X l X X Lf 0/40))
  have hl1 : 1 ≤ l := by dsimp [l]; linarith
  have hL : l^α ≤ L := shift_loss hl1 hsep'
  have hq : l^(4/200000 : ℝ) ≤ l :=
    Real.rpow_le_self_of_one_le hl1 (by norm_num)
  have hL1 : 1 ≤ L^(1/100 : ℝ) := Real.one_le_rpow
    ((Real.one_le_rpow hl1 ha.le).trans hL) (by norm_num)
  have hs' := shift_size hx3 hl hs
  have gen (g : Fn) (hg : B g) (η : G) (hη : N η = 1) :
      ‖corr X Lf g η 1 0‖ ≤ K*π*X/(log X)^(α*b) := by
    have hu := hd X l X X Lf g 0 0 hx3 Lf_B hg Lf_U hq hs' η 1
      hη.ge (hη.le.trans hL1) one_ne_zero
    change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then Lf z*g (z+η) else 0‖/(π*X) ≤ K*L^(-b) at hu
    rw [corr_sum] at hu
    exact shift_decay (by linarith) hk hl1 ha hL hu
  exact ⟨gen _ Lf_B 1 N_one,gen _ Uf_B 1 N_one,gen _ Uf_B (-1) (by simp)⟩

end As05
