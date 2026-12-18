import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Separation

/- Based on the window estimate of @zhengjieji, conductor seven,
   revision 108bb05fa. Licensed under the Apache License 2.0,
   https://www.apache.org/licenses/LICENSE-2.0

   Shorten the divisor cutoff for characters with small global symbol.
   The loss from this restriction is proportional to the low tail. -/

open Seven Finset CMGold Filter
open scoped Classical BigOperators ComplexConjugate unitInterval
namespace Twenty
noncomputable section

structure Cut where
  s : ℝ
  d : ℝ
  pos : 0 < s
  small : s ≤ 1
  drop : 0 < d
  cap : d ≤ Window.threshold s

namespace Cut
open Twenty.Aux Twenty.Window Twenty.WedgeGrid Twenty.ConeSelection
variable (b : Cut) {b₁ : ℝ}

lemma threshold_pos : 0 < threshold b.s := by
  have := b.pos
  unfold Window.threshold
  positivity

lemma drop_le_one : b.d ≤ 1 := by
  apply b.cap.trans
  unfold Window.threshold
  exact pow_le_one₀ (by linarith [b.pos]) (by linarith [b.small])

def limit (x : ℝ) := 1 - b.d + b.d * rise (threshold b.s) (threshold b.s) x

def capped (x y : ℝ) := min y (b.limit x)

lemma capped_lip (x x' y y' r : ℝ) (hr : 0 ≤ r) (hx : |x-x'| ≤ r)
    (hy : |y-y'| ≤ 20*r) : |b.capped x y - b.capped x' y'| ≤ 20*r := by
  have h₁ : |b.limit x - b.limit x'| ≤ r := by
    rw [limit,limit,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos b.drop]
    refine (mul_le_mul_of_nonneg_left (rise_lip _ b.threshold_pos x x') b.drop.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ b.threshold_pos]
    exact (mul_le_mul b.cap hx (abs_nonneg _) b.threshold_pos.le).trans_eq (mul_comm _ _)
  unfold capped
  have h := abs_le.mp h₁
  have h' := abs_le.mp hy
  rw [abs_le]
  constructor <;> cases le_total y (b.limit x) <;> cases le_total y' (b.limit x') <;>
    simp only [min_def] <;> split_ifs <;> linarith

lemma capped_floor (x y : ℝ) (h₀ : 0 ≤ y) (hy : y ≤ 1) : (1-b.d)*y ≤ b.capped x y := by
  have h : 0 ≤ rise (threshold b.s) (threshold b.s) x := (clip_bounds _).1
  have hd := b.drop
  refine le_min (by nlinarith) ?_
  unfold limit
  nlinarith [mul_nonneg hd.le h,b.drop_le_one]

lemma large_eq {A : SixArray} (h : b.s < cost6 A) {y : ℝ} (hy : y ≤ 1) :
    b.capped (powerMean A) y = y := by
  rw [capped,limit,powerMean_high A b.pos h,mul_one,sub_add_cancel,min_eq_left hy]

variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
    {Δ : AddSubgroup O} {B θ : ℝ} {D m N k T n : ℕ}
    {γ C₀ : ℝ} {z : O}

lemma read_lip (x y : Features → I) {d : ℝ} (hd : 0 ≤ d)
    (hh : ∀ i, |(x i:ℝ)-y i| ≤ d) :
    |b.capped (x none) (cost6 (readArray x)) - b.capped (y none) (cost6 (readArray y))| ≤ 20*d :=
  b.capped_lip _ _ _ _ _ hd (hh none) (read_cost_lip x y hd hh)

def slot (x : Features → I) (i : Fin D) :=
  gateLevel D i * (hinge D (b.capped (x none) (cost6 (readArray x))) i.val -
    hinge D (b.capped (x none) (cost6 (readArray x))) (i.val+1))

lemma slot_abs (x : Features → I) (i : Fin D) : |b.slot x i| ≤ 1 := by
  rw [slot,abs_mul,abs_of_pos (gateLevel_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gateLevel_le _)).trans (hinge_abs _ _ _)

lemma slot_lip (x y : Features → I) {d : ℝ} (hd : 0 ≤ d)
    (hh : ∀ i, |(x i:ℝ)-y i| ≤ d) (i : Fin D) :
    |b.slot x i-b.slot y i| ≤ 40*D*d := by
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hj (j : ℕ) :
      |hinge D (b.capped (x none) (cost6 (readArray x))) j - hinge D (b.capped (y none) (cost6 (readArray y))) j| ≤ 20*d*D := by
    refine (rise_lip _ (inv_pos.mpr hD) _ _).trans ?_
    rw [div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (b.read_lip _ _ hd hh) hD.le
  rw [slot,slot,← mul_sub,abs_mul,abs_of_pos (gateLevel_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (gateLevel_le _)).trans ?_
  have h₁ := abs_le.mp (hj i.val)
  have h₂ := abs_le.mp (hj (i.val+1))
  rw [abs_le]
  constructor <;> linarith

def pairSlot (i j : Fin D) (a : ℝ) (x : Features → I) := b.slot x i + a*b.slot x j

def coeff (b₁ : ℝ) (i j : Fin D) (a : ℝ) (x : Features → I) :=
  ratio b₁ (x none) * b.pairSlot i j a x

lemma pair_abs (i j : Fin D) {a : ℝ} (ha : |a| ≤ 1) (x : Features → I) :
    |b.pairSlot i j a x| ≤ 2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith [b.slot_abs x i,(mul_le_of_le_one_left (abs_nonneg _) ha).trans (b.slot_abs x j)]

lemma coeff_abs (hb : 0 < b₁) (i j : Fin D) {a : ℝ} (ha : |a| ≤ 1) (x : Features → I) :
    |b.coeff b₁ i j a x| ≤ (1/b₁)*2 := by
  rw [coeff,abs_mul]
  exact mul_le_mul (ratio_range hb _) (b.pair_abs _ _ ha _) (abs_nonneg _) (by positivity)

lemma coeff_lip (hb : 0 < b₁) (i j : Fin D) {a : ℝ} (ha : |a| ≤ 1)
    (x y : Features → I) (d : ℝ) (hd : 0 ≤ d) (hh : ∀ i, |(x i:ℝ)-y i| ≤ d) :
    |b.coeff b₁ i j a x - b.coeff b₁ i j a y| ≤ gateLip D b₁ * d := by
  have ht : |b.pairSlot i j a x - b.pairSlot i j a y| ≤ 80*D*d := by
    rw [pairSlot,pairSlot,add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [b.slot_lip x y hd hh i,b.slot_lip x y hd hh j,
      mul_le_of_le_one_left (abs_nonneg (b.slot x j-b.slot y j)) ha]
  have hc := (ratio_lip hb (x none) (y none)).trans
    (mul_le_mul_of_nonneg_left (hh none) (by positivity))
  refine (lip_product (ratio_range hb _) (b.pair_abs _ _ ha _) ht hc).trans_eq ?_
  rw [gateLip]
  ring

def gates (D : ℕ) (θ : ℝ) (A L : SixArray) : Fin D → ℝ :=
  gateWeight D (rise (threshold θ) (threshold θ) (powerMean A)) (hinge D (b.capped (powerMean A) (cost6 L)))

lemma coeff_gates (A L : SixArray) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hL : ∀ i j, ‖L i j‖ ≤ 1)
    (hθ : 0 < θ) (i j : Fin D) (a : ℝ) :
    b.coeff (threshold θ) i j a (features A L hA hL) * powerMean A =
      gateLevel D i * b.gates D θ A L i + a * (gateLevel D j * b.gates D θ A L j) := by
  have ht : 0 < threshold θ := by unfold Window.threshold; positivity
  rw [coeff,mul_right_comm,features,ratio_identity ht]
  simp only [pairSlot,slot,read_features,gates,gateWeight,show (features A L hA hL none:ℝ) = powerMean A from rfl]
  ring

variable [NeZero k] [NeZero N]

def packet (W : WedgeGrid m k N γ C₀) (φ : O →+ G) (z : O) (T D : ℕ) (θ : ℝ)
    (g : ℤ × ℤ) (χ : AddChar G ℂ) :=
  b.gates D θ (edgeSymbol φ z (positions realPeriod) (unitPool m T) χ)
    (localArray W φ z g χ)

omit [NeZero N] in
lemma packet_edges [Fintype (Γ n)] (W : WedgeGrid m k N γ C₀) (z : O) (T : ℕ)
    (hθ : 0 < θ) (g : ℤ × ℤ) (P : Γ n → ℝ) (i j : Fin D) (a : ℝ) :
    let F := layerTest P (gateLevel D) (b.packet W (gridMap n) z T D θ g)
    OnEdges n m T z (θ/120) (paired (F i) (F j) a) := by
  intro F χ hχ
  apply powerMean_edge _ hθ
  intro h
  simp only [F,paired_transform,layerTest_fourier,packet,gates,gateWeight,h,zero_mul,
    mul_zero,Complex.ofReal_zero,add_zero] at hχ
  exact hχ rfl

lemma packet_wave (W : WedgeGrid m k N γ C₀) (φ : O →+ G) (z : O) (T : ℕ)
    (hθ : 0 < θ) (g : ℤ × ℤ) (P : G → ℝ) (i j : Fin D) (a : ℝ) (χ : AddChar G ℂ) :
    let F := layerTest P (gateLevel D) (b.packet W φ z T D θ g)
    fiberFourier (paired (F i) (F j) a) χ =
      (b.coeff (threshold θ) i j a (moments W φ z T g χ):ℂ) *
        fiberFourier (diagWave φ m T z P) χ := by
  intro F
  rw [paired_transform,diagWave,wedge_fourier_inv,← mul_assoc,← Complex.ofReal_mul,
    moments,b.coeff_gates _ _ _ _ hθ]
  simp only [F,layerTest_fourier,packet,Complex.ofReal_add,Complex.ofReal_mul]
  ring



variable {h r : ℕ} {ε δ c C t : ℝ} {z : O} {S : Finset ℕ}
set_option maxHeartbeats 700000 in
theorem packet_prepared (q : ConeSelection m z ε δ c C (scaleT t) h S)
    [Fintype (Γ n)] (W : WedgeGrid m k N γ C₀) (g : ℤ × ℤ)
    (j : Fin 4) (i l : Fin D) {a : ℝ} (ha : |a| ≤ 1) (hθ : 0 < θ)
    {R : ℝ} (hR : 0 < R) (hM : 0 ≤ totalMass (q.F n)) (hp : 0 ≤ q.density)
    (hr : startRadius D θ ≤ r)
    (hb : bandRadius r t + (capHeight t+capHeight t) ≤ (inner t:ℝ)/2)
    (hA : ∀ u v, u ≠ v → Band (gridMap n) q.lattice (capHeight t) 1 (fun χ =>
      edgeSymbol (gridMap n) z (positions realPeriod) (unitPool m (scaleT t)) χ u v))
    (hL : ∀ u v, Band (gridMap n) q.lattice (capHeight t) 1 (fun χ =>
      localArray W (gridMap n) z g χ u v))
    (h₂ : (∑ x, ‖diagWave (gridMap n) m (scaleT t) z (q.F n j) x‖^2) ≤
      R * totalMass (q.F n) * q.density)
    (h₄ : (∑ x, ‖diagWave (gridMap n) m (scaleT t) z (q.F n j) x‖^4) ≤
      R * totalMass (q.F n) * q.density^3) :
    let F := layerTest (q.F n j) (gateLevel D) (b.packet W (gridMap n) z (scaleT t) D θ g)
    Prepared q n t r (testPrice θ R) (paired (F i) (F l) a) := by
  intro F
  have ht : 0 < threshold θ := by unfold Window.threshold; positivity
  let x := moments W (gridMap n) z (scaleT t) g
  let f := b.coeff (threshold θ) i l a
  have hC := b.coeff_abs ht i l ha
  have hX := feature_bands (base_unit (gridMap n) m (scaleT t) z)
    (local_unit W (gridMap n) z g) (cap_pos _).le hA hL
  refine prepared_of_wave q j _ (fun χ => f (x χ))
    (fun χ => interpolate (degree r) f (x χ)) hR hM hp hr hb
    (power_band (cap_pos _).le hA)
    (interpolation_band (add_nonneg (cap_pos _).le (cap_pos _).le) x hX hC (degree r))
    (fun _ => hC _) ?_ (b.packet_wave _ _ _ _ hθ _ _ _ _ _)
    h₂ h₄
  intro χ
  exact (poly_error (degree_pos hr) (b.coeff_lip ht i l ha) (x χ)).trans (poly_budget hr)


end Cut
end
end Twenty
