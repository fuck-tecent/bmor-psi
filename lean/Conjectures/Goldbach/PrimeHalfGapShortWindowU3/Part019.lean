import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part013
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part014
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part015
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part016
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part018

/- IntervalCube.  -/
section
namespace HalfGapFour.Window
open Finset
open scoped BigOperators
variable {G : Type*} [Fintype G] [AddCommGroup G]

private theorem shift_left (f : G → ℝ) (t : G) : (𝔼 x, f (t+x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addLeft t) _ f (fun _ => rfl)

private theorem independent_vertices (J : G → G → G → G → ℝ) :
    (𝔼 u, 𝔼 v, 𝔼 t, 𝔼 w, J t (t+u) (t+v) (t+w)) = 𝔼 t, 𝔼 b, 𝔼 c, 𝔼 d, J t b c d := by
  calc
    _ = 𝔼 u, 𝔼 t, 𝔼 v, 𝔼 w, J t (t+u) (t+v) (t+w) := by
      apply expect_congr rfl; intros; apply expect_comm
    _ = 𝔼 t, 𝔼 u, 𝔼 v, 𝔼 w, J t (t+u) (t+v) (t+w) := expect_comm _ _ _
    _ = _ := by
      apply expect_congr rfl; intro t _
      have hw (u v : G) : (𝔼 w, J t (t+u) (t+v) (t+w)) = 𝔼 d, J t (t+u) (t+v) d := shift_left _ _
      simp only [hw]
      exact (shift_left (fun b => 𝔼 v, 𝔼 d, J t b (t+v) d) t).trans (by
        apply expect_congr rfl; intro b _; exact shift_left (fun c => 𝔼 d, J t b c d) t)

def polyCorners {A : Type*} [AddCommGroup A] (f : A → ℝ) (t b c d : A) : ℝ :=
  f t * f b * f c * f d *
  (f (c+d-t) * f (b+d-t) * f (b+c-t) * f (b+c+d-t-t))

theorem u3_vertices (f : G → ℝ) : u3Eighth f = 𝔼 t, 𝔼 b, 𝔼 c, 𝔼 d, polyCorners f t b c d := by
  rw [u3_increments, ← independent_vertices (polyCorners f)]
  iterate 4 (apply expect_congr rfl; intro _ _)
  unfold polyCorners
  have h₁ (t v w : G) : (t+v)+(t+w)-t = t+v+w := by abel
  have h₂ (t u v w : G) : (t+u)+(t+v)+(t+w)-t-t = t+u+v+w := by abel
  simp_rw [h₂, h₁]; ring

noncomputable def onInterval (H : ℕ) (f : ℕ → ℝ) (x : ℤ) : ℝ :=
  if (H : ℤ) < x ∧ x ≤ 2*H then f x.toNat else 0

theorem small_cast_int (H : ℕ) (f : ℕ → ℝ) (x : ℤ)
    (h₁ : -(H:ℤ) ≤ x) (h₂ : x ≤ 4*(H:ℤ)) : small H f (x : Cyc H) = onInterval H f x := by
  by_cases hx : 0 ≤ x
  · lift x to ℕ using hx
    rw [Int.cast_natCast]
    have hv := ZMod.val_natCast_of_lt (n := 6*H+1) (a := x) (by omega)
    simp only [small, onInterval, hv, Int.toNat_natCast]
    congr 1; norm_cast
  · let n := (x+(6*H+1:ℕ)).toNat
    have hn : (n:ℤ) = x+(6*H+1:ℕ) := Int.toNat_of_nonneg (by omega)
    have hlt : n < 6*H+1 := by omega
    have he : (n : Cyc H) = (x : Cyc H) := by
      have he' := congrArg (fun t : ℤ => (t : Cyc H)) hn
      simpa only [Int.cast_natCast, Int.cast_add, ZMod.natCast_self, add_zero] using he'
    have hv := ZMod.val_natCast_of_lt (n := 6*H+1) hlt
    have high : 2*H < n := by omega
    simp [small, onInterval, ← he, hv, show ¬n ≤ 2*H by omega, show ¬(H:ℤ) < x by omega]

noncomputable def weightAvg {D : Type*} [Fintype D] (f T : D → ℝ) : ℝ :=
  𝔼 x, f x * T x

def upperCorners {D : Type*} [AddCommGroup D] (f : D → ℝ) (t b c d : D) : ℝ :=
  f (c+d-t) * f (b+d-t) * f (b+c-t) * f (b+c+d-t-t)

private theorem corners_weighted (f : G → ℝ) : u3Eighth f =
    weightAvg f (fun t => weightAvg f (fun b => weightAvg f (fun c => weightAvg f (fun d =>
      upperCorners f t b c d)))) := by
  unfold weightAvg
  rw [u3_vertices]
  simp only [mul_expect]
  iterate 4 (apply expect_congr rfl; intro _ _)
  dsimp [polyCorners, upperCorners]; ring

private theorem weightAvg_to_interval (H : ℕ) (f : ℕ → ℝ) (T : Cyc H → ℝ) :
    weightAvg (small H f) T = (∑ x ∈ Ioc H (2*H), f x * T (x : Cyc H)) / ((6*H+1 : ℕ) : ℝ) := by
  unfold weightAvg
  rw [avg_to_sum]
  simp only [small, ite_mul, zero_mul]
  rw [slice (by omega : 2*H < 6*H+1)]
  congr 1
  apply sum_congr rfl; intro x hx
  rw [ZMod.val_natCast_of_lt (n := 6*H+1) ((mem_Ioc.mp hx).2.trans_lt (by omega))]

private theorem corners_lift (H : ℕ) (f : ℕ → ℝ) (t b c d : ℕ)
    (ht : t ∈ Ioc H (2*H)) (hb : b ∈ Ioc H (2*H))
    (hc : c ∈ Ioc H (2*H)) (hd : d ∈ Ioc H (2*H)) :
    upperCorners (small H f) (t : Cyc H) b c d =
    upperCorners (onInterval H f) (t : ℤ) b c d := by
  have ht' := mem_Ioc.mp ht; have hb' := mem_Ioc.mp hb
  have hc' := mem_Ioc.mp hc; have hd' := mem_Ioc.mp hd
  have hw (x : ℤ) (lo : -(H:ℤ) ≤ x) (hi : x ≤ 4*(H:ℤ)) := small_cast_int H f x lo hi
  have h₁ := hw ((c:ℤ)+d-t) (by omega) (by omega)
  have h₂ := hw ((b:ℤ)+d-t) (by omega) (by omega)
  have h₃ := hw ((b:ℤ)+c-t) (by omega) (by omega)
  have h₄ := hw ((b:ℤ)+c+d-t-t) (by omega) (by omega)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at h₁ h₂ h₃ h₄
  simp only [upperCorners, h₁, h₂, h₃, h₄]

noncomputable def integerCubeSum (H : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Ioc H (2*H), ∑ b ∈ Ioc H (2*H), ∑ c ∈ Ioc H (2*H), ∑ d ∈ Ioc H (2*H),
    f t * (f b * (f c * (f d * upperCorners (onInterval H f) (t : ℤ) b c d)))

theorem cube_embedding (H : ℕ) (f : ℕ → ℝ) :
    u3Eighth (small H f) = integerCubeSum H f / ((6*H+1 : ℕ) : ℝ)^4 := by
  rw [corners_weighted]
  simp_rw [weightAvg_to_interval]
  unfold integerCubeSum
  simp only [← mul_div_assoc, ← sum_div, div_div, Finset.mul_sum]
  apply congrArg₂ (fun x y : ℝ => x/y)
  · iterate 4 (apply sum_congr rfl; intro _ _)
    rw [corners_lift H f _ _ _ _ ‹_› ‹_› ‹_› ‹_›]
  · ring

noncomputable def cubeMass (H : ℕ) := integerCubeSum H (fun _ => 1)
noncomputable def intervalU3Eighth (H : ℕ) (f : ℕ → ℝ) := integerCubeSum H f / cubeMass H

private theorem cube_indicator (H : ℕ) (t b c d : ℕ) :
    upperCorners (onInterval H (fun _ => 1)) (t:ℤ) b c d = 0 ∨
    upperCorners (onInterval H (fun _ => 1)) (t:ℤ) b c d = 1 := by
  unfold upperCorners onInterval
  split_ifs <;> norm_num

private theorem mass_pos (H : ℕ) (hH : 0 < H) : 0 < cubeMass H := by
  unfold cubeMass integerCubeSum
  simp only [one_mul]
  let F := fun (t b c d : ℕ) => upperCorners (onInterval H (fun _ => 1)) (t:ℤ) b c d
  have hpos (t b c d : ℕ) : 0 ≤ F t b c d := by
    rcases cube_indicator H t b c d with h | h <;> dsimp only [F] <;> simp [h]
  have hmem : H+1 ∈ Ioc H (2*H) := mem_Ioc.mpr (by omega)
  have hdiag : 0 < F (H+1) (H+1) (H+1) (H+1) := by
    simp [F, upperCorners, onInterval, show (H:ℤ) < H+1 by omega,
      show (H:ℤ)+1 ≤ 2*H by omega]
  refine sum_pos' (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hpos ..)))) ⟨_, hmem, ?_⟩
  refine sum_pos' (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hpos ..))) ⟨_, hmem, ?_⟩
  refine sum_pos' (fun _ _ => sum_nonneg (fun _ _ => hpos ..)) ⟨_, hmem, ?_⟩
  exact sum_pos' (fun _ _ => hpos ..) ⟨_, hmem, hdiag⟩

private theorem mass_bound (H : ℕ) : cubeMass H ≤ ((6*H+1 : ℕ) : ℝ)^4 := by
  unfold cubeMass integerCubeSum
  simp only [one_mul]
  have hle (t b c d : ℕ) : upperCorners (onInterval H (fun _ => 1)) (t:ℤ) b c d ≤ 1 := by
    rcases cube_indicator H t b c d with h | h <;> simp [h]
  calc
    _ ≤ ∑ _t ∈ Ioc H (2*H), ∑ _b ∈ Ioc H (2*H), ∑ _c ∈ Ioc H (2*H), ∑ _d ∈ Ioc H (2*H), (1:ℝ) := by
      iterate 4 (apply sum_le_sum; intro _ _)
      apply hle
    _ = (H:ℝ)^4 := by
      simp [Nat.card_Ioc, show 2*H-H=H by omega]; ring
    _ ≤ _ := by gcongr; exact_mod_cast (by omega : H ≤ 6*H+1)

theorem cube_rescale (H : ℕ) (hH : 0 < H) (f : ℕ → ℝ) :
    u3Eighth (small H f) = intervalU3Eighth H f * (cubeMass H / ((6*H+1 : ℕ) : ℝ)^4) := by
  rw [cube_embedding]; unfold intervalU3Eighth
  rw [← mul_div_assoc, div_mul_cancel₀ _ (mass_pos H hH).ne']

theorem cube_le_interval (H : ℕ) (hH : 0 < H) (f : ℕ → ℝ) :
    u3Eighth (small H f) ≤ intervalU3Eighth H f := by
  have nonneg : 0 ≤ u3Eighth (small H f) := by
    simpa [Fintype.expect_const] using fourLinear (small H f) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by simp) (by simp) (by simp)
  rw [cube_embedding] at nonneg ⊢
  have hq : 0 < ((6*H+1 : ℕ) : ℝ)^4 := by positivity
  have hn : 0 ≤ integerCubeSum H f := by
    simpa only [div_mul_cancel₀ _ hq.ne'] using mul_nonneg nonneg hq.le
  exact div_le_div_of_nonneg_left hn (mass_pos H hH) (mass_bound H)

theorem raw_bound_interval (H M : ℕ) (hH : 0 < H) (hM : 2*H ≤ M) (f g h cut : ℕ → ℝ)
    {F K L : ℝ} (hF : 0 < F) (hK : 0 < K) (hL : 0 < L)
    (hf : ∀ d ∈ Ioc H (2*H), |f d| ≤ F)
    (hg : ∀ n ∈ Icc (M-2*H) (M+4*H), |g n| ≤ K)
    (hh : ∀ n ∈ Icc (M-2*H) (M+4*H), |h n| ≤ L)
    (hw : ∀ n ∈ Ioc M (M+H), |cut n| ≤ 1) :
    ((∑ m ∈ Ioc M (M+H), cut m * (raw H f g h m)^2) / ((6*H+1 : ℕ) : ℝ)^3)^8 ≤
      (F*K^2*L^2)^8 * intervalU3Eighth H f := by
  exact (raw_mean_square_bound H M hM f g h cut hF hK hL hf hg hh hw).trans
    (mul_le_mul_of_nonneg_left (cube_le_interval H hH f) (by positivity))

end HalfGapFour.Window
end

/- SmallInput.  -/
section
open Filter Finset
open scoped Topology
namespace PrimeHalfGap.SmallInput

def PrimeIntervalUniformity (B : ℕ) : Prop :=
  Tendsto (fun X : ℕ => (Real.log (X : ℝ))^40 *
    HalfGapFour.Window.intervalU3Eighth (width X)
      (weight - Wheel.weight (MovingScale.cutoff B X))) atTop (𝓝 0)

private theorem raw_centers (H M : ℕ) (f g h : ℕ → ℝ) :
    (∑ m ∈ Ioc M (M+H), (if 6 ∣ m then (1:ℝ) else 0) *
      (HalfGapFour.Window.raw H f g h m)^2) = meanSquare M H (triple f g h H) := by
  unfold meanSquare centers
  rw [Finset.sum_filter]
  simp only [ite_mul, one_mul, zero_mul]
  rfl

theorem finite_bound (X M w : ℕ) (hX : 16 ≤ X) (hM : X ≤ M) (hMX : M ≤ 2*X)
    (hH : 0 < width X) (hw : 1 ≤ w) (hnorm : Wheel.normalizer w ≤ Real.log X) :
    (meanSquare M (width X) (triple (weight - Wheel.weight w) weight weight (width X)) /
      ((6*width X+1 : ℕ) : ℝ)^3)^8 ≤
        (48 : ℝ)^8 * ((Real.log (X : ℝ))^40 *
          HalfGapFour.Window.intervalU3Eighth (width X) (weight - Wheel.weight w)) := by
  let H := width X
  let L := Real.log (X : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hgeo := Wheel.twice_width_le hX
  change 2*H ≤ X at hgeo
  have hwabs (d : ℕ) : |Wheel.weight w d| ≤ L := by
    rw [← abs_of_nonneg (Wheel.normalizer_bounds hw).1] at hnorm
    exact (Wheel.abs_weight_le w d).trans hnorm
  have hpabs (n : ℕ) (hn : n ≤ 5*X) : |weight n| ≤ 2*L := by
    have hb := weight_bounds (by omega : 5 ≤ X) hn
    rw [abs_of_nonneg hb.1]
    exact hb.2
  let f := weight - Wheel.weight w
  have hf (d : ℕ) (hd : d ∈ Ioc H (2*H)) : |f d| ≤ 3*L := by
    have ht := hpabs d (by have := (mem_Ioc.mp hd).2; omega)
    have hw' := hwabs d
    change |weight d - Wheel.weight w d| ≤ _
    exact (abs_sub _ _).trans (by linarith only [ht,hw'])
  have hg (n : ℕ) (hn : n ∈ Icc (M-2*H) (M+4*H)) : |weight n| ≤ 2*L :=
    hpabs n (by have := (mem_Icc.mp hn).2; omega)
  have hraw := HalfGapFour.Window.raw_mean_square_bound H M (hgeo.trans hM)
    f weight weight (fun m => if 6 ∣ m then (1 : ℝ) else 0)
    (F := 3*L) (K := 2*L) (L := 2*L) (by positivity) (by positivity) (by positivity)
    hf hg hg (fun m _ => by split_ifs <;> norm_num)
  rw [raw_centers] at hraw
  have he := HalfGapFour.Window.cube_le_interval H hH f
  calc
    _ ≤ _ := hraw
    _ ≤ ((3*L)*(2*L)^2*(2*L)^2)^8 * HalfGapFour.Window.intervalU3Eighth H f :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      change ((3*L)*(2*L)^2*(2*L)^2)^8 * HalfGapFour.Window.intervalU3Eighth H f =
        (48:ℝ)^8 * (L^40 * HalfGapFour.Window.intervalU3Eighth H f)
      rw [← mul_assoc, show (3*L*(2*L)^2*(2*L)^2)^8 = (48:ℝ)^8*L^40 by ring]

theorem denormalize {V δ : ℝ} {H : ℕ} (hH : 0 < H) (hd : 0 < δ)
    (h : (V / ((6*H+1 : ℕ) : ℝ)^3)^8 ≤ (δ/343)^8) :
    V ≤ δ * (H : ℝ)^3 := by
  have hroot : V / ((6*H+1 : ℕ) : ℝ)^3 ≤ δ/343 :=
    le_of_not_gt fun hg => h.not_gt (pow_lt_pow_left₀ hg (by positivity) (by decide))
  have hsize : ((6*H+1 : ℕ) : ℝ) ≤ 7 * (H : ℝ) := by
    exact_mod_cast (show 6*H+1 ≤ 7*H by omega)
  calc
    V ≤ δ/343 * ((6*H+1 : ℕ) : ℝ)^3 := (div_le_iff₀ (by positivity)).mp hroot
    _ ≤ δ/343 * (7 * (H : ℝ))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 3) (by positivity)
    _ = δ * (H : ℝ)^3 := by ring

theorem small_input_negligible {B : ℕ} (hB : 1 ≤ B)
    (hn : ∀ᶠ X : ℕ in atTop, Wheel.normalizer (MovingScale.cutoff B X) ≤ Real.log X)
    (hU : PrimeIntervalUniformity B) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      meanSquare M (width X) (triple (weight - Wheel.weight (MovingScale.cutoff B X))
        weight weight (width X)) ≤ δ*(width X : ℝ)^3 := by
  let τ := (δ/343)^8 / (48:ℝ)^8
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have he := hU.eventually (gt_mem_nhds hτ)
  filter_upwards [he, hn, (cutoff_growth hB).1.eventually_ge_atTop 1,
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1, eventually_ge_atTop (16:ℕ)]
    with X hE hnX hw hH hX
  intro M hM hMX
  have hposH : 0 < width X := hH
  apply denormalize hposH hδ
  have hfin := finite_bound X M (MovingScale.cutoff B X) hX hM hMX hposH hw hnX
  apply hfin.trans
  change _ < τ at hE
  calc
    _ ≤ (48:ℝ)^8 * τ := mul_le_mul_of_nonneg_left hE.le (by positivity)
    _ = (δ/343)^8 := by dsimp [τ]; ring

theorem small_gap_global {B : ℕ} (hB : 1 ≤ B)
    (hn : ∀ᶠ X : ℕ in atTop, Wheel.normalizer (MovingScale.cutoff B X) ≤ Real.log X)
    (hU : PrimeIntervalUniformity B) :
    globalSmall (smallGapDiscrepancy B) :=
  small_input_negligible hB hn hU

end PrimeHalfGap.SmallInput
end

/- PrimePowers.  -/
section
namespace HalfGapFour.SmallPrimePowers
open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt

noncomputable def primeWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

theorem discrepancy_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ,
    (∑ d ∈ Ioc H (2*H), |Λ d - primeWeight d|) ≤ C*Real.sqrt (2*H) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun H => ?_⟩
  have hdiff (n : ℕ) : |Λ n - primeWeight n| = if ¬ n.Prime then Λ n else 0 := by
    by_cases hp : n.Prime
    · simp [primeWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [primeWeight, hp, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  simp only [hdiff, ← sum_filter]
  have hsum := Chebyshev.psi_sub_theta_eq_sum_not_prime ((2*H : ℕ) : ℝ)
  simp only [Nat.floor_natCast] at hsum
  calc
    _ ≤ ∑ d ∈ (Ioc 0 (2*H)).filter (fun d : ℕ => ¬ d.Prime), Λ d := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd; have he := mem_filter.mp hd; have hr := mem_Ioc.mp he.1
        exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),he.2⟩
      · intros; exact ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := hsum.symm
    _ ≤ C * Real.sqrt ((2*H : ℕ) : ℝ) := hC _
    _ ≤ _ := by push_cast; gcongr; exact le_max_left _ _

theorem weighted_discrepancy : ∃ C : ℝ, 0 ≤ C ∧ ∀ (H m : ℕ) (g h : ℕ → ℝ) (K L : ℝ),
    (∀ d ∈ Ioc H (2*H), |g (m-d)| ≤ K) →
    (∀ d ∈ Ioc H (2*H), |h (m+d)| ≤ L) → 0 ≤ K → 0 ≤ L →
    |Window.raw H ArithmeticFunction.vonMangoldt g h m - Window.raw H primeWeight g h m| ≤
      C * Real.sqrt (2*H) * (K*L) := by
  obtain ⟨C,hC,hmass⟩ := discrepancy_mass
  refine ⟨C,hC,?_⟩
  intro H m g h K L hg hh hK hL
  unfold Window.raw
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Ioc H (2*H), |Λ d - primeWeight d| * (K*L) := by
      apply sum_le_sum; intro d hd
      rw [show Λ d * g (m-d) * h (m+d) - primeWeight d * g (m-d) * h (m+d) =
        (Λ d-primeWeight d)*(g (m-d)*h (m+d)) by ring, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hg d hd) (hh d hd) (abs_nonneg _) hK) (abs_nonneg _)
    _ = (∑ d ∈ Ioc H (2*H), |Λ d-primeWeight d|) * (K*L) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hmass H) (mul_nonneg hK hL)

end HalfGapFour.SmallPrimePowers
end

/- SmallLambdaInput.  -/
section
open Filter Finset
open scoped Topology ArithmeticFunction.vonMangoldt
namespace PrimeHalfGap.SmallInput

noncomputable def lambdaWeight (n : ℕ) : ℝ := Λ n

def LambdaIntervalUniformity (B : ℕ) : Prop :=
  Tendsto (fun X : ℕ => (Real.log (X:ℝ))^40 * HalfGapFour.Window.intervalU3Eighth
    (width X) (lambdaWeight - Wheel.weight (MovingScale.cutoff B X))) atTop (𝓝 0)

private theorem lambda_finite (X M w : ℕ) (hX : 16 ≤ X) (hM : X ≤ M) (hMX : M ≤ 2*X)
    (hH : 0 < width X) (hw : 1 ≤ w) (hnorm : Wheel.normalizer w ≤ Real.log X) :
    (meanSquare M (width X) (triple (lambdaWeight - Wheel.weight w) weight weight (width X)) /
      ((6*width X+1:ℕ):ℝ)^3)^8 ≤ (48:ℝ)^8 * ((Real.log (X:ℝ))^40 *
      HalfGapFour.Window.intervalU3Eighth (width X) (lambdaWeight - Wheel.weight w)) := by
  let H := width X
  let L := Real.log (X:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hgeo := Wheel.twice_width_le hX
  change 2*H ≤ X at hgeo
  have hf (d : ℕ) (hd : d ∈ Ioc H (2*H)) : |(lambdaWeight - Wheel.weight w) d| ≤ 3*L := by
    have hr := mem_Ioc.mp hd
    have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hl : |lambdaWeight d| ≤ L := by
      unfold lambdaWeight
      rw [abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg : 0 ≤ Λ d)]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hdpos (by exact_mod_cast (show d ≤ X by omega)))
    have hg := Wheel.abs_weight_le w d
    rw [abs_of_nonneg (Wheel.normalizer_bounds hw).1] at hg
    exact (abs_sub _ _).trans (by change |lambdaWeight d| + |Wheel.weight w d| ≤ 3*L; linarith)
  have hg (n : ℕ) (hn : n ∈ Icc (M-2*H) (M+4*H)) : |weight n| ≤ 2*L := by
    have hb := weight_bounds (by omega : 5 ≤ X) (by have := (mem_Icc.mp hn).2; omega : n ≤ 5*X)
    simpa only [abs_of_nonneg hb.1] using hb.2
  have bound := HalfGapFour.Window.raw_bound_interval H M hH (hgeo.trans hM)
    (lambdaWeight - Wheel.weight w) weight weight (fun m => if 6 ∣ m then (1:ℝ) else 0)
    (F := 3*L) (K := 2*L) (L := 2*L) (by positivity) (by positivity) (by positivity)
    hf hg hg (fun _ _ => by split_ifs <;> norm_num)
  unfold meanSquare centers
  rw [Finset.sum_filter]
  simp only [ite_mul, one_mul, zero_mul] at bound
  refine bound.trans_eq ?_
  change (3*L*(2*L)^2*(2*L)^2)^8 * _ = (48:ℝ)^8 * (L^40 * _)
  ring

private theorem lambda_small {B : ℕ} (hB : 1 ≤ B)
    (hn : ∀ᶠ X : ℕ in atTop, Wheel.normalizer (MovingScale.cutoff B X) ≤ Real.log X)
    (hU : LambdaIntervalUniformity B) : globalSmall (fun X _ => triple
      (lambdaWeight - Wheel.weight (MovingScale.cutoff B X)) weight weight (width X)) := by
  intro δ hδ
  let τ := (δ/343)^8 / (48:ℝ)^8
  have hτ : 0 < τ := by dsimp [τ]; positivity
  filter_upwards [hU.eventually (gt_mem_nhds hτ), hn, (cutoff_growth hB).1.eventually_ge_atTop 1,
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1, eventually_ge_atTop (16:ℕ)] with X hE hnX hw hH hX
  intro M hM hMX
  apply denormalize (by omega) hδ
  refine (lambda_finite X M _ hX hM hMX (by omega) hw hnX).trans ?_
  change _ < τ at hE
  exact (mul_le_mul_of_nonneg_left hE.le (by positivity : (0:ℝ) ≤ 48^8)).trans_eq (by dsimp [τ]; ring)

private theorem log4_le_width (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (Real.log (X:ℝ))^4 ≤ η*(width X:ℝ) := by
  have b := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ) < 11/20)).bound
    (show 0 < η/2 by positivity)
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 11/20)).eventually_ge_atTop 2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually b,tendsto_natCast_atTop_atTop.eventually t] with X hx hlarge
  change 2 ≤ (X : ℝ)^(11/20 : ℝ) at hlarge
  change ‖(Real.log X)^(4 : ℝ)‖ ≤ η/2 * ‖(X : ℝ)^(11/20 : ℝ)‖ at hx
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
  have hp : (X:ℝ)^(11/20:ℝ) ≤ 2*(width X:ℝ) := by
    have := Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ)); unfold width; linarith
  linarith [mul_le_mul_of_nonneg_left hp hη.le]

private noncomputable def powerError (X _M m : ℕ) : ℝ :=
  triple lambdaWeight weight weight (width X) m - triple weight weight weight (width X) m

theorem prime_powers_small : globalSmall powerError := by
  obtain ⟨C,hC,herr⟩ := HalfGapFour.SmallPrimePowers.weighted_discrepancy
  intro ε hε
  let η := ε / (32*(C+1)^2)
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [log4_le_width η hη, eventually_ge_atTop (5:ℕ)] with X hsmall hX
  intro M _ hM
  let H := width X
  let L := Real.log (X:ℝ)
  have hH := width_le (by omega : 1 ≤ X)
  have hp (m : ℕ) (hm : m ∈ centers M H) :
      |powerError X M m| ≤ C * Real.sqrt (2*(H:ℝ)) * ((2*L)*(2*L)) := by
    have hcent := (mem_Ioc.mp (mem_filter.mp hm).1).2
    apply herr H m weight weight (2*L) (2*L)
    · intro d hd
      have hb := weight_bounds hX (n := m-d) (by dsimp [H] at hcent; omega)
      simpa only [abs_of_nonneg hb.1] using hb.2
    · intro d hd
      have hu := (mem_Ioc.mp hd).2
      have hb := weight_bounds hX (n := m+d) (by dsimp [H] at hcent hu; omega)
      simpa only [abs_of_nonneg hb.1] using hb.2
    all_goals dsimp [L]; positivity
  have ncard : (centers M H).card ≤ H := (card_filter_le ..).trans (by simp)
  have hsq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*(H:ℝ))
  calc
    _ ≤ ∑ _m ∈ centers M H, (C*Real.sqrt (2*(H:ℝ))*((2*L)*(2*L)))^2 := by
      apply sum_le_sum; intro m hm
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp m hm) 2
    _ ≤ (H:ℝ)*(C*Real.sqrt (2*(H:ℝ))*((2*L)*(2*L)))^2 := by
      simp only [sum_const, nsmul_eq_mul]; gcongr
    _ = (H:ℝ)^2*(32*C^2*L^4) := by simp only [mul_pow, hsq]; ring
    _ ≤ (H:ℝ)^2*(32*(C+1)^2*(η*(H:ℝ))) := by
      gcongr
      · linarith
    _ = _ := by dsimp [η,H]; field_simp

private theorem first_sub (f g h k : ℕ → ℝ) (H m : ℕ) :
    triple (f-g) h k H m = triple f h k H m - triple g h k H m := by
  unfold triple; simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem small_gap_global_of_lambda {B : ℕ} (hB : 1 ≤ B)
    (hn : ∀ᶠ X : ℕ in atTop, Wheel.normalizer (MovingScale.cutoff B X) ≤ Real.log X)
    (hU : LambdaIntervalUniformity B) : globalSmall (smallGapDiscrepancy B) := by
  refine (global_change (e := powerError) (g := fun X _ => triple
    (lambdaWeight - Wheel.weight (MovingScale.cutoff B X)) weight weight (width X)) ?_ prime_powers_small).2
    (lambda_small hB hn hU)
  intro X M m
  right
  unfold smallGapDiscrepancy powerError
  dsimp only
  rw [first_sub, first_sub]; ring

end PrimeHalfGap.SmallInput
end

/- SmallLinearBlocks.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.SmallInput
open PhaseTransfer TruePrimeWindow

theorem linear_blocks {Y l N B : ℕ} (hB : 1≤B) (hBY : B≤Y) (hl : Y≤l)
    (hN : l+N≤2*Y) {E:ℝ} (hE:0≤E) (f:ℕ→ℂ)
    (short : ∀ a h : ℕ, Y≤a → a+h≤2*Y → h≤B → ‖∑ n∈Ioc a (a+h),f n‖≤E) :
    ‖∑ n∈Ioc l (l+N),f n‖/(Y:ℝ) ≤ 2*E/B := by
  let j := N/B
  let v := N % B
  have he : j*B+v=N := Nat.div_add_mod' N B
  have hj : j*B≤Y := by omega
  have hp (m:ℕ) (hm:m*B≤N) : ‖∑ n∈Ioc l (l+m*B),f n‖ ≤ m*E := by
    induction m with
    | zero => simp [Ioc_eq_empty_of_le (le_refl l)]
    | succ m ih =>
      have hg : m*B+B≤N := by simpa only [Nat.succ_mul] using hm
      have hm0 : m*B≤N := by omega
      have eq := sum_Ioc_consecutive f (by omega : l≤l+m*B) (by omega : l+m*B≤ l+m*B+B)
      rw [Nat.succ_mul,← Nat.add_assoc,← eq]
      exact (norm_add_le ..).trans (by push_cast;linarith only [ih hm0,short (l+m*B) B (by omega) (by omega) le_rfl])
  have hsum : ‖∑ n∈Ioc l (l+N),f n‖ ≤ (j+1:ℝ)*E := by
    have eq := sum_Ioc_consecutive f (by omega : l≤l+j*B) (by omega : l+j*B≤ l+j*B+v)
    rw [show l+N=l+j*B+v by omega,← eq]
    have hend := short (l+j*B) v (by omega) (by omega) (Nat.mod_lt _ hB).le
    exact (norm_add_le ..).trans (by linarith only [hp j (by omega),hend])
  have hbr : 0<(B:ℝ) := by exact_mod_cast hB
  have hyr : 0<(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  apply (div_le_div_iff₀ hyr hbr).mpr
  have h1 : (j:ℝ)*B≤Y := by exact_mod_cast hj
  have h2 : (B:ℝ)≤Y := by exact_mod_cast hBY
  calc
    _ ≤ (((j:ℝ)+1)*E)*B := mul_le_mul_of_nonneg_right hsum hbr.le
    _ = ((j:ℝ)*B+B)*E := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (add_le_add h1 h2) hE]

theorem small_linear_block_bound : ∃ K K₀ : ℝ, 0<K ∧ 0≤K₀ ∧
    ∀ (Y z k l N:ℕ) (α:ℝ), 2≤Y → 1≤width Y → 1≤z → Y≤l → l+N≤2*Y →
    ‖∑ n∈Ioc l (l+N),cis (α*n)*((lambdaWeight n-Wheel.weight z n:ℝ):ℂ)‖/(Y:ℝ) ≤
      2*K*(Wheel.normalizer z*(((z:ℝ)+1)^6/(2:ℝ)^k)+1/(z:ℝ))+
      2*K*(1+Wheel.normalizer z)*(1+(z:ℝ)^k)*(Y:ℝ)^(8/15:ℝ)*(1+Real.log (2*(Y:ℝ)))^2/(width Y:ℝ)+
      K₀*Real.sqrt (2*(Y:ℝ))/(Y:ℝ) := by
  obtain ⟨C,hC,realFreq⟩ := all_real_centered_frequency_bound
  obtain ⟨K,hK,compare⟩ := pair_comparison_error_bound hC.le (show 0≤2*Real.pi by positivity)
  obtain ⟨K₀,hK₀,power⟩ := HalfGapFour.SmallPrimePowers.discrepancy_mass
  refine ⟨K,K₀,hK,hK₀,?_⟩
  intro Y z k l N α hY hB hz hl hN
  let B := width Y
  let f (n:ℕ) := cis (α*n)*((PrimeHalfGap.weight n-Wheel.weight z n:ℝ):ℂ)
  let P (n:ℕ) := cis (α*n)*((lambdaWeight n-PrimeHalfGap.weight n:ℝ):ℂ)
  let U := Wheel.normalizer z*(((z:ℝ)+1)^6/(2:ℝ)^k)+1/(z:ℝ)
  let V := (1+Wheel.normalizer z)*(1+(z:ℝ)^k)*(Y:ℝ)^(8/15:ℝ)*(1+Real.log (2*(Y:ℝ)))^2
  let E := B*(K*U)+K*V
  have hE : 0≤E := by dsimp [E,U,V]; positivity [Wheel.Rough.normalizer_nonneg z]
  have hyr : (1:ℝ)≤Y := by exact_mod_cast (show 1≤Y by omega)
  have hQ1 := (denominator_bounds hyr).2.1
  have hQ : dirichletDenominator Y≤Y := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact hQ1.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hyr (by norm_num : (1/15:ℝ)≤1))
  have err : ‖∑ n∈Ioc l (l+N),f n‖/(Y:ℝ)≤2*E/B := by
    apply linear_blocks hB (width_le (by omega)) hl hN hE
    intro a h ha hu hh
    have hlen : ((1*h:ℕ):ℝ) ≤ (Y:ℝ)^(11/20:ℝ) := by
      rw [one_mul];exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
    have ht := realFreq Y z k 0 1 a h α hY (by simpa using ha) (by simp;omega)
      (by simpa using hQ) hlen (by decide) (by decide) (by omega) (by simp)
    have hc := compare Y z k 1 h (by omega) (by decide) (by simp;omega)
    simp only [zero_add,one_mul,Nat.totient_one,Nat.cast_one,div_one] at ht hc
    exact ht.trans (hc.trans_eq (by dsimp only [E,U,V,B];ring))
  have hp : ‖∑ n∈Ioc l (l+N),P n‖≤K₀*Real.sqrt (2*Y) := by
    apply (norm_sum_le _ _).trans
    calc
      _ = ∑ n∈Ioc l (l+N), |lambdaWeight n-PrimeHalfGap.weight n| := by
        apply sum_congr rfl
        intro n _
        simp only [P,norm_mul,norm_cis,one_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ ∑ n∈Ioc Y (2*Y), |lambdaWeight n-PrimeHalfGap.weight n| := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn;obtain ⟨h1,h2⟩ := mem_Ioc.mp hn;exact mem_Ioc.mpr ⟨by omega,by omega⟩
        · intros;exact abs_nonneg _
      _ ≤ _ := power Y
  have heq : (∑ n∈Ioc l (l+N),cis (α*n)*((lambdaWeight n-Wheel.weight z n:ℝ):ℂ)) =
      (∑ n∈Ioc l (l+N), f n) + ∑ n∈Ioc l (l+N), P n := by
    rw [←sum_add_distrib];apply sum_congr rfl;intro n _;simp only [P,f,Complex.ofReal_sub];ring
  rw [heq]
  have hBr : (B:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hB
  calc
    _ ≤ ‖∑ n∈Ioc l (l+N),f n‖/Y+‖∑ n∈Ioc l (l+N),P n‖/Y := by
      rw [←add_div];exact div_le_div_of_nonneg_right (norm_add_le ..) (Nat.cast_nonneg _)
    _ ≤ 2*E/B+K₀*Real.sqrt (2*Y)/Y := add_le_add err (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _))
    _ = _ := by change 2*E/B+_ = 2*K*U+_+_;dsimp only [E,V];field_simp;ring

end PrimeHalfGap.SmallInput
end

/- SmallLinearNestedRate.  -/
section
open Filter
open scoped Topology
namespace PrimeHalfGap.MovingScale

theorem nested_divisor_rate (A : ℕ) :
    Tendsto (fun X : ℕ => (divisorBudget 192 X:ℝ) * (Real.log X)^A *
      (width X:ℝ)^(8/15:ℝ) / (width (width X):ℝ)) atTop (𝓝 0) := by
  have small := (divisor_log_over_power 192 1 A (by norm_num : 0 < (1/240:ℝ))).const_mul 2
  have growX := (tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have growH := (tendsto_rpow_atTop (by norm_num : 0<(11/20:ℝ))).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp Wheel.width_tendsto_atTop)
  refine squeeze_zero' (Eventually.of_forall (fun X => by positivity)) ?_
    (by simpa only [pow_one,mul_zero] using small)
  filter_upwards [growX.eventually_ge_atTop 2,growH.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)]
    with X hxlarge hhlarge hx1
  let V := (divisorBudget 192 X:ℝ)*(Real.log X)^A
  let Y := (width X:ℝ)
  have hx : (1:ℝ)≤X := by exact_mod_cast hx1
  have xp : 0<(X:ℝ) := lt_of_lt_of_le zero_lt_one hx
  change 2 ≤ (X:ℝ)^(1/4:ℝ) at hxlarge
  change 2 ≤ Y^(11/20:ℝ) at hhlarge
  have sub : (X:ℝ)^(1/4:ℝ) ≤ Y := by
    have hq : (X:ℝ)^(1/4:ℝ) * (X:ℝ)^(1/4:ℝ) ≤ (X:ℝ)^(11/20:ℝ) := by
      rw [←Real.rpow_add xp]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have hf := Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ))
    change (X:ℝ)^(11/20:ℝ) < Y+1 at hf
    nlinarith [mul_nonneg (sub_nonneg.mpr hxlarge) (Real.rpow_nonneg xp.le (1/4:ℝ))]
  have yp : 0<Y := lt_of_lt_of_le (Real.rpow_pos_of_pos xp _) sub
  have hs : (X:ℝ)^(1/240:ℝ) ≤ Y^(1/60:ℝ) := calc
    _ = ((X:ℝ)^(1/4:ℝ))^(1/60:ℝ) := by rw [←Real.rpow_mul xp.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) sub (by norm_num)
  have hwidth : Y^(11/20:ℝ)/2 ≤ (width (width X):ℝ) := by
    have hf := Nat.lt_floor_add_one (Y^(11/20:ℝ))
    change Y^(11/20:ℝ) < (width (width X):ℝ)+1 at hf
    linarith
  have v0 : 0≤V := by dsimp [V]; positivity
  change V * Y^(8/15:ℝ)/(width (width X):ℝ) ≤ 2*(V/(X:ℝ)^(1/240:ℝ))
  calc
    _ ≤ V * Y^(8/15:ℝ)/(Y^(11/20:ℝ)/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hwidth
    _ = 2*(V/Y^(1/60:ℝ)) := by
      rw [show (11/20:ℝ)=8/15+1/60 by norm_num,Real.rpow_add yp]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left v0 (by positivity) hs) (by norm_num)

end PrimeHalfGap.MovingScale
end

/- SmallLinearAllReal.  -/
section
open Filter Finset
open scoped Topology
namespace PrimeHalfGap.SmallInput
open MovingScale PhaseTransfer

theorem all_real_linear_saving (A:ℕ) (hA:A<192) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ X : ℕ in atTop, let H:=width X; let z:=cutoff 192 X
      ∀ (l h:ℕ) (α:ℝ), H≤l → l+h≤2*H →
      (Real.log X)^A * ‖∑ n∈Ioc l (l+h), cis (α*n)*((lambdaWeight n-Wheel.weight z n:ℝ):ℂ)‖/(H:ℝ) ≤ ε := by
  obtain ⟨K,K₀,hK,hK₀,bound⟩ := small_linear_block_bound
  have hlim := ((((polylog_tail_tendsto_zero 192 (A+1)).add (log_pow_over_cutoff hA)).const_mul (2*K)).add
    ((nested_divisor_rate (A+3)).const_mul (72*K+2*K₀)))
  simp only [add_zero,mul_zero] at hlim
  filter_upwards [(tendsto_order.mp hlim).2 ε hε, pair_rate_local_bounds,
      Wheel.width_tendsto_atTop.eventually_ge_atTop 2,
      Wheel.width_tendsto_atTop.eventually (Wheel.width_tendsto_atTop.eventually_ge_atTop 1),
      (cutoff_growth (by decide : 1≤192)).1.eventually_ge_atTop 1,
      eventually_ge_atTop (2:ℕ)] with X herr hloc hY hB hz hX
  intro Y z l h α hl hgeo
  let B := width Y
  let L := Real.log (X:ℝ)
  let D : ℝ := divisorBudget 192 X
  let c := Wheel.normalizer z
  let R := (Y:ℝ)^(8/15:ℝ)
  let J := 1+Real.log (2*(Y:ℝ))
  let τ := ((z:ℝ)+1)^6/(2:ℝ)^depth X
  let M := D*L^(A+3)*R/(B:ℝ)
  have hYr : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1≤Y by dsimp only [Y];omega)
  have hBy : B≤Y := width_le (by dsimp only [Y];omega)
  have hYx : Y≤X := width_le (by omega)
  have hBr : 0<(B:ℝ) := by exact_mod_cast hB
  have hL : 1 ≤ L := hloc.1
  have hD : 1 ≤ D := by dsimp only [D];exact_mod_cast hloc.2.2.1
  have hcn : 0 ≤ c := hloc.2.2.2.1
  have hc : c ≤ L := hloc.2.2.2.2.1
  have hτ : 0≤τ := by dsimp only [τ];positivity
  have hR : 0≤R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJ : J ≤ 3*L := by
    refine le_trans (add_le_add_right (Real.log_le_log (by positivity : 0<2*(Y:ℝ))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hYx) (by norm_num : (0:ℝ)≤2))) 1) hloc.2.2.2.2.2.2
  have hJ0 : 0≤J := by dsimp only [J];linarith [Real.log_nonneg (by linarith : (1:ℝ)≤2*Y)]
  have hJs := pow_le_pow_left₀ hJ0 hJ 2
  have hroot : Real.sqrt (2*(Y:ℝ)) ≤ 2*R := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    apply mul_le_mul (by nlinarith only [Real.sqrt_two_lt_three_halves]) _ (Real.sqrt_nonneg _) (by norm_num)
    rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le hYr (by norm_num)
  have hzD : (z:ℝ)^depth X = D := by simp [z,D,divisorBudget]
  have hterm : (1+c)*(1+D)*R*J^2 ≤ 36*D*L^3*R := by
    calc
      _ ≤ (2*L)*(2*D)*R*(3*L)^2 := by gcongr <;> linarith
      _ = _ := by ring
  have hM : L^A*(K₀*Real.sqrt (2*Y)/Y) ≤ 2*K₀*M := by
    have hb : K₀*Real.sqrt (2*Y)/(Y:ℝ) ≤ K₀*(2*R)/(B:ℝ) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hroot hK₀) hBr (Nat.cast_le.mpr hBy)
    have hfac : L^A ≤ D*L^(A+3) :=
      (pow_le_pow_right₀ hL (by omega : A≤A+3)).trans (le_mul_of_one_le_left (by positivity) hD)
    calc
      _ ≤ (D*L^(A+3))*(K₀*(2*R)/(B:ℝ)) := mul_le_mul hfac hb (by positivity) (by positivity)
      _ = _ := by dsimp only [M];ring
  have hV : L^A*(2*K*(1+c)*(1+D)*R*J^2/(B:ℝ)) ≤ 72*K*M := by
    calc
      _ = (L^A*(2*K)/(B:ℝ))*((1+c)*(1+D)*R*J^2) := by ring
      _ ≤ (L^A*(2*K)/(B:ℝ))*(36*D*L^3*R) := mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = _ := by dsimp only [M];rw [pow_add];ring
  have hU : L^A*(2*K*(c*τ+1/(z:ℝ))) ≤ 2*K*(τ*L^(A+1)+L^A/(z:ℝ)) := by
    calc
      _ ≤ L^A*(2*K*(L*τ+1/(z:ℝ))) := by gcongr
      _ = _ := by rw [pow_succ];ring
  have hh := bound Y z (depth X) l h α hY hB hz hl hgeo
  change _ ≤ 2*K*(c*τ+1/(z:ℝ))+2*K*(1+c)*(1+(z:ℝ)^depth X)*R*J^2/(B:ℝ)+K₀*Real.sqrt (2*Y)/(Y:ℝ) at hh
  rw [hzD] at hh
  change 2*K*(τ*L^(A+1)+L^A/(z:ℝ))+(72*K+2*K₀)*M < ε at herr
  have hh' := mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hL) A)
  rw [mul_add,mul_add] at hh'
  rw [mul_div_assoc]
  exact hh'.trans (by linarith only [hU,hV,hM,herr])

end PrimeHalfGap.SmallInput
end

/- SmallLinearCyclic.  -/
section
open Finset Filter
open HalfGapFour.Window PrimeHalfGap.PhaseTransfer
namespace PrimeHalfGap.SmallInput

theorem cyclic_small_dft (H:ℕ) (f:ℕ→ℝ) (k:Cyc H) :
    ZMod.dft (fun x:Cyc H => ((small H f x:ℝ):ℂ)) k =
    ∑ n ∈ Ioc H (2*H),cis ((-2*Real.pi*(k.val:ℝ)/(6*H+1:ℕ))*(n:ℝ))*(f n:ℂ) := by
  classical
  let N := 6*H+1
  let α := -2*Real.pi*(k.val:ℝ)/N
  rw [ZMod.dft_apply]
  have hgate (x:Cyc H) :
      ZMod.stdAddChar (-(x*k)) • ((small H f x:ℝ):ℂ) =
        if H<x.val ∧ x.val≤2*H then cis (α*x.val)*(f x.val:ℂ) else 0 := by
    have hchar := PairProgressions.negative_character_eq_exp k x.val
    rw [ZMod.natCast_zmod_val] at hchar
    change ZMod.stdAddChar (-(x*k)) = Complex.exp (((α*x.val:ℝ):ℂ)*Complex.I) at hchar
    rw [smul_eq_mul,hchar]
    unfold small
    split_ifs <;> simp [cis,mul_comm Complex.I]
  simp_rw [hgate]
  rw [← sum_filter]
  symm
  apply sum_nbij' (fun n:ℕ => (n:Cyc H)) ZMod.val
  · intro n hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
    rw [mem_filter,ZMod.val_natCast_of_lt (by omega : n<6*H+1)]
    exact ⟨mem_univ _,ha,hb⟩
  · intro x hx;exact mem_Ioc.mpr (mem_filter.mp hx).2
  · intro n hn;exact ZMod.val_natCast_of_lt (by have := (mem_Ioc.mp hn).2;omega)
  · intro x _;exact ZMod.natCast_zmod_val x
  · intro n hn;rw [ZMod.val_natCast_of_lt (by have := (mem_Ioc.mp hn).2;omega : n<6*H+1)]

theorem small_cyclic_dft_saving (A:ℕ) (hA:A<192) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ X : ℕ in atTop, let H:=width X; let z:=MovingScale.cutoff 192 X
      ∀ k:Cyc H, (Real.log X)^A *
        ‖ZMod.dft (fun x:Cyc H => ((small H (lambdaWeight-Wheel.weight z) x:ℝ):ℂ)) k‖/(H:ℝ) ≤ ε := by
  filter_upwards [all_real_linear_saving A hA hε] with X hx
  intro H z k
  rw [cyclic_small_dft]
  simpa only [two_mul,Pi.sub_apply] using hx H H (-2*Real.pi*(k.val:ℝ)/(6*H+1:ℕ)) le_rfl (by omega)

end PrimeHalfGap.SmallInput
end
