import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Mean
open Finset Filter Topology
namespace GHE
noncomputable section

def r (n i : ℕ) :=
  -(3/2)*(X n i ^ 2 + Y n i ^ 2) - X n i * Y n i + 4*(X n i + Y n i) - 4 + z
def V := 4 - 2*z

lemma ap (n : ℕ) (f : ℕ → ℝ) :
    av n (fun i => f i * Y n i) = av n (fun i => H n * f i - P f i) := by
  have h : (∑ i ∈ range n, P f i) = ∑ i ∈ range n, f i * H (rev n i) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ', sum_range_succ (fun i => f i * H (rev (n+1) i))]
      simp only [P,rev,Nat.add_sub_cancel,range_zero,sum_empty, Nat.sub_self,H0,mul_zero, add_zero]
      rw [sum_range_diag_flip n (fun i j => f i * u j)]
      simp only [H, mul_sum]
  unfold av
  rw [sum_sub_distrib, h, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold Y X
  ring

lemma PX (n i : ℕ) : P (X n) i = H n * H i - (H i ^ 2 - B i) := by
  rw [← PH]
  unfold P X
  simp only [sub_mul, sum_sub_distrib,mul_assoc,← mul_sum,reflsum]
  rfl

lemma PXX (n i : ℕ) : P (fun j => X n j ^ 2 - B j) i =
    H n ^ 2 * H i - 2*H n*(H i ^ 2 - B i) + (H i ^ 3 - 3 * H i * B i + 2 * T i) := by
  have a : (∑ j ∈ range i, u (rev i j)) = H i := reflsum i u
  calc
    _ = H n ^ 2 * H i - 2*H n*P H i + P (fun j => H j ^ 2 - B j) i := by
      unfold P
      rw [← a, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      unfold X
      ring
    _ = _ := by rw [PHH, PH]

lemma XY (n : ℕ) :
    av n (fun i => X n i * Y n i) = av n (fun i => X n i ^ 2) - av n B := by
  rw [ap, ← asub]
  apply ac
  intro i _
  rw [PX]
  unfold X
  ring

lemma XXY (n : ℕ) :
    av n (fun i => X n i ^ 2 * Y n i) =
      av n (fun i => X n i ^ 3) - 3 * av n (fun i => X n i * B i) -
        2 * av n T + av n (fun i => Y n i * B i) := by
  have a := ap n (fun i => X n i ^ 2 - B i)
  have h : av n (fun i => (X n i ^ 2 - B i) * Y n i) =
      av n (fun i => X n i ^ 3 - 3*(X n i * B i) - 2*T i) := by
    rw [a]
    apply ac
    intro i _
    rw [PXX]
    unfold X
    ring
  simp only [asub,ak] at h
  simp_rw [mul_comm (Y n _) (B _)]
  rw [← h, ← aa]
  apply ac
  intro i _
  ring

lemma symav (n : ℕ) (f : ℝ → ℝ → ℝ) :
    av n (fun i => f (Y n i) (X n i)) = av n (fun i => f (X n i) (Y n i)) := by
  rw [← ar n (fun i => f (X n i) (Y n i))]
  apply ac
  intro i hi
  unfold Y
  rw [rr hi]

lemma bb (n : ℕ) (hn : 0 < n) :
    av n (fun i => b n i ^ 2) = 4 * av n (fun i => X n i ^ 2) - 2 * av n B - 4 := by
  calc
    _ = av n (fun i => X n i ^ 2 + Y n i ^ 2 + 2*(X n i * Y n i) -
          4*X n i - 4*Y n i + 4) := ac fun i _ => by unfold b; ring
    _ = _ := by
      simp only [aa, asub, ak, aconst hn, Xmean hn, Ymean hn, XY,
        symav n (fun x _ => x^2)]
      ring

lemma br (n : ℕ) (hn : 0 < n) :
    av n (fun i => b n i * r n i) = (-3) * av n (fun i => X n i ^ 3) -
      5 * av n (fun i => X n i ^ 2 * Y n i) + 14 * av n (fun i => X n i ^ 2) +
      10 * av n (fun i => X n i * Y n i) - 16 := by
  calc
    _ = av n (fun i => (-3/2)*(X n i^3+Y n i^3) - (5/2)*(X n i^2*Y n i + Y n i^2*X n i)
         + 7*(X n i^2+Y n i^2) + 10*(X n i*Y n i) - 12*(X n i+Y n i) + 8 + z*b n i) :=
           ac fun i _ => by unfold b r; ring
    _ = _ := by
      simp only [aa, asub, ak, aconst hn, Xmean hn, Ymean hn, bmean hn,
        symav n (fun x _ => x^2), symav n (fun x _ => x^3), symav n (fun x y => x^2*y)]
      ring

lemma vanish {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |f n| ≤ g n) :
    Tendsto f atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hg.neg : Tendsto (fun n => -g n) _ _)
    hg (h.mono fun n hn => (abs_le.mp hn).1) (h.mono fun n hn => (abs_le.mp hn).2)

lemma Hdiv : Tendsto (fun n => H n / (n:ℝ)) atTop (𝓝 0) := by simpa using Hsmall 1
lemma AH (k : ℕ) : Tendsto (fun n => H n ^ k * av n u) atTop (𝓝 0) := by
  simpa only [av,H,pow_succ, mul_div_assoc] using Hsmall (k+1)

lemma X2lim : Tendsto (fun n => av n (fun i => X n i ^ 2)) atTop (𝓝 2) := by
  refine Tendsto.congr' ?_ (show Tendsto (fun n => 2 - H n / n) _ _ by simpa using Hdiv.const_sub 2)
  filter_upwards [eventually_gt_atTop 0] with n hn using (Xtwo hn).symm

lemma X3lim : Tendsto (fun n => av n (fun i => X n i ^ 3)) atTop (𝓝 6) := by
  have h : Tendsto (fun n => av n (fun i => X n i ^ 3) - 3*av n (fun i => X n i ^ 2)) atTop (𝓝 0) := by
    apply vanish (show Tendsto (fun n => 3*(H n * av n u)) _ _ by simpa using (AH 1).const_mul 3)
    filter_upwards with n
    have he := tel n 2
    have h0 : av n (fun i => X n i ^ 3) =
        av n (fun i => 3*X n i^2 - (3*X n i-u i)*u i) := by
      unfold av
      rw [← he]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [Xs]
      linear_combination (3*X n i^2-3*X n i*u i+u i^2)*um i
    rw [h0, asub, ak, sub_sub_cancel_left, abs_neg, ← ak, ← ak]
    apply (aabs _ _).trans
    apply am
    intro i hi
    have hh : u i ≤ X n i := by
      unfold X; linarith [show H i + u i ≤ H n by rw [← Hs]; exact hm hi]
    rw [abs_of_nonneg (mul_nonneg (by linarith [up i]) (up i).le), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [xr n i, up i]) (up i).le
  have hh := h.add (X2lim.const_mul 3)
  norm_num at hh
  exact hh

lemma XBlim (f : ℕ → ℕ → ℝ) (hf : ∀ n, 0 < n → av n (f n) = 1)
    (hb : ∀ n i, i < n → 0 ≤ f n i ∧ f n i ≤ H n) :
    Tendsto (fun n => av n (fun i => f n i * B i)) atTop (𝓝 z) := by
  have h : Tendsto (fun n => z - av n (fun i => f n i * B i)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun n => 2*(H n * av n u)) _ (𝓝 0) by simpa using (AH 1).const_mul 2)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [sub_nonneg]
      calc
        _ ≤ av n (fun i => z*f n i) := am fun i hi => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (sub_nonneg.mp (Btail i).1) (hb n i hi).1
        _ = z := by rw [ak,hf n hn,mul_one]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show z = av n (fun i => z*f n i) by rw [ak,hf n hn,mul_one], ← asub, ← ak, ← ak]
      apply am
      intro i hi
      calc
        _ = f n i * (z-B i) := by ring
        _ ≤ H n * (2*u i) := mul_le_mul (hb n i hi).2 (Btail i).2 (Btail i).1 (hp n)
        _ = _ := by ring
  simpa using h.const_sub z

lemma ABlim : Tendsto (fun n => av n B) atTop (𝓝 z) := by
  simpa only [av, div_eq_inv_mul] using Blim.cesaro
lemma ATlim : Tendsto (fun n => av n T) atTop (𝓝 t) := by
  simpa only [av, div_eq_inv_mul] using Tlim.cesaro

lemma brlim : Tendsto (fun n => av n (fun i => b n i * r n i)) atTop (𝓝 (-16+10*t)) := by
  have x := XBlim X (fun _ hn => Xmean hn) (fun n i hi => ⟨xp hi,xr n i⟩)
  have y := XBlim Y (fun _ hn => Ymean hn) (fun n i hi => ⟨xp (rv hi),xr n _⟩)
  have h := ((X3lim.sub (x.const_mul 3)).sub (ATlim.const_mul 2)).add y
  have w := (((((X3lim.const_mul (-3)).sub (h.const_mul 5)).add
    (X2lim.const_mul 14)).add ((X2lim.sub ABlim).const_mul 10)).sub_const 16)
  ring_nf at w
  refine Tendsto.congr' ?_ (by convert w using 2 <;> ring)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [br n hn, XXY, XY]
  ring
