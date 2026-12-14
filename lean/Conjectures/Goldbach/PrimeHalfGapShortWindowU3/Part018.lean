import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part012
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part013
import Mathlib

/- FourPrimeTensorFirstMoment.  -/
section
open Finset
namespace PrimeHalfGap.Dispersion.Geometry

private theorem positive_dft {N:ℕ} [NeZero N] (f:ZMod N→ℂ) (a:ZMod N) :
    (∑ x:ZMod N,ZMod.stdAddChar (a*x)*f x)=ZMod.dft f (-a) := by
  rw [ZMod.dft_apply];apply sum_congr rfl;intro x _;rw [smul_eq_mul,mul_neg,neg_neg,mul_comm x a]

theorem first_moment_spectrum {N:ℕ} [NeZero N] (f g h:ZMod N→ℂ) (k:ZMod N) :
    (N:ℂ)*(∑ q:ZMod N, ZMod.stdAddChar (k*q)*(∑ d:ZMod N, f d*g (q-d)*h (q+d))) =
      ∑ j:ZMod N,ZMod.dft h j*ZMod.dft g (-(k+j))*ZMod.dft f (-(k+2*j)) := by
  let χ:= ZMod.stdAddChar (N:=N)
  have inv (x:ZMod N) : (N:ℂ)*h x= ∑ j:ZMod N,ZMod.dft h j*χ (j*x) := by
    have hx:=congrFun (ZMod.dft_dft h) (-x);rw [ZMod.dft_apply] at hx
    simpa only [neg_neg,Pi.smul_apply,smul_eq_mul,mul_neg,χ,mul_comm (ZMod.dft h _)] using hx.symm
  have fact (q d:ZMod N) : (N:ℂ)*(χ (k*q)*(f d*g (q-d)*h (q+d)))=
      ∑ j:ZMod N, ZMod.dft h j*(χ (k*q)*χ (j*(q+d))*f d*g (q-d)) := by
    rw [show (N:ℂ)*(χ (k*q)*(f d*g (q-d)*h (q+d)))=χ (k*q)*f d*g (q-d)*((N:ℂ)*h (q+d)) by ring, inv,mul_sum]
    apply sum_congr rfl;intro j _;ring
  have bymode (j d:ZMod N) :
      (∑ q:ZMod N, χ (k*q)*χ (j*(q+d))*f d*g (q-d)) =
        χ ((k+2*j)*d)*f d * ZMod.dft g (-(k+j)) := by
    rw [←positive_dft,mul_sum]
    apply Fintype.sum_equiv (Equiv.subRight d);intro q
    change χ (k*q)*χ (j*(q+d))*f d*g (q-d)=χ ((k+2*j)*d)*f d*(χ ((k+j)*(q-d))*g (q-d))
    rw [←AddChar.map_add_eq_mul,show k*q+j*(q+d)=(k+2*j)*d+(k+j)*(q-d) by ring,AddChar.map_add_eq_mul]
    ring
  change (N:ℂ)*(∑ q:ZMod N,χ (k*q)*_) = _
  simp_rw [mul_sum,fact]
  rw [sum_comm]
  simp_rw [sum_comm (f:=fun q j => ZMod.dft h j*(χ (k*q)*χ (j*(q+_))*f _*g (q-_)))]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  simp_rw [←mul_sum,bymode]
  rw [←positive_dft f]
  simp only [mul_sum]
  apply sum_congr rfl;intro d _;ring

theorem center_character_bound {N:ℕ} [NeZero N] (f g h:ZMod N→ℂ) (k:ZMod N) {δ L:ℝ}
    (hf:∀ s,‖ZMod.dft f s‖≤δ) (hg:∀ x,‖g x‖≤L) (hh:∀ x,‖h x‖≤L) :
    ‖∑ q:ZMod N, ZMod.stdAddChar (k*q)*(∑ d:ZMod N, f d*g (q-d)*h (q+d))‖≤δ*N*L^2 := by
  let S:=∑ q:ZMod N, ZMod.stdAddChar (k*q)*(∑ d:ZMod N, f d*g (q-d)*h (q+d))
  let A (j:ZMod N):=‖ZMod.dft h j‖
  let B (j:ZMod N):=‖ZMod.dft g (-(k+j))‖
  let U:ℝ:=(N:ℝ)^2*L^2
  have energy (b:ZMod N→ℂ) (hb:∀ x,‖b x‖≤L) : (∑ j:ZMod N,‖ZMod.dft b j‖^2)≤U := by
    rw [DFTTools.dft_parseval]
    have hsum:(∑ x:ZMod N,‖b x‖^2) ≤ ∑ _x:ZMod N,L^2 :=
      sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤(N:ℝ))).trans_eq
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,U];ring
  have hA : (∑ j:ZMod N,A j^2)≤U := energy h hh
  have hB : (∑ j:ZMod N,B j^2)≤U := by
    have he:=Equiv.sum_comp ((Equiv.addLeft k).trans (Equiv.neg (ZMod N))) (fun j=>‖ZMod.dft g j‖^2)
    exact (le_of_eq he).trans (energy g hg)
  have hcs := (sum_mul_sq_le_sq_mul_sq (univ:Finset (ZMod N)) A B).trans
    (mul_le_mul hA hB (sum_nonneg fun _ _=>sq_nonneg _) (by dsimp [U];positivity))
  have hl : (∑ j:ZMod N,A j*B j)≤U := by
    have hu : 0≤U := by dsimp [U]; positivity
    nlinarith
  have hd := (norm_nonneg _).trans (hf 0)
  have hr:=norm_sum_le (univ:Finset (ZMod N)) (fun j=>ZMod.dft h j*ZMod.dft g (-(k+j))*ZMod.dft f (-(k+2*j)))
  rw [←first_moment_spectrum,norm_mul,Complex.norm_natCast] at hr
  simp only [norm_mul] at hr
  have bound : (N:ℝ)*‖S‖≤δ*U := calc
    _ ≤ ∑ j:ZMod N,(A j*B j)*‖ZMod.dft f (-(k+2*j))‖ := hr
    _ ≤ ∑ j:ZMod N,(A j*B j)*δ := sum_le_sum fun j _=> mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = δ*(∑ j:ZMod N,A j*B j) := by rw [←sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hd
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos N) : 0 < (N:ℝ))).mp
  exact bound.trans_eq (by dsimp [U];ring)

end PrimeHalfGap.Dispersion.Geometry
end

/- FourLinear.  -/
section
namespace HalfGapFour
open Finset
open scoped BigOperators

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

noncomputable def avg₃ (F : A → B → C → ℝ) : ℝ := 𝔼 a, 𝔼 b, 𝔼 c, F a b c

private theorem pair_avg (F : A → B → ℝ) :
    (𝔼 p : A × B, F p.1 p.2) = 𝔼 a, 𝔼 b, F a b := by
  simpa using (Finset.expect_product' (univ : Finset A) (univ : Finset B) F)

private theorem rotate (F : A → B → C → ℝ) :
    avg₃ F = avg₃ (fun c a b => F a b c) := by
  unfold avg₃
  calc
    _ = 𝔼 a, 𝔼 c, 𝔼 b, F a b c := by
      apply expect_congr rfl
      intro a _
      exact expect_comm _ _ _
    _ = 𝔼 c, 𝔼 a, 𝔼 b, F a b c := expect_comm _ _ _

private theorem peel [Nonempty A] [Nonempty B]
    (w : A → B → ℝ) (T : A → B → C → ℝ) (hw : ∀ a b, |w a b| ≤ 1) :
    (avg₃ (fun a b c => w a b * T a b c))^2 ≤
    avg₃ (fun (cc : C × C) a b => T a b cc.1 * T a b cc.2) := by
  let W := fun (p : A × B) => w p.1 p.2
  let U := fun (p : A × B) => 𝔼 c, T p.1 p.2 c
  have hW : (𝔼 p : A × B, W p ^ 2) ≤ 1 := by
    apply expect_le univ_nonempty
    intro p _
    have h := hw p.1 p.2
    simpa [W, sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hU : 0 ≤ 𝔼 p : A × B, U p ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hcs := expect_mul_sq_le_sq_mul_sq univ W U
  have h : (𝔼 p : A × B, W p * U p)^2 ≤ 𝔼 p : A × B, U p ^ 2 :=
    hcs.trans ((mul_le_mul_of_nonneg_right hW hU).trans_eq (one_mul _))
  have hLeft : avg₃ (fun a b c => w a b * T a b c) = 𝔼 p : A × B, W p * U p := by
    simpa only [avg₃, W, U, ← mul_expect] using
      (pair_avg (fun a b => w a b * 𝔼 c, T a b c)).symm
  rw [hLeft]
  refine h.trans_eq ?_
  calc
    _ = 𝔼 a, 𝔼 b, (𝔼 c, T a b c)^2 := pair_avg _
    _ = avg₃ (fun a b (cc : C × C) => T a b cc.1 * T a b cc.2) := by
      unfold avg₃
      apply expect_congr rfl
      intro a _
      apply expect_congr rfl
      intro b _
      exact (by rw [sq, Fintype.expect_mul_expect]; exact (pair_avg (fun u v => T a b u * T a b v)).symm)
    _ = _ := rotate _

private theorem avg₃_congr {F T : A → B → C → ℝ} (h : ∀ a b c, F a b c = T a b c) :
    avg₃ F = avg₃ T := congrArg avg₃ (funext fun a => funext fun b => funext (h a b))

noncomputable def boxEighth (F : A → B → C → ℝ) : ℝ :=
  avg₃ (fun (xs : A × A) (ys : B × B) (zs : C × C) =>
    F xs.1 ys.1 zs.1 * F xs.1 ys.1 zs.2 * F xs.1 ys.2 zs.1 * F xs.1 ys.2 zs.2 *
    (F xs.2 ys.1 zs.1 * F xs.2 ys.1 zs.2 * F xs.2 ys.2 zs.1 * F xs.2 ys.2 zs.2))

theorem box_bound [Nonempty A] [Nonempty B] [Nonempty C]
    (F : A → B → C → ℝ) (a : A → B → ℝ) (b : A → C → ℝ) (c : B → C → ℝ)
    (ha : ∀ x y, |a x y| ≤ 1) (hb : ∀ x z, |b x z| ≤ 1) (hc : ∀ y z, |c y z| ≤ 1) :
    (avg₃ (fun x y z => a x y * (b x z * c y z * F x y z))) ^ 8 ≤ boxEighth F := by
  let T := fun x y z => b x z * c y z * F x y z
  let T₂ := fun (zs : C × C) x y => c y zs.1 * c y zs.2 * F x y zs.1 * F x y zs.2
  let W₂ := fun (zs : C × C) x => b x zs.1 * b x zs.2
  let T₃ := fun (ys : B × B) (zs : C × C) x =>
    F x ys.1 zs.1 * F x ys.1 zs.2 * F x ys.2 zs.1 * F x ys.2 zs.2
  let W₃ := fun (ys : B × B) (zs : C × C) =>
    (c ys.1 zs.1 * c ys.1 zs.2) * (c ys.2 zs.1 * c ys.2 zs.2)
  have hmul {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u*v| ≤ 1 := by
    rw [abs_mul]; simpa using (mul_le_mul hu hv (abs_nonneg _) zero_le_one)
  let s₁ := avg₃ (fun x y z => a x y * T x y z)
  let s₂ := avg₃ (fun zs x y => W₂ zs x * T₂ zs x y)
  let s₃ := avg₃ (fun ys zs x => W₃ ys zs * T₃ ys zs x)
  have h₁ : s₁^2 ≤ s₂ := by
    refine (peel a T ha).trans_eq (avg₃_congr ?_)
    intros; dsimp [T, W₂, T₂]; ring
  have h₂ : s₂^2 ≤ s₃ := by
    refine (peel W₂ T₂ (fun zs x => hmul (hb _ _) (hb _ _))).trans_eq (avg₃_congr ?_)
    intros; dsimp [T₂, W₃, T₃]; ring
  have h₃ : s₃^2 ≤ boxEighth F :=
    peel W₃ T₃ (fun ys zs => hmul (hmul (hc _ _) (hc _ _)) (hmul (hc _ _) (hc _ _)))
  have h₄ := (pow_le_pow_left₀ (sq_nonneg s₁) h₁ 2).trans h₂
  have h₈ := (pow_le_pow_left₀ (sq_nonneg (s₁ ^ 2)) h₄ 2).trans h₃
  simpa only [← pow_mul] using h₈

variable {G : Type*} [Fintype G] [AddCommGroup G]

private theorem avg_shift (t : G) (f : G → ℝ) : (𝔼 x, f (x+t)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight t) (fun x => f (x+t)) f (fun _ => rfl)

private theorem lift_pair (K : G → G → ℝ) :
    avg₃ (fun x y z => K (x+y+z) (y-z)) = 𝔼 m, 𝔼 d, K d m := by
  rw [rotate, rotate]
  unfold avg₃
  calc
    _ = 𝔼 y, 𝔼 z, 𝔼 d, K d (y-z) := by
      apply expect_congr rfl; intro y _
      apply expect_congr rfl; intro z _
      simpa only [add_assoc] using (avg_shift (y+z) (fun d => K d (y-z)))
    _ = 𝔼 z, 𝔼 y, 𝔼 d, K d (y-z) := expect_comm _ _ _
    _ = 𝔼 _z : G, 𝔼 m, 𝔼 d, K d m := by
      apply expect_congr rfl; intro z _
      simpa only [sub_eq_add_neg] using (avg_shift (-z) (fun m => 𝔼 d, K d m))
    _ = _ := Fintype.expect_const _

noncomputable def u3Eighth (f : G → ℝ) : ℝ := boxEighth (fun x y z => f (x+y+z))

theorem fourLinear (f g h a : G → ℝ)
    (hg : ∀ t, |g t| ≤ 1) (hh : ∀ t, |h t| ≤ 1) (ha : ∀ t, |a t| ≤ 1) :
    (𝔼 m, 𝔼 d, f d * g (m-d) * h (m+d) * a m)^8 ≤ u3Eighth f := by
  let K := fun d m => f d * g (m-d) * h (m+d) * a m
  change (𝔼 m, 𝔼 d, K d m)^8 ≤ _
  rw [← lift_pair K]
  have hbox := box_bound (fun x y z => f (x+y+z)) (fun x y => h (x+y+y))
    (fun x z => g (-x-z-z)) (fun y z => a (y-z)) (fun _ _ => hh _)
    (fun _ _ => hg _) (fun _ _ => ha _)
  refine le_trans (le_of_eq ?_) hbox
  congr 1
  apply avg₃_congr
  intro x y z
  change f (x+y+z) * g ((y-z)-(x+y+z)) * h ((y-z)+(x+y+z)) * a (y-z) = _
  rw [show (y-z)-(x+y+z) = -x-z-z by abel,
      show (y-z)+(x+y+z) = x+y+y by abel]
  ring

end HalfGapFour
end

/- CubeCoordinates.  -/
section
namespace HalfGapFour
open Finset
open scoped BigOperators
variable {G : Type*} [Fintype G] [AddCommGroup G]

private theorem shift (t : G) (f : G → ℝ) : (𝔼 x, f (x+t)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight t) _ f (fun _ => rfl)

private theorem increments (F : G × G → ℝ) :
    (𝔼 p, F p) = 𝔼 x, 𝔼 h, F (x, x+h) := by
  calc
    _ = 𝔼 x, 𝔼 y, F (x,y) := by simpa using (expect_product univ univ F)
    _ = _ := by
      apply expect_congr rfl; intro x _
      simpa only [add_comm x] using (shift x (fun y => F (x,y))).symm

private theorem coordinates (J : G → G → G → G → ℝ) :
    avg₃ (fun (x y z : G × G) =>
      J (x.1+y.1+z.1) (x.2-x.1) (y.2-y.1) (z.2-z.1)) =
    𝔼 u, 𝔼 v, 𝔼 t, 𝔼 w, J t u v w := by
  unfold avg₃
  rw [increments]
  apply Eq.trans _ (Fintype.expect_const (ι := G) (𝔼 u, 𝔼 v, 𝔼 t, 𝔼 w, J t u v w))
  apply expect_congr rfl; intro x _
  apply expect_congr rfl; intro u _
  rw [increments]
  apply Eq.trans _ (Fintype.expect_const (ι := G) (𝔼 v, 𝔼 t, 𝔼 w, J t u v w))
  apply expect_congr rfl; intro y _
  apply expect_congr rfl; intro v _
  rw [increments]
  simp only [add_sub_cancel_left]
  simpa only [add_comm (x+y)] using (shift (x+y) (fun t => 𝔼 w, J t u v w))

theorem u3_increments (f : G → ℝ) : u3Eighth f =
    𝔼 u, 𝔼 v, 𝔼 t, 𝔼 w,
      f t * f (t+w) * f (t+v) * f (t+v+w) *
        (f (t+u) * f (t+u+w) * f (t+u+v) * f (t+u+v+w)) := by
  let J := fun (t u v w : G) => f t * f (t+w) * f (t+v) * f (t+v+w) *
      (f (t+u) * f (t+u+w) * f (t+u+v) * f (t+u+v+w))
  change _ = 𝔼 u, 𝔼 v, 𝔼 t, 𝔼 w, J t u v w
  rw [← coordinates J]
  unfold u3Eighth boxEighth
  congr 1
  funext x y z
  dsimp [J]
  repeat' first | rfl | (apply congrArg f; abel) | apply congrArg₂ (· * ·)

end HalfGapFour
end

/- MeanSquare.  -/
section
namespace HalfGapFour
open Finset
open scoped BigOperators
variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def corr (f g h : G → ℝ) (m : G) : ℝ :=
  𝔼 d, f d * g (m-d) * h (m+d)

theorem corr_abs_le (f g h : G → ℝ) {F K L : ℝ} (m : G)
    (hf : ∀ t, |f t| ≤ F) (hg : ∀ t, |g t| ≤ K) (hh : ∀ t, |h t| ≤ L) :
    |corr f g h m| ≤ F*K*L := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hf 0)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hg 0)
  refine (abs_expect_le univ _).trans (expect_le univ_nonempty ?_)
  intro d _
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (hf _) (hg _) (abs_nonneg _) hF) (hh _) (abs_nonneg _) (mul_nonneg hF hK)

theorem corr_mean_square (f g h cut : G → ℝ) {F K L : ℝ}
    (hF : 0 < F) (hK : 0 < K) (hL : 0 < L)
    (hf : ∀ t, |f t| ≤ F) (hg : ∀ t, |g t| ≤ K) (hh : ∀ t, |h t| ≤ L)
    (hcut : ∀ t, |cut t| ≤ 1) :
    (𝔼 m, cut m * (corr f g h m)^2)^8 ≤ (F * K^2 * L^2)^8 * u3Eighth f := by
  let scale := F * K^2 * L^2
  have hs : 0 < scale := by dsimp [scale]; positivity
  let g' := fun t => g t / K
  let h' := fun t => h t / L
  let a := fun m => cut m * corr f g h m / (F*K*L)
  have hg' (t) : |g' t| ≤ 1 := by
    dsimp [g']; rw [abs_div, abs_of_pos hK]; exact (div_le_one hK).2 (hg _)
  have hh' (t) : |h' t| ≤ 1 := by
    dsimp [h']; rw [abs_div, abs_of_pos hL]; exact (div_le_one hL).2 (hh _)
  have ha (t) : |a t| ≤ 1 := by
    dsimp [a]; rw [abs_div, abs_of_pos (mul_pos (mul_pos hF hK) hL), abs_mul, div_le_one (mul_pos (mul_pos hF hK) hL)]
    simpa using mul_le_mul (hcut t) (corr_abs_le f g h t hf hg hh) (abs_nonneg _) zero_le_one
  have bound := fourLinear f g' h' a hg' hh' ha
  let E := 𝔼 m, cut m * (corr f g h m)^2
  have ident : (𝔼 m, 𝔼 d, f d * g' (m-d) * h' (m+d) * a m) = E / scale := by
    dsimp only [E]
    rw [Finset.expect_div]
    apply expect_congr rfl; intro m _
    have he : (𝔼 d, f d * g' (m-d) * h' (m+d) * a m) = corr f g h m * (a m / (K*L)) := by
      unfold corr
      rw [expect_mul]
      apply expect_congr rfl; intro d _
      dsimp [g',h']; ring
    rw [he]
    dsimp only [a, scale]
    ring
  rw [ident, div_pow, div_le_iff₀ (pow_pos hs _)] at bound
  simpa only [mul_comm (u3Eighth f) _] using bound

end HalfGapFour
end

/- IntegerWindow.  -/
section
namespace HalfGapFour.Window
open Finset
open scoped BigOperators

abbrev Cyc (H : ℕ) := ZMod (6*H+1)

noncomputable def small (H : ℕ) (f : ℕ → ℝ) (d : Cyc H) : ℝ :=
  if H < d.val ∧ d.val ≤ 2*H then f d.val else 0

noncomputable def large (H M : ℕ) (g : ℕ → ℝ) (x : Cyc H) : ℝ := g (M-2*H+x.val)

noncomputable def centers (H M : ℕ) (cut : ℕ → ℝ) (u : Cyc H) : ℝ :=
  if 2*H < u.val ∧ u.val ≤ 3*H then cut (M-2*H+u.val) else 0

theorem avg_to_sum {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    (𝔼 x, f x) = (∑ x, f x) / (q : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  apply (eq_div_iff hq).2
  simpa only [ZMod.card, mul_comm] using Fintype.card_mul_expect f

theorem slice {q a b : ℕ} [NeZero q] (hb : b < q) (f : ZMod q → ℝ) :
    (∑ x : ZMod q, if a < x.val ∧ x.val ≤ b then f x else 0) =
    ∑ n ∈ Ioc a b, f (n : ZMod q) := by
  classical
  rw [← sum_filter]; symm
  apply sum_bij (fun (n : ℕ) _ => (n : ZMod q))
  · intro n hn
    have hh := mem_Ioc.mp hn
    simpa [ZMod.val_natCast_of_lt (hh.2.trans_lt hb)] using hh
  · intro n hn m hm h
    have h' := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt hb),
      ZMod.val_natCast_of_lt ((mem_Ioc.mp hm).2.trans_lt hb)] using h'
  · intro x hx
    have hh := (mem_filter.mp hx).2
    exact ⟨x.val, mem_Ioc.mpr hh, ZMod.natCast_zmod_val x⟩
  · intros; rfl

theorem corr_at_center (H M : ℕ) (hM : 2*H ≤ M) (f g h : ℕ → ℝ)
    (u : Cyc H) (hu : 2*H < u.val ∧ u.val ≤ 3*H) :
    corr (small H f) (large H M g) (large H M h) u =
    (∑ d ∈ Ioc H (2*H), f d * g (M-2*H+u.val-d) * h (M-2*H+u.val+d)) /
      ((6*H+1 : ℕ) : ℝ) := by
  classical
  unfold corr; rw [avg_to_sum]
  congr 1
  simp only [small, ite_mul, zero_mul]
  rw [slice (by omega : 2*H < 6*H+1)]
  apply sum_congr rfl
  intro d hd
  have hr := mem_Ioc.mp hd
  have hv := ZMod.val_natCast_of_lt (n := 6*H+1) (a := d) (by omega)
  have hlo : (d : Cyc H).val ≤ u.val := by omega
  have hhi : u.val + (d : Cyc H).val < 6*H+1 := by omega
  simp only [large, ZMod.val_sub hlo, ZMod.val_add_of_lt hhi, hv]
  rw [show M-2*H+(u.val-d) = M-2*H+u.val-d by omega,
      show M-2*H+(u.val+d) = M-2*H+u.val+d by omega]

noncomputable def raw (H : ℕ) (f g h : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ Ioc H (2*H), f d * g (m-d) * h (m+d)

private theorem move_centers (H M : ℕ) (hM : 2*H ≤ M) (F : ℕ → ℝ) :
    (∑ u ∈ Ioc (2*H) (3*H), F (M-2*H+u)) = ∑ m ∈ Ioc M (M+H), F m := by
  apply sum_bij (fun (u : ℕ) _ => M-2*H+u)
  · intro u hu; have := mem_Ioc.mp hu; apply mem_Ioc.mpr; omega
  · intro u _ v _ eq; omega
  · intro m hm; have := mem_Ioc.mp hm
    refine ⟨m-M+2*H, mem_Ioc.mpr ?_, ?_⟩ <;> omega
  · intros; rfl

theorem mean_square_embedding (H M : ℕ) (hM : 2*H ≤ M) (f g h cut : ℕ → ℝ) :
    (𝔼 u : Cyc H, centers H M cut u *
      (corr (small H f) (large H M g) (large H M h) u)^2) =
      (∑ m ∈ Ioc M (M+H), cut m * (raw H f g h m)^2) / ((6*H+1 : ℕ) : ℝ)^3 := by
  classical
  let q : ℝ := ((6*H+1 : ℕ) : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  rw [avg_to_sum]
  simp only [centers, ite_mul, zero_mul]
  rw [slice (by omega : 3*H < 6*H+1)]
  have sum_eq : (∑ x ∈ Ioc (2*H) (3*H),
      cut (M-2*H+(x : Cyc H).val) *
      (corr (small H f) (large H M g) (large H M h) (x : Cyc H))^2) =
      ∑ m ∈ Ioc M (M+H), cut m * (raw H f g h m / q)^2 := by
    refine Eq.trans (sum_congr rfl ?_) (move_centers H M hM (fun m => cut m * (raw H f g h m / q)^2))
    intro x hx
    have hu := mem_Ioc.mp hx
    have hv := ZMod.val_natCast_of_lt (n := 6*H+1) (a := x) (by omega)
    rw [corr_at_center H M hM f g h (x : Cyc H) (by simpa only [hv] using hu), hv]
    rfl
  rw [sum_eq]
  change (∑ m ∈ Ioc M (M+H), cut m * (raw H f g h m / q)^2) / q = _ / q^3
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  ring

theorem raw_mean_square_bound (H M : ℕ) (hM : 2*H ≤ M) (f g h cut : ℕ → ℝ)
    {F K L : ℝ} (hF : 0 < F) (hK : 0 < K) (hL : 0 < L)
    (hf : ∀ d ∈ Ioc H (2*H), |f d| ≤ F)
    (hg : ∀ n ∈ Icc (M-2*H) (M+4*H), |g n| ≤ K)
    (hh : ∀ n ∈ Icc (M-2*H) (M+4*H), |h n| ≤ L)
    (hw : ∀ n ∈ Ioc M (M+H), |cut n| ≤ 1) :
    ((∑ m ∈ Ioc M (M+H), cut m * (raw H f g h m)^2) / ((6*H+1 : ℕ) : ℝ)^3)^8 ≤
      (F*K^2*L^2)^8 * u3Eighth (small H f) := by
  rw [← mean_square_embedding H M hM f g h cut]
  apply corr_mean_square _ _ _ _ hF hK hL
  · intro d
    unfold small
    split_ifs with hd
    · exact hf _ (mem_Ioc.mpr hd)
    · simpa using hF.le
  · intro u
    have lim := u.val_lt
    exact hg _ (mem_Icc.mpr (by omega))
  · intro u
    have lim := u.val_lt
    exact hh _ (mem_Icc.mpr (by omega))
  · intro u
    unfold centers
    split_ifs with hu
    · exact hw _ (mem_Ioc.mpr (by omega))
    · norm_num

end HalfGapFour.Window
end

/- PeriodicModulatedFourier.  -/
section
open Finset
namespace PrimeHalfGap.FourierEnergy
open PhaseTransfer

private theorem bounded_dft_l1 {q : ℕ} [NeZero q] (g : ZMod q → ℂ) (hg : ∀ r, ‖g r‖≤1) :
    (∑ r : ZMod q, ‖ZMod.dft g r‖) ≤ Real.sqrt (q:ℝ)*(q:ℝ) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (ZMod q)) (fun _ => (1:ℝ)) (fun r => ‖ZMod.dft g r‖)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    DFTTools.dft_parseval] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_iff).2
  refine ⟨Nat.cast_nonneg _,?_⟩
  have hs : (∑ r : ZMod q, ‖g r‖^2) ≤ (q:ℝ) := by
    calc
      _ ≤ ∑ _r : ZMod q, (1:ℝ)^2 := sum_le_sum (fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hg r) _)
      _ = _ := by simp [ZMod.card]
  simpa only [pow_two] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) q)

theorem periodic_modulated_fourier {q : ℕ} [NeZero q] (I : Finset ℕ)
    (f : ℕ → ℂ) (g : ZMod q → ℂ) (hg : ∀ r, ‖g r‖≤1)
    (β : ℝ) {D : ℝ} (hD : ∀ θ : ℝ, ‖∑ n ∈ I,cis (θ*n)*f n‖ ≤ D) :
    ‖∑ n ∈ I,g (n:ZMod q)*cis (β*n)*f n‖ ≤ Real.sqrt (q:ℝ)*D := by
  let χ := ZMod.stdAddChar (N:=q)
  have inv (x : ZMod q) : (q:ℂ)*g x = ∑ k : ZMod q, ZMod.dft g k*χ (k*x) := by
    have h := congrFun (ZMod.dft_dft g) (-x)
    rw [ZMod.dft_apply] at h
    simpa only [neg_neg,Pi.smul_apply,smul_eq_mul,mul_neg,χ,mul_comm (ZMod.dft g _)] using h.symm
  let B (k : ZMod q) := ∑ n ∈ I, cis ((2*Real.pi*k.val/q+β)*n)*f n
  have hb (k : ZMod q) : ‖B k‖ ≤ D := hD _
  have he : (q:ℂ)*(∑ n ∈ I,g (n:ZMod q)*cis (β*n)*f n) =
      ∑ k : ZMod q,ZMod.dft g k*B k := by
    rw [mul_sum]
    simp_rw [B,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    have hρ (k : ZMod q) : cis ((2*Real.pi*k.val/q+β)*n) = cis (β*n)*χ (k*(n:ZMod q)) := by
      simpa only [ZMod.natCast_zmod_val,χ] using Wheel.Rough.cis_rational_detuning q k.val n β
    simp_rw [hρ]
    rw [←mul_assoc,←mul_assoc,inv,sum_mul,sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hd0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply (mul_le_mul_iff_right₀ hq).mp
  calc
    _ = ‖(q:ℂ)*(∑ n ∈ I,g (n:ZMod q)*cis (β*n)*f n)‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = _ := congrArg norm he
    _ ≤ ∑ k : ZMod q, ‖ZMod.dft g k*B k‖ := norm_sum_le _ _
    _ ≤ ∑ k : ZMod q, ‖ZMod.dft g k‖*D := sum_le_sum (fun k _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _))
    _ ≤ Real.sqrt (q:ℝ)*(q:ℝ)*D := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (bounded_dft_l1 g hg) hd0
    _ = _ := by ring

end PrimeHalfGap.FourierEnergy
end

/- BracketIntervalFourier.  -/
section
open Finset
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
namespace PrimeHalfGap.FourierEnergy
variable {P : ℕ} [NeZero P]

noncomputable def intervalMask (P A B : ℕ) [NeZero P] (x : ZMod P) : ℂ :=
  if x.val ∈ Icc A B then 1 else 0

private theorem char_neg (k j : ℕ) :
    ZMod.stdAddChar (-((j:ZMod P)*(k:ZMod P))) = ePhase (((-1/(P:ℝ))*k)*j) := by
  have h : (-((j:ZMod P)*(k:ZMod P))) = ((-((j:ℤ)*k):ℤ):ZMod P) := by push_cast; ring
  rw [h,ZMod.stdAddChar_coe,ePhase]
  push_cast
  congr 1
  ring

private theorem mask_dft (A B : ℕ) (hB : B<P) (k : ZMod P) :
    ZMod.dft (intervalMask P A B) k = ∑ j∈Icc A B, ePhase (((-1/(P:ℝ))*k.val)*j) := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul,intervalMask,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_nbij' ZMod.val (fun j : ℕ => (j:ZMod P))
  · exact fun x hx => (mem_filter.mp hx).2
  · intro j hj
    apply mem_filter.mpr
    simpa only [ZMod.val_natCast_of_lt ((mem_Icc.mp hj).2.trans_lt hB),mem_univ,true_and] using hj
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun j hj => ZMod.val_natCast_of_lt ((mem_Icc.mp hj).2.trans_lt hB)
  · intro x _
    simpa only [ZMod.natCast_zmod_val] using char_neg (P:=P) k.val x.val

theorem interval_fourier_l1 (A B : ℕ) (hB : B<P) :
    (∑ k : ZMod P, ‖ZMod.dft (intervalMask P A B) k‖) ≤ (P:ℝ)*(21+10*Real.log P) := by
  let G (r : ℕ) := distBound (P:ℝ) ((-1/(P:ℝ))*r)
  have hP : 0<(P:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hcard : ((Icc A B).card:ℝ) ≤ P := by
    exact_mod_cast (show (Icc A B).card≤P by rw [Nat.card_Icc];omega)
  have hsum := sum_distBound_le P (-1) (NeZero.pos P) (by simp) (-1/(P:ℝ)) (by simp) P (P:ℝ) hP.le
  have hinc : range P ⊆ insert 0 (Icc 1 P) := by intro i hi; simp at hi ⊢; omega
  have hG0 : G 0 = P := by simp [G,distBound,distInt]
  have hZ : (∑ x : ZMod P, G x.val) = ∑ i∈range P, G i := by
    apply sum_nbij' ZMod.val (fun n : ℕ => (n:ZMod P))
    · exact fun x _ => mem_range.mpr x.val_lt
    · simp
    · exact fun x _ => ZMod.natCast_zmod_val x
    · exact fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn)
    · simp
  calc
    _ ≤ ∑ k : ZMod P, G k.val := sum_le_sum fun k _ => by
      rw [mask_dft A B hB]
      exact norm_sum_ePhase_linear_le _ _ _ _ hcard
    _ = _ := hZ
    _ ≤ ∑ i∈insert 0 (Icc 1 P), G i := sum_le_sum_of_subset_of_nonneg hinc (fun i _ _ => distBound_nonneg hP.le _)
    _ = (P:ℝ) + ∑ i∈Icc 1 P,G i := by rw [sum_insert (by simp),hG0]
    _ ≤ _ := by
      rw [div_self hP.ne'] at hsum
      change (P:ℝ) + ∑ i∈Icc 1 P, distBound _ _ ≤ _
      nlinarith only [hsum]

end PrimeHalfGap.FourierEnergy
end

/- FourPrimeCenterLift.  -/
section
open Finset HalfGapFour.Window
namespace PrimeHalfGap.Dispersion
open FourierEnergy PhaseTransfer

noncomputable def smallC (H:ℕ) (f:ℕ→ℂ) (d:Cyc H) : ℂ :=
  if H<d.val ∧ d.val≤2*H then f d.val else 0

noncomputable def largeC (H M:ℕ) (g:ℕ→ℂ) (q:Cyc H) : ℂ := g (M-2*H+q.val)

noncomputable def halfTwist (θ:ℝ) (g:ℕ→ℂ) (n:ℕ) : ℂ := cis (θ/2*n)*g n

@[simp] theorem norm_halfTwist (θ:ℝ) (g:ℕ→ℂ) (n:ℕ) : ‖halfTwist θ g n‖=‖g n‖ := by
  simp [halfTwist,norm_cis]

private theorem sliceC {q a b:ℕ} [NeZero q] (hb:b<q) (F:ZMod q→ℂ) :
    (∑ x:ZMod q,if a<x.val ∧ x.val≤b then F x else 0)=∑ n∈Ioc a b,F (n:ZMod q) := by
  classical
  rw [←sum_filter];symm
  apply sum_nbij' (fun n:ℕ=>(n:ZMod q)) ZMod.val
  · intro n hn;have h:=(mem_Ioc.mp hn)
    simp [ZMod.val_natCast_of_lt (h.2.trans_lt hb),h.1,h.2]
  · intro x hx;exact mem_Ioc.mpr (mem_filter.mp hx).2
  · intro n hn;exact ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt hb)
  · intro x _;exact ZMod.natCast_zmod_val x
  · intro _ _;rfl

private theorem lift_pair_at (H M:ℕ) (f g h : ℕ→ℂ) (u:Cyc H)
    (hu:2*H<u.val ∧ u.val≤3*H) :
    (∑ d:Cyc H,smallC H f d*largeC H M g (u-d)*largeC H M h (u+d))=
      ∑ d∈Ioc H (2*H),f d*g (M-2*H+u.val-d)*h (M-2*H+u.val+d) := by
  simp only [smallC,ite_mul,zero_mul]
  rw [sliceC (by omega : 2*H<6*H+1)]
  apply sum_congr rfl;intro d hd
  have hr:=mem_Ioc.mp hd
  have hv:=ZMod.val_natCast_of_lt (n:=6*H+1) (a:=d) (by omega)
  have lo : (d:Cyc H).val≤u.val := by omega
  have hi : u.val+(d:Cyc H).val<6*H+1 := by omega
  simp only [largeC,ZMod.val_sub lo,ZMod.val_add_of_lt hi,hv]
  rw [show M-2*H+(u.val-d)=M-2*H+u.val-d by omega,
      show M-2*H+(u.val+d)=M-2*H+u.val+d by omega]

private theorem window_exact (H M:ℕ) (hM:2*H≤M) (f g h:ℕ→ℂ) :
    (∑ u:Cyc H, intervalMask (6*H+1) (2*H+1) (3*H) u *
      ∑ d:Cyc H,smallC H f d*largeC H M g (u-d)*largeC H M h (u+d))=
    ∑ m∈Ioc M (M+H),∑ d∈Ioc H (2*H), f d*g (m-d)*h (m+d) := by
  let A (u:Cyc H) := ∑ d:Cyc H,smallC H f d*largeC H M g (u-d)*largeC H M h (u+d)
  change (∑ u:Cyc H, intervalMask _ _ _ u * A u)=_
  have gate (u:Cyc H) : intervalMask (6*H+1) (2*H+1) (3*H) u*A u=
      if 2*H<u.val ∧ u.val≤3*H then A u else 0 := by
    simp only [intervalMask,mem_Icc,Nat.succ_le_iff,ite_mul,one_mul,zero_mul]
  simp_rw [gate]
  rw [sliceC (by omega : 3*H<6*H+1)]
  apply sum_bij (fun (u:ℕ) _ => M-2*H+u)
  · intro u hu;have := mem_Ioc.mp hu;apply mem_Ioc.mpr;omega
  · intro u _ v _ eq;omega
  · intro m hm;have := mem_Ioc.mp hm
    refine ⟨m-M+2*H,mem_Ioc.mpr ?_,?_⟩ <;> omega
  · intro u hu;have hr:=mem_Ioc.mp hu
    have hv:=ZMod.val_natCast_of_lt (n:=6*H+1) (a:=u) (by omega)
    exact (lift_pair_at H M f g h (u:Cyc H) (by simpa only [hv] using hr)).trans (by rw [hv])

theorem center_mask_bound {P:ℕ} [NeZero P] (a b:ℕ) (hb:b<P) (A:ZMod P→ℂ) {D:ℝ}
    (hh:∀k:ZMod P,‖∑ u:ZMod P,ZMod.stdAddChar (k*u)*A u‖≤D) :
    ‖∑ u:ZMod P,intervalMask P a b u*A u‖≤(21+10*Real.log P)*D := by
  let g:=intervalMask P a b
  let B (k:ZMod P):=∑ u:ZMod P,ZMod.stdAddChar (k*u)*A u
  have inv (x:ZMod P) : (P:ℂ)*g x=∑k:ZMod P,ZMod.dft g k*ZMod.stdAddChar (k*x) := by
    have h:=congrFun (ZMod.dft_dft g) (-x)
    rw [ZMod.dft_apply] at h
    simpa only [neg_neg,Pi.smul_apply,smul_eq_mul,mul_neg,mul_comm (ZMod.dft g _)] using h.symm
  have he : (P:ℂ)*(∑ u:ZMod P,g u*A u) =∑ k:ZMod P,ZMod.dft g k*B k := by
    rw [mul_sum]
    simp_rw [←mul_assoc (P:ℂ),inv,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl;intro k _
    simp [B,mul_sum,mul_assoc]
  have hp:0<(P:ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hD:0≤D := (norm_nonneg _).trans (hh 0)
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = ‖(P:ℂ)*(∑u:ZMod P,g u*A u)‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = _ := congrArg norm he
    _ ≤ ∑k:ZMod P,‖ZMod.dft g k*B k‖ := norm_sum_le _ _
    _ ≤ ∑k:ZMod P,‖ZMod.dft g k‖*D := sum_le_sum fun k _ => by
      rw [norm_mul];exact mul_le_mul_of_nonneg_left (hh k) (norm_nonneg _)
    _ ≤ ((P:ℝ)*(21+10*Real.log P))*D := by
      rw [←sum_mul];exact mul_le_mul_of_nonneg_right (interval_fourier_l1 a b hb) hD
    _ = _ := by ring

theorem center_phase_lift (H M:ℕ) (hM:2*H≤M) (f g h:ℕ→ℂ) (θ:ℝ) {D:ℝ}
    (hh:∀ k:Cyc H,‖∑ u:Cyc H,ZMod.stdAddChar (k*u)*
      ∑ d:Cyc H,smallC H f d*largeC H M (halfTwist θ g) (u-d)*largeC H M (halfTwist θ h) (u+d)‖≤D) :
    ‖∑ m∈Ioc M (M+H),cis (θ*m)* ∑ d∈Ioc H (2*H),f d*g (m-d)*h (m+d)‖
      ≤ (21+10*Real.log (6*H+1:ℕ))*D := by
  have ht : (∑ m∈Ioc M (M+H),cis (θ*m)* ∑ d∈Ioc H (2*H),f d*g (m-d)*h (m+d))=
    ∑ m∈Ioc M (M+H), ∑ d∈Ioc H (2*H),f d*halfTwist θ g (m-d)*halfTwist θ h (m+d) := by
    apply sum_congr rfl;intro m hm;rw [mul_sum]
    apply sum_congr rfl;intro d hd
    have dm : d ≤ m := (mem_Ioc.mp hd).2.trans (hM.trans (mem_Ioc.mp hm).1.le)
    have phase : cis (θ*(m:ℝ))=cis (θ/2*(m-d:ℕ))*cis (θ/2*(m+d:ℕ)) := by
      rw [←cis_add,Nat.cast_sub dm,Nat.cast_add];congr 1;ring
    rw [phase];unfold halfTwist;ring
  rw [ht,←window_exact H M hM]
  exact center_mask_bound (2*H+1) (3*H) (by omega) _ hh

theorem smallC_ofReal (H:ℕ) (f:ℕ→ℝ) :
    smallC H (fun n => (f n : ℂ)) = fun q => ((HalfGapFour.Window.small H f q : ℝ) : ℂ) := by
  funext q;unfold smallC HalfGapFour.Window.small
  split_ifs <;> simp

theorem norm_largeC_halfTwist_weight {X M:ℕ} (hx:16≤X) (hMX:X≤M) (hM:M≤2*X)
    (θ:ℝ) (u:Cyc (width X)) :
    ‖largeC (width X) M (halfTwist θ (fun n=>(weight n:ℂ))) u‖ ≤ 2*Real.log X := by
  have hr:=u.val_lt
  have hH:=Wheel.twice_width_le hx
  have bounds:=weight_bounds (X:=X) (n:=M-2*width X+u.val) (by omega) (by omega)
  simpa only [largeC,norm_halfTwist,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bounds.1] using bounds.2

end PrimeHalfGap.Dispersion
end
