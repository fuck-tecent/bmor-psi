import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Extrema

/-!
A nonnegative trigonometric weight selects arithmetic progressions
of frequencies. Orthogonality gives the usual quadratic bound. For
two distinct progressions, the extra character moments give a
correction to the bound for the real linear test.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate
namespace Law

theorem re_product_unit (a b z : ℂ) (hz : ‖z‖ = 1) :
    (a*z).re * (b*z).re = ((a*b*z^2).re + (conj a*b).re) / 2 := by
  have hu : z.re^2+z.im^2 = 1 := by
    simpa [Complex.normSq_apply,hz,pow_two] using Complex.normSq_eq_norm_sq z
  simp only [Complex.mul_re, Complex.mul_im, sq,Complex.conj_re,Complex.conj_im]
  linear_combination (a.re*b.re+a.im*b.im)/2 * hu

theorem two_sq (p q z : ℂ) (hz : ‖z‖ = 1) :
    ‖p+q*z‖ ^ 2 = (‖p‖^2 + ‖q‖^2) + 2 * (conj p*q*z).re := by
  have hh (a b : ℂ) : ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 + 2*(conj a*b).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [hh, norm_mul,hz,mul_one,mul_assoc]

variable {P : Law} {χ : ℕ → ℂ}

theorem kill (h : P.av χ = 0) (a : ℂ) :
    P.ev (fun k => (a * χ k).re) = 0 := by
  rw [← av_re, av_mul, h,mul_zero,Complex.zero_re]

theorem second (hu : ∀ k, ‖χ k‖ = 1) (h₂ : P.av (fun k => χ k ^ 2) = 0)
    (a b : ℂ) :
    P.ev (fun k => (a*χ k).re * (b*χ k).re) = (conj a * b).re / 2 := by
  calc
    _ = P.ev (fun k => 2⁻¹ * ((a*b*χ k^2).re + (conj a*b).re)) := by
      exact P.ev_congr fun k => (re_product_unit _ _ _ (hu k)).trans (by ring)
    _ = _ := by
      rw [ev_mul,ev_add,kill h₂ (a*b),ev_const]
      ring

theorem third (hu : ∀ k, ‖χ k‖ = 1) (h₁ : P.av χ = 0)
    (a b : ℂ) :
    P.ev (fun k => (a*χ k).re ^ 2 * (b*χ k).re) =
      4⁻¹ * (P.av (fun k => a^2*b*χ k^3)).re := by
  have aux (z : ℂ) (hz : ‖z‖ = 1) :
      (a*z).re ^ 2 * (b*z).re =
        4⁻¹ * ((a^2*b*z^3).re + ((conj b*a^2+2*conj a*a*b)*z).re) := by
    have h : z.re^2+z.im^2 = 1 := by
      simpa [Complex.normSq_apply,hz,pow_two] using Complex.normSq_eq_norm_sq z
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat,
      sq,show z^3=z*z*z by ring]
    linear_combination (((a.re^2-a.im^2)*b.re+2*a.re*a.im*b.im+2*(a.re^2+a.im^2)*b.re)*z.re -
      ((a.im^2-a.re^2)*b.im+2*a.re*a.im*b.re+2*(a.re^2+a.im^2)*b.im)*z.im)/4 * h
  simp_rw [aux _ (hu _)]
  rw [ev_mul,ev_add,kill h₁,add_zero,av_re]

theorem polynomial (P : Law) (f Z : ℕ → ℝ) (S V : ℝ)
    (h : ∀ k, f k ^ 2 = S + 2*Z k) (hz : P.ev Z = 0)
    (hv : P.ev (fun k => Z k ^ 2) = V/2) (ha : S ≤ 2*(P.ev f)^2) :
    0 ≤ 8*(P.ev f)^4*(S-(P.ev f)^2) - 4*(P.ev f)^2*V + 8*P.ev (fun k => Z k^3) := by
  let a := P.ev f
  let b := 2*a^2-S
  let g (k : ℕ) := (f k^2-2*a*f k+b)^2*((f k+2*a)^2+b)
  have h0 : 0 ≤ P.ev g :=
    sum_nonneg fun k _ => mul_nonneg (P.pos k) (mul_nonneg (sq_nonneg _)
      (add_nonneg (sq_nonneg _) (sub_nonneg.mpr ha)))
  have e (k : ℕ) :
      g k = 8*a^4*(S-a^2) - 8*a^2 * Z k^2 + 8*Z k^3 +
        16*a^3*b*(a-f k) + 8*a^2*(5*a^2-3*S)*Z k := by
    dsimp [g,b]
    rw [show Z k = (f k ^ 2 - S)/2 by linarith only [h k]]
    ring
  rw [funext e] at h0
  rw [ev_add,ev_add,ev_add,ev_sub,ev_const,ev_mul,ev_mul,ev_mul,ev_sub,
    ev_const,ev_mul,hz,hv] at h0
  dsimp [a] at h0
  linarith

theorem pair_aux (a S Y η t V : ℝ) (hs : 0 ≤ S) (hy : 0 ≤ Y) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hb : 2*Y ≤ S) (hk : η = 4/5 ∨ η = 1)
    (hm : S ≤ 2 * a^2 → 0 ≤ 8*a^4*(S-a^2) - 4*a^2*Y^2 + 8*V)
    (he : V ≤ Y^3/4) (hef : η = 1 → V = 0) :
    (1-t^2/2)*a^2 ≤ S-η*t*Y := by
  have hη : η ≤ 1 := by rcases hk with h|h <;> linarith
  by_cases heasy : a^2 ≤ 3/4*S
  · have hu : η*t*Y ≤ t*(S/2) := by
      have := mul_le_mul_of_nonneg_right hη (mul_nonneg ht hy)
      nlinarith only [this,mul_le_mul_of_nonneg_left hb ht]
    have e1 := mul_le_mul_of_nonneg_left heasy (show 0 ≤ 1-t^2/2 by nlinarith)
    linarith only [hu,e1,mul_nonneg hs (sq_nonneg (3*t-2)),hs]
  have hpos : 0 < a^2 := by linarith
  specialize hm (by linarith)
  have hr : (η*Y)^2 ≤ 2*a^2*(S-a^2) := by
    apply le_of_mul_le_mul_left _ hpos
    rcases hk with h|h
    · rw [h]
      linarith only [hm,he,mul_le_mul_of_nonneg_right (show 3*Y ≤ 2*a^2 by linarith) (sq_nonneg Y),
        mul_nonneg hpos.le (sq_nonneg Y)]
    · rw [hef h] at hm
      rw [h]
      linarith only [hm]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hr,sq_nonneg (t*a^2-η*Y)]

theorem pair (hu : ∀ k, ‖χ k‖ = 1) (h₁ : P.av χ = 0)
    (h₂ : P.av (fun k => χ k ^ 2) = 0)
    {η : ℝ} (hk : η = 4/5 ∨ η = 1) (h₃ : η = 1 → P.av (fun k => χ k ^ 3) = 0)
    (p q t : ℂ) (ht : ‖t‖ ≤ 1) :
    (1-‖t‖^2/2)*(P.ev (fun k => ‖p+q*χ k‖))^2 ≤
      ‖p‖^2+‖q‖^2 - η*(conj t * (conj p*q)).re := by
  let f (k : ℕ) := ‖p+q*χ k‖
  let S := ‖p‖^2+‖q‖^2
  let X := conj p * q
  let Z (k : ℕ) := (X * χ k).re
  have e (k : ℕ) : f k ^ 2 = S + 2 * Z k := two_sq _ _ _ (hu k)
  have hxx : (conj X*X).re = ‖X‖ ^ 2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hzz : P.ev (fun k => Z k ^ 2) = ‖X‖^2/2 := by
    simpa only [Z,hxx,sq] using second hu h₂ X X
  have hz : P.ev Z = 0 := kill h₁ X
  have h3 : P.ev (fun k => Z k^3) =
      4⁻¹ * (P.av (fun k => X^2 * X * χ k ^ 3)).re := by
    simpa only [Z,pow_succ _ 2] using third hu h₁ X X
  have he : P.ev (fun k => Z k ^ 3) ≤ ‖X‖^3/4 := by
    rw [h3]
    have hu' := (Complex.re_le_norm _).trans (P.norm_av (fun k => X ^ 2 * X * χ k ^ 3))
    simp only [norm_mul,norm_pow,hu,one_pow,mul_one,ev_const] at hu'
    linarith
  have he' : η = 1 → P.ev (fun k => Z k^3) = 0 := by
    intro heq
    rw [h3,av_mul,h₃ heq,mul_zero,Complex.zero_re,mul_zero]
  have hb : 2*‖X‖ ≤ S := by
    dsimp [X,S]
    rw [norm_mul,RCLike.norm_conj]
    linarith [sq_nonneg (‖p‖-‖q‖)]
  have hη : 0 ≤ η := by rcases hk with h|h <;> linarith
  apply (pair_aux (P.ev f) S ‖X‖ η ‖t‖ (P.ev (fun k => Z k^3))
    (by dsimp [S]; positivity) (norm_nonneg _) (norm_nonneg _) ht hb hk
      (P.polynomial f Z S _ e hz hzz) he he').trans
  apply sub_le_sub_left
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hη
  simpa only [norm_mul,RCLike.norm_conj] using Complex.re_le_norm (conj t*X)

theorem orthogonal {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℂ) (φ : ι → ℕ → ℂ)
    (h : ∀ i j, P.av (fun k => φ i k * conj (φ j k)) = if i = j then 1 else 0)
    :
    (P.ev (fun k => ‖∑ i, p i * φ i k‖))^2 ≤ ∑ i, ‖p i‖^2 := by
  refine (P.ev_sq _).trans_eq ?_
  have aux (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [aux]
  rw [← av_re]
  have e (k : ℕ) : (∑ i, p i*φ i k) * conj (∑ i, p i*φ i k) =
      ∑ i, ∑ j, p i*conj (p j)*(φ i k*conj (φ j k)) := by
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul]; ring
  simp_rw [e,av_sum,av_mul _ (_ * conj (p _)),h]
  simp [Complex.re_sum]

end Law
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

structure Sample (D : ℤ) (s t : Finset ℤ) (v : ℤ → ℂ) (c : ℝ) where
  P : Law
  u : ℕ → ℂ
  h : ℕ → ℂ
  unit : ∀ k, ‖u k‖ = 1
  cap : ∀ k, ‖h k‖ ≤ c
  off : ∀ m ∈ t, ¬ D ∣ m → P.av (fun k => u k ^ m) = 0
  moment : ∀ b ∈ s, P.av (fun k => h k * u k ^ (-b)) = v b

namespace Window
variable (W : Window)

def smooth (v : ℤ → ℂ) (D : ℤ) (z : ℂ) (b : ℤ) :=
  ∑ n ∈ W.span, (W.corr n : ℂ) * z ^ n * v (b+D*n)

def kernel (D : ℤ) (z : ℂ) (L k : ℕ) : ℝ :=
  ‖W.filterSum (z * point L k ^ (-D))‖ ^ 2 / W.energy / L

theorem expand {L : ℕ} (hL : 0 < L) (D : ℤ) {z : ℂ} (hz : ‖z‖ = 1) (f : ℕ → ℂ) :
    ∑ k ∈ range L, (W.kernel D z L k : ℂ) * f k =
    ∑ n ∈ W.span, (W.corr n:ℂ) * z^n *
      avg L (fun k => f k * point L k ^ (-(D*n))) := by
  have e (k : ℕ) :
      (W.kernel D z L k : ℂ) * f k =
      (∑ n ∈ W.span, (W.corr n:ℂ) * z^n * (f k * point L k ^ (-(D*n)))) / (L:ℂ) := by
    have h : ‖z * point L k ^ (-D)‖ = 1 := by
      rw [norm_mul,hz,norm_zpow,norm_point hL,one_zpow,mul_one]
    rw [kernel,Complex.ofReal_div,← W.positiveKernel h,div_mul_eq_mul_div,sum_mul]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [mul_zpow,← zpow_mul,neg_mul]
    ring
  simp_rw [e]
  simp only [avg, ← Finset.sum_div, ← mul_div_assoc,mul_sum]
  rw [sum_comm]

theorem kernel_total {L : ℕ} (hL : 0 < L) {D : ℤ} (hD : 0 < D)
    {z : ℂ} (hz : ‖z‖ = 1) (h : ∀ n ∈ W.span, (-(D*n)).natAbs < L) :
    ∑ k ∈ range L, W.kernel D z L k = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have e := W.expand hL D hz (fun _ => 1)
  simp only [one_mul,mul_one,point] at e
  rw [e, sum_eq_single_of_mem 0 W.zero_span]
  · rw [avg_char (root_prim hL) hL (h 0 W.zero_span)]
    simp [W.corr_zero]
  · intro n hn hne
    rw [avg_char (root_prim hL) hL (h n hn)]
    simp [hD.ne',hne]

end Window

theorem spectral.sample {v : ℤ → ℂ} {c : ℝ} (hv : spectral v c) (W : Window)
    {D : ℤ} (hD : 0 < D) {z : ℂ} (hz : ‖z‖ = 1) (s t : Finset ℤ) :
    Nonempty (Sample D s t (W.smooth v D z) c) := by
  let A := (s ×ˢ W.span).image (fun x => x.1 + D*x.2)
  have hm : ∀ᶠ L : ℕ in atTop, ∀ m ∈ insert 0 t, ∀ n ∈ W.span, (m-D*n).natAbs < L :=
    (Finset.eventually_all _).mpr fun _ _ => (Finset.eventually_all _).mpr
      fun _ _ => eventually_gt_atTop _
  obtain ⟨L,hL,hlarge,he⟩ :=
    ((eventually_gt_atTop 0).and (hm.and (hv A))).exists
  obtain ⟨h,hc,ha⟩ := he _ (root_prim hL)
  have h0 (n : ℤ) (hn : n ∈ W.span) : (-(D*n)).natAbs < L := by
    simpa only [zero_sub] using hlarge 0 (mem_insert_self _ _) n hn
  let P : Law := ⟨L,W.kernel D z L,fun _ =>
    div_nonneg (div_nonneg (sq_nonneg _) W.energy_pos.le) (Nat.cast_nonneg _),
      W.kernel_total hL hD hz h0⟩
  refine ⟨⟨P,point L,h,norm_point hL,hc,?_,?_⟩⟩
  · intro m hm hnd
    change ∑ k ∈ range L, (W.kernel D z L k : ℂ) * point L k ^ m = 0
    rw [W.expand hL D hz]
    refine sum_eq_zero fun n hn => ?_
    have e (k : ℕ) : point L k ^ m * point L k ^ (-(D*n)) =
        (root L ^ k) ^ (m-D*n) :=
      by rw [← zpow_add₀ (unit_ne (norm_point hL k))]; rfl
    simp_rw [e]
    rw [avg_char (root_prim hL) hL (hlarge m (mem_insert_of_mem hm) n hn)]
    rw [ite_eq_right (fun h => hnd ⟨n, sub_eq_zero.mp h⟩),mul_zero]
  · intro b hb
    change ∑ k ∈ range L, (W.kernel D z L k : ℂ) * (h k * point L k ^ (-b)) = _
    rw [W.expand hL D hz,Window.smooth]
    refine sum_congr rfl fun n hn => ?_
    have hbn : b + D*n ∈ A := mem_image.mpr ⟨(b,n),mem_product.mpr ⟨hb,hn⟩,rfl⟩
    rw [← ha _ hbn]
    congr 1
    refine avg_congr fun k => ?_
    rw [mul_assoc,← zpow_add₀ (unit_ne (norm_point hL k)),← neg_add]
    rfl

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

def quad (η : ℝ) (p q r t : ℂ) : ℝ :=
  (‖p‖^2 + ‖q‖^2 + ‖r‖^2 - η * (conj t * (conj p * q)).re) / (1 - ‖t‖^2/2)

def test (η : ℝ) (C : ℝ) (x y z : ℂ) : Prop :=
  ∀ p q r t : ℂ, (η = 0 → t = 0) → ‖t‖ ≤ 1 → ∀ R : ℝ, 0 < R →
    2*R*(x*conj p + y*conj q + z*conj r).re ≤ C*(quad η p q r t + R^2)

def weak (C : ℝ) (x y z : ℂ) : Prop := ‖x‖^2 + ‖y‖^2 + ‖z‖^2 ≤ C^2

theorem weak.tested {C : ℝ} (hC : 0 ≤ C) {x y z : ℂ} (h : weak C x y z) :
    test 0 C x y z := by
  intro p q r t ht _ R hR
  rw [ht rfl,quad]
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero, not_false_eq_true,zero_pow,
    zero_div,zero_mul,sub_zero,div_one]
  have b (x p : ℂ) : (x * conj p).re ≤ ‖x‖ * ‖p‖ := by
    simpa only [norm_mul,RCLike.norm_conj] using Complex.re_le_norm (x*conj p)
  have h1 : (x*conj p+y*conj q+z*conj r).re ≤ ‖x‖*‖p‖+‖y‖*‖q‖+‖z‖*‖r‖ := by
    simp only [Complex.add_re]
    exact add_le_add (add_le_add (b _ _) (b _ _)) (b _ _)
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*R)).trans
  have hs : (‖x‖*‖p‖+‖y‖*‖q‖+‖z‖*‖r‖)^2 ≤ C^2*(‖p‖^2+‖q‖^2+‖r‖^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
    linarith only [sq_nonneg (‖x‖*‖q‖-‖y‖*‖p‖),sq_nonneg (‖x‖*‖r‖-‖z‖*‖p‖),
      sq_nonneg (‖y‖*‖r‖-‖z‖*‖q‖)]
  have hh := Real.le_sqrt_of_sq_le hs
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC] at hh
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*R)).trans
  have h0 : 0 ≤ ‖p‖^2+‖q‖^2+‖r‖^2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left (sq_nonneg (Real.sqrt (‖p‖^2+‖q‖^2+‖r‖^2) - R)) hC
  rw [sub_sq,Real.sq_sqrt h0] at h2
  linarith

theorem weak.down {C : ℝ} {x y z a b c : ℂ} (h : weak C x y z)
    (ha : ‖a‖ ≤ ‖x‖) (hb : ‖b‖ ≤ ‖y‖) (hc : ‖c‖ ≤ ‖z‖) : weak C a b c :=
  le_trans (add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha _)
    (pow_le_pow_left₀ (norm_nonneg _) hb _)) (pow_le_pow_left₀ (norm_nonneg _) hc _)) h

def polar (z : ℂ) : ℂ := if z = 0 then 1 else z / ‖z‖

theorem norm_polar (z : ℂ) : ‖polar z‖ = 1 := by
  by_cases hz : z = 0
  · simp [polar,hz]
  simp [polar,hz]

theorem polar_mul (z : ℂ) : z * conj (polar z) = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [polar,ite_eq_right hz,map_div₀,Complex.conj_ofReal,← mul_div_assoc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  field_simp

namespace Sample
variable {D : ℤ} {s t : Finset ℤ} {v : ℤ → ℂ} {C : ℝ} (S : Sample D s t v C)

theorem moment_factor {b : ℤ} (hb : b ∈ s) (p : ℂ) :
    S.P.av (fun k => S.h k * conj (p*S.u k ^ b)) = v b * conj p := by
  have he (k : ℕ) : S.h k * conj (p*S.u k ^ b) =
      conj p * (S.h k * S.u k ^ (-b)) := by
    rw [map_mul,map_zpow₀,unit_conj (S.unit k),inv_zpow,zpow_neg]
    ring
  simp_rw [he]
  rw [Law.av_mul, S.moment b hb, mul_comm]

include S in
theorem value {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ℤ)
    (hb : ∀ i, b i ∈ s) (hsep : ∀ i j, i ≠ j → b i - b j ∈ t ∧ ¬ D ∣ b i - b j)
    (hC : 0 ≤ C) :
    ∑ i, ‖v (b i)‖^2 ≤ C^2 := by
  let φ (i : ι) (k : ℕ) := S.u k ^ b i
  have hu (i j : ι) : S.P.av (fun k => φ i k * conj (φ j k)) = if i=j then 1 else 0 := by
    have e (k : ℕ) : φ i k * conj (φ j k) = S.u k ^ (b i-b j) := by
      dsimp [φ]
      rw [map_zpow₀,unit_conj (S.unit k),inv_zpow,zpow_sub₀ (unit_ne (S.unit k))]
      rfl
    simp_rw [e]
    split
    · rename_i h
      simp [h,Law.av_const]
    · rename_i h
      exact S.off _ (hsep i j h).1 (hsep i j h).2
  let p (i : ι) := v (b i)
  let g (k : ℕ) := ∑ i, p i * φ i k
  have hq := Law.orthogonal p φ hu
  have hd := S.P.dot_bound S.cap g
  have he : S.P.av (fun k => S.h k * conj (g k)) = ∑ i, p i * conj (p i) := by
    simp only [g,map_sum,mul_sum]
    rw [Law.av_sum]
    exact sum_congr rfl fun i _ => S.moment_factor (hb i) _
  rw [he,Complex.re_sum] at hd
  simp_rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hd
  change (S.P.ev (fun k => ‖g k‖))^2 ≤ ∑ i, ‖p i‖^2 at hq
  change ∑ i, ‖p i‖^2 ≤ C^2
  let a := S.P.ev (fun k => ‖g k‖)
  have e : a ≤ C := by
    by_contra! hn
    exact (hq.trans hd).not_gt (by nlinarith [mul_pos (sub_pos.mpr hn) (hC.trans_lt hn)])
  exact hd.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left e hC)

include S in
theorem mixed_raw {b : ℤ} (h0 : 0 ∈ s) (hb : b ∈ s) (hu : b ∈ t)
    (hv : b*2 ∈ t) (hw : b*3 ∈ t)
    (hu' : ¬ D ∣ b) (hv' : ¬ D ∣ b*2) {η : ℝ} (hk : η = 4/5 ∨ η = 1) (hw' : η = 1 → ¬ D ∣ b*3)
    (p q t' : ℂ) (ht : ‖t'‖ ≤ 1) :
    ∃ a : ℝ, (v 0 * conj p+v b*conj q).re ≤ C*a ∧
      (1-‖t'‖^2/2)*a^2 ≤ ‖p‖^2+‖q‖^2 - η*(conj t' * (conj p*q)).re := by
  let χ (k : ℕ) := S.u k ^ b
  have e (n : ℕ) (k : ℕ) : χ k ^ n = S.u k ^ (b*(n:ℤ)) := by
    rw [zpow_mul,zpow_natCast]
  have h1 : S.P.av χ = 0 := S.off b hu hu'
  have h2 : S.P.av (fun k => χ k ^ 2) = 0 := by
    simp only [e,Nat.cast_ofNat]
    exact S.off _ hv hv'
  have h3 : η = 1 → S.P.av (fun k => χ k ^ 3) = 0 := by
    intro heq
    simp only [e,Nat.cast_ofNat]
    exact S.off _ hw (hw' heq)
  have hc (k : ℕ) : ‖χ k‖ = 1 := by simp [χ,norm_zpow,S.unit k]
  refine ⟨_,?_,Law.pair hc h1 h2 hk h3 p q t' ht⟩
  have hd := S.P.dot_bound S.cap (fun k => p+q*χ k)
  have h0' := S.moment_factor h0 p
  simp only [zpow_zero,mul_one] at h0'
  simp only [χ,map_add,mul_add] at hd
  rw [Law.av_add,h0',S.moment_factor hb] at hd
  exact hd

theorem radial (x p : ℂ) :
    (x * conj ((‖p‖:ℂ)*polar x)).re = ‖x‖ * ‖p‖ := by
  rw [map_mul,Complex.conj_ofReal,mul_comm (‖p‖:ℂ),← mul_assoc,polar_mul]
  simp

theorem radial_rhs (x t : ℂ) : (conj ((‖t‖:ℂ)*polar x)*x).re = ‖t‖ * ‖x‖ := by
  rw [mul_comm,radial,mul_comm]

include S in
theorem mixed {b : ℤ} (h0 : 0 ∈ s) (hb : b ∈ s) (hu : b ∈ t)
    (hv : b*2 ∈ t) (hw : b*3 ∈ t)
    (hu' : ¬ D ∣ b) (hv' : ¬ D ∣ b*2) {η : ℝ} (hk : η = 4/5 ∨ η = 1) (hw' : η = 1 → ¬ D ∣ b*3)
    (hC : 0 ≤ C) {x y : ℂ} (hx : ‖x‖ ≤ ‖v 0‖) (hy : ‖y‖ ≤ ‖v b‖) :
    test η C x y 0 := by
  intro p q r t' _ ht' R hR
  let p' := (‖p‖:ℂ) * polar (v 0)
  let q' := (‖q‖:ℂ) * polar (v b)
  let t₀ := (‖t'‖:ℂ) * polar (conj p' * q')

  have hp : ‖p'‖ = ‖p‖ := by simp [p',norm_polar]
  have hq : ‖q'‖ = ‖q‖ := by simp [q',norm_polar]
  have ht : ‖t₀‖ = ‖t'‖ := by simp [t₀,norm_polar]
  obtain ⟨a,ha,ha2⟩ := S.mixed_raw h0 hb hu hv hw hu' hv' hk hw' p' q' t₀ (ht.trans_le ht')
  rw [Complex.add_re,radial,radial] at ha
  rw [ht,hp,hq,radial_rhs,norm_mul,RCLike.norm_conj,hp,hq] at ha2
  have h1 : (x * conj p + y * conj q + 0 * conj r).re ≤ C * a := by
    rw [zero_mul,add_zero,Complex.add_re]
    apply le_trans _ ha
    refine add_le_add ((Complex.re_le_norm _).trans ?_) ((Complex.re_le_norm _).trans ?_)
    · rw [norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · rw [norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have h2 : a^2 ≤ quad η p q r t' := by
    have he : 0 < 1 - ‖t'‖^2/2 := by nlinarith [norm_nonneg t']
    rw [quad,le_div_iff₀ he,mul_comm]
    apply ha2.trans
    apply sub_le_sub (le_add_of_nonneg_right (sq_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ (by rcases hk with h|h <;> linarith)
    simpa only [norm_mul,RCLike.norm_conj] using Complex.re_le_norm (conj t'*(conj p*q))
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*R)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (R-a)]) hC

end Sample
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def slice (v : ℤ → ℂ) (D b : ℤ) (a u : ℂ) (n : ℤ) :=
  a * (u ^ n * v (b+D*n))

def Window.view (W : Window) (v : ℤ → ℂ) (z : ℂ) :=
  ∑ i ∈ W.span, (W.corr i:ℂ) * z ^ i * v i

def Fits (η : ℝ) (C : ℝ) (x y z : ℤ → ℂ) : Prop :=
  ∀ W : Window, ∀ w : ℂ, ‖w‖ = 1 →
    test η C (W.view x w) (W.view y w) (W.view z w)

theorem Window.view_zero (W : Window) (z : ℂ) :
    W.view (fun _ => 0) z = 0 := by simp [view]

theorem Window.view_slice (W : Window) (v : ℤ → ℂ) (D b : ℤ) (a u z : ℂ) :
    W.view (slice v D b a u) z = a * W.smooth v D (z*u) b := by
  rw [view,smooth,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [slice,mul_zpow]
  ring

theorem Window.view_slice_le (W : Window) (v : ℤ → ℂ) (D b : ℤ) {a : ℂ}
    (ha : ‖a‖ ≤ 1) (u z : ℂ) :
    ‖W.view (slice v D b a u) z‖ ≤ ‖W.smooth v D (z*u) b‖ := by
  rw [view_slice,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ha

namespace spectral
variable {v : ℤ → ℂ} {C : ℝ} {D : ℤ}

theorem energy (hv : spectral v C) (hD : 0 < D)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ℤ)
    (hb : ∀ i j, i ≠ j → ¬ D ∣ b i - b j)
    (hC : 0 ≤ C) (W : Window) {w : ℂ} (hw : ‖w‖ = 1) :
    ∑ i, ‖W.smooth v D w (b i)‖^2 ≤ C^2 := by
  let s := univ.image b
  let t := (s ×ˢ s).image (fun p => p.1 - p.2)
  obtain ⟨S⟩ := hv.sample W hD hw s t
  have hi (i : ι) : b i ∈ s := mem_image_of_mem _ (mem_univ _)
  exact S.value b hi (fun i j h =>
    ⟨mem_image.mpr ⟨(b i,b j),mem_product.mpr ⟨hi i,hi j⟩,rfl⟩,hb i j h⟩) hC

theorem triple (hv : spectral v C) (hC : 0 ≤ C) (hD : 0 < D) {b c : ℤ}
    (hb : ¬ D ∣ b) (hc : ¬ D ∣ c) (hbc : ¬ D ∣ b-c)
    {u a f g : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    Fits 0 C (slice v D 0 a u) (slice v D b f u) (slice v D c g u) := by
  intro W z hz
  let B : Fin 3 → ℤ := ![0,b,c]
  have hb' : ¬ D ∣ c-b := fun h => hbc (by simpa using dvd_neg.mpr h)
  have hsep : ∀ i j, i ≠ j → ¬ D ∣ B i - B j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B,hb,hc,hbc,hb']
  have h := hv.energy hD B hsep hC W (show ‖z*u‖ = 1 by rw [norm_mul,hz,hu,one_mul])
  simp [B, Fin.sum_univ_succ, ← add_assoc] at h
  refine weak.tested hC ?_
  exact weak.down h (W.view_slice_le _ D 0 ha u z)
    (W.view_slice_le _ D b hf u z) (W.view_slice_le _ D c hg u z)

theorem double (hv : spectral v C) (hC : 0 ≤ C) (hD : 0 < D) {b : ℤ}
    (hb : ¬ D ∣ b) {u a f : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1) :
    Fits 0 C (slice v D 0 a u) (slice v D b f u) (fun _ => 0) := by
  intro W z hz
  let B : Fin 2 → ℤ := ![0,b]
  have hsep : ∀ i j, i ≠ j → ¬ D ∣ B i - B j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B,hb]
  have h := hv.energy hD B hsep hC W (show ‖z*u‖ = 1 by rw [norm_mul,hz,hu,one_mul])
  simp [B,Fin.sum_univ_succ] at h
  rw [Window.view_zero]
  refine weak.tested hC ?_
  exact weak.down (x := W.smooth v D (z*u) 0) (y := W.smooth v D (z*u) b) (z := 0) (by simpa [weak] using h) (W.view_slice_le _ D 0 ha u z)
    (W.view_slice_le _ D b hf u z) le_rfl

theorem fine (hv : spectral v C) (hC : 0 ≤ C) (hD : 0 < D) {b : ℤ}
    (hb : ¬ D ∣ b) (h₂ : ¬ D ∣ b*2) {η : ℝ} (hk : η = 4/5 ∨ η = 1) (h₃ : η = 1 → ¬ D ∣ b*3)
    {u a f : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1) :
    Fits η C (slice v D 0 a u) (slice v D b f u) (fun _ => 0) := by
  intro W z hz
  obtain ⟨S⟩ := hv.sample W hD (show ‖z*u‖ = 1 by rw [norm_mul,hz,hu,one_mul])
    {0,b} {b,b*2,b*3}
  rw [Window.view_zero]
  exact S.mixed (by simp) (by simp) (by simp) (by simp) (by simp)
    hb h₂ hk h₃ hC (W.view_slice_le _ D 0 ha u z) (W.view_slice_le _ D b hf u z)

end spectral
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

theorem cap_pos : 0 < c₀ := by norm_num [c₀]

def singleWindow : Window where
  base := {0}
  u := fun _ => 1
  pos := by simp
  span := {0}
  diff := by simp

theorem single_smooth (v : ℤ → ℂ) (D i : ℤ) :
    singleWindow.smooth v D 1 i = v i := by
  simp [Window.smooth,show singleWindow.span = {0} from rfl,Window.corr_zero]

theorem spectral.bessel {v : ℤ → ℂ} (hv : spectral v c₀)
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℤ} (hb : Function.Injective b) :
    ∑ i, ‖v (b i)‖^2 ≤ c₀^2 := by
  let m := univ.sup (fun x : ι × ι => (b x.1-b x.2).natAbs)
  have hs (i j : ι) (h : i ≠ j) : ¬ ((m+1:ℕ):ℤ) ∣ b i-b j := by
    intro hd
    have ht : (b i-b j).natAbs ≤ m :=
      Finset.le_sup (f := fun x : ι × ι => (b x.1-b x.2).natAbs) (mem_univ (i,j))
    exact h (hb (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [Int.natAbs_natCast]; omega))))
  simpa only [single_smooth] using hv.energy (by positivity) b hs cap_pos.le singleWindow norm_one

theorem spectral.three {v : ℤ → ℂ} (hv : spectral v c₀) {a b c : ℤ}
    (hab : a < b) (hbc : b < c) :
    ‖v a‖^2+‖v b‖^2+‖v c‖^2 ≤ c₀^2 := by
  have hi : Function.Injective (![a,b,c] : Fin 3 → ℤ) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp at he ⊢ <;> omega
  simpa [Fin.sum_univ_succ,← add_assoc] using hv.bessel hi

theorem spectral.four {v : ℤ → ℂ} (hv : spectral v c₀) {a b c d : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ‖v a‖^2+‖v b‖^2+‖v c‖^2+‖v d‖^2 ≤ c₀^2 := by
  have hi : Function.Injective (![a,b,c,d] : Fin 4 → ℤ) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp at he ⊢ <;> omega
  simpa [Fin.sum_univ_succ,← add_assoc] using hv.bessel hi

theorem spectral.unit_div {v : ℤ → ℂ} (hv : spectral v c₀) {x : ℂ} (hx : ‖x‖ = 1) :
    spectral (fun i => v i / x) c₀ :=
  spectral.div (by simpa only [hx,mul_one] using hv : spectral v (c₀*‖x‖)) (unit_ne hx)

theorem wins_term {a : ℕ → ℂ} {n : ℕ} {r : ℝ} (hr : 0 < r) (hw : Wins a r n) (i : ℤ) :
    ‖term a r i‖ ≤ ‖term a r n‖ := by
  rw [norm_term_nat a hr]
  by_cases h : 0 ≤ i
  · rw [← Int.toNat_of_nonneg h,norm_term_nat a hr]
    exact hw _
  · simp [term,extend,h,weight]
    positivity

def normSeq (a : ℕ → ℂ) (r : ℝ) (n l : ℕ) (i : ℤ) :=
  term a r (n+i) / term a r l

namespace Profile
variable (P : Profile)

theorem term_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (hw : Wins P.a r n) : term P.a r n ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_term_nat _ hr]; exact P.positive hr hw)

theorem norm_seq {n l : ℕ} {r : ℝ} (hr : 0 < r) (hw : Wins P.a r l) (i : ℤ) :
    ‖normSeq P.a r n l i‖ ≤ 1 := by
  rw [normSeq,norm_div,div_le_one (norm_pos_iff.mpr (P.term_pos hr hw))]
  exact wins_term hr hw _

theorem norm_seq_at {n l m : ℕ} {r : ℝ} (hr : 0 < r) (hl : Wins P.a r l)
    (hm : Wins P.a r m) {i : ℤ} (h : (n:ℤ)+i=m) :
    ‖normSeq P.a r n l i‖ = 1 := by
  rw [normSeq,h,norm_div,norm_term_nat _ hr,norm_term_nat _ hr,
    hm.eq_top.symm.trans hl.eq_top,div_self (P.positive hr hl).ne']

theorem spectral_seq {n l : ℕ} {r : ℝ} (hr : P.threshold ≤ r) (hw : Wins P.a r l) :
    spectral (normSeq P.a r n l) c₀ := by
  have hp := P.tpos.trans_le hr
  have h := (P.term_spectral hr hw).translate n
  rw [← norm_term_nat _ hp] at h
  exact spectral.div h (P.term_pos hp hw)

end Profile
end MaxTerm513
end
