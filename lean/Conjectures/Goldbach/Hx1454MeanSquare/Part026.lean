import Conjectures.Goldbach.Hx1454MeanSquare.Part002
import Conjectures.Goldbach.Hx1454MeanSquare.Part022
import Conjectures.Goldbach.Hx1454MeanSquare.Part024
import Conjectures.Goldbach.Hx1454MeanSquare.Part025

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.ScreenLong -/
section
namespace HXMS19.Boxes.SliceScreen

open Finset

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ} {T D : ℝ}

theorem long_estimates (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (b : ℕ → ℂ) (hb' : ∀ y : ℕ, 1 ≤ y → y ≤ 4*X → ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ))) :
    let Z := longEnd X (length s) (2^c.2*width s l)
    let E := longLabels X (ys (2^k) (width s i) c) Z
    (∀ m ∈ E, 0 < longKey m ∧ (longKey m:ℝ) ≤ (Z:ℝ)) ∧
    (∀ n ∈ E.image longKey, ((E.filter fun m => longKey m = n).card:ℝ) ≤ D) ∧
    (∀ m ∈ E, ‖longCoeff s i l b m‖ ≤ T^2*D^80) := by
  intro Z E
  have hkey (m : LongLabel) (hm : m ∈ E) : 0 < longKey m ∧ longKey m ≤ Z := by
    obtain ⟨hp,hz⟩ := mem_filter.mp hm
    obtain ⟨hy,hn⟩ := mem_product.mp hp
    exact ⟨Nat.mul_pos (ys_bounds hb hy).1 (mem_Icc.mp hn).1,hz⟩
  refine ⟨fun m hm => ⟨(hkey m hm).1,Nat.cast_le.mpr (hkey m hm).2⟩,?_,?_⟩
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hz⟩ := hkey m hm
    exact (Nat.cast_le.mpr (screen_long_fibre E _ hp)).trans
      (hD _ (mem_Icc.mpr ⟨hp,hz.trans (long_limits hb).2.1⟩))
  · intro m hm
    obtain ⟨hy,hn⟩ := mem_product.mp (mem_filter.mp hm).1
    obtain ⟨hy1,hy2,_⟩ := ys_bounds hb hy
    have hbt := (hb' _ hy1 hy2).trans hT
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    have h1 : 1 ≤ (m.2:ℝ) := by exact_mod_cast hn1
    have h2 : (m.2:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hn2
    have hlog : 1 + Real.log m.2 ≤ T :=
      (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le h1) h2)).trans hT
    have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (hD _ hn) 80
    have hr := screen_side_bound s ({i,l} : Finset (Part j))ᶜ hb.five.narrow.flat.product.order hn1
    rw [longCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ T * (D^80 * T) := mul_le_mul hbt (hr.trans (mul_le_mul hd hlog
        (add_nonneg zero_le_one (Real.log_nonneg h1)) (by positivity)))
        (abs_nonneg _) ((norm_nonneg _).trans hbt)
      _ = T^2*D^80 := by ring

end HXMS19.Boxes.SliceScreen
end

/- Goldbach19.ScreenWeights -/
section
namespace HXMS19.Boxes

open ArithmeticFunction

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {k : ℕ} {c : Bool × ℕ}

theorem screen_weights (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c) :
    ∃ a b : Bool → ℕ → ℂ,
      (∀ x y : ℕ, 0 < x → 0 < y → (atom (4*X) j i (x*y) : ℂ) =
        a false x * b false y + a true x * b true y) ∧
      (∀ (e : Bool) (x z : ℕ), 1 ≤ x → x ≤ 4*X → 1 ≤ z → z ≤ 4*X →
        ‖a e x * (atom (4*X) j l z : ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      ∀ (e : Bool) (y : ℕ), 1 ≤ y → y ≤ 4*X → ‖b e y‖ ≤ 1 + Real.log (4*(X:ℝ)) := by
  have h4 : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have h1 : 1 ≤ 1 + Real.log (4*(X:ℝ)) := le_add_of_nonneg_right (Real.log_nonneg h4)
  have hone : ‖(1:ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ)) := by rwa [norm_one]
  have hlog (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 4*X) :
      ‖(Real.log n : ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ)) := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hu' : (n:ℝ) ≤ 4*X := by exact_mod_cast hu
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn')]
    exact (Real.log_le_log (zero_lt_one.trans_le hn') hu').trans (le_add_of_nonneg_left zero_le_one)
  have hzeta (u : Fin (j-1)) (n : ℕ) (hn : 0 < n) :
      (atom (4*X) j (.inr (.inl u)) n : ℂ) = 1 := by
    rw [atom, natCoe_apply, zeta_apply_ne hn.ne', Nat.cast_one, Complex.ofReal_one]
  obtain ⟨p,rfl⟩ := hb.five.flat i hb.left
  obtain ⟨q,rfl⟩ := hb.five.flat l hb.right
  rcases p with p | ⟨⟩
  · refine ⟨fun _ _ => 1, fun e _ => if e then 0 else 1, ?_, ?_, ?_⟩
    · intro x y hx' hy
      rw [hzeta p _ (Nat.mul_pos hx' hy)]
      simp
    · intro _ _ z _ _ hz hu
      rw [one_mul]
      rcases q with q | ⟨⟩
      · rw [hzeta q z hz]
        exact hone
      rw [atom, log_apply]
      exact hlog z hz hu
    · intro e _ _ _
      cases e
      · exact hone
      change ‖(0:ℂ)‖ ≤ _
      rw [norm_zero]
      exact zero_le_one.trans h1
  rcases q with q | ⟨⟩
  · refine ⟨fun e x => if e then 1 else (Real.log x : ℂ),
      fun e y => if e then (Real.log y : ℂ) else 1, ?_, ?_, ?_⟩
    · intro x y hx' hy
      rw [atom, log_apply, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Complex.ofReal_add]
      simp
    · intro e x z hx' hu hz _
      rw [hzeta q z hz, mul_one]
      cases e
      · exact hlog x hx' hu
      exact hone
    · intro e y hy hu
      cases e
      · exact hone
      exact hlog y hy hu
  exact (hb.distinct rfl).elim

end HXMS19.Boxes
end

/- Goldbach19.ScreenSelect -/
section
namespace HXMS19.Boxes.SliceScreen

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ} {T D : ℝ}

set_option maxRecDepth 4096 in

theorem select_test (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (f : (ℕ → ℂ) → (ℕ → ℂ) → ℂ)
    (he : ∀ a b : Bool → ℕ → ℂ,
      (∀ x y : ℕ, 0 < x → 0 < y → (atom (4*X) j i (x*y):ℂ) =
        a false x * b false y + a true x * b true y) →
      slicePairing ψ X t J s i (2^k) c = f (a false) (b false) + f (a true) (b true)) :
    ∃ a b : ℕ → ℂ,
      (∀ x z : ℕ, 1 ≤ x → x ≤ 4*X → 1 ≤ z → z ≤ 4*X →
        ‖a x * (atom (4*X) j l z : ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      (∀ y : ℕ, 1 ≤ y → y ≤ 4*X → ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      (J.card:ℝ)*V ≤ 4*(depth (4*X):ℝ)*loss (4*X)*‖f a b‖ := by
  obtain ⟨a,b,hab,ha,hb'⟩ := screen_weights hx hb
  let g (e : Bool) := f (a e) (b e)
  obtain ⟨e,h⟩ : ∃ e, ‖g false‖ + ‖g true‖ ≤ 2*‖g e‖ := by
    rcases le_total ‖g false‖ ‖g true‖ with h | h
    · exact ⟨true, by rw [two_mul]; exact add_le_add h le_rfl⟩
    · exact ⟨false, by rw [two_mul]; exact add_le_add le_rfl h⟩
  refine ⟨a e,b e,ha e,hb' e,hb.large.trans ?_⟩
  rw [he a b hab]
  have hl := loss_pos (4*X)
  calc
    _ ≤ 2*(depth (4*X):ℝ)*loss (4*X)*(2*‖g e‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le (g false) (g true)).trans h) (by positivity)
    _ = 4*(depth (4*X):ℝ)*loss (4*X)*‖g e‖ := by ring

end HXMS19.Boxes.SliceScreen
end

/- Goldbach19.ScreenSlice -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision SliceScreen

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

set_option maxRecDepth 4096 in

theorem screen_slice {T D : ℝ} (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D) :
    Nonempty (ScreenData X t J V (2^c.2*width s l) (length s) T D) := by
  obtain ⟨a,b,ha,hb',he⟩ := select_test hx hb (test ψ X t J s i l (2^k) c)
    (slice_pairing_eq hψ hx hb)
  obtain ⟨hs,hp,hf,ha',hq⟩ := short_estimates hb hT hD a ha
  obtain ⟨hl,hg,hb''⟩ := long_estimates hb hT hD b hb'
  obtain ⟨hz,_,h3,h4⟩ := long_limits hb
  have hw : 0 < 2^c.2*width s l := Nat.mul_pos (by positivity) (width_pos _ _)
  have hd : 0 ≤ D := (Nat.cast_nonneg _).trans (hD 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩))
  refine ⟨{
    S := shortLabels J (xs (2^k) (width s i) c) (width s l)
    E := longLabels X (ys (2^k) (width s i) c) (longEnd X (length s) (2^c.2*width s l))
    U := Icc 1 (4*(2^c.2*width s l))
    Z := longEnd X (length s) (2^c.2*width s l)
    p := pairKey
    f := longKey
    a := shortCoeff ψ X j t l a
    b := longCoeff s i l b
    cuts := keys (4*X) (width s i) c
    q := shortKey
    v := fun m => smooth ψ X (longKey m)
    hlen := rfl
    hW := by exact_mod_cast hw
    hM := Nat.cast_pos.mpr (length_pos _)
    hz := by exact_mod_cast hz
    h1 := by exact_mod_cast hb.size
    h2 := by exact_mod_cast hb.five.narrow.flat.product.upper.le
    h3 := by exact_mod_cast h3
    h4 := by exact_mod_cast h4
    hs := hs
    hd := hd
    hp := hp
    hD := hf
    hf := hl
    hG := hg
    ha := ha'
    hb := hb''
    hk := ?_
    hq := hq
    hw := fun m => smooth_bounds hψ hm X (longKey m)
    he := he }⟩
  intro r hr u hu
  obtain ⟨hu1,hu2,_⟩ := xs_bounds hb (mem_product.mp (mem_product.mp hu).2).1
  exact (keys_le (u:=u) hu1 hu2 hr).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)

end HXMS19.Boxes
end

/- Goldbach19.FinitePowers -/
section
noncomputable section
namespace HXMS19.EndpointPowers

variable {Q S N L P D : ℝ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
structure FiniteScales (p : Params) (Q S N L P : ℝ) : Prop where
  base : 1 < Q
  width : S = Q^p.a
  count : N = Q^(p.ν-p.u)
  height : L = Q^(2+p.g)
  lower : Q^(1-p.u) ≤ P
  upper : P ≤ Q
  gap : (2:ℝ)^629 < Q^p.gap
  e : p.e₀ = p.u - p.σ
  pi : p.π₀ = 0
  xi : p.ξ = 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem finite_scales (hQ : 1 < Q) (hn : 0 < N) (hl : 0 < L) (hs : 0 < S)
    (hsd : S ≤ D) (hsize : S*D^4 ≤ Q^2) (hw : L < Q^2*(S*D))
    (hp : N*L ≤ P*Q^3) (hp' : P ≤ Q)
    (hex : 2^629*Q^(27/4:ℝ) < N*L^2) :
    ∃ p : Params, FiniteScales p Q S N L P ∧ p.σ = 0 := by
  have hq := zero_lt_one.trans hQ
  let a := Real.logb Q S
  let b := Real.logb Q D
  let n := Real.logb Q N
  let h := Real.logb Q L
  have ha : Q^a = S := Real.rpow_logb hq hQ.ne' hs
  have hb : Q^b = D := Real.rpow_logb hq hQ.ne' (hs.trans_le hsd)
  have hN : Q^n = N := Real.rpow_logb hq hQ.ne' hn
  have hL : Q^h = L := Real.rpow_logb hq hQ.ne' hl
  have hab : a ≤ b := (Real.rpow_le_rpow_left_iff hQ).mp (by rwa [ha,hb])
  have h4 : a + b * ↑(4:ℕ) ≤ 2 := by
    apply (Real.rpow_le_rpow_left_iff hQ).mp
    rwa [Real.rpow_add hq,Real.rpow_mul_natCast hq.le,ha,hb,Real.rpow_two]
  have hh : h < 2+(a+b) := by
    apply (Real.rpow_lt_rpow_left_iff hQ).mp
    rwa [Real.rpow_add hq,Real.rpow_add hq,Real.rpow_two,ha,hb,hL]
  have hP : Q^(n+h-3) ≤ P := by
    rw [Real.rpow_sub hq,Real.rpow_add hq,hN,hL,show Q^(3:ℝ) = Q^3 by simp]
    exact (div_le_iff₀ (by positivity)).mpr hp
  have hu : n+h-3 ≤ 1 := by
    apply (Real.rpow_le_rpow_left_iff hQ).mp
    rw [Real.rpow_one]
    exact hP.trans hp'
  have hg : (2:ℝ)^629 < Q^(n+h*↑(2:ℕ)-27/4) := by
    rw [Real.rpow_sub hq,Real.rpow_add hq,Real.rpow_mul_natCast hq.le,hN,hL]
    exact (lt_div_iff₀ (by positivity)).mpr hex
  have hg' : 0 < n+h*↑(2:ℕ)-27/4 := by
    apply (Real.rpow_lt_rpow_left_iff hQ).mp
    rw [Real.rpow_zero]
    exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans_lt hg
  push_cast at h4 hg hg'
  let u := 4 - n - h
  let w := 14/5 - h
  have hu' : 0 ≤ u := by unfold u; linarith only [hu]
  have hw' : 0 ≤ w := by unfold w; linarith only [hh,hab,h4]
  have hbudget : u + w ≤ 1/20 := by unfold u w; linarith only [hg']
  have hlo : -(4*w)/3 ≤ a-2/5 := by unfold w; linarith only [hh,h4]
  have hhi : a-2/5 ≤ 0 := by linarith only [hab,h4]
  let p : Params := ⟨u,w,a-2/5,0,u,0,0,hu',hw',hbudget,hlo,hhi,le_rfl,hu',hu',
    (sub_zero u).symm.le,le_rfl,le_rfl,le_rfl⟩
  refine ⟨p,⟨hQ,?_,?_,?_,?_,hp',?_,(sub_zero u).symm,rfl,rfl⟩,rfl⟩
  · rw [show p.a = a by simp [p,Params.a],ha]
  · rw [show p.ν-p.u = n by dsimp [p,Params.ν,u,w]; ring,hN]
  · rw [show 2+p.g = h by dsimp [p,Params.g,w]; ring,hL]
  · rw [show 1-p.u = n+h-3 by dsimp [p,u]; ring]; exact hP
  · rw [show p.gap = n+h*2-27/4 by dsimp [p,Params.gap,u,w]; ring]; exact hg

variable {p : Params}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem FiniteScales.reweight (h : FiniteScales p Q S N L P) {σ : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ p.u) :
    ∃ p' : Params, FiniteScales p' Q S N L P ∧ p'.σ = σ ∧ p'.u = p.u ∧
      p'.w = p.w ∧ p'.d = p.d := by
  let p' : Params := ⟨p.u,p.w,p.d,σ,p.u-σ,0,0,p.hu,p.hw,p.budget,p.dlo,p.dhi,
    hσ,hσ',sub_nonneg.mpr hσ',sub_le_sub_left hσ _,le_rfl,hσ,le_rfl⟩
  exact ⟨p',⟨h.base,h.width,h.count,h.height,h.lower,h.upper,h.gap,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem FiniteScales.mass (h : FiniteScales p Q S N L P) :
    N*L = (Q^2)^2*Q^(-p.u) := by
  have hq := zero_lt_one.trans h.base
  rw [h.count,h.height,← Real.rpow_add hq,← pow_mul,← Real.rpow_natCast,
    ← Real.rpow_add hq]
  congr 1
  unfold Params.ν Params.g
  push_cast
  ring

end HXMS19.EndpointPowers
end
end
