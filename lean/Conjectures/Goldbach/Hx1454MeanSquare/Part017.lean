import Conjectures.Goldbach.Hx1454MeanSquare.Part011
import Conjectures.Goldbach.Hx1454MeanSquare.Part015
import Conjectures.Goldbach.Hx1454MeanSquare.Part016

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.AtomScale -/
section
namespace HXMS19.Collision

open Finset

theorem choose_scale {x W δ : ℝ} (hx : 1 ≤ x) (hw : 0 < W)
    (ha : x^(1/4:ℝ) ≤ W) (hb : W ≤ x^(5/16-δ/4)) (hg : 128 ≤ x^(δ/2)) :
    ∃ L : ℕ, 0 < L ∧ 16384 * (2*W*L)^2 ≤ 4*x/W ∧
      (4*x/W)/(2*W*L) ≤ 512*x^(3/8:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hc : 128 * W^2 ≤ x^(5/8:ℝ) := by
    apply (mul_le_mul hg (pow_le_pow_left₀ hw.le hb 2) (sq_nonneg _) (by positivity)).trans_eq
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  let L := ⌊x^(5/8:ℝ) / (128*W^2)⌋₊
  have hl : 0 < L := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hc)
  have hu : (L:ℝ)*(128*W^2) ≤ x^(5/8:ℝ) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have ht : x^(5/8:ℝ) < ((L:ℝ)+1)*(128*W^2) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hd : x^(5/8:ℝ) ≤ 256*L*W^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_right hL (sq_nonneg W)]
  refine ⟨L,hl,?_,?_⟩
  · rw [le_div_iff₀ hw]
    apply le_of_mul_le_mul_right _ hw
    have hpow : (x^(5/8:ℝ))^2 = x*x^(1/4:ℝ) := by
      rw [← Real.rpow_mul_natCast hp.le,mul_comm x,← Real.rpow_add_one hp.ne']
      congr 1
      push_cast
      ring
    have h := pow_le_pow_left₀ (by positivity) hu 2
    rw [hpow] at h
    linarith only [h, mul_le_mul_of_nonneg_left ha hp.le]
  · rw [div_le_iff₀ (by positivity),div_le_iff₀ hw]
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ x^(3/8:ℝ) by positivity)
    rw [← Real.rpow_add hp, show (3/8:ℝ)+5/8 = 1 by norm_num, Real.rpow_one] at h
    linarith only [h]

theorem row_identity {X L : ℕ} {δ V W : ℝ} (hx : 0 < X) (hv : 0 < V)
    (hw : 0 < W) (hl : 0 < L) :
    let x := (X:ℝ)
    let Z := 4*x/W
    let D := 2*W*L
    let A := x^(δ/4)
    Z * D^2 * rowCost X δ V (2*W) Z L * V^2 =
      90 * (Z/D) * A * x^3 + 1296 * Z * A^2 * x^4 / V^2 := by
  dsimp only [rowCost,returnBound,partnerBound]
  have h : 0 < (X:ℝ)^(δ/4) := by positivity
  field_simp
  ring

private theorem first_power {x Z D δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ)
    (hc : Z/D ≤ 512*x^(3/8:ℝ)) :
    (Z/D) * x^(δ/4) * x^3 ≤ 512*x^(27/8+δ/2) := by
  have hp := zero_lt_one.trans_le hx
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ x^(δ/4) by positivity)) (show 0 ≤ x^3 by positivity)).trans
  rw [mul_assoc,mul_assoc,← Real.rpow_add_natCast hp.ne',← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith

private theorem second_power {x Z V δ : ℝ} (hx : 1 ≤ x)
    (hz : Z ≤ 4*x^(3/4:ℝ)) (hv : 0 < V) (hp : x^(11/16:ℝ) ≤ 2*V) :
    Z * (x^(δ/4))^2 * x^4 / V^2 ≤ 16*x^(27/8+δ/2) := by
  have h := zero_lt_one.trans_le hx
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
    (sq_nonneg (x^(δ/4)))) (show 0 ≤ x^4 by positivity)).trans
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
    (show 0 ≤ 4*x^(27/8+δ/2) by positivity)
  apply le_trans _ (hu.trans_eq (by ring))
  rw [← Real.rpow_mul_natCast h.le,← Real.rpow_mul_natCast h.le]
  rw [mul_assoc,mul_assoc,← Real.rpow_add_natCast h.ne',← Real.rpow_add h,
    mul_assoc,← Real.rpow_add h]
  exact le_of_eq (by congr 2; push_cast; ring)

theorem row_scale {X L : ℕ} {δ V W : ℝ} (hx : 0 < X) (hv : 0 < V)
    (hw : 0 < W) (hl : 0 < L) (hd : 0 < δ)
    (ha : (X:ℝ)^(1/4:ℝ) ≤ W) (hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V)
    (hc : (4*(X:ℝ)/W)/(2*W*L) ≤ 512*(X:ℝ)^(3/8:ℝ)) :
    (4*(X:ℝ)/W) * (2*W*L)^2 * rowCost X δ V (2*W) (4*(X:ℝ)/W) L * V^2 ≤
      66816 * (X:ℝ)^(27/8 + δ/2) := by
  rw [row_identity hx hv hw hl]
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have h : 0 < (X:ℝ) := by positivity
  have hz : 4*(X:ℝ)/W ≤ 4*(X:ℝ)^(3/4:ℝ) := by
    rw [div_le_iff₀ hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
    rw [mul_assoc,← Real.rpow_add h,show (3/4:ℝ)+1/4 = 1 by norm_num,Real.rpow_one]
  have he := add_le_add
    (mul_le_mul_of_nonneg_left (first_power hx' hd hc) (by norm_num : (0:ℝ) ≤ 90))
    (mul_le_mul_of_nonneg_left (second_power (δ := δ) hx' hz hv hp) (by norm_num : (0:ℝ) ≤ 1296))
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

end HXMS19.Collision
end

/- Goldbach19.SingleAtom -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j L : ℕ} {δ V P C : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

theorem level_lt_depth {Y : ℕ} (s : Shape Y j) (i : Part j) : level s i < depth Y := by
  rcases i with i|i
  · exact (s.1 i).isLt
  rcases i with i|⟨⟩
  · exact (s.2.1 i).isLt
  exact s.2.2.isLt

private theorem energy_long (s : Shape (4*X) j) (i : Part j)
    (hb : ∀ m ≤ 4*X, |rest s i m| ≤ C) :
    (∑ m ∈ longSide X (width s i), ‖(rest s i m:ℂ)‖^2) ≤
      (4*(X:ℝ)/width s i)*C^2 := by
  have hw := width_pos s i
  calc
    _ ≤ ∑ _m ∈ longSide X (width s i), C^2 := by
      refine sum_le_sum fun m h => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact hb m (long_mem hw h).2.1
    _ = (↑(4*X / width s i:ℕ):ℝ) * C^2 := by
      simp only [longSide,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (4*X) (width s i)

theorem single_atom (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : ProductBlock ψ X δ t J V P j s) (i : FlatIndex j)
    (hcoef : ∀ m ≤ 4*X, |rest s (.inr i) m| ≤ C)
    (hl : 0 < L) (hsmall : 16384 * (2*(width s (.inr i):ℝ)*L)^2 ≤
      4*(X:ℝ)/width s (.inr i)) :
    let W := (width s (.inr i):ℝ)
    let Z := 4*(X:ℝ)/W
    ‖evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s)‖^2 ≤
      1048576 * Z * (C * logCost (4*X) * (depth (4*X):ℝ))^2 *
        J.card * (2*W*L)^2 * rowCost X δ V (2*W) Z L := by
  let r := level s (.inr i)
  let W := width s (.inr i)
  let Z := 4*(X:ℝ)/W
  let H := 2*(W:ℝ)
  let Y := 4*X
  let S := Ico W (2*W)
  have hy : 0 < 4*X := by omega
  have hw : 0 < W := width_pos _ _
  have hw' : W ≤ 4*X := (width_le s (.inr i)).trans hb.upper.le
  have hw1 : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hh : 1 ≤ H := by unfold H; linarith
  have hz : 1 ≤ Z := by
    apply (one_le_div (show 0 < (W:ℝ) by positivity)).mpr
    exact_mod_cast hw'
  have hu : Z/(2*L) ≤ 4*(X:ℝ) := by
    have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast hl
    apply (div_le_self (zero_le_one.trans hz) (by linarith : (1:ℝ) ≤ 2*L)).trans
    exact div_le_self (by positivity) hw1
  have hs (a : ℕ) (h : a ∈ S) : 0 < a ∧ (a:ℝ) ≤ H := by
    obtain ⟨ha,hh'⟩ := mem_Ico.mp h
    exact ⟨hw.trans_le ha,by unfold H; exact_mod_cast hh'.le⟩
  have ha (a : ℕ) (h : a ∈ S) : ‖(atom (4*X) j (.inr i) a:ℂ)‖ ≤ logCost (4*X) := by
    obtain ⟨_,hn,hb'⟩ := flat_values hy i
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn a)]
    exact hb' a ((mem_Ico.mp h).2.trans_le (Nat.mul_le_mul_left 2 hw'))
  have hS (a : ℕ) (h : a ∈ S) : W ≤ a ∧ a < W + 2^r := by
    rw [show 2^r = W from rfl,← two_mul]
    exact mem_Ico.mp h
  have hcut (m : ℕ) : AntitoneOn (smooth ψ X m) (S : Set ℕ) ∧
      (∀ k ∈ S, 0 ≤ smooth ψ X m k) ∧ (∀ k ∈ S, smooth ψ X m k ≤ 1) := by
    obtain ⟨hc,h0,h1⟩ := smooth_bounds hψ hm X m
    exact ⟨hc.antitoneOn _,fun k _ => h0 k,fun k _ => h1 k⟩
  have hf := weighted_sparse (E := longSide X W) (fun m => (rest s (.inr i) m:ℂ))
    hx hb.block.2.1 hb.critical hh hz hl hu hsmall hs
    (fun a _ => phaseAt_bound (ψ := ψ) (X := X) (t := t) a)
    ha (fun _ h => (long_mem hw h).2.2) hS hcut
  have hv := hb.block.2.1
  have hlc := logCost_pos hy
  have hrow : 0 ≤ rowCost X δ V H Z L := by
    have hz' := zero_lt_one.trans_le hz
    have hh' := zero_lt_one.trans_le hh
    unfold rowCost returnBound partnerBound
    positivity
  have hdepth : (r:ℝ)+1 ≤ (depth (4*X):ℝ) := by
    exact_mod_cast (show r + 1 ≤ depth (4*X) from level_lt_depth s (.inr i))
  have hed := energy_long s (.inr i) hcoef
  have hc := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hdepth hlc.le) 2
  dsimp only
  rw [exact_rectangle hψ hx t J s (.inr i)]
  apply hf.trans
  change _ ≤ 1048576 * Z * (C * logCost Y * (depth Y:ℝ))^2 *
      J.card * (H*L)^2 * rowCost X δ V H Z L
  have hz' := zero_lt_one.trans_le hz
  calc
    _ ≤ 1048576 * (Z*C^2) * ((depth (4*X):ℝ)*logCost (4*X))^2 *
          J.card * (H*L)^2 * rowCost X δ V H Z L := by gcongr
    _ = _ := by unfold Y; ring

end HXMS19.Boxes
end

/- Goldbach19.QuarterAtom -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P C : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

private theorem combine {x N v e R F Z D T : ℝ} (hx : 0 < x) (hn : 0 < N)
    (he : N*v ≤ F*e) (hv : 0 < v)
    (hb : e^2 ≤ 1048576*Z*T^2*N*D^2*R)
    (hr : Z*D^2*R*v^2 ≤ 66816*x^(27/8+δ/2))
    (hp : 0 ≤ F*T) (hf : F*T*1048576 ≤ x^(δ/4)) :
    N*v^4 ≤ x*x^(19/8+δ) := by
  apply le_of_mul_le_mul_left _ hn
  have ha : (N*v)^2 ≤ F^2 * (1048576*Z*T^2*N*D^2*R) := (pow_le_pow_left₀ (mul_pos hn hv).le he 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ F*T*1048576) hf 2
  calc
    _ = (N*v)^2 * v^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ = 1048576 * (F*T)^2 * N * (Z*D^2*R*v^2) := by ring
    _ ≤ 1048576 * (F*T)^2 * N * (66816*x^(27/8+δ/2)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ (F*T*1048576)^2 * N * x^(27/8+δ/2) := by
      linarith only [show 0 ≤ (F*T)^2 * N * x^(27/8+δ/2) by positivity]
    _ ≤ (x^(δ/4))^2 * N * x^(27/8+δ/2) := by gcongr
    _ = _ := by
      rw [mul_comm _ N, mul_assoc, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx, mul_comm x,← Real.rpow_add_one hx.ne']
      congr 2
      push_cast
      ring

set_option maxRecDepth 4096 in

theorem quarter_atom (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hd : 0 < δ) (hg : 128 ≤ (X:ℝ)^(δ/2))
    (hb : FlatBlock ψ X δ t J V P j s) (i : FlatIndex j)
    (hc : 0 < C)
    (hcoef : ∀ m ≤ 4*X, |rest s (.inr i) m| ≤ C)
    (hbudget : loss (4*X) * (C * logCost (4*X) * (depth (4*X):ℝ)) * 1048576 ≤
      (X:ℝ)^(δ/4))
    (hw : (X:ℝ)^(1/4:ℝ) ≤ width s (.inr i)) :
    (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hw' : 0 < (width s (.inr i):ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  have hv := hb.product.block.2.1
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hb.product.critical.2.1
  obtain ⟨k,hk⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  have ht := hb.product.block.2.2.2 k hk
  have hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V :=
    (Real.rpow_le_rpow_of_exponent_le hx' (by linarith : (11/16:ℝ) ≤ 11/16+δ/2)).trans
      (ht.1.trans ht.2.2.1.2).le
  obtain ⟨L,hl,hs,hc'⟩ := choose_scale hx' hw' hw (hb.upper i) hg
  have he := single_atom hψ hm hx hb.product i hcoef hl hs
  have hr := row_scale hx hv hw' hl hd hw hp hc'
  have hpos := loss_pos (4*X)
  have hpos' := logCost_pos (show 0 < 4*X by omega)
  have hh := hb.product.large
  unfold Large at hh
  dsimp only at hr he
  exact combine (δ := δ) (show 0 < (X:ℝ) by positivity) hn hh hv he hr (by positivity) hbudget

theorem quarter_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      FlatBlock ψ X δ t J V P j s → ∀ i : FlatIndex j,
        (X:ℝ)^(1/4:ℝ) ≤ width s (.inr i) →
        (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  let d := δ/4
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨C,hC,hc⟩ := rest_bound (show 0 < d/8 by positivity)
  obtain ⟨N,hN⟩ := flat_budget hd' hC (show (0:ℝ) < 1048576 by norm_num)
  have ht := (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 128))
  refine ⟨max 1 (max N M),?_⟩
  intro X hX t J V P j s hb i hw
  have hx : 0 < X := by omega
  exact quarter_atom hψ hm hx hd (hM X (by omega)) hb i (by positivity)
    (hc _ _ s _ hb.product.order) (hN X (by omega)) hw

end HXMS19.Boxes
end

/- Goldbach19.NarrowCount -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ}
  {t : AddCircle (1:ℝ)} {s : Shape (4*X) j}

theorem restricted_twentyfourth (hx : 1 ≤ (X:ℝ)) (hu : 4 ≤ (X:ℝ)^(1/3:ℝ))
    (hb : ProductBlock ψ X δ t J V P j s) (i : Fin j) :
    (width s (.inl i):ℝ) ≤ (X:ℝ)^(1/24:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hs : (⌊Real.sqrt (4*X:ℕ)⌋₊:ℝ) ≤ (X:ℝ)^(2/3:ℝ) := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    push_cast
    apply (mul_le_mul_of_nonneg_right hu hp.le).trans_eq
    rw [← Real.rpow_add_one hp.ne',← Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  apply (hb.restricted i).trans
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hs (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq ?_
  rw [← Real.rpow_mul hp.le]
  congr 1
  ring

theorem four_factors (hd : 0 < δ) (hx : 1 ≤ (X:ℝ))
    (hb : ProductBlock ψ X δ t J V P j s)
    (ha : ∀ i : Fin j, (width s (.inl i):ℝ) ≤ (X:ℝ)^(1/24:ℝ))
    (hf : ∀ i : FlatIndex j, (width s (.inr i):ℝ) < (X:ℝ)^(1/4:ℝ)) :
    4 ≤ j := by
  have hp := zero_lt_one.trans_le hx
  have h := length_of_widths s (mem_Icc.mp hb.order).1 ha (fun i => (hf i).le)
  rw [← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le] at h
  by_contra! hj
  have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
  exact hb.long.not_ge (h.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hj',hd])))

structure NarrowBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop where
  flat : FlatBlock ψ X δ t J V P j s
  order : 4 ≤ j
  short : ∀ i : Fin j, (width s (.inl i):ℝ) ≤ (X:ℝ)^(1/24:ℝ)
  narrow : ∀ i : FlatIndex j, (width s (.inr i):ℝ) < (X:ℝ)^(1/4:ℝ)

def NarrowCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P j (s : Shape (4*X) j), NarrowBlock ψ X δ t J V P j s →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

theorem flat_case_split (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      FlatBlock ψ X δ t J V P j s →
      (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) ∨ NarrowBlock ψ X δ t J V P j s := by
  obtain ⟨N,hN⟩ := quarter_eventually hψ hm hd
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 4))
  refine ⟨max 1 (max N M),?_⟩
  intro X hX t J V P j s hb
  by_cases hf : ∀ i : FlatIndex j, (width s (.inr i):ℝ) < (X:ℝ)^(1/4:ℝ)
  · have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have ha := restricted_twentyfourth hx (hM X (by omega)) hb.product
    exact .inr ⟨hb,four_factors hd hx hb.product ha hf,ha,hf⟩
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  exact .inl (hN X (by omega) t J V P j s hb i hi)

theorem flat_iff_narrow (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    FlatCount ψ δ ↔ NarrowCount ψ δ := by
  constructor
  · rintro ⟨K,hK,N,hN⟩
    exact ⟨K,hK,N,fun X hx t J V P j s hb => hN X hx t J V P j s hb.flat⟩
  rintro ⟨K,hK,N,hN⟩
  obtain ⟨M,hM⟩ := flat_case_split hψ hm hd
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),max N M,?_⟩
  intro X hx t J V P j s hb
  rcases hM X (by omega) t J V P j s hb with h|h
  · apply h.trans
    have hh : (X:ℝ) ≤ max 1 K * (4*(X:ℝ)) := by
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_left 1 K))
      linarith [Nat.cast_nonneg (α := ℝ) X]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · apply (hN X (by omega) t J V P j s h).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 K)
      (by positivity)) (by positivity)

end HXMS19.Boxes
end

/- Goldbach19.Bundle -/
section
namespace HXMS19.Boxes

open ArithmeticFunction Finset HeathBrown
open scoped Classical

variable {Y j n : ℕ}

def mass (s : Shape Y j) (A : Finset (Part j)) : ℕ := ∏ i ∈ A, 2^(level s i)

noncomputable def side (s : Shape Y j) (A : Finset (Part j)) : ArithmeticFunction ℝ :=
  ∏ i, if i ∈ A then band (atom Y j i) (level s i) else 1

theorem side_split (s : Shape Y j) (A : Finset (Part j)) :
    piece Y j s = side s A * side s Aᶜ := by
  rw [piece_eq_prod, side, side, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [hi]

theorem side_support (s : Shape Y j) (A : Finset (Part j)) (hj : j ∈ Icc 1 40)
    (hn : side s A n ≠ 0) : mass s A ≤ n ∧ n ≤ 2^80 * mass s A := by
  unfold side at hn
  obtain ⟨m, hm, h⟩ := prod_nonzero _ hn
  let w (i : Part j) := if i ∈ A then 2^(level s i) else 1
  have hw : ∏ i, w i = mass s A := by
    unfold w mass
    rw [← prod_filter, filter_mem_eq_of_subset (subset_univ A)]
  have hb (i : Part j) : w i ≤ m i ∧ m i ≤ 2 * w i := by
    have hi := h i
    by_cases ha : i ∈ A
    · rw [ite_eq_left ha] at hi
      simp only [w, ite_eq_left ha]
      exact ⟨(band_mem hi).1, (band_mem hi).2.1.le⟩
    rw [ite_eq_right ha] at hi
    have hu : m i = 1 := Classical.byContradiction fun he => hi (one_apply_ne he)
    simp [w, ha, hu]
  rw [← hw, ← hm]
  refine ⟨prod_le_prod fun i _ => (hb i).1, ?_⟩
  apply (prod_le_prod fun i _ => (hb i).2).trans
  rw [prod_mul_distrib, prod_const, card_univ, part_card (mem_Icc.mp hj).1]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by have := (mem_Icc.mp hj).2; omega))

private theorem side_factor (s : Shape Y j) (A : Finset (Part j)) (i : Part j) (k : ℕ)
    {M : ℝ} (hM : 1 ≤ M) (hl : i = .inr (.inr ()) → |Real.log k| ≤ M) :
    |(if i ∈ A then band (atom Y j i) (level s i) else 1) k| ≤ M := by
  have h0 : (0 : ℝ) ≤ M := one_pos.le.trans hM
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    change |if Nat.log 2 k = level s i then atom Y j i k else 0| ≤ M
    split
    · rcases i with u | u
      · apply le_trans _ hM
        change |paperMoebius ⌊Real.sqrt Y⌋₊ k| ≤ 1
        rw [paperMoebius_apply (Nat.cast_nonneg _)]
        split
        · exact_mod_cast (abs_moebius_le_one (n := k))
        simp
      rcases u with u | ⟨⟩
      · apply le_trans _ hM
        change |(zeta : ArithmeticFunction ℝ) k| ≤ 1
        rw [natCoe_apply, zeta_apply]
        split <;> simp
      change |log k| ≤ M
      rw [log_apply]
      exact hl rfl
    simpa only [abs_zero] using h0
  rw [ite_eq_right hi, ArithmeticFunction.one_apply]
  split <;> simp [hM, h0]

private theorem side_tuple_dvd {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : m ∈ factorTuples ι n) (i : ι) : m i ∈ n.divisors :=
  (Fintype.mem_piFinset.mp (mem_filter.mp hm).1) i

private theorem side_tuple_card (ι : Type*) [Fintype ι] (n : ℕ) :
    (factorTuples ι n).card ≤ n.divisors.card^(Fintype.card ι) := by
  unfold factorTuples
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset, prod_const, card_univ]

private theorem side_tuple (s : Shape Y j) (A : Finset (Part j)) {m : Part j → ℕ}
    (hm : m ∈ factorTuples (Part j) n) :
    |∏ i, (if i ∈ A then band (atom Y j i) (level s i) else 1) (m i)| ≤
      1 + Real.log n := by
  let l : Part j := .inr (.inr ())
  have hd := side_tuple_dvd hm l
  have h1 : 1 ≤ (m l : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have h2 : 1 ≤ (n : ℝ) := h1.trans (Nat.cast_le.mpr (Nat.divisor_le hd))
  rw [abs_prod, ← prod_erase_mul _ _ (mem_univ l)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun i hi => side_factor s A i (m i) le_rfl (fun he => ((mem_erase.mp hi).1 he).elim)))).trans
  refine side_factor s A l (m l) (le_add_of_nonneg_right (Real.log_nonneg h2)) (fun _ => ?_)
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.divisor_le hd))).trans
    (le_add_of_nonneg_left one_pos.le)

private theorem side_coefficient (s : Shape Y j) (A : Finset (Part j))
    (hj : j ∈ Icc 1 40) (hn : 0 < n) :
    |side s A n| ≤ (n.divisors.card : ℝ)^80 * (1 + Real.log n) := by
  have h1 : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨n, Nat.mem_divisors_self n hn.ne'⟩)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (factorTuples (Part j) n).card ≤ n.divisors.card^(2*j) := by
    simpa only [part_card (mem_Icc.mp hj).1] using side_tuple_card (Part j) n
  rw [side, prod_apply_eq_sum_factorTuples]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => side_tuple s A hm).trans
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (by positivity)
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h1 (by have := (mem_Icc.mp hj).2; omega)

theorem side_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y j : ℕ) (s : Shape Y j) (A : Finset (Part j)), j ∈ Icc 1 40 →
      ∀ n ≤ Y, |side s A n| ≤ C * (Y:ℝ)^η := by
  have hd : 0 < η/2 := by positivity
  obtain ⟨C, hC, h⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
    (m := 80) (by norm_num) hd
  refine ⟨C*(1+1/(η/2)), by positivity, ?_⟩
  intro Y j s A hj n hn
  by_cases hp : n = 0
  · subst n
    rw [ArithmeticFunction.map_zero, abs_zero]
    positivity
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hp' : 0 < (n : ℝ) := by linarith
  have hl : 1 + Real.log n ≤ (n:ℝ)^(η/2) + (n:ℝ)^(η/2)/(η/2) := add_le_add (Real.one_le_rpow hn1 hd.le) (Real.log_le_rpow_div hp'.le hd)
  apply (side_coefficient s A hj (Nat.pos_of_ne_zero hp)).trans
  apply (mul_le_mul (h n (Nat.pos_of_ne_zero hp)) hl
    (add_nonneg one_pos.le (Real.log_nonneg hn1)) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp'.le (Nat.cast_le.mpr hn) hη.le) (by positivity))
  apply le_of_eq
  rw [show (n:ℝ)^η = (n:ℝ)^(η/2)*(n:ℝ)^(η/2) by rw [← Real.rpow_add hp']; congr 1; ring]
  ring

end HXMS19.Boxes
end
