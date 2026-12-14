import Conjectures.Goldbach.Hx1454Exceptions.Part011
import Conjectures.Goldbach.Hx1454Exceptions.Part012
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.Rectangle -/
section
namespace HXEX19.Boxes

open ArithmeticFunction Finset

theorem rectangle (Y W : ℕ) (hw0 : 0 < W) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ)
    (hw : ∀ n, Y ≤ n → w n = 0)
    (hf : ∀ k, f k ≠ 0 → W ≤ k ∧ k < 2*W) :
    (∑ n ∈ range Y, (((f*g) n:ℝ):ℂ) * w n) =
      ∑ m ∈ Icc 1 Y, (g m:ℂ) * ∑ k ∈ Ico W (2*W), (f k:ℂ) * w (k*m) := by
  let R := Ico W (2*W) ×ˢ Icc 1 Y
  let P : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let F : ℕ × ℕ → ℂ := fun p => ((f p.1 * g p.2 : ℝ) : ℂ) * w (P p)
  calc
    _ = ∑ n ∈ range Y, ∑ p ∈ R with P p = n, F p := by
      refine sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      trans ∑ p ∈ n.divisorsAntidiagonal, F p
      · refine sum_congr rfl fun p hp => ?_
        have he : P p = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        simp only [F, he]
      symm
      apply sum_subset
      · intro p hp
        obtain ⟨hpR, he⟩ := mem_filter.mp hp
        obtain ⟨hk, hm⟩ := mem_product.mp hpR
        have hpos : 0 < P p :=
          Nat.mul_pos (hw0.trans_le (mem_Ico.mp hk).1) (mem_Icc.mp hm).1
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨he, he ▸ hpos.ne'⟩
      · intro p hp hmiss
        have hzero : f p.1 = 0 := by
          by_contra hne
          have hm := Nat.snd_mem_divisors_of_mem_antidiagonal hp
          obtain ⟨hd, hn0⟩ := Nat.mem_divisors.mp hm
          have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans (mem_range.mp hn).le
          exact hmiss (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr (hf _ hne),
            mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, hle⟩⟩,
            (Nat.mem_divisorsAntidiagonal.mp hp).1⟩)
        simp [F, hzero]
    _ = ∑ p ∈ R with P p ∈ range Y, F p := sum_fiberwise_eq_sum_filter R (range Y) P F
    _ = ∑ p ∈ R, F p := by
      refine sum_subset (filter_subset _ _) fun p hp hmiss => ?_
      have hy : Y ≤ P p := le_of_not_gt fun h => hmiss (mem_filter.mpr ⟨hp, mem_range.mpr h⟩)
      simp [F, hw _ hy]
    _ = _ := by
      rw [sum_product_right]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [F, P, Complex.ofReal_mul]
      ac_rfl

end HXEX19.Boxes
end

/- Goldbach19.FlatAtom -/
section
namespace HXEX19.Boxes

open ArithmeticFunction GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Multiplier

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y j m r : ℕ}

abbrev FlatIndex (j : ℕ) := Fin (j-1) ⊕ Unit

def width (s : Shape Y j) (i : Part j) : ℕ := 2^(level s i)

theorem width_pos (s : Shape Y j) (i : Part j) : 0 < width s i := by
  unfold width
  positivity

theorem width_le (s : Shape Y j) (i : Part j) : width s i ≤ length s := by
  unfold length
  rw [← mul_prod_erase _ _ (mem_univ i)]
  apply Nat.le_mul_of_pos_right
  exact prod_pos (fun _ _ => by positivity)

private theorem factor_phase (x : AddCircle (1:ℝ)) (k m : ℕ) :
    fourier ((k*m:ℕ):ℤ) x = (fourier 1 (m • x))^k := by
  rw [fourier_apply,fourier_one,natCast_zsmul,mul_smul,toCircle_nsmul,Circle.coe_pow]

noncomputable def smooth (ψ : ℝ → ℝ) (X m k : ℕ) : ℝ :=
  ψ ((k:ℝ)*m/(4*X))

theorem smooth_bounds (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (X m : ℕ) :
    Antitone (smooth ψ X m) ∧ (∀ k, 0 ≤ smooth ψ X m k) ∧ (∀ k, smooth ψ X m k ≤ 1) := by
  have hp (k : ℕ) : 0 ≤ (k:ℝ)*m/(4*X) := by positivity
  unfold smooth
  refine ⟨fun i j h => hm (hp i) (hp j) (by gcongr),?_,?_⟩
  · intro k
    rcases le_total 1 ((k:ℝ)*m/(4*X)) with h|h
    · exact (hψ.zero _ h).ge
    exact (hψ.zero 1 le_rfl).ge.trans (hm (hp k) (by norm_num : (1:ℝ) ∈ Set.Ici 0) h)
  · intro k
    exact (hm (by simp : (0:ℝ) ∈ Set.Ici 0) (hp k) (hp k)).trans_eq
      (hψ.one 0 le_rfl (by norm_num))

theorem band_value {k : ℕ} (f : ArithmeticFunction ℝ)
    (hk : k ∈ Ico (2^r) (2*2^r)) : band f r k = f k := by
  have h := mem_Ico.mp hk
  have he : Nat.log 2 k = r :=
    Nat.log_eq_of_pow_le_of_lt_pow h.1 (by rw [pow_succ,mul_comm];exact h.2)
  change (if Nat.log 2 k = r then f k else 0) = _
  rw [ite_eq_left he]

noncomputable def logCost (Y : ℕ) : ℝ := 1 + Real.log (2*(Y:ℝ))

theorem logCost_pos (hy : 0 < Y) : 0 < logCost Y := by
  have h : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by linarith))

theorem flat_values (hy : 0 < Y) (i : FlatIndex j) :
    Monotone (atom Y j (.inr i) : ℕ → ℝ) ∧
    (∀ k, 0 ≤ atom Y j (.inr i) k) ∧
    ∀ k : ℕ, k < 2*Y → atom Y j (.inr i) k ≤ logCost Y := by
  have h1 : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hl : 0 ≤ Real.log (2*(Y:ℝ)) := Real.log_nonneg (by linarith)
  rcases i with i|⟨⟩
  · change Monotone (⇑(zeta : ArithmeticFunction ℝ)) ∧ (∀ k, 0 ≤ (zeta : ArithmeticFunction ℝ) k) ∧
      ∀ k : ℕ, k < 2*Y → (zeta : ArithmeticFunction ℝ) k ≤ logCost Y
    simp only [Monotone,natCoe_apply,zeta_apply,logCost]
    push_cast
    refine ⟨?_,?_,?_⟩
    · intro a b hab
      split_ifs <;> norm_num
      omega
    · intro k
      split <;> norm_num
    · intro k _
      split <;> linarith
  change Monotone (⇑log) ∧ (∀ k, 0 ≤ log k) ∧ ∀ k : ℕ, k < 2*Y → log k ≤ logCost Y
  have hp (k : ℕ) : 0 ≤ log k := by
    by_cases hk : k = 0
    · simp [hk]
    rw [log_apply]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  refine ⟨?_,hp,?_⟩
  · intro a b hab
    by_cases h : a = 0
    · simpa [h] using hp b
    rw [log_apply,log_apply]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hab)
  intro k hk
  by_cases h : k = 0
  · simpa [h] using (logCost_pos hy).le
  rw [log_apply,logCost]
  exact (Real.log_le_log (by positivity) (show (k:ℝ) ≤ 2*Y by exact_mod_cast hk.le)).trans
    (le_add_of_nonneg_left one_pos.le)

theorem flat_atom (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hp : 0 < m) (i : FlatIndex j)
    (hr : 2^r ≤ 4*X) (x : AddCircle (1:ℝ)) :
    ‖∑ k ∈ Ico (2^r) (2*2^r), (band (atom (4*X) j (.inr i)) r k:ℂ) *
      (weights ψ X (k*m) * fourier ((k*m:ℕ):ℤ) x)‖ ≤
      logCost (4*X) * cap (2^r) (m • x) := by
  obtain ⟨ha,ha0,ha1⟩ := smooth_bounds hψ hm X m
  have hy : 0 < 4*X := by positivity
  obtain ⟨hb,hb0,hb1⟩ := flat_values hy i
  have hw : 0 < (2:ℕ)^r := by positivity
  have hu (k : ℕ) (hk : k ∈ Ico (2^r) (2*2^r)) :
      atom (4*X) j (.inr i) k ≤ logCost (4*X) :=
    hb1 k ((mem_Ico.mp hk).2.trans_le (Nat.mul_le_mul_left 2 hr))
  have hh := flat_abel hw (fun k => (fourier 1 (m • x))^k) _ _
    (logCost_pos hy).le (cap_nonneg (by positivity : 0 < (2:ℝ)^r) (m • x))
    ha hb ha0 ha1 hb0 hu (fun l u hl hr hu => by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using partial_sum hw hl hr hu (m • x))
  apply le_trans _ hh
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro k hk
  have hkp := (hw.trans_le (mem_Ico.mp hk).1).ne'
  rw [band_value _ hk,factor_phase,weights,ite_eq_right (mul_ne_zero hkp hp.ne'),Nat.cast_mul]
  simp [smooth,mul_assoc]

end HXEX19.Boxes
end

/- Goldbach19.FlatProduct -/
section
namespace HXEX19.Boxes

open ArithmeticFunction GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Multiplier

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y j : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)}
  {J : Finset ℕ} {s : Shape (4*X) j}

theorem rest_range (s : Shape Y j) (hj : j ∈ Icc 1 40) (hl : length s < Y) (i : Part j) :
    ∃ N : ℕ, 0 < N ∧ N ≤ Y ∧ N * width s i ≤ 2^80 * length s ∧
      ∀ n ≤ Y, rest s i n ≠ 0 → n ≤ N := by
  let W := width s i
  have hw : 0 < W := width_pos _ _
  have hW : W ≤ length s := width_le _ _
  have h : W ≤ 2^80 * length s :=
    hW.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨min Y (2^80 * length s / W),lt_min (by omega) (Nat.div_pos h hw),
    min_le_left _ _,(Nat.le_div_iff_mul_le hw).mp (min_le_right _ _),?_⟩
  intro n hn hne
  exact le_min hn ((Nat.le_div_iff_mul_le hw).mpr (rest_support s i hj hne))

noncomputable def height (X : ℕ) (δ V : ℝ) : ℝ :=
  V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ)))

theorem height_pos (hx : 0 < X) (hv : 0 < V) : 0 < height X δ V := by
  unfold height
  positivity

theorem flat_point (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : ProductBlock ψ X δ t J V P j s)
    (i : FlatIndex j) {B : ℝ} (hp : 0 < B)
    (hf : ∀ n ≤ 4*X, |rest s (.inr i) n| ≤ B)
    {N : ℕ} (hn : 0 < N) (hn' : N ≤ 4*X)
    (hN : N * width s (.inr i) ≤ 2^80 * length s)
    (hz : ∀ n ≤ 4*X, rest s (.inr i) n ≠ 0 → n ≤ N)
    {k : ℕ} (hk : k ∈ J) :
    ‖∑ n ∈ range (4*X), (piece (4*X) j s n:ℂ) * weights ψ X n *
        fourier (n:ℤ) (t + sample X k)‖ ≤
      B * logCost (4*X) * (depth (4*X):ℝ) *
        (10*N + 4*((2:ℝ)^80 * (4*X) + 4*X) / height X δ V) := by
  let x := t + sample X k
  let b := level s (.inr i)
  let W := 2^b
  let f := band (atom (4*X) j (.inr i)) b
  let g := rest s (.inr i)
  let w := fun n : ℕ => weights ψ X n * fourier (n:ℤ) x
  let u := fun m : ℕ => (g m:ℂ) * ∑ a ∈ Ico W (2*W), (f a:ℂ) * w (a*m)
  have hv := hb.block.2.1
  have hy : 0 < 4*X := by positivity
  have hw : 0 < W := by unfold W; positivity
  have hW : W ≤ 4*X := (width_le s (.inr i)).trans hb.upper.le
  have hw' (n : ℕ) (h : 4*X ≤ n) : w n = 0 := by
    have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast h
    unfold w
    rw [weights]
    split
    · exact zero_mul _
    rw [hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]
    simp
  have he : ∑ n ∈ range (4*X), (piece (4*X) j s n:ℂ) * weights ψ X n *
        fourier (n:ℤ) x = ∑ m ∈ Icc 1 N, u m := by
    simp only [split_piece s (.inr i),mul_assoc]
    apply (rectangle (4*X) W hw f g w hw' (fun _ h => ⟨(band_mem h).1,(band_mem h).2.1⟩)).trans
    symm
    apply sum_subset (Icc_subset_Icc le_rfl hn')
    intro m hm hne
    have h := mem_Icc.mp hm
    have h0 : g m = 0 := by
      by_contra ha
      exact hne (mem_Icc.mpr ⟨h.1,hz m h.2 ha⟩)
    simp only [u,h0,Complex.ofReal_zero,zero_mul]
  have hL := logCost_pos hy
  have hS (m : ℕ) (h : m ∈ Icc 1 N) :
      ‖u m‖ ≤ B * logCost (4*X) * cap (2^b) (m • x) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc B]
    apply mul_le_mul (hf m (h2.trans hn')) _ (norm_nonneg _) hp.le
    exact flat_atom hψ hm hx h1 i hW x
  have hA : (N:ℝ) * 2^b ≤ (2:ℝ)^80 * (4*X) := by
    exact_mod_cast hN.trans (Nat.mul_le_mul_left _ hb.upper.le)
  have hD : (b+1:ℝ) ≤ (depth (4*X):ℝ) := by
    have h : b < depth (4*X) := by
      rcases i with i|⟨⟩
      · exact (s.2.1 i).isLt
      · exact s.2.2.isLt
    exact_mod_cast h
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hS).trans
  rw [← mul_sum,mul_assoc (B * logCost _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.le hL.le)
  apply (cap_sum hx hv hb.critical hk hn hn' b hA).trans
  have hH := height_pos (δ := δ) hx hv
  exact mul_le_mul_of_nonneg_right hD (by unfold height at *; positivity)

set_option maxRecDepth 4096 in
theorem flat_large (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : ProductBlock ψ X δ t J V P j s)
    (i : FlatIndex j) {B : ℝ} (hp : 0 < B)
    (hf : ∀ n ≤ 4*X, |rest s (.inr i) n| ≤ B)
    {N : ℕ} (hn : 0 < N) (hn' : N ≤ 4*X)
    (hN : N * width s (.inr i) ≤ 2^80 * length s)
    (hz : ∀ n ≤ 4*X, rest s (.inr i) n ≠ 0 → n ≤ N) :
    V ≤ loss (4*X) * (B * logCost (4*X) * (depth (4*X):ℝ) *
        (10*N + 4*((2:ℝ)^80 * (4*X) + 4*X) / height X δ V)) := by
  have hJ : 0 < (J.card:ℝ) := lt_trans (by positivity) hb.critical.2.1
  apply le_of_mul_le_mul_left _ hJ
  apply LE.le.trans hb.large
  rw [pairing,mul_left_comm (J.card:ℝ) (loss _)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _).le
  rw [← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  have hs := hb.block.2.1.trans_le (hb.block.2.2.2 k hk).2.2.1.1
  rw [norm_mul,direction_unit (norm_pos_iff.mp hs),one_mul]
  exact flat_point hψ hm hx hb i hp hf hn hn' hN hz hk

end HXEX19.Boxes
end

/- Goldbach19.FlatLength -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y j : ℕ} {δ η d V P : ℝ} {t : AddCircle (1:ℝ)}
  {J : Finset ℕ} {s : Shape (4*X) j}

private theorem logCost_bound (hd : 0 < d) (hY : 0 < Y) :
    logCost Y ≤ (1 + (2:ℝ)^d / d) * (Y:ℝ)^d := by
  have h1 : (1:ℝ) ≤ (Y:ℝ)^d := Real.one_le_rpow (by exact_mod_cast hY) hd.le
  apply (add_le_add h1 (Real.log_le_rpow_div (show 0 ≤ 2*(Y:ℝ) by positivity) hd)).trans_eq
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  ring

set_option maxRecDepth 4096 in
theorem flat_budget (hd : 0 < d) {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      loss (4*X) * (C * (↑(4*X:ℕ):ℝ)^(d/8) * logCost (4*X) * (depth (4*X):ℝ)) * R
        ≤ (X:ℝ)^d := by
  let b := d/8
  have hb : 0 < b := by unfold b; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨A,hA,ha⟩ := loss_bound hb
  let D := A * C * (1 + (2:ℝ)^b / b) * (1 + 1/b / Real.log 2) * R * ((4:ℝ)^b)^4
  have hp := (tendsto_rpow_atTop (show 0 < d/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.eventually (eventually_ge_atTop D))
  refine ⟨max 1 N,?_⟩
  intro X hX
  have hx : 0 < X := by omega
  have hx' : 0 < (X:ℝ) := by positivity
  have hy : 0 < 4*X := by omega
  have ht : D ≤ (X:ℝ)^(d/2) := hN X (by omega)
  have hu := mul_le_mul_of_nonneg_left (logCost_bound hb hy)
    (show 0 ≤ C * (↑(4*X:ℕ):ℝ)^b by positivity)
  have hv := mul_le_mul hu (depth_bound hb hy) (Nat.cast_nonneg _) (by positivity)
  have hlog := logCost_pos hy
  have hl := mul_le_mul (ha (4*X) hy) hv (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right hl hR.le).trans
  calc
    _ = D * ((X:ℝ)^b)^4 := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx'.le]
      unfold D
      ring
    _ ≤ (X:ℝ)^(d/2) * ((X:ℝ)^b)^4 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
      congr 1
      unfold b
      push_cast
      ring

theorem absorb_height {x : ℝ} (hx : 1 ≤ x) (hv : 0 < V)
    (hd : d ≤ 1/32) (hδ : 0 < δ) (hx' : 16 ≤ x^(1/32:ℝ))
    (hs : x^(11/16+δ/2) < 2*V) :
    2 * x^d * (x^(2+δ/4) / V^2) ≤ V := by
  have hp := zero_lt_one.trans_le hx
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 8)
  calc
    _ = 16 * x^d * x^(2+δ/4) := by ring
    _ ≤ x^(1/32:ℝ) * x^d * x^(2+δ/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' (by positivity)) (by positivity)
    _ ≤ (x^(11/16+δ/2))^3 := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith
    _ ≤ (2*V)^3 := pow_le_pow_left₀ (by positivity) hs.le _
    _ = _ := by ring

theorem flat_arithmetic {A D x W N L : ℝ} (hx : 0 < x) (hv : 0 < V)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hw : 0 ≤ W) (hL : 0 ≤ L)
    (hn : N * W ≤ D * L)
    (h : V ≤ A * (10*N + 4*(D * (4*x) + 4*x) / (V^2 / (x^(δ/4) * (4*x)))))
    (ha : A * (64*(D+1)) ≤ x^d)
    (hz : 2 * x^d * (x^(2+δ/4) / V^2) ≤ V) (he : 2*x^d ≤ x^η) :
    W * V ≤ L * x^η := by
  let Z := x^(2+δ/4) / V^2
  have heq : 4*(D * (4*x) + 4*x) / (V^2 / (x^(δ/4) * (4*x))) = 64*(D+1) * Z := by
    unfold Z
    rw [Real.rpow_add hx,Real.rpow_two,div_div_eq_mul_div]
    ring
  rw [heq] at h
  have hl : 10 * (N*W) ≤ 64*(D+1) * L := by
    linarith only [hn, mul_nonneg hD hL,hL]
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hf : W * V ≤ x^d * (L + W * Z) := calc
    _ ≤ W * (A * (10*N + 64*(D+1)*Z)) := mul_le_mul_of_nonneg_left h hw
    _ = A * (10 * (N*W) + 64*(D+1)*(W*Z)) := by ring
    _ ≤ A * (64*(D+1) * L + 64*(D+1)*(W*Z)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hl _) hA
    _ = A * (64*(D+1)) * (L + W*Z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)
  change 2 * x^d * Z ≤ V at hz
  apply le_trans _ (mul_le_mul_of_nonneg_left he hL)
  linarith only [hf,mul_le_mul_of_nonneg_left hz hw]

set_option maxRecDepth 4096 in

theorem flat_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ X : ℕ, N₀ ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      ProductBlock ψ X δ t J V P j s → ∀ i : FlatIndex j,
        (width s (.inr i):ℝ) * V ≤ (length s:ℝ) * (X:ℝ)^η := by
  let d : ℝ := min (η/2) (1/32)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨C,hC,hc⟩ := rest_bound (show 0 < d/8 by positivity)
  obtain ⟨N₁,h₁⟩ := flat_budget hd hC (show (0:ℝ) < 64*(2^80+1) by positivity)
  have ht := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 16))
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro X hX t J V P j s hb i
  have hx : 0 < X := by omega
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hv := hb.block.2.1
  have hJ : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_trans (by positivity) hb.critical.2.1))
  obtain ⟨k,hk⟩ := hJ
  have hh := hb.block.2.2.2 k hk
  have hd' : d ≤ 1/32 := min_le_right _ _
  have hx16 : 16 ≤ (X:ℝ)^d := h₂ X (by omega)
  have hz := absorb_height hx' hv hd' hδ
    (hx16.trans (Real.rpow_le_rpow_of_exponent_le hx' hd')) (hh.1.trans hh.2.2.1.2)
  obtain ⟨N,hn,hn',hNW,hZ⟩ := rest_range s hb.order hb.upper (.inr i)
  have hb' : 0 < C * (↑(4*X:ℕ):ℝ)^(d/8) := by positivity
  have hl := flat_large hψ hm hx hb i hb' (hc _ _ s _ hb.order) hn hn' hNW hZ
  rw [← mul_assoc (loss _),height] at hl
  have he : 2 * (X:ℝ)^d ≤ (X:ℝ)^η := calc
    _ ≤ (X:ℝ)^d * (X:ℝ)^d := mul_le_mul_of_nonneg_right (by linarith only [hx16]) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by positivity : 0 < (X:ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le hx' (by linarith [show d ≤ η/2 from min_le_left _ _])
  have hp := loss_pos (4*X)
  have hq := logCost_pos (show 0 < 4*X by positivity)
  exact flat_arithmetic (by positivity) hv (by positivity) (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hNW) hl (h₁ X (by omega)) hz he

end HXEX19.Boxes
end

/- Goldbach19.FlatCount -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y j : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)}
  {J : Finset ℕ} {s : Shape (4*X) j}

theorem length_of_widths {A B : ℝ} (s : Shape Y j) (hj : 1 ≤ j)
    (ha : ∀ i : Fin j, (width s (.inl i):ℝ) ≤ A)
    (hb : ∀ i : FlatIndex j, (width s (.inr i):ℝ) ≤ B) :
    (length s:ℝ) ≤ (A*B)^j := by
  have hb' : Fintype.card (FlatIndex j) = j := by
    simp only [FlatIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  have ht (ι : Type) [Fintype ι] (e : ι → Part j) (a : ℝ)
      (h : ∀ i, (width s (e i):ℝ) ≤ a) :
      (∏ i, (width s (e i):ℝ)) ≤ a^Fintype.card ι := by
    rw [← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
  have h₁ := ht _ .inl A ha
  have h₂ := ht _ .inr B hb
  rw [Fintype.card_fin] at h₁
  rw [hb'] at h₂
  change ((∏ i, width s i : ℕ):ℝ) ≤ _
  rw [Nat.cast_prod,Fintype.prod_sum_type,mul_pow]
  exact mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ ∏ i : Fin j,
    (width s (.inl i):ℝ)).trans h₁)

theorem flat_width (hx : 1 ≤ (X:ℝ)) (hx' : 8 ≤ (X:ℝ)^(3*δ/16))
    (hb : ProductBlock ψ X δ t J V P j s)
    (i : FlatIndex j)
    (hw : (width s (.inr i):ℝ)*V ≤ (length s:ℝ) * (X:ℝ)^(δ/16)) :
    (width s (.inr i):ℝ) ≤ (X:ℝ)^(5/16-δ/4) := by
  have hp := zero_lt_one.trans_le hx
  have hJ : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_trans (by positivity) hb.critical.2.1))
  obtain ⟨k,hk⟩ := hJ
  have hh := hb.block.2.2.2 k hk
  have hu : (length s:ℝ) ≤ 4*X := by exact_mod_cast hb.upper.le
  apply le_of_mul_le_mul_right _ (show 0 < (X:ℝ)^(11/16+δ/2) by positivity)
  calc
    _ ≤ (width s (.inr i):ℝ) * (2*V) :=
      mul_le_mul_of_nonneg_left (hh.1.trans hh.2.2.1.2).le (Nat.cast_nonneg _)
    _ ≤ 8 * X * (X:ℝ)^(δ/16) := by
      linarith only [hw, mul_le_mul_of_nonneg_right hu (show 0 ≤ (X:ℝ)^(δ/16) by positivity)]
    _ ≤ (X:ℝ)^(3*δ/16) * X * (X:ℝ)^(δ/16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' hp.le) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne', ← Real.rpow_add hp]
      congr 1
      ring

theorem three_factors (hδ : 0 < δ) (hx : 4 ≤ X)
    (hb : ProductBlock ψ X δ t J V P j s)
    (hf : ∀ i : FlatIndex j, (width s (.inr i):ℝ) ≤ (X:ℝ)^(5/16-δ/4)) :
    3 ≤ j := by
  have h : (4:ℝ) ≤ X := by exact_mod_cast hx
  have hx' : 1 ≤ (X:ℝ) := by linarith
  have hp := zero_lt_one.trans_le hx'
  have hs : (⌊Real.sqrt (4*X:ℕ)⌋₊:ℝ) ≤ X := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
    apply Real.sqrt_le_iff.mpr
    push_cast
    exact ⟨hp.le, by nlinarith⟩
  have ha (i : Fin j) : (width s (.inl i):ℝ) ≤ (X:ℝ)^(1/16:ℝ) :=
    (hb.restricted i).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hs (by norm_num))
  have hb' (i : FlatIndex j) : (width s (.inr i):ℝ) ≤ (X:ℝ)^(5/16:ℝ) :=
    (hf i).trans (Real.rpow_le_rpow_of_exponent_le hx' (by linarith))
  have hl := length_of_widths s (mem_Icc.mp hb.order).1 ha hb'
  rw [← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le] at hl
  by_contra! hj
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
  exact (not_le_of_gt hb.long) (hl.trans
    (Real.rpow_le_rpow_of_exponent_le hx' (by linarith only [hj',hδ])))

structure FlatBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop where
  product : ProductBlock ψ X δ t J V P j s
  order : 3 ≤ j
  localLength : ∀ i : FlatIndex j,
    (width s (.inr i):ℝ) * V ≤ (length s:ℝ) * (X:ℝ)^(δ/16)
  upper : ∀ i : FlatIndex j, (width s (.inr i):ℝ) ≤ (X:ℝ)^(5/16-δ/4)

def FlatCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P j (s : Shape (4*X) j), FlatBlock ψ X δ t J V P j s →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

theorem flat_of_products (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      ProductBlock ψ X δ t J V P j s → FlatBlock ψ X δ t J V P j s := by
  obtain ⟨N,hN⟩ := flat_eventually hψ hm (show 0 < δ/16 by positivity) hδ
  have ht := (tendsto_rpow_atTop (show 0 < 3*δ/16 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 8))
  refine ⟨max 4 (max N M),?_⟩
  intro X hX t J V P j s hb
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hs := hN X (by omega) t J V P j s hb
  have hf := fun i => flat_width hx (hM X (by omega)) hb i (hs i)
  exact ⟨hb,three_factors hδ (by omega) hb hf,hs,hf⟩

theorem products_iff_flat (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hδ : 0 < δ) :
    ProductCount ψ δ ↔ FlatCount ψ δ := by
  constructor
  · rintro ⟨K,hK,N,hN⟩
    exact ⟨K,hK,N,fun X hx t J V P j s hb => hN X hx t J V P j s hb.product⟩
  rintro ⟨K,hK,N,hN⟩
  obtain ⟨M,hM⟩ := flat_of_products hψ hm hδ
  exact ⟨K,hK,max N M,fun X hx t J V P j s hb =>
    hN X (by omega) t J V P j s (hM X (by omega) t J V P j s hb)⟩

end HXEX19.Boxes
end
