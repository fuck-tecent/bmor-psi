import Conjectures.Goldbach.ZwsCentral.Part06
import Conjectures.Goldbach.ZwsCentral.Part18
import Conjectures.Goldbach.ZwsCentral.Part30

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- BoxEnergy.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve
open scoped Classical

def charge (s : Finset ℕ) (a : ℕ → ℂ) := ∑ i ∈ s, ‖a i‖^2

theorem charge_nonneg (s : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ charge s a :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem charge_mono {s t : Finset ℕ} (h : s ⊆ t) (a : ℕ → ℂ) : charge s a ≤ charge t a :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem split_charge (s : Finset ℕ) (a : ℕ → ℂ) (y : ℕ → ℕ) (p : ℕ) :
    charge (before s y p) a + charge (after s y p) a = charge s a :=
  sum_filter_add_sum_filter_not s (fun d => y d < p) _

theorem prefix_energy (T : Finset ℕ+) (l : ℕ) (S U : Finset ℕ) (a b : ℕ → ℂ)
    (y : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ s ⊆ S, ∀ t ⊆ U, blockCost T l (rectangular s t a b) ≤
      C * (√(charge s a)*√(charge t b))) (k : ℕ)
    {s t : Finset ℕ} (hs : s ⊆ S) (ht : t ⊆ U)
    {x : ℕ} (hx : ∀ i ∈ t, x ≤ i ∧ i < x+2^k) :
    blockCost T l (prefixSum s t a b y) ≤ ((k:ℝ)+1)*C*(√(charge s a)*√(charge t b)) := by
  induction k generalizing s t x with
  | zero =>
    rw [prefix_single s t a b y (x:=x) (by intro i hi; have h := hx i hi; simp at h; omega)]
    refine (hr _ ((filter_subset _ _).trans hs) _ ht).trans ?_
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (charge_mono (filter_subset _ _) a)) (by positivity)) hC
  | succ k ih =>
    let p := x+2^k
    let s₁ := before s y p
    let s₂ := after s y p
    let t₁ := before t id p
    let t₂ := after t id p
    have hs₁ : s₁ ⊆ s := filter_subset _ _
    have hs₂ : s₂ ⊆ s := filter_subset _ _
    have ht₁ : t₁ ⊆ t := filter_subset _ _
    have ht₂ : t₂ ⊆ t := filter_subset _ _
    have h₁ := ih (hs₁.trans hs) (ht₁.trans ht) (x:=x) (fun i hi =>
      ⟨(hx i (ht₁ hi)).1,(mem_filter.mp hi).2⟩)
    have h₂ := ih (hs₂.trans hs) (ht₂.trans ht) (x:=p) (by
      intro i hi
      have h := (hx i (ht₂ hi)).2
      rw [pow_succ] at h
      have hh : ¬i < p := (mem_filter.mp hi).2
      unfold p at *
      omega)
    have h₃ := hr s₂ (hs₂.trans hs) t₁ (ht₁.trans ht)
    have hc : √(charge s₁ a)*√(charge t₁ b) + √(charge s₂ a)*√(charge t₂ b) ≤
        √(charge s a)*√(charge t b) := by
      rw [← split_charge s a y p, ← split_charge t b id p]
      exact sqrt_pair (charge_nonneg _ _) (charge_nonneg _ _) (charge_nonneg _ _) (charge_nonneg _ _)
    have hd : √(charge s₂ a)*√(charge t₁ b) ≤ √(charge s a)*√(charge t b) := by
      exact mul_le_mul (sqrt_le_sqrt (charge_mono hs₂ a))
        (sqrt_le_sqrt (charge_mono ht₁ b)) (by positivity) (by positivity)
    rw [prefix_split s t a b y p]
    refine (blockCost_add _ _ _ _).trans (add_le_add
      ((blockCost_add _ _ _ _).trans (add_le_add h₁ h₂)) h₃ |>.trans ?_)
    rw [← mul_add, Nat.cast_succ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hd hC)).trans_eq (by ring)


theorem sieve_charge (M R : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) :
    √(((2*(R:ℝ))^2 + 4*π*M) * ∑ i ∈ s, ‖a i‖^2) ≤
      4*(√(M:ℝ)+R)*√(charge s a) := by
  rw [sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_sqrt (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg M),
    mul_nonneg (sqrt_nonneg (M:ℝ)) (Nat.cast_nonneg R)]

theorem rectangle_energy {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s t : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : ∀ n ∈ s, n ≤ M) (ht : ∀ n ∈ t, n ≤ K) :
    blockCost T l (rectangular s t a b) ≤
      sieveConstant M K R l 1 * (√(charge s a)*√(charge t b)) := by
  refine (bilinear hR hl hT s t a b hM hK hs ht).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (sieve_charge M R s a) (sieve_charge K R t b)
      (by positivity) (by positivity)) (by positivity :
        0 ≤ (R:ℝ)*l.totient)).trans_eq ?_
  unfold sieveConstant
  ring

theorem product_energy {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : charge s a ≤ M*Z^2) (hb : charge (Icc 1 K) b ≤ K*Z^2)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    blockCost T l (productWindow s a b x y) ≤
    2*((Nat.log 2 K:ℕ)+2:ℝ)*sieveConstant M K R l 1 * ((√(M:ℝ)*Z)*(√(K:ℝ)*Z)) := by
  let C := sieveConstant M K R l 1
  have hC : 0 ≤ C := by unfold C sieveConstant; positivity
  have h (z : ℕ → ℕ) : blockCost T l (prefixSum s (Icc 1 K) a b z) ≤
      (((Nat.log 2 K:ℕ):ℝ)+2)*C*((√(M:ℝ)*Z)*(√(K:ℝ)*Z)) := by
    have hx : ∀ i ∈ Icc 1 K, 1 ≤ i ∧ i < 1+2^(Nat.log 2 K+1) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      omega
    refine (prefix_energy T l s (Icc 1 K) a b z hC ?_ (Nat.log 2 K+1)
      (Subset.refl _) (Subset.refl _) hx).trans ?_
    · exact fun t ht u hu => rectangle_energy hR hl hT t u a b hM hK
        (fun i hi => (mem_Icc.mp (hs (ht hi))).2) (fun i hi => (mem_Icc.mp (hu hi)).2)
    · rw [Nat.cast_add,Nat.cast_one,show ∀ i : ℝ, i+1+1=i+2 by intro; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha' := sqrt_le_sqrt ha
      have hb' := sqrt_le_sqrt hb
      rw [sqrt_mul (by positivity),sqrt_sq hz.le] at ha' hb'
      exact mul_le_mul ha' hb' (by positivity) (by positivity)
  rw [productWindow_eq s a b x y hxy]
  exact (blockCost_sub _ _ _ _).trans ((add_le_add (h y) (h x)).trans_eq (by unfold C; ring))

theorem energy_power {T : Finset ℕ+} {R l : ℕ} (hr : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : charge s a ≤ M*Z^2) (hb : charge (Icc 1 K) b ≤ K*Z^2)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K)
    {N : ℝ} (hn : 0 ≤ N) (hp : (M:ℝ)*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    (hlog : ((Nat.log 2 K:ℕ):ℝ)+2 ≤ Z) :
    blockCost T l (productWindow s a b x y) ≤
      (1/(l.totient:ℝ)) * (320*Z^3*N/Z^40) := by
  have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have h := saving_numeric (by positivity : 0 ≤ (M:ℝ)) (by positivity : 0 ≤ (K:ℝ))
    hn hr' hp hM hK hR hL
  refine (product_energy hr hl hT s a b hm hk hs hz ha hb x y hxy).trans ?_
  unfold sieveConstant
  calc
    _ = 32*Z^2*(((Nat.log 2 K:ℕ):ℝ)+2) *
        (Z^40*(√(M:ℝ)+R)*(√(K:ℝ)+R)*(√(M:ℝ)*√(K:ℝ))) /
        (Z^40*R*l.totient) := by field_simp; ring
    _ ≤ 32*Z^2*Z*(10*N*R)/(Z^40*R*l.totient) := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hlog (by positivity)) h (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

end SpectralChen.Boxes
end
end

-- BoxScale.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix Mixed Filter
open scoped Classical

structure Frame (N : ℕ) (Z W : ℝ) : Prop where
  hn : 16 ≤ N
  hz : 1000 ≤ Z
  hw : Z^500 ≤ W
  room : W^2000 ≤ N
  hR : ∀ q ∈ moduli N, W^80*(q:ℝ)^2 ≤ N
  ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ W
  hlog : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ Z
  hsum : (1+log N)^4 ≤ Z

variable {N : ℕ} {Z W : ℝ}

namespace Frame

theorem zpos (p : Frame N Z W) : 0 < Z := by linarith [p.hz]
theorem zone (p : Frame N Z W) : 1 ≤ Z := by linarith [p.hz]
theorem zw (p : Frame N Z W) : Z ≤ W :=
  (le_self_pow₀ p.zone (by decide : (500:ℕ) ≠ 0)).trans p.hw
theorem wone (p : Frame N Z W) : 1 ≤ W := p.zone.trans p.zw
theorem wpos (p : Frame N Z W) : 0 < W := p.zpos.trans_le p.zw
theorem npos (p : Frame N Z W) : 0 < N := (by have := p.hn; omega)
theorem tauN (p : Frame N Z W) : tau N ≤ W := p.ht N p.npos le_rfl
theorem hL (p : Frame N Z W) : 0 ≤ log N := log_nonneg (by exact_mod_cast p.npos)
theorem log_one (p : Frame N Z W) : 1+log N ≤ Z :=
  (le_self_pow₀ (by linarith [p.hL] : 1 ≤ 1+log N) (by decide : (4:ℕ) ≠ 0)).trans p.hsum

theorem log_two (p : Frame N Z W) : (1+log N)^2 ≤ Z :=
  (pow_le_pow_right₀ (by linarith [p.hL] : 1 ≤ 1+log N) (by decide : 2 ≤ 4)).trans p.hsum

theorem harmonic (p : Frame N Z W) :
    (∑ d ∈ Icc 1 N, 1 / (d.totient:ℝ)) ≤ Z := (totient_harmonic N).trans p.log_two

theorem logs_size (p : Frame N Z W) : ((logs N).card:ℝ) ≤ Z := by
  simp only [logs, card_range, Nat.cast_add, Nat.cast_one]
  linarith [p.hlog]

theorem tau_cut (p : Frame N Z W) {M : ℕ} (hM : M ≤ N) :
    (∑ n ∈ Icc 1 M, tau n ^ 2) ≤ M*Z := by
  have hz := p.zpos
  by_cases hm : M = 0
  · simp [hm]
  refine (tau_moment M 2).trans ?_
  have h₁ := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  have h₂ := log_le_log (by positivity : 0 < (M:ℝ)) (by exact_mod_cast hM : (M:ℝ) ≤ N)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (add_le_add_right h₂ 1) 4).trans p.hsum) (by positivity)

end Frame

def powerIndex (δ : ℝ) := min (δ/2000) Mixed.exponent

theorem power_pos {δ : ℝ} (hδ : 0 < δ) : 0 < powerIndex δ :=
  lt_min (by positivity) exponent_pos

theorem large_log_scale (D : ℕ) (hd : 10 ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      1000 ≤ (log N)^D ∧ ((Nat.log 2 N : ℕ):ℝ)+2 ≤ (log N)^D ∧
      (1+log N)^4 ≤ (log N)^D := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop (1000+(log 2)⁻¹))] with N hN
  change 1000+(log 2)⁻¹ ≤ log N at hN
  have hx : 0 < log 2 := log_pos (by norm_num)
  have hi : 0 < (log 2)⁻¹ := by positivity
  have hp : 1 ≤ log N := by linarith
  have h := Real.natLog_le_logb N 2
  rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at h
  have h₁ : 1+log N ≤ (log N)^2 := by nlinarith
  exact ⟨(by linarith : 1000 ≤ log N).trans (le_self_pow₀ hp (by omega)),
    (by nlinarith : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ (log N)^2).trans
      (pow_le_pow_right₀ hp (by omega)),
    (pow_le_pow_left₀ (by linarith) h₁ 4).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hp (by omega))⟩

theorem frame_eventually {δ : ℝ} (hδ : 0 < δ) (D : ℕ) (hd : 10 ≤ D) :
    ∀ᶠ N : ℕ in atTop, Frame N ((log N)^D) ((N:ℝ)^powerIndex δ) := by
  filter_upwards [large_log_scale D hd, tau_subpower (power_pos hδ),
    log_loss_eventually (D*500) one_pos (power_pos hδ),eventually_ge_atTop 16]
    with N h ht hg hn
  have hp : 1 ≤ (N:ℝ) := by norm_cast; omega
  have hL := log_nonneg hp
  have hi := min_le_right (δ/2000) Mixed.exponent
  refine ⟨hn,h.1,?_,?_,?_,ht,h.2.1,h.2.2⟩
  · rw [one_mul] at hg
    rw [← pow_mul]
    exact (pow_le_pow_left₀ hL (by linarith : log N ≤ 1+log N) _).trans hg
  · rw [← rpow_natCast _ 2000, ← rpow_mul (by positivity)]
    refine (rpow_le_rpow_of_exponent_le hp ?_).trans_eq (rpow_one _)
    unfold powerIndex
    push_cast
    unfold Mixed.exponent Wave.gap at hi ⊢
    linarith
  · intro q hq
    have hq' := mem_filter.mp hq
    have hx := pow_of_len (show 2 ≤ N by omega) (mem_Icc.mp hq'.1).1 hq'.2.2
    refine exponent_bound (by omega) hx ?_
    unfold powerIndex
    push_cast
    unfold Mixed.exponent Wave.gap at hi ⊢
    linarith

end SpectralChen.Boxes
end
end

-- ShapeBoxGain.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open Wave

def root (x y : ℝ) := response ratio (max (y/x) 0)
def gain (x y : ℝ) := x^2 * root x y

theorem root_pos (x y : ℝ) : 0 ≤ root x y :=
  response_nonneg ratio_ge (le_max_right _ _)

theorem gain_pos (x y : ℝ) : 0 ≤ gain x y :=
  mul_nonneg (sq_nonneg _) (root_pos _ _)

theorem gain_eq (x y : ℝ) :
    ratio * gain x y + gain x y * root x y * (5/6) = max (x*y) 0 := by
  rw [← scaled_positive_part]
  unfold gain root
  linarith only [congrArg (fun t => x^2*t) (response_eq ratio_ge (le_max_right (y/x) 0))]

theorem gain_upper (x y : ℝ) : gain x y ≤ |x| * |y| := by
  rw [← abs_mul]
  have h := max_le (le_abs_self (x*y)) (abs_nonneg _)
  linarith only [gain_eq x y,h,mul_nonneg (gain_pos x y) (root_pos x y),
    mul_nonneg (sub_nonneg.mpr ratio_ge) (gain_pos x y)]

theorem root_upper (x y : ℝ) : |x| * root x y ≤ |y| := by
  rcases eq_or_ne x 0 with h|h
  · simp [h]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr h)
  rw [← mul_assoc,← sq,sq_abs]
  exact gain_upper x y

theorem gain_le {x y u v C : ℝ} (hy : |y| ≤ C) (hu : |u| ≤ C) :
    gain x y - gain u v ≤ 2*C*(|x-u| + |y-v|) := by
  have hc := (abs_nonneg _).trans hy
  have hp := mul_nonneg hc (abs_nonneg (x-u))
  have hq := mul_nonneg hc (abs_nonneg (y-v))
  rcases le_total (gain x y) (gain u v) with hg|hg
  · linarith only [hg,hp,hq]
  rcases le_total (root u v) (root x y) with hr|hr
  · have hh := mul_le_mul hg hr (root_pos _ _) (gain_pos _ _)
    have hs := mul_nonneg (sub_nonneg.mpr ratio_ge) (sub_nonneg.mpr hg)
    have hb : max (x*y) 0 - max (u*v) 0 ≤ C*(|x-u| + |y-v|) := by
      refine (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
      rw [show x*y-u*v = y*(x-u)+u*(y-v) by ring,mul_add C]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    linarith only [hh,hs,hb,gain_eq x y,gain_eq u v,hp,hq]
  rcases le_total |x| |u| with ha|ha
  · have he : gain x y ≤ gain u v := by
      unfold gain
      apply mul_le_mul _ hr (root_pos _ _) (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    linarith only [he,hp,hq]
  have h₁ : gain x y - gain u v ≤ (|x|-|u|)*((|x|+|u|)*root x y) := by
    rw [← mul_assoc,show (|x|-|u|)*(|x|+|u|) = |x|^2-|u|^2 by ring,sq_abs,sq_abs]
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg u)]
  have h₂ : (|x|+|u|)*root x y ≤ 2*C := by
    linarith only [mul_le_mul_of_nonneg_right ha (root_pos x y),root_upper x y,hy]
  have h₃ := mul_le_mul ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub x u)) h₂
    (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (root_pos x y)) (abs_nonneg _)
  linarith only [h₁,h₃,hq]

theorem gain_lip {x y u v C : ℝ}
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hu : |u| ≤ C) (hv : |v| ≤ C) :
    |gain x y - gain u v| ≤ 2*C*(|x-u| + |y-v|) := by
  rw [abs_sub_le_iff]
  refine ⟨gain_le hy hu,?_⟩
  rw [abs_sub_comm x u,abs_sub_comm y v]
  exact gain_le hv hx

end SpectralChen.ShapeBox
end
end

-- ShapeBoxStable.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open Wave

abbrev Form := List ℝ → ℝ

structure Control (F : Form) (M : ℕ) (C : ℝ) : Prop where
  pos : 1 ≤ C
  size : ∀ l, l.length ≤ M → (∀ x ∈ l, 0 ≤ x) → |F l| ≤ C
  change : ∀ l, l.length < M → (∀ x ∈ l, 0 ≤ x) →
    ∀ x y, 0 ≤ x → 0 ≤ y → |F (x::l) - F (y::l)| ≤ C * |x-y|

structure Stable (F : Form) : Prop where
  perm : ∀ {l r : List ℝ}, l.Perm r → F l = F r
  prime : ∀ x, 4/5 ≤ x → F [x] = F [1]
  bound : ∀ M, ∃ C, Control F M C

variable {F G : Form} {M : ℕ} {C : ℝ}

theorem Control.weaken (h : Control F M C) {B : ℝ} (hb : C ≤ B) : Control F M B :=
  ⟨h.pos.trans hb,fun l hl hp => (h.size l hl hp).trans hb,
    fun l hl hp x y hx hy => (h.change l hl hp x y hx hy).trans
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))⟩

theorem Stable.const (a : ℝ) : Stable (fun _ => a) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun _ =>
    ⟨1+|a|,by have := abs_nonneg a; linarith,fun _ _ _ => by linarith,?_⟩⟩
  intro l hl hp x y hx hy
  simp only [sub_self,abs_zero]
  positivity

theorem Stable.combine (hf : Stable F) (hg : Stable G) (u : ℝ → ℝ → ℝ)
    (hu : ∀ c : ℝ, 1 ≤ c → ∃ b : ℝ, 1 ≤ b ∧
      (∀ x y, |x| ≤ c → |y| ≤ c → |u x y| ≤ b) ∧
      ∀ x y z t, |x| ≤ c → |y| ≤ c → |z| ≤ c → |t| ≤ c →
        |u x y - u z t| ≤ b * (|x-z| + |y-t|)) :
    Stable (fun l => u (F l) (G l)) := by
  refine ⟨fun h => by rw [hf.perm h,hg.perm h],
    fun x hx => by rw [hf.prime x hx,hg.prime x hx],?_⟩
  intro n
  obtain ⟨c,hc⟩ := hf.bound n
  obtain ⟨d,hd⟩ := hg.bound n
  let s := max c d
  have h₁ := hc.weaken (le_max_left c d)
  have h₂ := hd.weaken (le_max_right c d)
  have hs : 1 ≤ s := h₁.pos
  obtain ⟨b,hb,hval,hsub⟩ := hu s hs
  have hb' : 0 ≤ b := by linarith
  have he : b ≤ b*(s+s) := le_mul_of_one_le_right hb' (by linarith)
  refine ⟨_,hb.trans he,fun l hl hp =>
    (hval _ _ (h₁.size l hl hp) (h₂.size l hl hp)).trans he,?_⟩
  intro l hl hp x y hx hy
  have hx' : ∀ t ∈ x::l, 0 ≤ t := by simpa using And.intro hx hp
  have hy' : ∀ t ∈ y::l, 0 ≤ t := by simpa using And.intro hy hp
  have hax : (x::l).length ≤ n := hl
  have hay : (y::l).length ≤ n := hl
  refine (hsub _ _ _ _ (h₁.size _ hax hx') (h₂.size _ hax hx')
    (h₁.size _ hay hy') (h₂.size _ hay hy')).trans ?_
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (h₁.change l hl hp x y hx hy) (h₂.change l hl hp x y hx hy)) hb'

theorem Stable.add (hf : Stable F) (hg : Stable G) :
    Stable (fun l => F l + G l) := by
  apply hf.combine hg (·+·)
  intro c hc
  refine ⟨c+c,by linarith,fun x y hx hy => (abs_add_le _ _).trans (add_le_add hx hy),?_⟩
  intro x y z t _ _ _ _
  rw [show x+y-(z+t) = (x-z)+(y-t) by ring]
  exact (abs_add_le _ _).trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem Stable.mul (hf : Stable F) (hg : Stable G) :
    Stable (fun l => F l * G l) := by
  apply hf.combine hg (·*·)
  intro c hc
  have hn : 0 ≤ c := by linarith
  have hp : c ≤ c*c := le_mul_of_one_le_left hn hc
  refine ⟨c*c,hc.trans hp,fun x y hx hy => ?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hn
  intro x y z t _ hy hz _
  rw [show x*y-z*t = y*(x-z)+z*(y-t) by ring,mul_add (c*c)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hy.trans hp) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hz.trans hp) (abs_nonneg _))

theorem Stable.square (hf : Stable F) : Stable (fun l => F l ^ 2) := by
  simp only [sq]
  exact hf.mul hf

theorem Stable.scale (hf : Stable F) (b : ℝ) : Stable (fun l => b * F l) :=
  (Stable.const b).mul hf

theorem Stable.gain (hf : Stable F) (hg : Stable G) :
    Stable (fun l => ShapeBox.gain (F l) (G l)) := by
  apply hf.combine hg ShapeBox.gain
  intro c hc
  have hn : 0 ≤ c := by linarith
  refine ⟨2*c+c*c,by nlinarith,fun x y hx hy => ?_,?_⟩
  · rw [abs_of_nonneg (gain_pos _ _)]
    exact (gain_upper _ _).trans ((mul_le_mul hx hy (abs_nonneg _) hn).trans (by linarith))
  intro x y z t hx hy hz ht
  exact (gain_lip hx hy hz ht).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

theorem Stable.part (hf : Stable F) : Stable (fun l => max (F l) 0) := by
  apply hf.combine (Stable.const 0) (fun x _ => max x 0)
  intro c hc
  refine ⟨c,hc,fun x y hx _ => ?_,?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hx) (by linarith)
  intro x y z t _ _ _ _
  exact (abs_max_sub_max_le_abs _ _ _).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_mul_of_one_le_left (by positivity) hc))

theorem Stable.cut (hf : Stable F) (k : ℕ) :
    Stable (fun l => if k ≤ l.length then F l else 0) := by
  refine ⟨fun h => by rw [h.length_eq,hf.perm h],
    fun x hx => by rw [hf.prime x hx]; rfl,?_⟩
  intro n
  obtain ⟨c,hc⟩ := hf.bound n
  have hp := zero_le_one.trans hc.pos
  refine ⟨c,hc.pos,fun l hl h => ?_,fun l hl h x y hx hy => ?_⟩
  · split
    · exact hc.size _ hl h
    · simpa
  simp only [List.length_cons]
  split
  · exact hc.change _ hl h _ _ hx hy
  · simp only [sub_self,abs_zero]; positivity

end SpectralChen.ShapeBox
end
end

-- ShapeBoxProfiles.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix
open scoped Classical

def Regular (f : ℝ → ℝ) (c : ℝ) : Prop :=
  (∀ t ≤ 1, |f t| ≤ c) ∧ ∀ x y, x ≤ 1 → y ≤ 1 → |f x - f y| ≤ c * |x-y|

theorem regular_diff {f : ℝ → ℝ} (hf : Regular f 2)
    (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) :
    Regular (diff f l) (2^(l.length+1)) := by
  induction l with
  | nil => simpa [diff] using hf
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hb,hl⟩ := ih h.2
    simp only [List.length_cons,pow_succ _ (l.length+1),diff]
    constructor
    · intro t ht
      refine (abs_sub _ _).trans ?_
      linarith only [hb t ht,hb (t-x) (by linarith [h.1])]
    intro t u ht hu
    rw [show diff f l t - diff f l (t-x) - (diff f l u - diff f l (u-x)) =
      diff f l t - diff f l u - (diff f l (t-x) - diff f l (u-x)) by ring]
    refine (abs_sub _ _).trans ?_
    have hs := hl (t-x) (u-x) (by linarith [h.1]) (by linarith [h.1])
    rw [sub_sub_sub_cancel_right] at hs
    linarith only [hs,hl t u ht hu]

theorem stable_diff {f : ℝ → ℝ} (hf : Regular f 2) (hz : ∀ x ≤ 0, f x = 0)
    {t : ℝ} (ht : t ≤ 4/5) : Stable (fun l => diff f l t) := by
  refine ⟨fun h => diff_perm _ h _,fun x hx => ?_,fun n => ?_⟩
  · simp only [diff,hz (t-x) (by linarith),hz (t-1) (by linarith)]
  refine ⟨2^(n+1),one_le_pow₀ (by norm_num),fun l hl hp => ?_,fun l hl hp x y hx hy => ?_⟩
  · exact ((regular_diff hf l hp).1 t (by linarith)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  simp only [diff,sub_sub_sub_cancel_left]
  have he := (regular_diff hf l hp).2 (t-y) (t-x) (by linarith) (by linarith)
  rw [sub_sub_sub_cancel_left] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _))

theorem small_ramp (x : ℝ) (hx : x ≤ 1) : |ramp x| ≤ 1 := by
  rw [abs_of_nonneg (ramp_nonneg _)]
  exact max_le hx zero_le_one

theorem stable_X {t : ℝ} (ht : t ≤ 4/5) : Stable (fun l => X l t) := by
  apply stable_diff (f:=ramp) _ (fun _ h => ramp_neg h) ht
  constructor
  · exact fun x hx => (small_ramp x hx).trans (by norm_num)
  intro x y _ _
  exact (abs_max_sub_max_le_abs x y 0).trans (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))

theorem stable_Y {t : ℝ} (ht : t ≤ 4/5) : Stable (fun l => Y l t) := by
  apply stable_diff (f:=fun x => ramp x ^ 2) _ (fun _ h => by simp [ramp_neg h]) ht
  constructor
  · intro x hx
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (small_ramp x hx) 2).trans (by norm_num)
  intro x y hx hy
  rw [sq_sub_sq,abs_mul]
  apply mul_le_mul _ (abs_max_sub_max_le_abs x y 0) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans (by linarith only [small_ramp x hx,small_ramp y hy])

theorem stable_A : Stable A := by
  simp only [show A = fun l => (Real.sqrt a)⁻¹ * X l a by ext; rw [A,div_eq_inv_mul]]
  exact (stable_X (by norm_num [a])).scale _

theorem stable_B : Stable B := by
  simp only [show B = fun l => (Real.sqrt a)⁻¹ * X l b by ext; rw [B,div_eq_inv_mul]]
  exact (stable_X (by norm_num [b,gap])).scale _

theorem stable_V : Stable V := by
  have h : e ≤ 4/5 := by norm_num [e,gap]
  have h' : c ≤ 4/5 := by norm_num [c]
  rw [show V = fun l => (Real.sqrt c)⁻¹ * ((alpha-beta*e)*X l e +
    beta/2 * Y l e + (-j)*X l c) by ext; rw [V,rawV,div_eq_inv_mul]; ring]
  exact ((((stable_X h).scale _).add ((stable_Y h).scale _)).add
    ((stable_X h').scale _)).scale _

def linear (l : List ℝ) := if 3 ≤ l.length then gain (A l) (B l) else 0
def paid (l : List ℝ) :=
  (if 3 ≤ l.length then max (A l * B l) 0 else 0) + (1-ratio) * linear l
def high (l : List ℝ) := if 4 ≤ l.length then V l ^ 2 else 0

theorem stable_linear : Stable linear := (stable_A.gain stable_B).cut 3
theorem stable_paid : Stable paid :=
  (((stable_A.mul stable_B).part).cut 3).add (stable_linear.scale _)
theorem stable_high : Stable high := stable_V.square.cut 4

def sample (i : ℕ) (f : Form) := restrictTo i (fun N m => f (lengths N m))

theorem sample_linear (i : ℕ) : sample i linear = gTest i := by
  funext N m
  simp only [sample,gTest,restrictTo]
  split
  next h =>
    simp only [linear,lengths,List.length_map,h.1.dedup,reflectedWaves,WaveData.G,WaveData.h,
      WaveData.ratio,gain,root]
    split <;> simp [response]
  rfl

theorem sample_high (i : ℕ) : sample i high = highTest i := by
  funext N m
  simp only [sample,highTest,restrictTo]
  split
  next h => simp only [high,lengths,List.length_map,h.1.dedup,reflectedWaves]
  rfl

theorem sample_paid (i : ℕ) : sample i paid = costTest i := by
  funext N m
  have he := congrFun (congrFun (sample_linear i) N) m
  simp only [sample,costTest,gTest,restrictTo] at he ⊢
  split
  next h =>
    simp only [h,ite_true] at he
    have hs : 1 ≤ (reflectedWaves N).s := ratio_ge
    have hc := (reflectedWaves N).calibrated m hs
    rw [paid,he]
    have hex : (if 3 ≤ (lengths N m).length then max (A (lengths N m)*B (lengths N m)) 0
      else 0) = (reflectedWaves N).excess m := by
      simp only [WaveData.excess,WaveData.F,reflectedWaves,lengths,List.length_map,h.1.dedup]
    rw [hex,← hc]
    change ratio * _ + _ + (1-ratio) * _ = _
    ring
  rfl

end SpectralChen.ShapeBox
end
end

-- SamplingSections.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Filter Shape ShapeBox MeasureTheory
open scoped Classical Topology

def layerMean (F : Form) (j n N : ℕ) :=
  normFactor N 1 * ∑ m ∈ pool n N 1, sample j F N m

def layerFunction (F : Form) (j n : ℕ) (r : Stream) :=
  if (n,r) ∈ compactSet j then liftShape 1 F (n,r) else 0

def LayerLaw : Prop :=
  ∀ (F : Form), Stable F → ∀ j n : ℕ, n ≤ j →
    Integrable (layerFunction F j n) (cube n) ∧
    Tendsto (layerMean F j n) atTop (𝓝 (∫ r, layerFunction F j n r ∂cube n))


def ExtraLayerLaw : Prop :=
  ∀ (F : Form), Stable F → ∀ j n : ℕ, n ≤ j →
    Integrable (layerFunction F j n) (cube (n+1)) ∧
    Tendsto (layerMean F j n) atTop (𝓝 (∫ r, layerFunction F j n r ∂cube (n+1)))

end SpectralChen.Sampling
end
end

-- SamplingValid.lean
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Classical Topology

def Good : ℕ → ℕ → ℕ → Stream → Prop
  | 0,N,d,r => finalPrime N d (r 0) ∈ lastPrimes N d
  | n+1,N,d,r =>
      nextPrime N d (r 0) ∈ options N d ∧ Good n N (d*nextPrime N d (r 0)) (rest r)

def marks (n N d : ℕ) (r : Stream) := (draws n N d r).map (Wave.len N)

variable {n N d : ℕ} {r : Stream}

lemma marks_nonneg (n N d : ℕ) (r : Stream) : ∀ x ∈ marks n N d r, 0 ≤ x := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact Wave.len_nonneg _ _

theorem good_of_score (h : score n N d r ≠ 0) : Good n N d r := by
  induction n generalizing d r with
  | zero =>
    rw [Good]
    rcases pick_cases (lastPrimes N d) (fun _ => 1) (r 0) with hp|hp
    · exact (h (by rw [score,finalPrime,ite_eq_left hp])).elim
    exact hp.1
  | succ n ih =>
    rw [Good]
    rcases pick_cases (options N d) bias (r 0) with hp|hp
    · exact (h (by simp only [score,draws,nextPrime,hp,List.prod_cons,zero_mul,
        Nat.cast_zero,log_zero,div_zero])).elim
    exact ⟨hp.1,ih fun h₀ => h (by rw [score,h₀,mul_zero,zero_div])⟩

theorem Good.factor (h : Good n N d r) :
    (draws n N d r).prod ∈ pool n N d ∧
    ((draws n N d r).prod).primeFactorsList.Perm (draws n N d r) := by
  induction n generalizing d r with
  | zero =>
    rw [Good] at h
    simp only [draws,List.prod_singleton,pool_zero]
    exact ⟨h,by rw [Nat.primeFactorsList_prime (Finset.mem_filter.mp h).2.1]⟩
  | succ n ih =>
    rw [Good] at h
    obtain ⟨hm,he⟩ := ih h.2
    obtain ⟨hx,hp⟩ := pool_perm h.1 hm
    simp only [draws,List.prod_cons]
    exact ⟨hp,hx.trans (he.cons _)⟩

theorem Good.log_length (h : Good n N d r) :
    (marks n N d r).sum = Wave.len N (draws n N d r).prod := by
  apply Wave.sum_len_prod
  exact fun _ hp => Nat.pos_of_mem_primeFactorsList (h.factor.2.mem_iff.mpr hp)

theorem Good.sample_eq (h : Good n N d r) {F : Form} (hf : Stable F) {j : ℕ} (hj : n ≤ j) :
    sample j F N (draws n N d r).prod =
      if ∀ x ∈ marks n N d r, 1/((j:ℝ)+2) ≤ x then F (marks n N d r) else 0 := by
  obtain ⟨hm,hp⟩ := h.factor
  obtain ⟨_,hnd,hc,_⟩ := Finset.mem_filter.mp hm
  have ht : compactRow j N (draws n N d r).prod ↔
      ∀ x ∈ marks n N d r, 1/((j:ℝ)+2) ≤ x := by
    refine ⟨fun h x hx => ?_,fun hh => ⟨hnd,by omega,fun p hh' => ?_⟩⟩
    · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
      exact h.2.2 _ (hp.mem_iff.mpr hp')
    · exact hh _ (List.mem_map.mpr ⟨_,hp.mem_iff.mp hh',rfl⟩)
  simp only [sample,Matrix.restrictTo,ht,Wave.lengths,hnd.dedup]
  exact if_congr Iff.rfl (hf.perm (hp.map _)) rfl

theorem exact_mean (n : ℕ) {N d : ℕ} (hN : 1 < N) (hd : 0 < d) (F : ℕ → ℝ) :
    (∫ r, readout n N d F r ∂cube (n+1)) = normFactor N d * ∑ m ∈ pool n N d, F m := by
  induction n generalizing d F with
  | zero => rw [pool_zero,draw_terminal]
  | succ n ih =>
    rw [draw_step,← pool_rec n hN hd F]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ih (Nat.mul_pos hd ((option_mem.mp hp).1.pos))]
    rfl

end SpectralChen.Sampling
end
end

-- SamplingTracks.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Filter ShapeBox
open scoped Topology

inductive Tracks : (ℕ → List ℝ) → List ℝ → Prop
  | nil : Tracks (fun _ => []) []
  | cons {x : ℕ → ℝ} {y : ℝ} {l : ℕ → List ℝ} {k : List ℝ}
      (hx : Tendsto x atTop (𝓝 y)) (hl : Tracks l k) :
      Tracks (fun N => x N :: l N) (y::k)

namespace Tracks

variable {l : ℕ → List ℝ} {k : List ℝ}

theorem length (h : Tracks l k) (N : ℕ) : (l N).length = k.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem sum (h : Tracks l k) :
    Tendsto (fun N => (l N).sum) atTop (𝓝 k.sum) := by
  induction h with
  | nil => exact tendsto_const_nhds
  | cons hx _ ih => exact hx.add ih

theorem good (h : Tracks l k) {a : ℝ} (ha : a ∉ k) :
    ∀ᶠ N in atTop, (∀ x ∈ l N, a ≤ x) ↔ (∀ x ∈ k, a ≤ x) := by
  induction h with
  | nil => exact Eventually.of_forall fun _ => Iff.rfl
  | @cons x y l k hx _ ih =>
    simp only [List.mem_cons,not_or] at ha
    have he : ∀ᶠ N in atTop, a ≤ x N ↔ a ≤ y := by
      rcases lt_or_gt_of_ne ha.1 with ht|ht
      · filter_upwards [hx.eventually (lt_mem_nhds ht)] with N hN
        exact iff_of_true hN.le ht.le
      · filter_upwards [hx.eventually (gt_mem_nhds ht)] with N hN
        exact iff_of_false hN.not_ge ht.not_ge
    filter_upwards [he,ih ha.2] with N h₁ h₂
    simp only [List.forall_mem_cons,h₁,h₂]

private theorem test_control (h : Tracks l k) {F : Form} {C : ℝ}
    (hc : Control F k.length C) (hf : ∀ {l r : List ℝ}, l.Perm r → F l = F r)
    (hpos : ∀ N, ∀ x ∈ l N, 0 ≤ x) :
    Tendsto (fun N => F (l N)) atTop (𝓝 (F k)) := by
  induction h generalizing F with
  | nil => exact tendsto_const_nhds
  | @cons x y l k hx hl ih =>
    have hx₀ (N) := hpos N _ List.mem_cons_self
    have hy : 0 ≤ y := ge_of_tendsto hx (Eventually.of_forall hx₀)
    have hl₀ (N) : ∀ t ∈ l N, 0 ≤ t :=
      fun _ ht => hpos N _ (List.mem_cons_of_mem _ ht)
    have hs : Control (fun r => F (y::r)) k.length C := by
      refine ⟨hc.pos,fun r hr hp => ?_,fun r hr hp u v hu hv => ?_⟩
      · exact hc.size _ (Nat.succ_le_succ hr) (List.forall_mem_cons.mpr ⟨hy,hp⟩)
      rw [hf (List.Perm.swap u y r),hf (List.Perm.swap v y r)]
      exact hc.change (y::r) (Nat.succ_lt_succ hr) (List.forall_mem_cons.mpr ⟨hy,hp⟩) _ _ hu hv
    have ht := ih hs (fun he => hf (he.cons _)) hl₀
    have hd : Tendsto (fun N => C * |x N - y|) atTop (𝓝 0) := by
      simpa using ((hx.sub (tendsto_const_nhds (x:=y))).abs.const_mul C)
    have he : Tendsto (fun N => F (x N :: l N) - F (y :: l N)) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ hd
      intro N
      rw [Real.norm_eq_abs]
      exact hc.change _ (by rw [hl.length,List.length_cons]; omega) (hl₀ N)
        _ _ (hx₀ N) hy
    simpa only [sub_add_cancel,zero_add] using he.add ht

theorem test (h : Tracks l k) {F : ShapeBox.Form} (hf : ShapeBox.Stable F)
    (hpos : ∀ N, ∀ x ∈ l N, 0 ≤ x) :
    Tendsto (fun N => F (l N)) atTop (𝓝 (F k)) := by
  obtain ⟨C,hc⟩ := hf.bound k.length
  exact h.test_control hc hf.perm hpos

end Tracks
end SpectralChen.Sampling
end
end
