import Mathlib
import Conjectures.Goldbach.Ogp02GowersLong.Induction

/- Window localization using the cube and energy identities of Ogp02GowersLong. -/

noncomputable section
namespace AllWindows
open OGPLongProof.High Finset
open scoped Classical BigOperators

variable {N : ℕ} [NeZero N]

def cut (H : ℕ) (x : ZMod N) : ℂ :=
  if 1 ≤ x.val ∧ x.val ≤ H then 1 else 0

def varSum (w : ZMod N → ℂ) := ∑ x, ‖w (x+1) - w x‖

omit [NeZero N] in
theorem cut_one (H : ℕ) (x : ZMod N) : ‖cut H x‖ ≤ 1 := by
  unfold cut
  split <;> simp

theorem cut_var {H : ℕ} (hn : H + 1 < N) :
    varSum (cut (N := N) H) ≤ 2 := by
  let d := fun (z x : ZMod N) => if x = z then (1:ℝ) else 0
  have hsum (z : ZMod N) : ∑ x, d z x = 1 := by simp [d]
  calc
    _ ≤ ∑ x : ZMod N, (d 0 x + d H x) := by
      refine sum_le_sum fun x _ => ?_
      have hx := x.val_lt
      have hval : (x+1).val = if x.val + 1 < N then x.val + 1 else 0 := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega)]
        split
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [show x.val + 1 = N by omega, Nat.mod_self]
      have h0 : x = 0 ↔ x.val = 0 := by simp
      have hh : x = (H : ZMod N) ↔ x.val = H := by
        rw [← ZMod.val_injective N |>.eq_iff, ZMod.val_natCast_of_lt (by omega : H < N)]
      simp only [cut, d, hval, h0, hh]
      split_ifs <;> first | omega | norm_num
    _ = 2 := by rw [sum_add_distrib, hsum, hsum]; norm_num

theorem var_shift (w : ZMod N → ℂ) (t : ℕ) :
    ∑ x, ‖w x - w (x+t)‖ ≤ t * varSum w := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : ∑ x : ZMod N, ‖w (x+t) - w (x+t+1)‖ = varSum w := by
      refine Fintype.sum_equiv (Equiv.addRight (t : ZMod N)) _ _ fun x => ?_
      exact norm_sub_rev _ _
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih h.le)
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← add_assoc]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem corr_approx {K : ℕ} (hk : 0 < K) {g w : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {e : ℝ} (he : ∀ t ∈ range K, (t : ℝ) * varSum w ≤ e * N) :
    ‖(𝔼 x, g x * w x) - (𝔼 x, g x * shortAv K w x)‖ ≤ e := by
  simp only [shortAv, mul_expect]
  rw [expect_comm (univ : Finset (ZMod N)) (range K)]
  conv_lhs => arg 1; lhs; rw [← expect_const (nonempty_range_iff.mpr hk.ne') (𝔼 x, g x * w x)]
  rw [← expect_sub_distrib]
  refine av_le (nonempty_range_iff.mpr hk.ne') fun t ht => ?_
  rw [← expect_sub_distrib]
  refine (tri _ _).trans ?_
  rw [expect_eq_sum_div_card, card_univ, ZMod.card,
    div_le_iff₀ (by exact_mod_cast NeZero.pos N : (0:ℝ) < N)]
  refine le_trans ?_ ((var_shift w t).trans (he t ht))
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg x)

end AllWindows
end

noncomputable section
namespace AllWindows
open OGPLongProof OGPLongProof.High Finset
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N]

theorem full_var {w : ZMod N → ℂ} (hw : ∀ x, ‖w x‖ ≤ 1)
    (s : ℕ) (h : Fin s → ZMod N) :
    varSum (fun x => full s w x h) ≤ 2^s * varSum w := by
  induction s with
  | zero => simp [full]
  | succ s ih =>
    let W := fun x => full s w x (Fin.tail h)
    have hb (x) : ‖W x‖ ≤ 1 := full_one hw _ _ _
    let D := fun x => ‖W (x+1) - W x‖
    have he : ∑ x, D (x + h 0) = varSum W :=
      Fintype.sum_equiv (Equiv.addRight (h 0)) _ _ fun _ => rfl
    calc
      _ ≤ ∑ x, (D x + D (x + h 0)) := by
        refine sum_le_sum fun x _ => ?_
        change ‖W (x+1) * star (W (x+1+h 0)) - W x * star (W (x+h 0))‖ ≤ _
        rw [add_right_comm x 1 (h 0)]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (W x * star (W (x+h 0+1))) _).trans ?_
        rw [← sub_mul, ← mul_sub, ← star_sub, norm_mul, norm_mul, norm_star, norm_star]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hb _))
          (mul_le_of_le_one_left (norm_nonneg _) (hb _))
      _ = 2 * varSum W := by rw [sum_add_distrib, he, two_mul]; rfl
      _ ≤ _ := by rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)

omit [NeZero N] in
theorem full_product (f w : ZMod N → ℂ) (s : ℕ) (x : ZMod N) (h : Fin s → ZMod N) :
    full s (fun y => f y * w y) x h = full s f x h * full s w x h := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [full, ih, star_mul']; ring

theorem energy_upper {s K : ℕ} (hs : 1 ≤ s) (hk : 0 < K) (hkn : K ≤ N)
    (f : ZMod N → ℂ) :
    (𝔼 h : Fin s → ZMod N, energy K 1 (fun x => full s f x h)) ≤
      ((N:ℝ)/K)*‖cube (s+1) f‖ := by
  have hh₀ : 0 ≤ 𝔼 h : Fin s → ZMod N, energy K 1 (fun x => full s f x h) :=
    expect_nonneg fun _ _ => energy_nonneg _ _ _
  rw [← Complex.norm_of_nonneg hh₀,expansion,cube_norm_delta hs]
  refine (tri _ _).trans (expect_le (nonempty_range_iff.mpr hk.ne') (fun i _ => ?_))
  exact (tri _ _).trans (jump_extend (q := 1) (by decide) (by simpa) i
    (fun y => ‖cube s (delta y f)‖) (fun y => norm_nonneg _))

theorem localized {s H : ℕ} (hs : 1 ≤ s) (hn : H + 1 < N)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (hl : a ≤ ‖cube (s+1) (fun x => f x * cut H x)‖) :
    a^2 ≤ (16 * 2^(s+1)) * ‖cube (s+1) f‖ := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have ha1 : a ≤ 1 := hl.trans (av_one fun x _ => av_one fun h _ =>
    full_one (fun y => bound_mul (hf y) (cut_one H y)) _ x h)
  let B : ℝ := 2^(s+1)
  have hb : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hb0 : 0 < B := by linarith
  let K := ⌈a * N / (4*B)⌉₊
  have hk : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hkn : K ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  have hk' : (N:ℝ)/K * a ≤ 4*B := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity), mul_comm (N:ℝ), mul_comm (4*B)]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have ht (h : Fin s → ZMod N) :
      ‖𝔼 x, full s (fun y => f y * cut H y) x h‖^2 ≤
      a/2 + 2 * energy K 1 (fun x => full s f x h) := by
    let g := fun x => full s f x h
    let w := fun x => full s (cut H) x h
    have hw (x) : ‖w x‖ ≤ 1 := full_one (cut_one H) _ _ _
    have hv : varSum w ≤ B :=
      (full_var (cut_one H) s h).trans (by
        unfold B
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (cut_var hn) (by positivity))
    have he (t) (ht : t ∈ range K) : (t:ℝ)*varSum w ≤ a/4 * N := by
      have ht' := Nat.lt_ceil.mp (mem_range.mp ht)
      have hj := (lt_div_iff₀ (by positivity)).mp ht'
      exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (by linarith)
    have hx := corr_approx hk (g := g) (fun x => full_one hf s x h) he
    have hy := energy_shift K (f := g) hw
    have hz := norm_le_norm_sub_add (𝔼 x, g x * w x) (𝔼 x, g x * shortAv K w x)
    simp_rw [full_product]
    change ‖𝔼 x, g x * w x‖^2 ≤ a/2 + 2 * energy K 1 g
    nlinarith [sq_nonneg (‖𝔼 x, g x * shortAv K w x‖ - a/4),
      pow_le_pow_left₀ (norm_nonneg _) (hz.trans (add_le_add hx le_rfl)) 2]
  rw [cube_real, Complex.norm_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _)] at hl
  have hh := hl.trans (expect_le_expect (fun h _ => ht h))
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at hh
  have hh' := hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (energy_upper hs hk hkn f) (by norm_num : (0:ℝ) ≤ 2)))
  change a^2 ≤ 16 * B * _
  linarith only [mul_le_mul_of_nonneg_right hh' ha.le,
    mul_le_mul_of_nonneg_right hk' (norm_nonneg (cube (s+1) f))]

end AllWindows
end

noncomputable section
namespace AllWindows
open OGPLongProof OGPLongProof.High Finset
open scoped Classical BigOperators

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem full_move (f : ZMod N → ℂ) (z : ZMod N) (s : ℕ) (x : ZMod N) (h : Fin s → ZMod N) :
    full s (fun y => f (y+z)) x h = full s f (x+z) h := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    simp only [full, ih]
    rw [add_right_comm x (h 0) z]

theorem cube_move (f : ZMod N → ℂ) (z : ZMod N) (s : ℕ) :
    cube s (fun y => f (y+z)) = cube s f := by
  unfold cube
  simp_rw [full_move]
  exact translate z (fun y => 𝔼 h, full s f y h)

omit [NeZero N] in
theorem zero_move {M x H : ℕ} (hend : x + H ≤ M) (hn : M < N) (f : ℕ → ℂ) :
    zeroMod (R := N) H (fun j => f (x+j)) =
      fun y : ZMod N => zeroMod M f (y+(x:ZMod N)) * cut H y := by
  funext y
  unfold zeroMod cut
  by_cases h : 1 ≤ y.val ∧ y.val ≤ H
  · have hx : (x : ZMod N).val = x := ZMod.val_natCast_of_lt (by omega)
    have hv : (y+x).val = y.val+x := by
      rw [ZMod.val_add_of_lt (by omega),hx]
    rw [ite_eq_left h, ite_eq_left h, mul_one, hv, ite_eq_left (by omega), add_comm y.val x]
  · simp [h]

def mass (s : ℕ) (η r : ℝ) := η^(2^s:ℕ) / ((5*((s:ℝ)+1))*r)^(s+1)

def level (s : ℕ) (η r : ℝ) := (mass s η r)^2 / (16*2^s)

theorem mass_pos (s : ℕ) {η r : ℝ} (hp : 0 < η) (hr : 0 < r) : 0 < mass s η r := by
  unfold mass
  positivity

theorem level_pos (s : ℕ) {η r : ℝ} (hp : 0 < η) (hr : 0 < r) : 0 < level s η r := by
  have := mass_pos s hp hr
  unfold level
  positivity

theorem lift_interval {s M x H : ℕ} (hs : 2 ≤ s) (hm : 1 ≤ M)
    (hend : x + H ≤ M) (hh : 1 ≤ H) {η : ℝ} {f : ℕ → ℂ} (hf : B f)
    (hp : 0 < η) (hu : η ≤ U s H (fun j => f (x+j))) :
    level s η ((M:ℝ)/H) ≤ U s M f := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hh' : (0:ℝ) < H := by exact_mod_cast hh
  have : NeZero (5*M) := ⟨by omega⟩
  have ha : mass s η ((M:ℝ)/H) ≤
      ‖cube s (zeroMod (R := 5*M) H (fun j => f (x+j)))‖ := by
    rw [cube_ratio, ← transfer hs hh (by omega : 4*H < 5*M), norm_div, norm_pow,
      Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (large_total hh hp.le hu)
    unfold mass
    rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow]
    field_simp
  rw [zero_move hend (by omega : M < 5*M) f] at ha
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have h := localized (f := fun y : ZMod (5*M) => zeroMod M f (y+(x:ZMod (5*M)))) (by omega : 1 ≤ k) (by omega : H + 1 < 5*M)
    (fun y => zeroMod_bound hf (y+(x:ZMod (5*M)))) (mass_pos _ hp (by positivity)) ha
  rw [cube_move] at h
  refine le_trans ?_ (cube_small hs hm (by omega : 4*M < 5*M) hf)
  rw [level, div_le_iff₀ (by positivity), mul_comm]
  exact h

end AllWindows
end

noncomputable section
namespace AllWindows
open OGPLongProof OGPLongProof.High Finset
open scoped Classical BigOperators

/- Adapted from OGPLongProof.ap_distance. The cutoff for the cost stays at X. -/
theorem ap_three :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
      (m₂ X f ≤ D + 2 * Real.log (Real.log X)) ∧
      ∀ Y : ℝ, 1 ≤ Y → LargeAP (3*X) f Y → m₂ X f ≤ D + 250 * Real.log Y := by
  obtain ⟨D,hD,htr⟩ := mertens_bound
  obtain ⟨A,C,hA,N,ht⟩ := Conjectures.Goldbach.Anon02Twist
  have hA0 : 0 < A := by linarith
  have ha := Real.log_nonneg hA.le
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let K := D + 2 * N + |C| + 250 * (Real.log 4 + Real.log A)
  have dk : D ≤ K := by unfold K; linarith [abs_nonneg C, Nat.cast_nonneg (α := ℝ) N]
  refine ⟨K,hD.trans dk,?_⟩
  intro X f hX hf h1
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  have hxlog := log_one hx
  have htriv := htr X f hX hf
  refine ⟨by linarith,?_⟩
  intro Y hY hbig
  have hY0 : 0 < Y := by linarith
  have hy := Real.log_nonneg hY
  unfold K
  by_cases hN : N ≤ X
  · by_cases hw : A * Y ≤ Real.log X ^ (1/125:ℝ) / 4
    · have hAY : A ≤ A * Y := le_mul_of_one_le_right hA0.le hY
      have hyA : Y ≤ A * Y := le_mul_of_one_le_left hY0.le hA.le
      obtain ⟨u,d,k,hu,hd,hk,hend,hbig'⟩ := (hbig.mono hY0 hyA).ext
      have h3 : X ≤ 3*X := by omega
      have hw3 : A * Y ≤ Real.log (↑(3*X:ℕ)) ^ (1/125:ℝ) / 4 :=
        hw.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith)
          (Real.log_le_log hx0 (by exact_mod_cast h3)) (by norm_num)) (by norm_num))
      obtain ⟨q,hq,hqY,χ,t,htY,hcost⟩ :=
        ht (3*X) u d k (A*Y) (extZero f) (hN.trans h3) hAY hw3 hu hd hk hend hf.ext_bound
          ((ext_pos Nat.one_pos f).trans h1) hf.ext_mul hbig'
      have hsub : primesTo X ⊆ primesTo (3*X) :=
        filter_subset_filter _ (Icc_subset_Icc le_rfl h3)
      have hext : B (extZero f) := ⟨fun n _ => hf.ext_bound n, fun a b _ _ => hf.ext_mul a b⟩
      have hm := (m_long_le hX hf (hA.le.trans hAY) hw hq hqY χ htY).trans
        ((sum_le_sum_of_subset_of_nonneg hsub fun _ hp _ =>
          (penalty_range hext χ t (mem_filter.mp hp).2.pos).1).trans hcost)
      rw [Real.log_mul hA0.ne' hY0.ne'] at hm
      linarith [le_abs_self C, Nat.cast_nonneg (α := ℝ) N]
    · have hr : Real.log X ^ (1/125:ℝ) ≤ 4 * (A * Y) := by linarith
      have hl := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) _) hr
      rw [Real.log_rpow (by linarith), Real.log_mul (by norm_num) (by positivity),
        Real.log_mul hA0.ne' hY0.ne'] at hl
      linarith [abs_nonneg C, Nat.cast_nonneg (α := ℝ) N]
  · have hxn : (X:ℝ) ≤ N := by exact_mod_cast (not_le.mp hN).le
    have hll := Real.log_le_sub_one_of_pos (show 0 < Real.log X by linarith)
    linarith [Real.log_le_sub_one_of_pos hx0, abs_nonneg C]

theorem from_global (s : ℕ) (hs : 2 ≤ s) :
    ∃ L : ℝ, 0 < L ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
      ∀ z : ℝ, 0 < z → z ≤ U s (3*X) f → m₂ X f ≤ L * height z := by
  obtain ⟨D,hD,hdist⟩ := ap_three
  obtain ⟨K,hK,hdet⟩ := detect s hs
  refine ⟨D + 250*K, by linarith, ?_⟩
  intro X f hx hf h1 z hz hu
  have hX : 16 ≤ 3*X := by omega
  have hh := height_one hz (hu.trans (U_le_one (by omega) hf))
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ D by linarith)
  have hk : 0 ≤ K * height z := mul_nonneg hK.le (by linarith)
  have hd := hdet (3*X) f hX hf h1 z hz hu
  rw [Real.rpow_one] at hd
  obtain ⟨htr,hap⟩ := hdist X f hx hf h1
  rcases hd with h | h
  · have hx' : (16:ℝ) ≤ X := by exact_mod_cast hx
    have hl := Real.log_le_log (by linarith [log_one hx'] : 0 < Real.log X)
      (Real.log_le_log (by linarith : (0:ℝ) < X)
        (show (X:ℝ) ≤ ↑(3*X:ℕ) by exact_mod_cast (by omega : X ≤ 3*X)))
    linarith
  · have H := hap _ (Real.one_le_exp_iff.mpr hk) h
    rw [Real.log_exp] at H
    linarith

end AllWindows
end

noncomputable section
namespace AllWindows
open OGPLongProof

theorem budget (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η r : ℝ, 0 < η → η ≤ 1 → 1 ≤ r →
      height (level s η r) ≤ C * (Real.log (2/η) + (1 + Real.log r)) := by
  let a : ℝ := 5 * ((s:ℝ)+1)
  let b : ℝ := 16 * 2^s
  let n : ℕ := 2^s
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hla := Real.log_nonneg ha
  have hlb := Real.log_nonneg hb
  refine ⟨1 + Real.log b + 2 * (n:ℝ) + 2 * ((s:ℝ)+1)*(1 + Real.log a), by positivity, ?_⟩
  intro η r hp hu hr
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  let T := Real.log (2/η) + (1 + Real.log r)
  have ht : 1 ≤ T := by
    unfold T
    rw [Real.log_div (by norm_num) hp.ne']
    linarith [Real.log_nonneg hr, Real.log_nonpos hp.le hu, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have h1 : -Real.log η ≤ T := by
    unfold T
    rw [Real.log_div (by norm_num) hp.ne']
    linarith [Real.log_nonneg hr, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have h2 : Real.log a + Real.log r ≤ (1 + Real.log a)*T := by
    have h3 : Real.log r ≤ T := by
      unfold T
      linarith [Real.log_nonneg (show 1 ≤ 2/η from (le_div_iff₀ hp).mpr (by linarith))]
    linarith [mul_le_mul_of_nonneg_left ht hla]
  change 1 - Real.log ((η^n/(a*r)^(s+1))^2 / b) ≤ _ * T
  rw [Real.log_div (by positivity) hb0.ne', Real.log_pow,
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul ha0.ne' hr0.ne', Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith only [ht, mul_le_mul_of_nonneg_left ht hlb,
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (s:ℝ)+1)]

end AllWindows
end

open AllWindows OGPLongProof in
theorem Conjectures.Goldbach.Ogp02AllWindows : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let U := fun (s X : ℕ) (f : ℕ → ℂ) =>
      let I := Finset.Icc (1 : ℤ) (X : ℤ)
      let J := Finset.Icc (-(X : ℤ)) (X : ℤ)
      let V := (Finset.univ : Finset (Fin s)).powerset
      let F := fun (x : ℤ × (Fin s → ℤ)) (S : Finset (Fin s)) => x.1 + ∑ i ∈ S, x.2 i
      let Q := (I ×ˢ (Fintype.piFinset (fun _ : Fin s => J))).filter (fun x => ∀ S ∈ V, F x S ∈ I)
      (‖∑ x ∈ Q, ∏ S ∈ V, (if Even S.card then f (F x S).toNat else star (f (F x S).toNat))‖ / Q.card) ^ (1/(2:ℝ)^s : ℝ)
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∀ s : ℕ, 2 ≤ s → ∃ A b C : ℝ, 1 ≤ A ∧ 0 ≤ b ∧ 0 < C ∧
    ∀ (X x H : ℕ) (η : ℝ) (f : ℕ → ℂ), 16 ≤ X → X ≤ x → x ≤ 2*X → 1 ≤ H → H ≤ X →
    B f → f 1 = 1 → 0 < η → η ≤ 1 → η ≤ U s H (fun j => f (x+j)) →
    let u := Real.log (2/η)
    m X ((X : ℝ)^2) f ≤ C * u^(A*b) * (u^A + (1+Real.log (3*(X : ℝ)/H)))) := by
  intro _ _ _ s hs
  obtain ⟨L,hL,hglobal⟩ := from_global s hs
  obtain ⟨D,hD,hbudget⟩ := budget s
  refine ⟨1,0,L*D,le_rfl,le_rfl,by positivity,?_⟩
  intro X x H η f hx _ hxx hh hhx hf h1 hp hu hU
  have hr : (1:ℝ) ≤ (↑(3*X:ℕ) : ℝ)/H := by
    rw [le_div_iff₀ (by exact_mod_cast hh : (0:ℝ) < H), one_mul]
    exact_mod_cast (by omega : H ≤ 3*X)
  have hv := lift_interval hs (by omega : 1 ≤ 3*X) (by omega : x+H ≤ 3*X) hh
    (f := f) hf hp hU
  have hw := hglobal X f hx hf h1 _ (level_pos s hp (by linarith)) hv
  have hc := hw.trans (mul_le_mul_of_nonneg_left (hbudget _ _ hp hu hr) hL.le)
  rw [← mul_assoc, Nat.cast_mul, Nat.cast_ofNat] at hc
  change m₂ X f ≤ L*D * Real.log (2/η)^((1:ℝ)*0) *
    (Real.log (2/η)^(1:ℝ) + (1+Real.log (3*(X:ℝ)/H)))
  rw [mul_zero, Real.rpow_zero, mul_one, Real.rpow_one]
  exact hc
