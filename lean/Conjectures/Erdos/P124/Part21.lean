import Conjectures.Erdos.P124.Part20
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFAnnStable
open Finset AddChar ZMod
open scoped Classical

variable {a j m s u : ℕ}

lemma epf_stable_root (h : j+6 ≤ u) (hm : u ≤ m) :
    epfStable (M:=2^m) (2^u) (epfRoot (2^(m-(j+6)))) (2^43) := by
  rw [show (2:ℝ)^43 = 2^32 * 2048 by norm_num]
  apply epf_stable_env (one_le_pow₀ (one_le_two (α:=ℝ)) (n:=j+6))
    (pow_le_pow_right₀ one_le_two h) (by positivity)
  intro x
  change ‖epfCoeff (epfHat (fun y => ((epfRootLaw (2^(m-(j+6))) (2^m)).w y:ℂ))) x‖ ≤ _
  rw [epf_coeff_hat,Complex.norm_real,Real.norm_of_nonneg (epLaw.nn _ _)]
  exact (epf_mean_bounds (h.trans hm) x).2

lemma epf_stable_clip (h : s ≤ u) (hm : u ≤ m) :
    epfStable (M:=2^m) (2^u) (epfClip (2^(m-s))) (2^20) := by
  rw [show (2:ℝ)^20 = 512 * 2048 by norm_num]
  apply epf_stable_env (one_le_pow₀ (one_le_two (α:=ℝ)) (n:=s))
    (pow_le_pow_right₀ one_le_two h) (by positivity)
  intro x
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using epf_clip_bound (by positivity)
    (epf_dyad_split (h.trans hm)) x

lemma epf_stable_ann (h : a ≤ j) (h' : j+6 ≤ s) (hs : s ≤ u) (hm : u ≤ m) (full : Bool) :
    epfStable (M:=2^m) (2^u) (fun t => epfAnn full a j s (-t)) (2^65) := by
  have hp : (0:ℝ) < 2^u := by positivity
  have hr : epfStable (M:=2^m) (2^u) (epfRef full a) (2^43) := by
    cases full
    · exact epf_stable_root (by omega) hm
    · exact (epfStable.one _ _).mono hp (by norm_num)
  have he := ((epf_stable_root (h'.trans hs) hm).sub hr hp).mul
    ((epfStable.one _ _).sub (epf_stable_clip hs hm) hp) hp
  exact he.neg.mono hp (by norm_num)

end EPFAnnStable

section EPFInput
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i a j s K v N L m : ℕ}
    {A : ℕ → ℝ} {full : Bool}

lemma epf_max_ge (A : ℕ → ℝ) (h : j ≤ N) : A j ≤ epfMax A N :=
  le_sup' A (mem_range.mpr (by omega))

lemma epf_max_mono (A : ℕ → ℝ) : Monotone (epfMax A) := by
  intro u v huv
  exact sup'_le _ _ fun n hn => epf_max_ge A (by have := mem_range.mp hn; omega)

lemma epf_max_pos (ha : epfMeans A) (n : ℕ) : 0 < epfMax A n :=
  (ha.pos n).trans_le (epf_max_ge A le_rfl)

lemma epf_gain_le (ha : epfMeans A) (full : Bool) (a j : ℕ) : epfGain A full a j ≤ A j :=
  sub_le_self _ (by split; exact le_rfl; exact (ha.pos _).le)

noncomputable def epfAngle (x : epfG m) : ℝ := x.valMinAbs / (2:ℝ)^m

lemma epf_angle_abs (x : epfG m) : |epfAngle x| = epfLen x / (2:ℝ)^m := by
  rw [epfAngle,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m),epf_len_eq]

lemma epf_angle_half (x : epfG m) : |epfAngle x| ≤ 1/2 := by
  rw [epf_angle_abs,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using epf_len_half x

noncomputable def epfInit (B : Finset ℕ) := (1+∑ b ∈ B,(b:ℝ))^4 * 2^37

structure epfInput (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (i a K v N m : ℕ) (D : ℝ) (A : ℕ → ℝ)
    (G : ℕ → epfG m → ℝ) (T : epfG m → ℂ) : Prop where
  large : N+6 ≤ m
  cyclic : epfCyclic B p i N m G
  stable : ∀ u, v ≤ u → u ≤ N → epfStable (2^u) T (2^65)
  budget : ∀ u, v ≤ u → u ≤ N → epfBudget (2^u) (G u) ≤ epfInit B * epfMax A u
  pair : (2:ℝ)^m * D ≤ ‖∑ t, epfFT (G i) t * T t‖
  small : ∀ t, T t ≠ 0 → |epfAngle t| * 2^a ≤ 1
  active : ∀ t, T t ≠ 0 → K ≤ (epfSupport B a v (epfAngle t)).card

lemma epf_ann_small (h : a ≤ j) (h' : j+6 ≤ s) (hm : s ≤ m)
    (ha : full = true → a = 0) {x : epfG m} (hx : epfAnn full a j s (-x) ≠ 0) :
    |epfAngle x| * 2^a ≤ 1 ∧ 1 < |epfAngle x| * 2^s := by
  have he := epf_ann_support h h' hm ha hx
  rw [epf_len_neg] at he
  rw [epf_angle_abs,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one (by positivity),
    one_lt_div (by positivity)]
  exact he

end EPFInput

section EPFUnit
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m : ℕ}

lemma epf_unit_dist (x : ℝ) :
    4 * |x - epfRound x| ≤ ‖epfUnit x - 1‖ := by
  let y := x - epfRound x
  have hh : |Real.pi*y| ≤ Real.pi / 2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (epfRound_err x) Real.pi_pos.le).trans (by linarith)
  have he := Real.mul_abs_le_abs_sin hh
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at he
  rw [← epf_unit_mod x (epfRound x),epfUnit,mul_assoc (2:ℝ),
    Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (by change 4 * |y| ≤ 2 * |Real.sin (Real.pi*y)|; linarith)

lemma epf_unit_activate {x : ℝ} (hd : epfDigit b n x ≠ 0) :
    2 ≤ (b:ℝ)*‖epfUnit ((b:ℝ)^n*x) - 1‖ := by
  have hh := epfRound_err ((b:ℝ)^(n+1)*x)
  have he : (epfDigit b n x:ℝ) =
      b*((b:ℝ)^n*x-epfRound ((b:ℝ)^n*x)) -
        ((b:ℝ)^(n+1)*x-epfRound ((b:ℝ)^(n+1)*x)) := by
    rw [epfDigit]
    push_cast
    ring
  have hn : (1:ℝ) ≤ |(epfDigit b n x : ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |epfDigit b n x| by have := abs_pos.mpr hd; omega)
  rw [he] at hn
  have hh' := hn.trans (abs_sub _ _)
  rw [abs_mul,Nat.abs_cast] at hh'
  linarith [mul_le_mul_of_nonneg_left (epf_unit_dist ((b:ℝ)^n*x))
    (Nat.cast_nonneg (α:=ℝ) b)]

lemma epf_unit_char (x : epfG m) (k : ℕ) :
    epfUnit (k * epfAngle x) = stdAddChar ((k : epfG m)*x) := by
  have he : (k : epfG m)*x = ↑((k:ℤ)*x.valMinAbs) := by
    rw [Int.cast_mul,Int.cast_natCast,coe_valMinAbs]
  rw [he,stdAddChar_coe,epfAngle,epfUnit]
  congr 1
  push_cast
  ring

lemma epf_ray_char (p : ℕ → ℕ → ℝ) (b n : ℕ) (x : epfG m) :
    epfRay b (p b) ((b:ℝ)^n*epfAngle x) =
      ∑ k : Fin b, (p b k:ℂ) * stdAddChar ((↑(k.val*b^n):epfG m)*x) := by
  rw [epf_ray_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← Nat.cast_pow,← Nat.cast_mul,epf_unit_char]

end EPFUnit

section EPFRay
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m : ℕ} {τ x : ℝ}

lemma epf_ray_part (hb : epfModel B p) (h : b ∈ B) (x : ℝ) (s : Finset ℕ) :
    ‖∑ j ∈ s, (p b j:ℂ) * epfUnit (j*x)‖ ≤ ∑ j ∈ s, p b j := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,epf_unit_abs,mul_one,Complex.norm_real,Real.norm_of_nonneg (hb.nonneg b h _)]
  exact le_rfl

lemma epf_ray_le (hb : epfModel B p) (h : b ∈ B) (x : ℝ) :
    ‖epfRay b (p b) x‖ ≤ 1 := by
  rw [epf_ray_sum]
  exact (epf_ray_part hb h x _).trans (hb.mass _ h).le

lemma epf_floor_le (hb : epfModel B p) (h : b ∈ B) (hτ : τ ≤ 1) (x : ℝ) :
    epfFloor b (p b) τ x ≤ 1 :=
  max_le hτ (epf_ray_le hb h x)

lemma epf_floor_pos (hτ : 0 < τ) (b : ℕ) (p : ℕ → ℝ) (x : ℝ) : 0 < epfFloor b p τ x :=
  hτ.trans_le (le_max_left _ _)

lemma epf_ray_double (u v q : ℝ) (hq : 0 ≤ q) (hu : q ≤ u) (hv : q ≤ v) {z : ℂ}
    (hz : ‖z‖ = 1) :
    ‖(u:ℂ)+(v:ℂ)*z‖ ≤ u + v - q * (2-‖z+1‖) := by
  have he : (u:ℂ)+(v:ℂ)*z = (((u-q:ℝ):ℂ) + ((v-q:ℝ):ℂ)*z) + q*(z+1) := by
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  rw [norm_mul,norm_mul,hz,mul_one,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hu),Real.norm_of_nonneg (sub_nonneg.mpr hv),
    Real.norm_of_nonneg hq]
  exact le_of_eq (by ring)

lemma epf_ray_gap (hb : epfModel B p) (h : b ∈ B) (x : ℝ) :
    ‖epfRay b (p b) x‖ ≤ 1 - min (p b 0) (p b 1) * (2-‖epfUnit x+1‖) := by
  have hs := range_mono (hb.radix b h)
  have he := hb.mass b h
  rw [← sum_sdiff hs] at he
  rw [epf_ray_sum,← sum_sdiff hs]
  refine (norm_add_le _ _).trans ((add_le_add (epf_ray_part hb h x _) (le_refl _)).trans ?_)
  rw [sum_range_succ,sum_range_succ,sum_range_zero] at he ⊢
  simp only [Nat.cast_zero,zero_mul,zero_add,epf_unit_zero,mul_one,Nat.cast_one,one_mul]
  have hq := le_min (hb.nonneg b h 0) (hb.nonneg b h 1)
  have hh := epf_ray_double _ _ _ hq (min_le_left _ _) (min_le_right _ _) (epf_unit_abs x)
  linarith

lemma epf_unit_loss {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z-1‖^2 ≤ 4 * (2-‖z+1‖) := by
  have h := parallelogram_law_with_norm ℝ z 1
  rw [hz,norm_one] at h
  nlinarith [sq_nonneg (2-‖z+1‖)]

lemma epf_ray_activate (hb : epfModel B p) (h : b ∈ B) (hd : epfDigit b n x ≠ 0) :
    ‖epfRay b (p b) ((b:ℝ)^n*x)‖ ≤ 1 - min (p b 0) (p b 1) * (1/(b:ℝ)^2) := by
  have hq := le_min (hb.nonneg b h 0) (hb.nonneg b h 1)
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b from lt_of_lt_of_le (by decide) (hb.radix b h))
  have he : 2/(b:ℝ) ≤ ‖epfUnit ((b:ℝ)^n*x)-1‖ :=
    (div_le_iff₀' hp).mpr (epf_unit_activate hd)
  refine (epf_ray_gap hb h _).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hq) _)
  have hh := (pow_le_pow_left₀ (by positivity) he 2).trans (epf_unit_loss (epf_unit_abs _))
  rw [div_pow,← mul_one ((2:ℝ)^2),mul_div_assoc] at hh
  linarith

lemma epf_ray_cost (hb : epfModel B p) (h : b ∈ B) (ht : 0 < τ) (ht' : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ x : ℝ, epfDigit b n x ≠ 0 →
      c ≤ -Real.log (epfFloor b (p b) τ ((b:ℝ)^n*x)) := by
  let c := min (1-τ) (min (p b 0) (p b 1) * (1/(b:ℝ)^2))
  have hq := lt_min (hb.left b h) (hb.next b h)
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b from lt_of_lt_of_le (by decide) (hb.radix b h))
  refine ⟨c,lt_min (sub_pos.mpr ht') (by positivity),fun n x hd => ?_⟩
  have hcl : c ≤ 1-τ := min_le_left _ _
  have hh : epfFloor b (p b) τ ((b:ℝ)^n*x) ≤ 1-c :=
    max_le (by linarith) ((epf_ray_activate hb h hd).trans
        (sub_le_sub_left (min_le_right _ _) _))
  linarith [Real.log_le_sub_one_of_pos (epf_floor_pos ht b (p b) ((b:ℝ)^n*x))]

end EPFRay

section EFDecayRay
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b m i u v : ℕ} {α β : ℝ}

noncomputable def efDrop (p : ℕ → ℕ → ℝ) (b : ℕ) :=
  min (p b 0) (p b 1) * (1/(b:ℝ)^2)

lemma ef_drop_pos (hp : epfModel B p) (hb : b ∈ B) : 0 < efDrop p b := by
  have hh : 0 < b := lt_of_lt_of_le (by decide) (hp.radix b hb)
  exact mul_pos (lt_min (hp.left b hb) (hp.next b hb)) (by positivity)

lemma ef_atom_le (hp : epfModel B p) (hb : b ∈ B) (n : ℕ) (t : epfG u) :
    ‖efAtom p b n t‖^2 ≤ 1 := by
  rw [efAtom,← epf_ray_char]
  exact pow_le_one₀ (norm_nonneg _) (epf_ray_le hp hb _)

lemma ef_atom_major (h : efThin B p α) (hb : b ∈ B) (n : ℕ) (t : epfG u) :
    ‖efAtom p b n t‖^2 ≤ efNoise α (efAtom p b n t) := by
  unfold efNoise
  linarith only [mul_le_mul_of_nonneg_left (ef_atom_le h.model hb n t) h.pos.le]

lemma ef_atom_step (h : efThin B p α) (hb : b ∈ B) (hd : 1-α*efDrop p b ≤ β)
    (n : ℕ) (t : epfG u) :
    ‖efAtom p b n t‖^2 ≤ efNoise α (efAtom p b n t)*efStep β (epfDigit b n (epfAngle t)) := by
  rw [efStep]
  split
  · rw [mul_one]
    exact ef_atom_major h hb n t
  next hz =>
    let z := efAtom p b n t
    have hu : ‖z‖ ≤ 1-efDrop p b := by
      rw [show z = _ from (epf_ray_char p b n t).symm]
      exact epf_ray_activate h.model hb hz
    have hv := ef_drop_pos h.model hb
    have hu' : ‖z‖^2 ≤ 1-efDrop p b := by nlinarith [norm_nonneg z]
    have hw : efNoise α z ≤ 1 := by
      unfold efNoise
      linarith only [mul_le_mul_of_nonneg_left (ef_atom_le h.model hb n t) (sub_nonneg.mpr h.lt.le)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd
      ((sq_nonneg _).trans (ef_atom_major h hb n t)))
    have hh := mul_le_mul_of_nonneg_right hw (mul_pos h.pos hv).le
    change ‖z‖^2 ≤ efNoise α z * _
    unfold efNoise at hh ⊢
    linarith only [hh,mul_le_mul_of_nonneg_left hu' h.pos.le]

lemma ef_run_places (hp : epfModel B p) (hb : b ∈ B) (i v : ℕ) (β x : ℝ) :
    efRun β b i v x = ∏ k ∈ epfPlaces B i v,
      if k.1 = b then efStep β (epfDigit b k.2 x) else 1 := by
  rw [efRun,← prod_filter]
  have hm (n : ℕ) : (b,n) ∈ (epfPlaces B i v).filter (fun k => k.1=b) ↔
      n ∈ Ico (epfQIdx b i) (epfQIdx b v) := by
    rw [mem_filter,epf_place_iff hp,mem_Ico,← not_le (a:=epfQIdx b v) (b:=n),epfQIdx_le_iff (hp.radix _ hb),epfQIdx_le_iff (hp.radix _ hb),not_le]
    simp [hb]
  exact prod_bij' (fun n _ => (b,n)) (fun k _ => k.2)
    (fun n hn => (hm n).mpr hn)
    (fun k hk => (hm _).mp (by rw [show (b,k.2)=k by rw [← (mem_filter.mp hk).2,Prod.mk.eta]]; exact hk))
    (fun _ _ => rfl)
    (fun k hk => by rw [← (mem_filter.mp hk).2,Prod.mk.eta])
    (fun _ _ => rfl)

lemma ef_poly_major (h : efThin B p α) (i v : ℕ) (t : epfG u) :
    ‖epfPoly B p i v t‖^2 ≤ efMajor B p α i v t := by
  rw [epfPoly,norm_prod,← prod_pow]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun k hk =>
    ef_atom_major h ((epf_place_iff h.model).mp hk).1 k.2 t

lemma ef_poly_run (h : efThin B p α) (hb : b ∈ B) (hd : 1-α*efDrop p b ≤ β)
    (i v : ℕ) (t : epfG u) :
    ‖epfPoly B p i v t‖^2 ≤ efMajor B p α i v t * efRun β b i v (epfAngle t) := by
  rw [epfPoly,norm_prod,← prod_pow,efMajor,ef_run_places h.model hb,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro k hk
  by_cases e : k.1 = b
  · rw [ite_eq_left e,e]
    exact ef_atom_step h hb hd k.2 t
  rw [ite_eq_right e,mul_one]
  exact ef_atom_major h ((epf_place_iff h.model).mp hk).1 k.2 t

end EFDecayRay

section EFDecayHigh
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b H u l : ℕ} {α β γ η : ℝ}

lemma ef_uni_le (u l : ℕ) (t : epfG u) :
    ‖(efUni (efBallWidth u l) (2^u)).fourier t‖^2 ≤ 1 := by
  apply pow_le_one₀ (norm_nonneg _)
  exact ((efUni (efBallWidth u l) (2^u)).fourier_le _).trans (ef_uni_mass (ef_width_pos u l) _).le

lemma ef_uni_far (t : epfG u) (hr : l+3 ≤ u)
    (ht : efFast^l ≤ |epfAngle t| * 2^(u-l)) :
    ‖(efUni (efBallWidth u l) (2^u)).fourier t‖^2 ≤ 16*(1/efFast)^l := by
  let h := efBallWidth u l
  let v := ‖(efUni h (2^u)).fourier t‖
  have hv : 0 ≤ v := norm_nonneg _
  have hh : v * (1+(h:ℝ)/(2:ℝ)^u * epfLen t) ≤ 2 := by
    have hh := epfGrid_hat_decay (ef_width_pos u l) (1:epfG u) t
    rw [one_mul,epfWt,Nat.cast_pow,Nat.cast_ofNat] at hh
    exact hh
  rw [epf_angle_abs,show (2:ℝ)^(u-l) = 8*h by exact_mod_cast (ef_width_eq hr).symm] at ht
  have hs : v*efFast^l ≤ 16 := by
    rw [show epfLen t / (2:ℝ)^u * (8*h) = 8*((h:ℝ)/(2:ℝ)^u*epfLen t) by ring] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hv,hh,hv]
  have h₁ : v ≤ 1 := by nlinarith [show v^2 ≤ 1 from ef_uni_le u l t]
  have hf := ef_fast_pos
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one hv h₁ (by decide : (2:ℕ) ≠ 0))
    (by positivity)).trans hs

lemma ef_high (h : efThin B p α)
    (ha : a ∈ B) (hb : b ∈ B) (h₁ : 1-α*efDrop p a ≤ β) (h₂ : 1-α*efDrop p b ≤ β)
    (hγ : 0 < γ) (hη : γ ≤ η) (hη' : 1/efFast ≤ η) (hr : l+3 ≤ u)
    (hf : efFlying a b H u l β γ) (t : epfG u) (ht : efMid^l ≤ epfLen t) :
    ‖epfFT (efOn B p H u l) t‖^2 ≤ 16*η^l * efBudget B p α H u l t := by
  let A := ‖epfPoly B p (u-l) (u-H) t‖^2
  let D := efMajor B p α (u-l) (u-H) t
  let T := ‖(efUni (efBallWidth u l) (2^u)).fourier t‖^2
  have hA : A ≤ D := ef_poly_major h _ _ t
  have hD : 0 ≤ D := (sq_nonneg _).trans hA
  have hT : 0 ≤ T := sq_nonneg _
  have hT' : T ≤ 1 := ef_uni_le _ _ t
  rw [efOn,epf_con_ft,norm_mul,ef_ker_char,mul_pow]
  change A*T^2 ≤ 16*η^l * (D*T)
  rw [sq,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hT
  rcases le_total (|epfAngle t| * 2^(u-l)) (efFast^l) with hc|hc
  · have hg : A ≤ D*γ^l := by
      have hh : efMid^l ≤ |epfAngle t| * 2^u := by
        rwa [epf_angle_abs,div_mul_cancel₀ _ (by positivity)]
      rcases hf _ hh hc with hu|hu
      · exact (ef_poly_run h ha h₁ _ _ t).trans (mul_le_mul_of_nonneg_left hu hD)
      exact (ef_poly_run h hb h₂ _ _ t).trans (mul_le_mul_of_nonneg_left hu hD)
    rw [mul_comm _ D]
    have hηp := hγ.trans_le hη
    exact (mul_le_of_le_one_right (sq_nonneg _) hT').trans (hg.trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hγ.le hη l).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))) hD))
  rw [mul_comm _ D]
  have hh := ef_fast_pos
  exact mul_le_mul hA ((ef_uni_far t hr hc).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hη' l) (by norm_num))) hT hD

end EFDecayHigh

section EFDecayLow
open Finset Filter AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {H u l r : ℕ}

noncomputable def efLips (B : Finset ℕ) := 8*((∑ b ∈ B,(b:ℝ))+1)

lemma ef_lips_pos (B : Finset ℕ) : 0 < efLips B := by unfold efLips; positivity

lemma ef_chord {ι : Type*} [Fintype ι] (w : ι → ℝ) (y : ι → epfG u)
    (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hl : l ≤ u)
    (hy : ∀ i, 0 < w i → epfLen (y i) ≤ ((∑ b ∈ B,(b:ℝ))+1)*2^(u-l))
    (t : epfG u) :
    ‖(∑ i, (w i:ℂ)*stdAddChar (y i*t)) - 1‖ ≤ efLips B * epfLen t / 2^l := by
  have he : (∑ i, (w i:ℂ)) = 1 := by rw [← Complex.ofReal_sum,hs,Complex.ofReal_one]
  rw [← he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hd : (∑ i, w i * (efLips B * epfLen t / 2^l)) = efLips B * epfLen t / 2^l := by
    rw [← sum_mul,hs,one_mul]
  refine le_trans ?_ hd.le
  apply sum_le_sum
  intro i _
  rcases (hn i).eq_or_lt with hw|hw
  · simp [← hw]
  rw [← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw.le]
  apply mul_le_mul_of_nonneg_left _ hw.le
  apply (epf_char_chord _).2.trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have h := (epf_len_mul (y i) t).trans
    (mul_le_mul_of_nonneg_right (hy i hw) (epf_len_nonneg t))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤8))
    (by positivity)).trans_eq ?_
  rw [efLips,div_eq_div_iff (by positivity) (by positivity)]
  have he' : (2:ℝ)^u = 2^(u-l)*2^l := by rw [← pow_add,Nat.sub_add_cancel hl]
  rw [he']
  ring

lemma ef_k_chord (B : Finset ℕ) (hl : l ≤ r) (hr : r+3 ≤ u) (t : epfG u) :
    ‖epfFT (efK (efBallWidth u r)) t - 1‖ ≤ efLips B * epfLen t / 2^l := by
  refine ef_chord (efK (efBallWidth u r)) id (ef_ker_nn _) (ef_ker_sum (ef_width_pos u r) _)
    (by omega) (fun x hx => ?_) t
  obtain ⟨i,_,hi,rfl⟩ := ef_ker_pos hx
  have hh : i ≤ 2^(u-l) :=
    (show i ≤ 8*efBallWidth u r from by omega).trans
      ((ef_width_eq hr).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine (epf_len_cast i).trans (le_trans ?_ (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_left (by positivity))))
  exact_mod_cast hh

lemma ef_p_chord (hp : epfModel B p) (hl : l ≤ u) (i : ℕ) (t : epfG u) :
    ‖epfPoly B p i (u-l) t - 1‖ ≤ efLips B * epfLen t / 2^l := by
  rw [epf_poly_sum]
  refine ef_chord (fun w : epfWord (epfPlaces B i (u-l)) => epfProb p w)
    (fun w => ↑(epfValue w)) (epf_prob_nn hp) (epf_prob_one hp _ _) hl (fun w _ => ?_) t
  refine (epf_len_cast _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  rw [← Nat.cast_sum]
  exact_mod_cast (epf_value_le hp w)

lemma ef_lo_abs (A X Y P : ℂ) (z : ℝ) (ha : ‖A‖ ≤ 1) (hp : ‖P‖ ≤ 1)
    (hx : ‖X-1‖ ≤ z) (hy : ‖Y-1‖ ≤ z) (hq : ‖P-1‖ ≤ z) :
    ‖A*X - P*A*Y‖ ≤ 3*z := by
  rw [show A*X-P*A*Y = A*((X-1)-(P-1)-P*(Y-1)) by ring,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul]
  linarith only [hx,hy,hq,norm_sub_le (X-1) (P-1),
    mul_le_of_le_one_left (norm_nonneg (Y-1)) hp]

lemma ef_low (hp : epfModel B p) (hh : H ≤ l) (hr : l+4 ≤ u) (t : epfG u) :
    ‖epfFT (efOn B p H u l) t - epfFT (efOn B p H u (l+1)) t‖ ≤
      3 * (efLips B * epfLen t / 2^l) := by
  rw [efOn,efOn,epf_con_ft,epf_con_ft,epf_poly_split hp
    (show u-(l+1) ≤ u-l by omega) (show u-l ≤ u-H by omega)]
  exact ef_lo_abs _ _ _ _ _ (epf_poly_norm hp _ _ _) (epf_poly_norm hp _ _ _)
    (ef_k_chord B le_rfl (by omega) t) (ef_k_chord B (by omega) (by omega) t)
    (ef_p_chord hp (by omega) _ t)

end EFDecayLow

section EFDecayTotal
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b H u l : ℕ} {α β γ η : ℝ}

lemma ef_triangle_sq (x y : ℂ) : ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖-‖y‖)]

noncomputable def efBaseCost (B : Finset ℕ) := 36*efLips B ^2 * efMid^3
noncomputable def efLoRate : ℝ := efMid^3/4

lemma ef_lo_rate : 0 < efLoRate ∧ efLoRate < 1 := by norm_num [efLoRate,efMid]

lemma ef_low_energy (B : Finset ℕ) (u l : ℕ) :
    ∑ t : epfG u, (if epfLen t < efMid^(l+1)
      then (3*(efLips B * efMid^(l+1)/2^l))^2 else 0) ≤ efBaseCost B * efLoRate^l := by
  let L := efMid^(l+1)
  let A := (3*(efLips B * L/2^l))^2
  have ha : 0 ≤ A := sq_nonneg _
  have hl : 1 ≤ L := one_le_pow₀ ef_mid.le
  let S := (range (2^u)).filter (fun i : ℕ => (i:ℝ) < L)
  have hc : (S.card:ℝ) ≤ 2*L := by
    have H : S ⊆ range ⌈L⌉₊ := fun i hi => mem_range.mpr
      (Nat.lt_ceil.mpr (mem_filter.mp hi).2)
    have h' := (card_le_card H).trans_eq (card_range _)
    have hh := Nat.ceil_lt_add_one (a:=L) (by linarith)
    exact (Nat.cast_le.mpr h').trans (by linarith)
  refine (epf_sum_len_le (2^u) (fun x => if x < L then A else 0)
    (fun x _ => by split <;> first | exact ha | exact le_rfl)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change 2*((S.card:ℝ)*A) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc ha) (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  unfold A L efBaseCost efLoRate
  rw [pow_succ,div_pow,show ((4:ℝ))^l = (2^l)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num,
    ← pow_mul,mul_comm 3 l,pow_mul]
  ring

def efTall (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (α η : ℝ) (H u l : ℕ) :=
  ∀ t : epfG u, efMid^l ≤ epfLen t →
    ‖epfFT (efOn B p H u l) t‖^2 ≤ 16*η^l * efBudget B p α H u l t

lemma ef_total (h : efThin B p α) (hη : 0 < η) (hh : H ≤ l) (hr : l+4 ≤ u)
    (ha : efTall B p α η H u l) (hb : efTall B p α η H u (l+1)) :
    efPower B p H u l ≤ efBaseCost B * efLoRate^l +
      32*η^l * (∑ t, efBudget B p α H u l t) +
      32*η^(l+1) * (∑ t, efBudget B p α H u (l+1) t) := by
  refine le_trans ?_ (add_le_add_left (add_le_add_left (ef_low_energy B u l) _) _)
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  split
  next ht =>
    have hh₁ := ef_budget_nn h H u l t
    have hh₂ := ef_budget_nn h H u (l+1) t
    refine le_trans ?_ (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (ef_low h.model hh hr t).trans
    have hh₃ := ef_lips_pos B
    gcongr
  next ht =>
    have ht' := le_of_not_gt ht
    have ht'' := (pow_le_pow_right₀ ef_mid.le (show l ≤ l+1 by omega)).trans ht'
    linarith only [ha t ht'',hb t ht',ef_triangle_sq (epfFT (efOn B p H u l) t)
      (epfFT (efOn B p H u (l+1)) t)]

end EFDecayTotal

section EFDecayClose
open Finset Filter
open scoped Classical Pointwise

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {M : epqBase} {W : epqWeight M} {α : ℝ}

lemma ef_tall (h : efThin B p α) (H : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ᶠ l : ℕ in atTop,
      ebRare (fun u => 3*l+6 ≤ u ∧ ¬efTall B p α η H u l) (efRareRate^l) := by
  obtain ⟨a,ha,b,hb,he⟩ := ef_pair h.model
  let β := max (1/2:ℝ) (max (1-α*efDrop p a) (1-α*efDrop p b))
  have hβ : 0 < β := lt_max_of_lt_left (by norm_num)
  have hβ' : β < 1 := max_lt (by norm_num) (max_lt
    (sub_lt_self _ (mul_pos h.pos (ef_drop_pos h.model ha)))
    (sub_lt_self _ (mul_pos h.pos (ef_drop_pos h.model hb))))
  obtain ⟨γ,hg,hg',hf⟩ := ef_flying h.model ha hb he H hβ hβ'
  refine ⟨max γ (1/efFast),lt_max_of_lt_left hg,max_lt hg' (by norm_num [efFast]),?_⟩
  filter_upwards [hf] with l hl
  refine hl.mono (fun u hu => ⟨hu.1,fun h' => hu.2 ?_⟩) le_rfl
  have hr := hu.1
  exact ef_high h ha hb ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hg (le_max_left _ _) (le_max_right _ _)
    (by omega) h'

lemma ef_decay (M : epqBase) (hp : epfModel M.B p) (ha : epqStrong M.B p) :
    efDecay M.B p := by
  intro H hH
  obtain ⟨α,h⟩ := ef_thin hp ha
  obtain ⟨η,hη,hη',ht⟩ := ef_tall h H
  obtain ⟨q,hq,hq'⟩ := exists_between ((one_lt_div hη).mpr hη')
  have hq₀ := zero_lt_one.trans hq
  have hv : η*q < 1 := (lt_div_iff₀' hη).mp hq'
  obtain ⟨C,hC,hb⟩ := ef_rate M h hq H
  obtain ⟨r,hrr,hr'⟩ := exists_between (max_lt (max_lt ef_rare.2 ef_lo_rate.2) hv)
  rw [max_lt_iff,max_lt_iff] at hrr
  have hr := ef_rare.1.trans hrr.1.1
  refine ⟨r,hr,hr',?_⟩
  have hs : ∀ᶠ l : ℕ in atTop, ∀ u : ℕ, 3*l+6 ≤ u →
      32*η^l * (∑ t, efBudget M.B p α H u l t) ≤ r^l / 3 := by
    filter_upwards [eventually_ge_atTop H,ef_compare (mul_pos hη hq₀) hrr.2 (96*C)]
      with l hl hc u hu
    rw [mul_pow] at hc
    exact (mul_le_mul_of_nonneg_left (hb u l ⟨hH,hl,by omega⟩)
      (by positivity : 0 ≤ 32*η^l)).trans (by linarith only [hc])
  have ht' := eventually_atTop.1 (ht.and hs)
  obtain ⟨N,hN⟩ := ht'
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop H,
    ef_compare ef_rare.1 hrr.1.1 3,ef_compare ef_lo_rate.1 hrr.1.2 (3*efBaseCost M.B)]
    with l hl hl' hc hd
  obtain ⟨he,hb⟩ := hN l hl
  obtain ⟨he',hb'⟩ := hN (l+1) (by omega)
  have hu₀ : ebRare (fun x => x < 3*(l+1)+6)  (efRareRate^l) :=
    ebRare.finite (by simpa using eventually_ge_atTop (3*(l+1)+6)) (pow_pos ef_rare.1 _)
  refine ((he.union he').union hu₀).mono (fun u hu => ?_) ?_
  · obtain ⟨hu,hg⟩ := hu
    by_contra! hh
    have hu' : 3*(l+1)+6 ≤ u := by omega
    have hh₁ := hh.1.1 hu
    have hh₂ := hh.1.2 hu'
    have hv := ef_total h hη hl' (by omega) hh₁ hh₂
    have h₀ : r^(l+1) ≤ r^l := pow_le_pow_of_le_one hr.le hr'.le (by omega)
    linarith only [hg,hv,hb u hu,hb' u hu',hd,h₀]
  · have h₀ : efRareRate^(l+1) ≤ efRareRate^l :=
      pow_le_pow_of_le_one ef_rare.1.le ef_rare.2.le (by omega)
    linarith only [hc,h₀]

theorem ep_suffices_positive (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1)
    (hm : M.valid) (hi : M.independent) (ha : epqStrong M.B W.p)
    (hp : epqPositive M.B W.p) (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k :=
  ep_suffices_variation hs hg hm hi ha (ef_decay M (W.model hm hi hg) ha) hp k

end EFDecayClose

section

open Finset
section
variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ] [DecidableEq σ]

def esDeg (k : ι × σ → ℕ) (i : ι) := ∑ j, k (i,j)

def esRead {α : Type} (X : ι → σ) (k : ι × σ → α) (i : ι) := k (i,X i)

def esLift (X : ι → σ) (k : ι → ℕ) (p : ι × σ) :=
  if p.2 = X p.1 then k p.1 else 0

def esOut (X Y : ι → σ) (k : ι × σ → ℕ) (p : ι × σ) :=
  if p.2 = X p.1 ∨ p.2 = Y p.1 then 0 else k p

def esMix {α : Type} (X Y : ι → σ) (x y : ι → α) (z : ι × σ → α) (p : ι × σ) :=
  if p.2 = X p.1 then x p.1 else if p.2 = Y p.1 then y p.1 else z p

def esKernel (q z : ι × σ → ℝ) : Prop := ∀ i, ∑ j, q (i,j)*z (i,j) = 0

omit [Fintype ι] [DecidableEq σ] in
lemma esRead_le (X : ι → σ) (k : ι × σ → ℕ) : esRead X k ≤ esDeg k :=
  fun i => Finset.single_le_sum (f:=fun j => k (i,j)) (fun _ _ => Nat.zero_le _) (mem_univ _)

omit [Fintype ι] in
lemma esDeg_lift (X : ι → σ) (u : ι → ℕ) : esDeg (esLift X u) = u := by
  ext i
  simp [esDeg, esLift]

omit [Fintype ι] [DecidableEq σ] in
lemma esDeg_add (k l : ι × σ → ℕ) : esDeg (k + l) = esDeg k + esDeg l := by
  ext i
  simp [esDeg, sum_add_distrib]

omit [DecidableEq σ] in
lemma esSize (k : ι × σ → ℕ) : erSize k = erSize (esDeg k) :=
  Fintype.sum_prod_type _

omit [Fintype ι] [Fintype σ] in
lemma esFull {X Y : ι → σ} (h : ∀ i, X i ≠ Y i) (k : ι × σ → ℕ) :
    esLift X (esRead X k) + esLift Y (esRead Y k) + esOut X Y k = k := by
  funext ⟨i,j⟩
  by_cases hx : j = X i
  · subst j
    simp [esLift, esRead, h, esOut]
  by_cases hy : j = Y i
  · subst j
    simp [esLift, esRead, hx, esOut]
  simp [esLift, hx, hy, esOut]

omit [Fintype ι] in
lemma esFull_inj {X Y : ι → σ} (h : ∀ i, X i ≠ Y i) {k l : ι × σ → ℕ}
    (hd : esDeg k = esDeg l) (hx : esRead X k = esRead X l)
    (ho : esOut X Y k = esOut X Y l) : k = l := by
  conv_lhs at hd => rw [← esFull h k]
  conv_rhs at hd => rw [← esFull h l]
  simp only [esDeg_add, esDeg_lift, hx, ho, add_left_inj, add_right_inj] at hd
  calc
    _ = _ := (esFull h k).symm
    _ = _ := by rw [hx, hd, ho, esFull h]

lemma esCh_lift (X : ι → σ) (k : ι × σ → ℕ) (u : ι → ℕ) :
    erCh k (esLift X u) = erCh (esRead X k) u := by
  simp only [erCh, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_eq_single (X i)]
  · simp [esLift, esRead]
  · intro j _ hj
    simp [esLift, hj]
  · simp

lemma esMon_lift (z : ι × σ → ℝ) (X : ι → σ) (u : ι → ℕ) :
    erMon z (esLift X u) = erMon (esRead X z) u := by
  simp only [erMon, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_eq_single (X i)]
  · simp [esLift, esRead]
  · intro j _ hj
    simp [esLift, hj]
  · simp

def esSign (s : ι → ℤ) (k : ι → ℕ) : ℤ := ∏ i, s i ^ k i

lemma esSign_size {s : ι → ℤ} (hs : ∀ i, (s i).natAbs = 1) (k : ι → ℕ) :
    (esSign s k).natAbs = 1 := by
  suffices ∀ U : Finset ι, (∏ i ∈ U, s i ^ k i).natAbs = 1 from this _
  classical
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih => simp [prod_insert hi, Int.natAbs_mul, Int.natAbs_pow, ih, hs]

lemma esMixed_term {X Y : ι → σ} (h : ∀ i, X i ≠ Y i) (x : ι → ℝ) (s : ι → ℤ)
    (z : ι × σ → ℝ) (k : ι × σ → ℕ) (u : ι → ℕ) :
    erTerm (esMix X Y x (fun i => (s i : ℝ)) z) k (esLift X u) =
      (esSign s (esRead Y k) : ℝ) * erTerm x (esRead X k) u * erMon z (esOut X Y k) := by
  let Z := esMix X Y x (fun i => (s i : ℝ)) z
  have hx : esRead X Z = x := by ext i; simp [Z, esRead, esMix]
  have hy : esRead Y Z = fun i => (s i : ℝ) := by
    ext i
    simp [Z, esRead, esMix, (h i).symm]
  have hm : erMon Z (esOut X Y k) = erMon z (esOut X Y k) := by
    apply Finset.prod_congr rfl
    rintro ⟨i,j⟩ _
    by_cases hj : j = X i ∨ j = Y i
    · simp [esOut, hj]
    simp [Z, esMix, (not_or.mp hj).1, (not_or.mp hj).2]
  have he : k - esLift X u =
      esLift X (esRead X k-u) + esLift Y (esRead Y k) + esOut X Y k := by
    funext ⟨i,j⟩
    by_cases hj : j = X i
    · subst j
      simp [esLift, esRead, h, esOut]
    by_cases hj' : j = Y i
    · subst j
      simp [esLift, esRead, hj, esOut]
    simp [esLift, hj, hj', esOut]
  change erTerm Z k (esLift X u) = _
  rw [erTerm, esCh_lift, he, erMon_add, erMon_add, esMon_lift, esMon_lift,
    hx, hy, hm, erTerm]
  simp only [esSign, Int.cast_prod, Int.cast_pow, erMon]
  ring

end
end

section

open Finset
section
variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ] [DecidableEq σ]

omit [Fintype κ] in
lemma esCodes (k : κ → ι → ℕ) {d : ι → ℕ} (hd : ∀ t, k t ≤ d) :
    ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧
      ∀ t u, erWt w (k t) = erWt w (k u) → k t = k u := by
  classical
  have aux (S : Finset ι) : ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧ ∀ t u,
      erWt w (k t) = erWt w (k u) → ∀ i ∈ S, k t i = k u i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨w, hp, hw⟩ := ih
      let D := d i + 1
      refine ⟨D • w + Pi.single i 1, ?_, ?_⟩
      · intro j
        exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (hp j)) _
      intro t u he j hj
      rw [erStepCode,erStepCode] at he
      have ht : k t i < D := Nat.lt_succ_of_le (hd t i)
      have hu : k u i < D := Nat.lt_succ_of_le (hd u i)
      have eq := congrArg (· % D) he
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] at eq
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact eq
      exact hw t u (Nat.eq_of_mul_eq_mul_left (by omega : 0 < D)
        (Nat.add_right_cancel (he.trans (by rw [eq])))) _ hj
  obtain ⟨w,hp,h⟩ := aux Finset.univ
  exact ⟨w,hp, fun t u he => funext fun i => h t u he i (Finset.mem_univ _)⟩

omit [Fintype ι] in
lemma esOut_le (X Y : ι → σ) (k : ι × σ → ℕ) (p : ι × σ) :
    esOut X Y k p ≤ esDeg k p.1 := by
  apply le_trans (b:=k p)
  · unfold esOut
    split <;> simp
  exact Finset.single_le_sum (f:=fun j => k (p.1, j)) (fun _ _ => Nat.zero_le _) (mem_univ _)

noncomputable def esSolve (X Y : ι → σ) (q : ι × σ → ℝ)
    (x : ι → ℝ) (W : ι × σ → ℕ) (r : ℝ) (i : ι) :=
  x i - (∑ j, if j = X i ∨ j = Y i then 0 else q (i,j)*r^W (i,j)) / q (i,X i)

omit [Fintype ι] in
lemma esSolve_zero (X Y : ι → σ) (q : ι × σ → ℝ) (x : ι → ℝ) {W : ι × σ → ℕ}
    (hW : ∀ p, 0 < W p) : esSolve X Y q x W 0 = x := by
  ext i
  simp [esSolve, zero_pow (hW _).ne']

omit [Fintype ι] in
lemma esSolve_cont (X Y : ι → σ) (q : ι × σ → ℝ) (x : ι → ℝ)
    (W : ι × σ → ℕ) (i : ι) : Continuous (fun r => esSolve X Y q x W r i) := by
  unfold esSolve
  apply continuous_const.sub
  apply Continuous.div_const
  apply continuous_finsetSum
  intro j _
  by_cases h : j = X i ∨ j = Y i
  · simp only [ite_eq_left h]
    exact continuous_const
  simp only [ite_eq_right h]
  fun_prop

omit [Fintype ι] in
lemma esSolve_kernel {X Y : ι → σ} (h : ∀ i, X i ≠ Y i)
    {q : ι × σ → ℝ} (hq : ∀ i, q (i,X i) ≠ 0) {x y : ι → ℝ}
    (he : ∀ i, q (i,X i)*x i + q (i,Y i)*y i = 0)
    (W : ι × σ → ℕ) (r : ℝ) :
    esKernel q (esMix X Y (esSolve X Y q x W r) y (fun p => r^W p)) := by
  intro i
  let Z := esMix X Y (esSolve X Y q x W r) y (fun p => r^W p)
  have hh (j : σ) : q (i,j) * Z (i,j) =
      (if j = X i then q (i,X i) * esSolve X Y q x W r i else 0) +
      (if j = Y i then q (i,Y i) * y i else 0) +
      (if j = X i ∨ j = Y i then 0 else q (i,j) * r^W (i,j)) := by
    by_cases hj : j = X i
    · subst j
      simp [Z, esMix, h]
    by_cases hj' : j = Y i
    · subst j
      simp [Z, esMix, hj]
    simp [Z, esMix, hj, hj']
  change ∑ j, q (i,j)* Z (i,j) = 0
  simp only [hh, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [esSolve, mul_sub, mul_div_cancel₀ _ (hq i)]
  linarith [he i]

lemma esMon_power (W k : ι → ℕ) (r : ℝ) :
    erMon (fun i => r^W i) k = r^erWt W k := by
  simp only [erMon, erWt, ← pow_mul, Finset.prod_pow_eq_pow_sum]

lemma esTerm_cont {x : ℝ → ι → ℝ} (hx : ∀ i, Continuous fun r => x r i)
    (k u : ι → ℕ) : Continuous (fun r => erTerm (x r) k u) := by
  unfold erTerm erMon
  apply continuous_const.mul
  apply continuous_finsetProd
  exact fun i _ => (hx i).pow _

end
end

section

open Finset
section
variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ] [DecidableEq σ]

lemma esLeading {X Y : ι → σ} (h : ∀ i, X i ≠ Y i)
    {d w : ι → ℕ} {x : ι → ℝ} {M N L : ℕ} (hI : erSmall d w x N L M)
    {s : ι → ℤ} (hs : ∀ i, (s i).natAbs = 1)
    {k : κ → ι × σ → ℕ} {c : κ → ℤ} (hk : Function.Injective k)
    (hd : ∀ t, esDeg (k t) = d) (hc : erNorm c ≤ 2^L)
    (T : κ → ℕ) (hT : ∀ a b, T a = T b → esOut X Y (k a) = esOut X Y (k b))
    (z : κ) (hz : c z ≠ 0) :
    ∃ u, M * erWt w u < N ∧
      (∑ t ∈ univ.filter (fun t => T t = T z),
        ((c t * esSign s (esRead Y (k t)) : ℤ) : ℝ) * erTerm x (esRead X (k t)) u) ≠ 0 := by
  classical
  let A := {t : κ // T t = T z}
  let l (a : A) := esRead X (k a)
  let C (t : κ) := c t * esSign s (esRead Y (k t))
  have hl : Function.Injective l := by
    intro a b hab
    exact Subtype.ext (hk (esFull_inj h ((hd a).trans (hd b).symm)
      hab (hT _ _ (a.property.trans b.property.symm))))
  have hD (a : A) : l a ≤ d := (esRead_le X (k a)).trans_eq (hd a)
  have hcn (t : κ) : (C t).natAbs = (c t).natAbs := by
    rw [show C t = _ from rfl, Int.natAbs_mul, esSign_size hs, mul_one]
  have hne : (fun a : A => C a) ≠ 0 := by
    intro he
    have hh : C z = 0 := congrFun he ⟨z,rfl⟩
    exact hz (Int.natAbs_eq_zero.mp ((hcn z).symm.trans (by simp [hh])))
  have hc' : erNorm (fun a : A => C a) ≤ 2^L := by
    apply le_trans _ hc
    unfold erNorm
    simp only [hcn]
    simpa [A] using (Nat.le.intro
      (Fintype.sum_subtype_add_sum_subtype (fun t => T t = T z) (fun t => (c t).natAbs)))
  obtain ⟨u,hu,hu'⟩ := hI l _ hD hc' (erVal_exists hl hD hne)
  refine ⟨u,hu,?_⟩
  rw [Finset.sum_subtype _ (p:=fun t => T t = T z) (by simp)]
  exact hu'

lemma esCurve_nonzero (T : κ → ℕ) (m : ℕ) (A : κ → ℝ → ℝ)
    (hm : ∀ t, T t < m → ∀ r, A t r = 0) (hA : ∀ t, Continuous (A t))
    (h : (∑ t ∈ univ.filter (fun t => T t = m), A t 0) ≠ 0) :
    ∃ r : ℝ, (∑ t, A t r * r^T t) ≠ 0 := by
  let g (r : ℝ) := ∑ t, A t r * r^(T t-m)
  have hg : Continuous g := by
    apply continuous_finsetSum
    intro t _
    exact (hA t).mul (continuous_id.pow _)
  have h0 : g 0 ≠ 0 := by
    refine ne_of_eq_of_ne ?_ h
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    rcases lt_trichotomy (T t) m with ht|ht|ht
    · simp [hm t ht, ht.ne]
    · simp [ht]
    · simp [zero_pow (Nat.sub_pos_of_lt ht).ne', ht.ne']
  have hpos : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hrg⟩ := (hpos.and
    ((hg.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,ne_of_eq_of_ne ?_ (mul_ne_zero hrg (pow_ne_zero m hr.ne'))⟩
  unfold g
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rcases lt_or_ge (T t) m with ht|ht
  · simp [hm t ht]
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht]

end
end

section

open Finset
section
variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ] [DecidableEq σ]

def esHigh (q : σ → ℚ) (w C : ℕ) : Prop :=
  ∃ X Y, X ≠ Y ∧ q X ≠ 0 ∧ 2^w ≤ (q Y / q X).den ^ C

def esPlane (q : ι → σ → ℚ) (z : ι × σ → ℝ) : Prop :=
  esKernel (fun p => (q p.1 p.2 : ℝ)) z

lemma esSign_choice (a b : ℚ) (ha : a ≠ 0) {w C : ℕ} (h : 2^w ≤ (b/a).den ^ C) :
    ∃ (s : ℤ) (x : ℝ), s.natAbs = 1 ∧ a*x + b*s = (0:ℝ) ∧ erAt x w C := by
  let r := b/a
  let s : ℤ := if 0 ≤ r.num then -1 else 1
  let x : ℝ := (r.num.natAbs : ℝ)/r.den
  have hs : s.natAbs = 1 := by unfold s; split <;> decide
  have eq : x = -(r : ℝ)*s := by
    rw [Rat.cast_def]
    unfold x s
    by_cases h0 : 0 ≤ r.num
    · simp [h0, abs_of_nonneg (show (0:ℝ) ≤ r.num by exact_mod_cast h0)]
    · simp [h0, neg_div, abs_of_neg
        (show (r.num : ℝ) < 0 by exact_mod_cast (lt_of_not_ge h0))]
  refine ⟨s,x,hs,?_,r.num.natAbs,r.den,r.reduced,r.den_pos,rfl,h⟩
  rw [eq, show r = b / a from rfl, Rat.cast_div]
  have hA : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  field_simp
  ring

lemma esFirst {X Y : ι → σ} (h : ∀ i, X i ≠ Y i)
    {q : ι × σ → ℝ} (hq : ∀ i, q (i,X i) ≠ 0)
    {s : ι → ℤ} (hs : ∀ i, (s i).natAbs = 1) {x : ι → ℝ}
    (he : ∀ i, q (i,X i)*x i + q (i,Y i)*(s i : ℝ) = 0)
    {d w : ι → ℕ} {M N L : ℕ} (hI : erSmall d w x N L M)
    {k : κ → ι × σ → ℕ} {c : κ → ℤ} (hk : Function.Injective k)
    (hd : ∀ t, esDeg (k t) = d) (hc : erNorm c ≤ 2^L) (hne : c ≠ 0) :
    ∃ u, M * erWt w u < N ∧ ∃ z, esKernel q z ∧ erVal k c z (esLift X u) ≠ 0 := by
  classical
  have hd' (t : κ) : esOut X Y (k t) ≤ fun p => d p.1 :=
    fun p => (esOut_le X Y _ p).trans_eq (congrFun (hd t) _)
  obtain ⟨W,hW,hW'⟩ := esCodes _ hd'
  let T (t : κ) := erWt W (esOut X Y (k t))
  have hsupp : (univ.filter fun t => c t ≠ 0).Nonempty := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨a,ha,ha'⟩ := Finset.exists_min_image _ T hsupp
  obtain ⟨u,hu,hu'⟩ := esLeading h hI hs hk hd hc T hW' a (mem_filter.mp ha).2
  let A (t : κ) (r : ℝ) := ((c t * esSign s (esRead Y (k t)) : ℤ) : ℝ) *
    erTerm (esSolve X Y q x W r) (esRead X (k t)) u
  have hA (t) : Continuous (A t) := continuous_const.mul
    (esTerm_cont (esSolve_cont X Y q x W) _ _)
  have heA (t) (ht : T t < T a) (r) : A t r = 0 := by
    have hc0 : c t = 0 := by
      by_contra hn
      exact ht.not_ge (ha' t (mem_filter.mpr ⟨mem_univ _,hn⟩))
    simp [A,hc0]
  have h0 : (∑ t ∈ univ.filter (fun t => T t = T a), A t 0) ≠ 0 := by
    simpa only [A, esSolve_zero _ _ _ _ hW] using hu'
  obtain ⟨r,hr⟩ := esCurve_nonzero T (T a) A heA hA h0
  refine ⟨u,hu,_,esSolve_kernel h hq he W r,ne_of_eq_of_ne ?_ hr⟩
  unfold erVal
  apply Finset.sum_congr rfl
  intro t _
  rw [esMixed_term h, esMon_power]
  unfold A T
  push_cast
  ring

theorem esIndex {d w : ι → ℕ} {m C M J N L : ℕ} (hI : erIndexAt m C M J)
    (hm : (erAct d).card ≤ m) (hw : ∀ i, 0 < d i → w i*d i = N)
    (hs : ∀ i j, i ≠ j → 0 < d i → d i ≤ d j → J*d i ≤ d j)
    (hN : J*(L+erSize d+1) < N)
    {q : ι → σ → ℚ} (hq : ∀ i, esHigh (q i) (w i) C)
    {k : κ → ι × σ → ℕ} {c : κ → ℤ} (hk : Function.Injective k)
    (hd : ∀ t, esDeg (k t) = d) (hc : erNorm c ≤ 2^L) (hne : c ≠ 0) :
    ∃ (X : ι → σ) (u : ι → ℕ), M * erWt w u < N ∧
      ∃ z, esPlane q z ∧ erVal k c z (esLift X u) ≠ 0 := by
  choose X Y h hX hY using hq
  choose s x hs' he hx using fun i => esSign_choice (q i (X i)) (q i (Y i)) (hX i) (hY i)
  have hq' (i : ι) : (q i (X i) : ℝ) ≠ 0 := by exact_mod_cast hX i
  have hI' : erSmall d w x N L M := hI d w x N L hm (fun i hi => ⟨hx i,hw i hi⟩) hs hN
  exact ⟨X, esFirst (q:=fun p => (q p.1 p.2 : ℝ)) h hq' hs' he hI' hk hd hc hne⟩

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

def esCounts (f : Fin n → σ) (j : σ) : ℕ := (univ.filter fun p => f p = j).card

abbrev esRow (n : ℕ) (σ : Type) [DecidableEq σ] := Set.range (@esCounts σ _ n)

abbrev esBox (d : ι → ℕ) (σ : Type) [DecidableEq σ] := ∀ i, esRow (d i) σ

def esOf (f : Fin n → σ) : esRow n σ := ⟨esCounts f, f, rfl⟩

noncomputable def esWord (u : esRow n σ) : Fin n → σ := Classical.choose u.property

def esPower (u : esBox d σ) (p : ι × σ) : ℕ := (u p.1).val p.2

omit [Fintype σ] in
lemma esWord_spec (u : esRow n σ) : esCounts (esWord u) = u.val :=
  Classical.choose_spec u.property

omit [Fintype σ] in
lemma esOf_word (u : esRow n σ) : esOf (esWord u) = u := Subtype.ext (esWord_spec u)

lemma esRow_degree (u : esRow n σ) : ∑ j, u.val j = n := by
  obtain ⟨_,f,rfl⟩ := u
  simpa [esCounts] using (Finset.sum_fiberwise univ f fun _ => 1 : _ = (_ : ℕ))

omit [Fintype ι] [DecidableEq ι] in
lemma esPower_degree (u : esBox d σ) : esDeg (esPower u) = d := by
  funext i
  exact esRow_degree (u i)

omit [Fintype ι] [Fintype σ] [DecidableEq ι] in
lemma esPower_inj : Function.Injective (@esPower ι σ _ d) := by
  intro u v h
  exact funext fun i => Subtype.ext (funext fun j => congrFun h (i,j))

lemma esRow_prod {M : Type} [CommMonoid M] (f : Fin n → σ) (x : σ → M) :
    (∏ p, x (f p)) = ∏ j, x j ^ (esCounts f j) := by
  simpa only [esCounts, Finset.prod_const] using (Finset.prod_fiberwise' univ f x).symm

lemma esWord_prod {M : Type} [CommMonoid M] (u : esRow n σ) (x : σ → M) :
    (∏ p, x (esWord u p)) = ∏ j, x j ^ u.val j :=
  (esRow_prod _ x).trans (by rw [esWord_spec])

lemma esRow_card (n : ℕ) :
    Fintype.card (esRow n σ) ≤ Fintype.card σ ^ n := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    (Fintype.card_le_of_surjective (@esOf σ _ n) fun u => ⟨esWord u,esOf_word u⟩)

lemma esBox_card (d : ι → ℕ) :
    Fintype.card (esBox d σ) ≤ Fintype.card σ ^ erSize d := by
  rw [Fintype.card_pi,erSize,← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => esRow_card _

omit [Fintype ι] [DecidableEq ι] in
lemma esPower_le (u : esBox d σ) : esPower u ≤ fun p => d p.1 := by
  rintro ⟨i,j⟩
  have := Finset.single_le_sum (f:=(u i).val) (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact this.trans_eq (esRow_degree (u i))

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

noncomputable def esEntry (A : Matrix σ τ ℤ) (u : esRow n σ) (v : esRow n τ) : ℤ :=
  ∑ f ∈ univ.filter (fun f : Fin n → τ => esOf f = v), ∏ p, A (esWord u p) (f p)

noncomputable def esMatrix (A : ι → Matrix σ τ ℤ) (u : esBox d σ) (v : esBox d τ) : ℤ :=
  ∏ i, esEntry (A i) (u i) (v i)

noncomputable def esPush (A : ι → Matrix σ τ ℤ)
    (c : esBox d σ → ℤ) (v : esBox d τ) : ℤ :=
  ∑ u, c u * esMatrix A u v

noncomputable def esAct (A : ι → Matrix σ τ ℤ) (x : ι × τ → ℝ) (p : ι × σ) : ℝ :=
  ∑ j, (A p.1 p.2 j : ℝ) * x (p.1, j)

noncomputable def esPoly (c : esBox d σ → ℤ) (x : ι × σ → ℝ) : ℝ :=
  ∑ u, (c u : ℝ) * erMon x (esPower u)

lemma esEntry_eval (A : Matrix σ τ ℤ) (u : esRow n σ) (x : τ → ℝ) :
    (∏ j, (∑ l, (A j l : ℝ) * x l)^u.val j) =
      ∑ v : esRow n τ, (esEntry A u v : ℝ) * ∏ l, x l ^ v.val l := by
  rw [← esWord_prod u (fun j => ∑ l, (A j l : ℝ) * x l), Fintype.prod_sum]
  rw [← Finset.sum_fiberwise _ (@esOf τ _ n)]
  apply Finset.sum_congr rfl
  intro v _
  rw [esEntry, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f hf
  have he : esCounts f = v.val := congrArg Subtype.val (Finset.mem_filter.mp hf).2
  rw [Finset.prod_mul_distrib, Int.cast_prod, esRow_prod f x, he]

lemma esMatrix_eval (A : ι → Matrix σ τ ℤ) (u : esBox d σ) (x : ι × τ → ℝ) :
    erMon (esAct A x) (esPower u) =
      ∑ v : esBox d τ, (esMatrix A u v : ℝ) * erMon x (esPower v) := by
  simp only [erMon, esPower, esAct, Fintype.prod_prod_type]
  have h (i : ι) := esEntry_eval (A i) (u i) (fun l => x (i,l))
  simp_rw [h]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [esMatrix, Int.cast_prod, Finset.prod_mul_distrib]

lemma esPush_eval (A : ι → Matrix σ τ ℤ) (c : esBox d σ → ℤ) (x : ι × τ → ℝ) :
    esPoly (esPush A c) x = esPoly c (esAct A x) := by
  simp only [esPoly, esPush, Int.cast_sum, Int.cast_mul, Finset.sum_mul, esMatrix_eval,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma esPoly_ext {c c' : esBox d σ → ℤ} (h : ∀ x, esPoly c x = esPoly c' x) : c = c' := by
  by_contra hn
  obtain ⟨x,hx⟩ := erVal_exists esPower_inj (fun u : esBox d σ => esPower_le u)
    (sub_ne_zero.mpr hn)
  apply hx
  simpa only [erVal, erTerm_zero, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    esPoly] using sub_eq_zero.mpr (h x)

omit [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ] in
lemma esAct_mul (A : ι → Matrix σ τ ℤ) (B : ι → Matrix τ υ ℤ) (x : ι × υ → ℝ) :
    esAct A (esAct B x) = esAct (fun i => A i * B i) x := by
  funext p
  simp only [esAct, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma esPush_comp (A : ι → Matrix σ τ ℤ) (B : ι → Matrix τ υ ℤ)
    (c : esBox d σ → ℤ) :
    esPush B (esPush A c) = esPush (fun i => A i * B i) c := by
  apply esPoly_ext
  intro x
  rw [esPush_eval, esPush_eval, esAct_mul, esPush_eval]

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

noncomputable def esLin (L : ι → σ → ℝ) (u : esBox d σ) :=
  ∑ i, ∑ j, ((u i).val j : ℝ) * L i j

noncomputable def esArch : AbsoluteValue ℤ ℝ :=
  AbsoluteValue.abs.comp (f:=Int.castRingHom ℝ) Int.cast_injective

lemma esArch_val (x : ℤ) : esArch x = |(x : ℝ)| := rfl

lemma esEntry_bound (φ : AbsoluteValue ℤ ℝ) (A : Matrix σ τ ℤ)
    (u : esRow n σ) (v : esRow n τ) {Y : σ → ℝ} {Z : τ → ℝ}
    (h : ∀ i j, φ (A i j) ≤ Real.exp (Y i + Z j)) :
    φ (esEntry A u v) ≤ (Fintype.card τ : ℝ)^n *
      Real.exp ((∑ i, (u.val i : ℝ) * Y i) + ∑ j, (v.val j : ℝ) * Z j) := by
  let L : ℝ := (∑ i, (u.val i : ℝ) * Y i) + ∑ j, (v.val j : ℝ) * Z j
  let S := univ.filter (fun f : Fin n → τ => esOf f = v)
  have hc : (S.card : ℝ) ≤ (Fintype.card τ : ℝ)^n := by
    exact_mod_cast (show S.card ≤ Fintype.card τ ^ n by
      simpa only [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ S)
  unfold esEntry
  apply (φ.sum_le _ _).trans
  refine le_trans (b:=(∑ _f ∈ S, Real.exp L)) ?_ ?_
  · apply Finset.sum_le_sum
    intro f hf
    have he : esCounts f = v.val := congrArg Subtype.val (Finset.mem_filter.mp hf).2
    rw [map_prod]
    refine le_trans (b:=∏ p, Real.exp (Y (esWord u p)+Z (f p)))
      (Finset.prod_le_prod₀ (fun p _ => φ.nonneg _) (fun p _ => h _ _)) ?_
    simp only [Real.exp_add]
    rw [Finset.prod_mul_distrib, esWord_prod u (fun i => Real.exp (Y i)),
        esRow_prod f (fun j => Real.exp (Z j)), he]
    simp only [L, Real.exp_add, Real.exp_sum, Real.exp_nat_mul, le_refl]
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

omit [DecidableEq ι] in
lemma esMatrix_bound (φ : AbsoluteValue ℤ ℝ) (A : ι → Matrix σ τ ℤ)
    (u : esBox d σ) (v : esBox d τ) {Y : ι → σ → ℝ} {Z : ι → τ → ℝ}
    (h : ∀ i j l, φ (A i j l) ≤ Real.exp (Y i j + Z i l)) :
    φ (esMatrix A u v) ≤ (Fintype.card τ : ℝ)^(erSize d) *
      Real.exp (esLin Y u + esLin Z v) := by
  rw [esMatrix, map_prod]
  apply le_trans (Finset.prod_le_prod₀ (fun i _ => φ.nonneg _)
    (fun i _ => esEntry_bound φ (A i) (u i) (v i) (h i)))
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, Finset.sum_add_distrib]
  exact le_rfl

omit [DecidableEq ι] in
lemma esLin_const (u : esBox d σ) (x : ℝ) :
    esLin (fun _ _ => x) u = erSize d * x := by
  simp only [esLin, ← Finset.sum_mul, ← Nat.cast_sum, esRow_degree, erSize]

omit [DecidableEq ι] in
lemma esMatrix_plain (φ : AbsoluteValue ℤ ℝ) {A : ι → Matrix σ τ ℤ} {B : ℝ}
    (h : ∀ i j l, φ (A i j l) ≤ Real.exp B)
    (u : esBox d σ) (v : esBox d τ) :
    φ (esMatrix A u v) ≤ (Fintype.card τ : ℝ)^(erSize d) *
      Real.exp (erSize d * B) := by
  simpa only [esLin_const, mul_zero, add_zero] using
    (esMatrix_bound φ A u v (Y:=fun _ _ => B) (Z:=fun _ _ => 0)
      fun i j l => by rw [add_zero]; exact h i j l)

omit [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] in
lemma esAct_smul (A : ι → Matrix σ τ ℤ) (x : ι × τ → ℝ) (b : ℤ) :
    esAct (fun i => b • A i) x = fun p => (b : ℝ) * esAct A x p := by
  funext p
  simp only [esAct, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum, mul_assoc]

lemma esPoly_smul (c : esBox d σ → ℤ) (b : ℤ) (x : ι × σ → ℝ) :
    esPoly (fun u => b*c u) x = b * esPoly c x := by
  simp only [esPoly, Int.cast_mul, Finset.mul_sum, mul_assoc]

lemma esPoly_scale (c : esBox d σ → ℤ) (b : ℝ) (x : ι × σ → ℝ) :
    esPoly c (fun p => b*x p) = b^(erSize d) * esPoly c x := by
  simp only [esPoly, erMon, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have he : (∑ p, esPower u p) = erSize d := by
    change erSize (esPower u) = _
    rw [esSize, esPower_degree]
  rw [he]
  ring

lemma esPush_smul (A : ι → Matrix σ τ ℤ) (c : esBox d σ → ℤ) (b : ℤ) :
    esPush (fun i => b • A i) c = fun v => b^(erSize d)*esPush A c v := by
  apply esPoly_ext
  intro x
  rw [esPush_eval, esAct_smul, esPoly_scale, esPoly_smul, esPush_eval, Int.cast_pow]

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

noncomputable def esShift (X : ι → σ) (x : ι × σ → ℝ) (y : ι → ℝ)
    (p : ι × σ) : ℝ := x p + if p.2 = X p.1 then y p.1 else 0

lemma esTaylor_one (x y : ℝ) {k n : ℕ} (h : k ≤ n) :
    (x+y)^k = ∑ a : Fin (n+1), ((k.choose a.val : ℝ) * x^(k-a.val)) * y^a.val := by
  rw [add_comm, add_pow]
  let f (u : ℕ) := y^u * x^(k-u) * (k.choose u : ℝ)
  refine Eq.trans (Finset.sum_subset (f:=f) (Finset.range_mono (Nat.succ_le_succ h)) ?_) ?_
  · intro j _ hj
    have hh : k < j := lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_of_not_gt (fun hm => hj (Finset.mem_range.mpr hm)))
    simp [f,Nat.choose_eq_zero_of_lt hh]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro u _
  unfold f
  ring

lemma esTaylor_row (x : σ → ℝ) (y : ℝ) (X : σ) (k : σ → ℕ) (h : k X ≤ n) :
    (∏ j, (x j + if j = X then y else 0)^k j) =
      ∑ a : Fin (n+1),
        (∏ j, ((k j).choose (if j = X then a.val else 0) : ℝ) *
          x j ^ (k j - if j = X then a.val else 0)) * y^a.val := by
  rw [← mul_prod_erase _ _ (mem_univ X)]
  simp only [ite_true, esTaylor_one _ _ h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_prod_erase _ _ (mem_univ X)]
  simp only [ite_true]
  have he : (∏ j ∈ univ.erase X, (x j + if j = X then y else 0)^k j) =
      ∏ j ∈ univ.erase X, ((k j).choose (if j = X then a.val else 0) : ℝ) *
        x j ^ (k j - if j = X then a.val else 0) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [he]
  ring

lemma esTaylor_mon (X : ι → σ) (x : ι × σ → ℝ) (y : ι → ℝ)
    (k : ι × σ → ℕ) (h : esRead X k ≤ d) :
    erMon (esShift X x y) k =
      ∑ a : erBox d, erTerm x k (esLift X (erDigits a)) * erMon y (erDigits a) := by
  have he (i : ι) := esTaylor_row (fun j => x (i,j)) (y i) (X i) (fun j => k (i,j)) (h i)
  rw [erMon, Fintype.prod_prod_type]
  simp only [esShift]
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [erTerm,erCh,erMon,Nat.cast_prod,Fintype.prod_prod_type,esLift,Pi.sub_apply,
    Finset.prod_mul_distrib,erDigits]

lemma esTaylor (X : ι → σ) (x : ι × σ → ℝ) (y : ι → ℝ) (c : esBox d σ → ℤ) :
    esPoly c (esShift X x y) =
      ∑ a : erBox d, erVal esPower c x (esLift X (erDigits a)) * erMon y (erDigits a) := by
  have he (u : esBox d σ) := esTaylor_mon X x y (esPower u)
    ((esRead_le X _).trans_eq (esPower_degree u))
  simp only [esPoly, he, erVal, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma esPoly_unique (d : ι → ℕ) (c c' : erBox d → ℝ)
    (h : ∀ y, (∑ a : erBox d, c a * erMon y (erDigits a)) =
      ∑ a : erBox d, c' a * erMon y (erDigits a)) : c = c' := by
  obtain ⟨W,hW⟩ := erCodes erDigits (erDigits_inj d) erDigits_le
  let F (z : erBox d → ℝ) : Polynomial ℝ :=
    ∑ a : erBox d, Polynomial.C (z a) * Polynomial.X^(erWt W (erDigits a))
  have he : F c = F c' := by
    apply Polynomial.funext
    intro r
    simpa only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, esMon_power] using h (fun i => r^W i)
  funext a
  have hf (z : erBox d → ℝ) : (F z).coeff (erWt W (erDigits a)) = z a := by
    simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun hh => hb (hW hh.symm))
    · simp
  rw [← hf c,← hf c',he]

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

def esPad (B : ι → Matrix σ σ ℤ) (X : ι → σ) (i : ι) :
    Matrix σ (Option σ) ℤ := Matrix.of fun j l =>
  l.elim (if j = X i then 1 else 0) (B i j)

noncomputable def esJoin (x : ι × σ → ℝ) (y : ι → ℝ) (p : ι × Option σ) : ℝ :=
  p.2.elim (y p.1) (fun j => x (p.1,j))

def esBase (v : esBox d (Option σ)) (p : ι × σ) : ℕ := (v p.1).val (some p.2)

def esError (v : esBox d (Option σ)) : erBox d :=
  fun i => ⟨(v i).val none, Nat.lt_succ_of_le (esPower_le v (i,none))⟩

omit [Fintype ι] [DecidableEq ι] in
lemma esPad_act (B : ι → Matrix σ σ ℤ) (X : ι → σ) (x : ι × σ → ℝ) (y : ι → ℝ) :
    esAct (esPad B X) (esJoin x y) = esShift X (esAct B x) y := by
  funext ⟨i,j⟩
  rw [esAct,Fintype.sum_option, esShift, esAct]
  by_cases hj : j = X i <;> simp [esJoin,esPad,hj,add_comm]

omit [DecidableEq ι] in
lemma esJoin_mon (x : ι × σ → ℝ) (y : ι → ℝ) (v : esBox d (Option σ)) :
    erMon (esJoin x y) (esPower v) = erMon x (esBase v) * erMon y (erDigits (esError v)) := by
  simp only [erMon, esPower, Fintype.prod_prod_type, Fintype.prod_option,
    esJoin, Option.elim, esBase, erDigits, esError, Finset.prod_mul_distrib]
  exact mul_comm _ _

noncomputable def esErrCoef (c : esBox d (Option σ) → ℤ) (x : ι × σ → ℝ)
    (a : erBox d) := ∑ v ∈ univ.filter (fun v => esError v = a),
    (c v : ℝ) * erMon x (esBase v)

lemma esJoin_eval (c : esBox d (Option σ) → ℤ) (x : ι × σ → ℝ) (y : ι → ℝ) :
    esPoly c (esJoin x y) = ∑ a : erBox d, esErrCoef c x a * erMon y (erDigits a) := by
  rw [esPoly, ← Finset.sum_fiberwise _ ((fun v : esBox d (Option σ) => esError v))]
  apply Finset.sum_congr rfl
  intro a _
  rw [esErrCoef, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [esJoin_mon, (mem_filter.mp hv).2, mul_assoc]

lemma esExtract {B : ι → Matrix σ σ ℤ} {X : ι → σ} {x : ι × σ → ℝ}
    {c : esBox d σ → ℤ} {u : ι → ℕ}
    (hne : erVal esPower c (esAct B x) (esLift X u) ≠ 0) :
    ∃ v, erDigits (esError v) = u ∧ esPush (esPad B X) c v ≠ 0 := by
  have he := esPoly_unique d (esErrCoef (esPush (esPad B X) c) x)
    (fun a => erVal esPower c (esAct B x) (esLift X (erDigits a))) (by
      intro y
      rw [← esJoin_eval, esPush_eval, esPad_act, esTaylor])
  have hu (i : ι) : u i ≤ d i := by
    simpa [esLift] using (erVal_ne_le hne esPower_le (i, X i))
  let a : erBox d := fun i => ⟨u i, Nat.lt_succ_of_le (hu i)⟩
  have ha : esErrCoef (esPush (esPad B X) c) x a ≠ 0 :=
    (congrFun he a).symm ▸ hne
  obtain ⟨v,hv,hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨v,congrArg erDigits (mem_filter.mp hv).2,
    fun hz => hv' (by simp [hz])⟩

def esSpans (q : ι → σ → ℚ) (B : ι → Matrix σ σ ℤ) : Prop :=
  ∀ z, esPlane q z → ∃ x, esAct B x = z

theorem esPerturb {w : ι → ℕ} {m C M J N L : ℕ} (hI : erIndexAt m C M J)
    (hm : (erAct d).card ≤ m) (hw : ∀ i, 0 < d i → w i*d i = N)
    (hs : ∀ i j, i ≠ j → 0 < d i → d i ≤ d j → J*d i ≤ d j)
    (hN : J*(L+erSize d+1) < N)
    {q : ι → σ → ℚ} (hq : ∀ i, esHigh (q i) (w i) C)
    {B : ι → Matrix σ σ ℤ} (hB : esSpans q B)
    {c : esBox d σ → ℤ} (hc : erNorm c ≤ 2^L) (hne : c ≠ 0) :
    ∃ (X : ι → σ) (v : esBox d (Option σ)), M * erWt w (erDigits (esError v)) < N ∧
      esPush (esPad B X) c v ≠ 0 := by
  obtain ⟨X,u,hu,z,hz,hz'⟩ := esIndex hI hm hw hs hN hq esPower_inj esPower_degree hc hne
  obtain ⟨x,rfl⟩ := hB z hz
  obtain ⟨v,rfl,hv⟩ := esExtract hz'
  exact ⟨X,v,hu,hv⟩

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

noncomputable def esMean (x : σ → ℝ) : ℝ := (∑ j, x j) / Fintype.card σ

noncomputable def esBar (d : ι → ℕ) (Y : ι → σ → ℝ) : ℝ :=
  ∑ i, d i * esMean (Y i)

noncomputable def esShifted (Y : ι → σ → ℝ) (u : esBox d σ) (i : ι) : ℝ :=
  ∑ j, ((u i).val j : ℝ) * (Y i j - esMean (Y i))

omit [DecidableEq σ] in
lemma esMean_sum [Nonempty σ] (x : σ → ℝ) : esMean x * Fintype.card σ = ∑ j, x j := by
  rw [esMean,div_mul_cancel₀ _ (by positivity)]

omit [DecidableEq σ] in
lemma esMean_center [Nonempty σ] (x : σ → ℝ) : (∑ j, (x j - esMean x)) = 0 := by
  rw [Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm,esMean_sum,sub_self]

omit [DecidableEq σ] in
lemma esMean_abs [Nonempty σ] {x : σ → ℝ} {a : ℝ} (h : ∀ j, |x j| ≤ a) :
    |esMean x| ≤ a := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card σ by positivity)
  rw [← abs_of_nonneg (show (0:ℝ) ≤ Fintype.card σ by positivity), ← abs_mul, esMean_sum]
  simpa [mul_comm] using ((Finset.abs_sum_le_sum_abs x univ).trans
    (Finset.sum_le_sum (fun j (_:j ∈ univ) => h j)))

omit [DecidableEq ι] in
lemma esShifted_sum (Y : ι → σ → ℝ) (u : esBox d σ) :
    ∑ i, esShifted Y u i = esLin Y u - esBar d Y := by
  simp only [esShifted, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    esRow_degree, esLin, esBar]

omit [Fintype σ] in
def esSwap (a b : σ) (u : esRow n σ) : esRow n σ :=
  ⟨fun j => u.val (Equiv.swap a b j), by
    refine ⟨fun p => Equiv.swap a b (esWord u p), ?_⟩
    funext j
    rw [← esWord_spec u]
    simp only [esCounts]
    apply congrArg Finset.card
    ext p
    have hh : Equiv.swap a b (esWord u p) = j ↔ esWord u p = Equiv.swap a b j :=
      (Equiv.swap a b).eq_symm_apply.symm
    simp [hh]⟩

omit [Fintype σ] in
lemma esSwap_swap (a b : σ) (u : esRow n σ) : esSwap a b (esSwap a b u) = u := by
  apply Subtype.ext
  funext j
  simp [esSwap]

lemma esShifted_cross [Nonempty σ] (Y : ι → σ → ℝ) (d : ι → ℕ) (i j : ι)
    (hji : j ≠ i) : ∑ u : esBox d σ, esShifted Y u i * esShifted Y u j = 0 := by
  let Z (u : esBox d σ) := esShifted Y u j
  have he (a b : σ) :
      ∑ u : esBox d σ, ((u i).val a : ℝ) * Z u =
        ∑ u : esBox d σ, ((u i).val b : ℝ) * Z u := by
    let f (u : esBox d σ) := Function.update u i (esSwap a b (u i))
    have hf : Function.Involutive f := by
      intro u
      simp [f, esSwap_swap]
    have hv (u : esBox d σ) : Z (f u) = Z u := by simp [Z, esShifted, f, hji]
    have ht (u : esBox d σ) : ((f u) i).val b = (u i).val a := by simp [f, esSwap]
    have hr : ∑ u, (((f u) i).val b : ℝ) * Z (f u) = ∑ u, ((u i).val b : ℝ) * Z u :=
      Equiv.sum_comp (hf.toPerm f) (fun u => ((u i).val b : ℝ) * Z u)
    simpa only [hv,ht] using hr
  have hh (u : esBox d σ) : esShifted Y u i * esShifted Y u j =
      ∑ a, ((u i).val a : ℝ)*Z u*(Y i a - esMean (Y i)) := by
    conv_lhs => lhs; unfold esShifted
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
  obtain ⟨b⟩ := ‹Nonempty σ›
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, he _ b]
  rw [← Finset.mul_sum,esMean_center,mul_zero]

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

variable [Nonempty σ] {Y : ι → σ → ℝ} {w : ι → ℕ} {C N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma esShifted_bound (hw : ∀ i, w i*d i = N) (hY : ∀ i j, |Y i j| ≤ C*(w i : ℝ))
    (i : ι) (u : esBox d σ) : |esShifted Y u i| ≤ 2*(C:ℝ)*N := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ j, ((u i).val j : ℝ) * (2*C*w i)) (Finset.sum_le_sum ?_) ?_
  · intro j _
    rw [abs_mul, Nat.abs_cast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (abs_sub _ _).trans
    linarith only [hY i j,esMean_abs (hY i)]
  rw [← Finset.sum_mul, ← Nat.cast_sum, esRow_degree, ← hw i, Nat.cast_mul]
  exact le_of_eq (by ring)

lemma esVariance (hw : ∀ i, w i*d i = N) (hY : ∀ i j, |Y i j| ≤ C*(w i : ℝ)) :
    (∑ u : esBox d σ, (esLin Y u - esBar d Y)^2) ≤
      (Fintype.card ι : ℝ) * (Fintype.card (esBox d σ) : ℝ) * (2*(C:ℝ)*N)^2 := by
  simp only [← esShifted_sum, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : ι) : (∑ u : esBox d σ, ∑ j, esShifted Y u i * esShifted Y u j) ≤
      (Fintype.card (esBox d σ) : ℝ)*((2*(C:ℝ)*N)*(2*C*N)) := by
    rw [Finset.sum_comm,Finset.sum_eq_single i]
    · have hdiag (u : esBox d σ) : esShifted Y u i * esShifted Y u i ≤
          (2*(C:ℝ)*N)*(2*C*N) := by
        simpa [sq] using pow_le_pow_left₀ (abs_nonneg _) (esShifted_bound hw hY i u) 2
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hdiag u)
    · exact fun j _ hj => esShifted_cross Y d i j hj
    · simp
  simp_rw [show ∀ (u : esBox d σ) i j, esShifted Y u i * esShifted Y u j =
    esShifted Y u j * esShifted Y u i from fun _ _ _ => mul_comm _ _]
  simpa [mul_assoc,mul_comm,mul_left_comm] using Finset.sum_le_sum
    (s:=Finset.univ) (fun i _ => h i)

def esBadRow (d : ι → ℕ) (C N : ℕ) (Y : ι → σ → ℝ) (u : esBox d σ) :=
  (Fintype.card ι : ℝ) * N < C * (esLin Y u - esBar d Y)

open scoped Classical in
noncomputable def esBadSet (d : ι → ℕ) (C N : ℕ) (Y : ι → σ → ℝ) :=
  univ.filter (esBadRow d C N Y)

lemma esBad_count [Nonempty ι] (hw : ∀ i, w i*d i = N) (hN : 0 < N)
    (hY : ∀ i j, |Y i j| ≤ C*(w i : ℝ)) :
    (esBadSet d C N Y).card * Fintype.card ι ≤
      4*C^4 * Fintype.card (esBox d σ) := by
  classical
  let m := Fintype.card ι
  let S := esBadSet d C N Y
  have hh : (S.card : ℝ) * ((m:ℝ) * N)^2 ≤
      C^2 * ((m:ℝ) * Fintype.card (esBox d σ) * (2*C*N)^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (esVariance hw hY) (sq_nonneg _))
    rw [Finset.mul_sum,← nsmul_eq_mul,← Finset.sum_const]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    apply Finset.sum_le_sum
    intro u hu
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_of_lt (Finset.mem_filter.mp hu).2) 2
  have hm : 0 < m := Fintype.card_pos
  suffices (S.card : ℝ) * m ≤ 4*(C:ℝ)^4*Fintype.card (esBox d σ) by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m*(N:ℝ)^2 by positivity)
  linarith only [hh]

variable {ν : Type} [Fintype ν]

open scoped Classical in
noncomputable def esBadAll (d : ι → ℕ) (C N : ℕ) (L : ν → ι → σ → ℝ) :=
  univ.filter (fun p : ν × esBox d σ => esBadRow d C N (L p.1) p.2)

lemma esBadAll_card [Nonempty ι] (hw : ∀ i, w i*d i = N) (hN : 0 < N)
    {L : ν → ι → σ → ℝ} (hL : ∀ v i j, |L v i j| ≤ C*(w i : ℝ))
    (hm : 8*C^4*Fintype.card ν ≤ Fintype.card ι) :
    2*(esBadAll d C N L).card ≤ Fintype.card (esBox d σ) := by
  classical
  have he : (esBadAll d C N L).card = ∑ v, (esBadSet d C N (L v)).card := by
    unfold esBadAll esBadSet
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [he]
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=ι))
  rw [mul_assoc,Finset.sum_mul]
  apply le_trans (Nat.mul_le_mul_left 2 (Finset.sum_le_sum (s:=univ)
    (fun v _ => esBad_count hw hN (hL v))))
  rw [sum_const,card_univ,smul_eq_mul]
  calc
    _ = Fintype.card (esBox d σ) * (8*C^4*Fintype.card ν) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hm

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

lemma esSiegel {κ J : Type} [Fintype κ] [Nonempty κ] [Fintype J] {E : ℕ}
    (A : Matrix J κ ℤ) (h : ∀ l t, esArch (A l t) ≤ (2:ℝ)^E)
    (hJ : 2*Fintype.card J ≤ Fintype.card κ) (hκ : Fintype.card κ ≤ 2^E) :
    ∃ c : κ → ℤ, c ≠ 0 ∧ erNorm c ≤ 2^(3*E) ∧ ∀ l, ∑ t, c t * A l t = 0 := by
  by_cases h0 : 0 < Fintype.card J
  swap
  · have : IsEmpty J := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    refine ⟨1,one_ne_zero,?_,fun l => isEmptyElim l⟩
    simp [erNorm]
    exact hκ.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  let _ : SeminormedAddCommGroup (Matrix J κ ℤ) := Matrix.seminormedAddCommGroup
  have hA : ‖A‖ ≤ (2:ℝ)^E := by
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro l t
    rw [Int.norm_eq_abs]
    exact h l t
  obtain ⟨v,hv,hz,hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A (by omega) h0
  have hlt : (Fintype.card J : ℝ) < Fintype.card κ := by
    exact_mod_cast (by omega : Fintype.card J < Fintype.card κ)
  have hle : (Fintype.card J : ℝ)/(Fintype.card κ-Fintype.card J : ℝ) ≤ 1 := by
    rw [div_le_one (sub_pos.mpr hlt)]
    have hh : 2*(Fintype.card J : ℝ) ≤ Fintype.card κ := by exact_mod_cast hJ
    linarith
  have hb' : ‖v‖ ≤ (2:ℝ)^(2*E) := by
    calc
      _ ≤ _ := hb
      _ ≤ (Fintype.card κ : ℝ)*max 1 ‖A‖ := by
        apply Real.rpow_le_self_of_one_le _ hle
        have h1 : (1:ℝ) ≤ Fintype.card κ := by
          exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
        exact one_le_mul_of_one_le_of_one_le h1 (le_max_left _ _)
      _ ≤ (2:ℝ)^E * (2:ℝ)^E :=
        mul_le_mul (by exact_mod_cast hκ) (max_le (one_le_pow₀ (by norm_num)) hA)
          (le_trans zero_le_one (le_max_left _ _)) (by positivity)
      _ = _ := by rw [← pow_add,two_mul]
  have hnv : erNorm v ≤ 2^(3*E) := by
    calc
      _ ≤ ∑ _ : κ, 2^(2*E) := by
        apply Finset.sum_le_sum
        intro t _
        have hh := (norm_le_pi_norm v t).trans hb'
        rw [Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hh
        exact_mod_cast hh
      _ = Fintype.card κ * 2^(2*E) := by simp
      _ ≤ 2^E * 2^(2*E) := Nat.mul_le_mul_right _ hκ
      _ = _ := by rw [← pow_add]; congr 1; omega
  refine ⟨v,hv,hnv,?_⟩
  intro l
  have he := congrFun hz l
  simp only [Matrix.mulVec_apply_eq_sum,Pi.zero_apply] at he
  simp_rw [mul_comm _ (v _)] at he
  exact he

variable {ν : Type} [Fintype ν]

omit [Fintype ι] [Fintype σ] [DecidableEq ι] in
lemma esBox_nonempty (d : ι → ℕ) [Nonempty σ] : Nonempty (esBox d σ) :=
  ⟨fun _ => esOf (fun _ => Classical.choice ‹Nonempty σ›)⟩

lemma esBad_mem {L : ν → ι → σ → ℝ} {C N : ℕ} (p : ν × esBox d σ) :
    p ∈ esBadAll d C N L ↔ esBadRow d C N (L p.1) p.2 := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (mem_univ _))

lemma esAux [Nonempty ι] [Nonempty σ] {w : ι → ℕ} {C N E : ℕ}
    (hw : ∀ i, w i*d i = N) (hN : 0 < N)
    {L : ν → ι → σ → ℝ} (hL : ∀ v i j, |L v i j| ≤ C*(w i : ℝ))
    (hm : 8*C^4*Fintype.card ν ≤ Fintype.card ι)
    (A : ν → Matrix σ σ ℤ)
    (hA : ∀ v (u z : esBox d σ), esArch (esMatrix (fun _ => A v) u z) ≤ (2:ℝ)^E)
    (hE : Fintype.card (esBox d σ) ≤ 2^E) :
    ∃ c : esBox d σ → ℤ, c ≠ 0 ∧ erNorm c ≤ 2^(3*E) ∧ ∀ v (z : esBox d σ),
      esPush (fun _ => A v) c z ≠ 0 →
        (C:ℝ) * (esLin (L v) z - esBar d (L v)) ≤ Fintype.card ι * (N:ℝ) := by
  let : Nonempty (esBox d σ) := esBox_nonempty d
  let S := esBadAll d C N L
  let M : Matrix S (esBox d σ) ℤ :=
    Matrix.of fun p u => esMatrix (fun _ => A p.val.1) u p.val.2
  have hS : 2*Fintype.card S ≤ Fintype.card (esBox d σ) := by
    rw [Fintype.card_coe]
    exact esBadAll_card hw hN hL hm
  obtain ⟨c,hc,hc',hvan⟩ := esSiegel M (fun p u => hA p.val.1 u p.val.2) hS hE
  refine ⟨c,hc,hc',?_⟩
  intro v z hz
  exact le_of_not_gt fun h => hz (hvan ⟨(v,z),(esBad_mem _).mpr h⟩)

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

lemma esAbs_bound (φ : AbsoluteValue ℤ ℝ) (x : ℤ) : φ x ≤ x.natAbs := by
  have h (n : ℕ) : φ n ≤ (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ]
      exact (φ.add_le _ _).trans (add_le_add ih (φ.map_one.le))
  rcases Int.natAbs_eq x with he|he
  · exact (congrArg φ he).le.trans (h _)
  · exact ((congrArg φ he).trans (φ.map_neg _)).le.trans (h _)

lemma esExp_two (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  simpa only [Real.exp_nat_mul, mul_one] using (show (2:ℝ)^n ≤ Real.exp (n*1) by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)

def esBasis (φ : AbsoluteValue ℤ ℝ) (A : Matrix σ σ ℤ) (B : ℕ) : Prop :=
  Fintype.card σ + 1 ≤ 2^B ∧
  (∀ j l, φ (A j l) ≤ (2:ℝ)^B) ∧
  (∀ j l, (A.adjugate j l).natAbs ≤ 2^B) ∧ Real.exp (-(B:ℝ)) ≤ φ A.det

def esBudget (B : ℕ) (d : ι → ℕ) := 2*(B*erSize d)

variable {φ : AbsoluteValue ℤ ℝ} {A : Matrix σ σ ℤ} {B : ℕ}

lemma esBasis_card (ha : esBasis φ A B) (d : ι → ℕ) :
    Fintype.card (esBox d σ) ≤ 2^esBudget B d := by
  refine (esBox_card d).trans ?_
  calc
    _ ≤ (2^B)^(erSize d) := Nat.pow_le_pow_left
      ((Nat.le_succ _).trans ha.1) _
    _ ≤ _ := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold esBudget; omega)

omit [DecidableEq ι] in
lemma esBasis_matrix (ha : esBasis φ A B) (ψ : AbsoluteValue ℤ ℝ)
    (u z : esBox d σ) :
    ψ (esMatrix (fun _ => A.adjugate) u z) ≤ (2:ℝ)^esBudget B d := by
  have h (i : ι) (j l : σ) : ψ (A.adjugate j l) ≤ Real.exp (Real.log ((2:ℝ)^B)) := by
    rw [Real.exp_log (by positivity)]
    exact (esAbs_bound _ _).trans (by exact_mod_cast ha.2.2.1 j l)
  have hc : (Fintype.card σ : ℝ) ≤ 2^B :=
    by exact_mod_cast ((Nat.le_succ _).trans ha.1)
  apply (esMatrix_plain ψ (A:=fun _ => A.adjugate) h u z).trans
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), esBudget, two_mul, pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) (by positivity)

lemma esBasis_push (ha : esBasis φ A B) {c : esBox d σ → ℤ}
    (hc : erNorm c ≤ 2^(3*esBudget B d)) (u : esBox d σ) :
    φ (esPush (fun _ => A.adjugate) c u) ≤ Real.exp (4*(esBudget B d : ℝ)) := by
  let E := esBudget B d
  apply (φ.sum_le _ _).trans
  calc
    _ ≤ ∑ t : esBox d σ, ((c t).natAbs : ℝ) * (2:ℝ)^E := by
      apply Finset.sum_le_sum
      intro t _
      rw [φ.map_mul]
      exact mul_le_mul (esAbs_bound _ _) (esBasis_matrix ha _ _ _) (φ.nonneg _) (by positivity)
    _ = (erNorm c : ℝ)*(2:ℝ)^E := by rw [← Finset.sum_mul,← Nat.cast_sum,erNorm]
    _ ≤ (2:ℝ)^(3*E)*(2:ℝ)^E :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      apply (esExp_two _).trans
      apply Real.exp_le_exp.mpr
      unfold E
      push_cast
      linarith

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

def esControlled (φ : AbsoluteValue ℤ ℝ) (A : Matrix σ σ ℤ)
    (L : ι → σ → ℝ) (R : ι → Matrix σ σ ℤ) : Prop :=
  ∀ i j k, φ ((A * R i) j k) ≤ Real.exp (L i j)

noncomputable def esCharge (C : ℕ) (w : ι → ℕ) (i : ι) (j : Option σ) : ℝ :=
  j.elim (C*(w i : ℝ)) (fun _ => 0)

omit [DecidableEq ι] in
lemma esLin_charge (C : ℕ) (w : ι → ℕ) (v : esBox d (Option σ)) :
    esLin (esCharge C w) v = C * (erWt w (erDigits (esError v)) : ℝ) := by
  simp only [esLin, Fintype.sum_option, esCharge, Option.elim, mul_zero,
    Finset.sum_const_zero, add_zero, erWt, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum,
    erDigits, esError]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
lemma esLin_add (L : ι → σ → ℝ) (u : esBox d σ) (K : ℝ) :
    esLin (fun i j => L i j + K) u = esLin L u + erSize d * K := by
  simpa only [esLin_const] using (show esLin (fun i j => L i j + K) u =
      esLin L u + esLin (fun _ _ => K) u by
    simp only [esLin, mul_add, Finset.sum_add_distrib])

variable {φ : AbsoluteValue ℤ ℝ} {A : Matrix σ σ ℤ} {B C : ℕ}
  {R : ι → Matrix σ σ ℤ} {L : ι → σ → ℝ} {w : ι → ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma esPad_some (A : Matrix σ σ ℤ) (R : ι → Matrix σ σ ℤ)
    (X : ι → σ) (i : ι) (j k : σ) :
    (A * esPad R X i) j (some k) = (A * R i) j k := by
  simp [Matrix.mul_apply,esPad]

omit [Fintype ι] [DecidableEq ι] in
lemma esPad_none (A : Matrix σ σ ℤ) (R : ι → Matrix σ σ ℤ)
    (X : ι → σ) (i : ι) (j : σ) :
    (A * esPad R X i) j none = A j (X i) := by
  simp [Matrix.mul_apply,esPad]

omit [Fintype ι] [DecidableEq ι] in
lemma esPad_bound (ha : esBasis φ A B) (hR : esControlled φ A L R)
    (hL : ∀ i j, |L i j| ≤ C*(w i : ℝ)) (X : ι → σ) (i : ι) (j : σ) (k : Option σ) :
    φ ((A * esPad R X i) j k) ≤ Real.exp (L i j + B + esCharge C w i k) := by
  cases k with
  | none =>
    rw [esPad_none]
    apply (ha.2.1 j (X i)).trans
    apply (esExp_two B).trans
    apply Real.exp_le_exp.mpr
    simp only [esCharge, Option.elim]
    linarith [(abs_le.mp (hL i j)).1]
  | some k =>
    rw [esPad_some]
    apply (hR i j k).trans
    apply Real.exp_le_exp.mpr
    simp [esCharge]

omit [DecidableEq ι] in
lemma esPad_matrix (ha : esBasis φ A B) (hR : esControlled φ A L R)
    (hL : ∀ i j, |L i j| ≤ C*(w i : ℝ)) (X : ι → σ)
    (u : esBox d σ) (v : esBox d (Option σ)) :
    φ (esMatrix (fun i => A * esPad R X i) u v) ≤
      Real.exp (esLin L u + esBudget B d + C * (erWt w (erDigits (esError v)) : ℝ)) := by
  apply (esMatrix_bound φ _ u v (Y:=fun i j => L i j + B) (Z:=esCharge C w)
    (esPad_bound ha hR hL X)).trans
  rw [esLin_charge, esLin_add]
  have hc : (Fintype.card (Option σ) : ℝ) ≤ Real.exp B := by
    rw [Fintype.card_option]
    exact (show ((Fintype.card σ + 1 : ℕ) : ℝ) ≤ 2^B by exact_mod_cast ha.1).trans
      (esExp_two B)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, esBudget]
  push_cast
  linarith

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

variable {φ : AbsoluteValue ℤ ℝ} {A : Matrix σ σ ℤ} {B C N : ℕ}
  {R : ι → Matrix σ σ ℤ} {L : ι → σ → ℝ} {w : ι → ℕ} {c : esBox d σ → ℤ}

lemma esPush_inv (A : Matrix σ σ ℤ) (P : ι → Matrix σ τ ℤ) (c : esBox d σ → ℤ) :
    esPush (fun i => A * P i) (esPush (fun _ => A.adjugate) c) =
      fun v => A.det^(erSize d)*esPush P c v := by
  rw [esPush_comp]
  simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    esPush_smul]

omit [DecidableEq ι] in
lemma esDet_bound (ha : esBasis φ A B) (d : ι → ℕ) :
    Real.exp (-(esBudget B d : ℝ)) ≤ φ (A.det^(erSize d)) := by
  rw [φ.map_pow]
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le ha.2.2.2 _)
  rw [← Real.exp_nat_mul, Real.exp_le_exp, esBudget]
  push_cast
  nlinarith only [show (0:ℝ) ≤ B*(erSize d : ℝ) by positivity]

lemma esPlace_bound (ha : esBasis φ A B) (hR : esControlled φ A L R)
    (hL : ∀ i j, |L i j| ≤ C*(w i : ℝ)) (hC : 0 < C)
    (hc : erNorm c ≤ 2^(3*esBudget B d))
    (hs : ∀ u, esPush (fun _ => A.adjugate) c u ≠ 0 →
      (C:ℝ) * (esLin L u - esBar d L) ≤ Fintype.card ι * (N:ℝ))
    (X : ι → σ) (v : esBox d (Option σ)) :
    φ (esPush (esPad R X) c v) ≤ Real.exp (esBar d L +
      Fintype.card ι * (N:ℝ)/C + C * erWt w (erDigits (esError v)) + 7 * esBudget B d) := by
  let E := esBudget B d
  let T := esBar d L + Fintype.card ι * (N:ℝ)/C + C * erWt w (erDigits (esError v))
  let P := esPad R X
  let c' := esPush (fun _ => A.adjugate) c
  have hterm (u : esBox d σ) :
      φ (c' u * esMatrix (fun i => A * P i) u v) ≤ Real.exp (T + 5 * E) := by
    by_cases hz : c' u = 0
    · rw [hz,zero_mul,φ.map_zero]
      exact (Real.exp_pos _).le
    rw [φ.map_mul]
    apply (mul_le_mul (esBasis_push ha hc u) (esPad_matrix ha hR hL X u v)
      (φ.nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    have hb : esLin L u - esBar d L ≤ Fintype.card ι * (N:ℝ)/C := by
      exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le (hs u hz))
    unfold T E
    linarith
  have hf : φ (A.det^(erSize d)*esPush P c v) ≤ Real.exp (T + 6 * E) := by
    rw [← congrFun (esPush_inv A P c) v]
    apply (φ.sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun u _ => hterm u)).trans
    rw [card_univ,nsmul_eq_mul]
    have hcard : (Fintype.card (esBox d σ) : ℝ) ≤ Real.exp E :=
      (show (Fintype.card (esBox d σ) : ℝ) ≤ 2^E by exact_mod_cast esBasis_card ha d).trans
        (esExp_two E)
    apply (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [φ.map_mul] at hf
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(E:ℝ)))
  apply (mul_le_mul_of_nonneg_right (esDet_bound ha d) (φ.nonneg _)).trans
  apply hf.trans
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold T E
  linarith

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

variable {ν : Type} [Fintype ν] [Nonempty ν] [Nonempty ι]
  {C B N : ℕ} {w : ι → ℕ} {L : ν → ι → σ → ℝ}

def esProductLaw (φ : ν → AbsoluteValue ℤ ℝ) : Prop :=
  ∀ x : ℤ, x ≠ 0 → 1 ≤ ∏ v, φ v x

omit [DecidableEq ι] [DecidableEq σ] [Nonempty ν] [Nonempty ι] in
lemma esBar_sum (hw : ∀ i, w i*d i = N)
    (hgap : ∀ i, C*(∑ v, esMean (L v i)) ≤ -(4*(Fintype.card ν : ℝ)*w i)) :
    C * (∑ v, esBar d (L v)) ≤ -(4*(Fintype.card ν : ℝ)*N*Fintype.card ι) := by
  simp only [esBar]
  rw [Finset.sum_comm,Finset.mul_sum]
  have h (i : ι) : C * (∑ v, (d i : ℝ)*esMean (L v i)) ≤ -(4*(Fintype.card ν : ℝ)*N) := by
    rw [← Finset.mul_sum, mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (hgap i) (Nat.cast_nonneg _)).trans
    rw [← hw i, Nat.cast_mul]
    exact le_of_eq (by ring)
  simpa [mul_comm] using Finset.sum_le_sum (s:=univ) (fun i _ => h i)

omit [DecidableEq ι] [DecidableEq σ] in
lemma esNegative (hw : ∀ i, w i*d i = N) (hN : 0 < N)
    (hgap : ∀ i, C*(∑ v, esMean (L v i)) ≤ -(4*(Fintype.card ν : ℝ)*w i))
    (hC : 0 < C) {E T : ℕ} (hE : 7*C*E < N) (hT : C^2*T < N) :
    (∑ v, (esBar d (L v) + Fintype.card ι * (N:ℝ)/C + C*T + 7 * E)) < 0 := by
  have hc : (0:ℝ) < C := by positivity
  have he : 7*(C:ℝ)*E < N := by exact_mod_cast hE
  have ht : (C:ℝ)^2*T < N := by exact_mod_cast hT
  have hm : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α:=ι))
  have hν : (0:ℝ) < Fintype.card ν := by positivity
  have hMN := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ N by positivity)
  have he' := mul_lt_mul_of_pos_left he hν
  have ht' := mul_lt_mul_of_pos_left ht hν
  have hm' := mul_le_mul_of_nonneg_left hMN hν.le
  apply lt_of_mul_lt_mul_left _ hc.le
  simp only [mul_zero, Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hd := congrArg (fun y : ℝ => (Fintype.card ν : ℝ)*y)
    (div_mul_cancel₀ ((Fintype.card ι : ℝ)*N) hc.ne')
  linarith only [esBar_sum hw hgap, he',ht',hm',hd,mul_pos hν (Nat.cast_pos.mpr hN)]

variable {φ : ν → AbsoluteValue ℤ ℝ} {A : ν → Matrix σ σ ℤ} {R : ι → Matrix σ σ ℤ}

lemma esProduct_zero (hφ : esProductLaw φ) (hA : ∀ v, esBasis (φ v) (A v) B)
    (hR : ∀ v, esControlled (φ v) (A v) (L v) R)
    (hw : ∀ i, w i*d i = N) (hN : 0 < N) (hC : 0 < C)
    (hL : ∀ v i j, |L v i j| ≤ C*(w i : ℝ))
    (hgap : ∀ i, C*(∑ v, esMean (L v i)) ≤ -(4*(Fintype.card ν : ℝ)*w i))
    (hE : 7*C*esBudget B d < N)
    {c : esBox d σ → ℤ} (hc : erNorm c ≤ 2^(3*esBudget B d))
    (hs : ∀ v u, esPush (fun _ => (A v).adjugate) c u ≠ 0 →
      (C:ℝ) * (esLin (L v) u - esBar d (L v)) ≤ Fintype.card ι * (N:ℝ))
    (X : ι → σ) (z : esBox d (Option σ)) (hz : C^2 * erWt w (erDigits (esError z)) < N) :
    esPush (esPad R X) c z = 0 := by
  by_contra hn
  have ht := (hφ _ hn).trans (Finset.prod_le_prod₀ (s:=univ)
    (fun v _ => (φ v).nonneg _) (fun v _ =>
      esPlace_bound (hA v) (hR v) (hL v) hC hc (hs v) X z))
  rw [← Real.exp_sum,Real.one_le_exp_iff] at ht
  exact (esNegative hw hN hgap hC hE hz).not_ge ht

theorem esNoFamily [Nonempty σ] {m J : ℕ}
    (hI : erIndexAt m C (C^2) J)
    (hφ : esProductLaw φ) (hA : ∀ v, esBasis (φ v) (A v) B)
    (hR : ∀ v, esControlled (φ v) (A v) (L v) R)
    (hw : ∀ i, w i*d i = N) (hN : 0 < N) (hC : 0 < C)
    (hL : ∀ v i j, |L v i j| ≤ C*(w i : ℝ))
    (hgap : ∀ i, C*(∑ v, esMean (L v i)) ≤ -(4*(Fintype.card ν : ℝ)*w i))
    (hE : 7*C*esBudget B d < N)
    (hm : 8*C^4*Fintype.card ν ≤ Fintype.card ι) (hm' : Fintype.card ι ≤ m)
    (hs : ∀ i j, i ≠ j → 0 < d i → d i ≤ d j → J*d i ≤ d j)
    (hJ : J*(3*esBudget B d + erSize d+1) < N)
    {q : ι → σ → ℚ} (hq : ∀ i, esHigh (q i) (w i) C)
    (hB : esSpans q R) : False := by
  obtain ⟨v⟩ := ‹Nonempty ν›
  obtain ⟨c,hc,hc',hvan⟩ := esAux hw hN hL hm (fun v => (A v).adjugate)
    (fun v => esBasis_matrix (hA v) esArch) (esBasis_card (hA v) d)
  have hcard : (erAct d).card ≤ m := (Finset.card_le_univ _).trans hm'
  obtain ⟨X,z,hz,hz'⟩ := esPerturb hI hcard (fun i _ => hw i) hs hJ hq hB hc' hc
  exact hz' (esProduct_zero hφ hA hR hw hN hC hL hgap hE hc' hvan X z hz)

end
end

section

open Finset
section
variable {ι σ τ υ : Type} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype υ]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
  {n : ℕ} {d : ι → ℕ}

open Filter

variable {ν : Type} [Fintype ν]

structure esSingle (φ : ν → AbsoluteValue ℤ ℝ) (A : ν → Matrix σ σ ℤ)
    (C w : ℕ) where
  q : σ → ℚ
  R : Matrix σ σ ℤ
  L : ν → σ → ℝ
  high : esHigh q w C
  cover : ∀ z : σ → ℝ, (∑ j, (q j : ℝ) * z j) = 0 →
    ∃ x : σ → ℝ, ∀ j, (∑ l, (R j l : ℝ) * x l) = z j
  control : ∀ v j l, φ v ((A v * R) j l) ≤ Real.exp (L v j)
  bound : ∀ v j, |L v j| ≤ C * (w : ℝ)
  gap : C * (∑ v, esMean (L v)) ≤ -(4 * (Fintype.card ν : ℝ) * w)

lemma esBasis_eventually (φ : AbsoluteValue ℤ ℝ) (A : Matrix σ σ ℤ) (hA : A.det ≠ 0) :
    ∀ᶠ B in atTop, esBasis φ A B := by
  have hN := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have hR := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))
  have h1 : ∀ᶠ B : ℕ in atTop, ∀ j l, φ (A j l) ≤ (2:ℝ)^B :=
    eventually_all.mpr fun j => eventually_all.mpr fun l =>
      hR.eventually (eventually_ge_atTop _)
  have h2 : ∀ᶠ B : ℕ in atTop, ∀ j l, (A.adjugate j l).natAbs ≤ 2^B :=
    eventually_all.mpr fun j => eventually_all.mpr fun l =>
      hN.eventually (eventually_ge_atTop _)
  have h3 : ∀ᶠ B : ℕ in atTop, Real.exp (-(B:ℝ)) < φ A.det :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually_lt_const
      (φ.pos hA)
  filter_upwards [h1,h2,h3,hN.eventually (eventually_ge_atTop (Fintype.card σ+1))]
    with B h1 h2 h3 h4
  exact ⟨h4,h1,h2,h3.le⟩

omit [DecidableEq ι] in
lemma esBudget_bound {C B J N : ℕ} (hN : 0 < N)
    (hk : 100*(14*C*B + 6*J*B + 2*J+1)*erSize d ≤ N)
    (hd : 0 < erSize d) :
    7*C*esBudget B d < N ∧ J*(3*esBudget B d + erSize d+1) < N := by
  unfold esBudget
  have hJ : J ≤ J*erSize d := by simpa using Nat.mul_le_mul_left J hd
  constructor <;> nlinarith only [hk, hJ, hN, Nat.zero_le (C*B*erSize d),
    Nat.zero_le (J*B*erSize d), Nat.zero_le (J*erSize d), hd]

theorem esNoHeights [Nonempty σ] [Nonempty ν] {C : ℕ} (hC : 0 < C)
    {φ : ν → AbsoluteValue ℤ ℝ} (hφ : esProductLaw φ) {A : ν → Matrix σ σ ℤ}
    (hA : ∀ v, (A v).det ≠ 0) :
    ∀ᶠ w in atTop, ¬ Nonempty (esSingle φ A C w) := by
  classical
  by_contra hn
  obtain ⟨B,hB⟩ := (eventually_all.mpr
    (fun v => esBasis_eventually (φ v) (A v) (hA v))).exists
  have ht : ∀ a, ∃ w ≥ a, Nonempty (esSingle φ A C w) := by
    simpa only [not_not] using frequently_atTop.mp (not_eventually.mp hn)
  let m := 8*C^4*Fintype.card ν
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨J,hJ,hI⟩ := erIndex m C (C^2) (by positivity)
  let K := 14*C*B + 6*J*B + 2*J+1
  obtain ⟨S,hS,h0,h1⟩ := erChoose m ((100*K+5*J+1)*m) J ht
  have hcard : Fintype.card S = m := (Fintype.card_coe _).trans hS
  have hs : 0 < Fintype.card S := hm.trans_eq hcard.symm
  have : Nonempty S := Fintype.card_pos_iff.mp hs
  let w (i : S) := i.val
  let H (i : S) : esSingle φ A C (w i) := Classical.choice (h0 i i.property).2
  obtain ⟨d,N,hN,hw,hk,_,hsep⟩ := erChoose_degrees (show 0 < K by unfold K; positivity)
    (J:=J) hs (w:=w) Subtype.val_injective
    (fun i => by rw [hcard]; exact (h0 i i.property).1)
    (fun i j => h1 i i.property j j.property)
  have hd : 0 < erSize d := by
    obtain ⟨i⟩ := ‹Nonempty S›
    exact (Nat.pos_of_mul_pos_left (a:=w i) (by rwa [hw])).trans_le (erSize_at d i)
  obtain ⟨hE,hbudget⟩ := esBudget_bound (C:=C) (B:=B) (J:=J) hN hk hd
  apply esNoFamily hI hφ hB (L:=fun v i => (H i).L v) (R:=fun i => (H i).R)
    (fun v i => (H i).control v) hw hN hC (fun v i => (H i).bound v)
    (fun i => (H i).gap) hE hcard.ge hcard.le hsep hbudget (q:=fun i => (H i).q)
    (fun i => (H i).high)
  intro z hz
  choose x hx using fun i => (H i).cover (fun j => z (i,j)) (hz i)
  exact ⟨fun p => x p.1 p.2, funext fun p => hx p.1 p.2⟩

end
end
