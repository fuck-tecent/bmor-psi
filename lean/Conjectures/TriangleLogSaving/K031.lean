import Conjectures.TriangleLogSaving.K022
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Round

open Finset Real

private noncomputable def E (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private lemma eadd (x y : ℝ) : E (x+y) = E x * E y := by
  unfold E
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma enorm (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

private lemma elip (x y : ℝ) : ‖E x - E y‖ ≤ |x-y| := by
  rw [show E x - E y = (E (x-y) - 1)*E y by rw [sub_mul, ← eadd]; ring_nf]
  rw [norm_mul, enorm, mul_one]
  simpa only [E, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y))

private lemma kgeom (u : ℝ) (r : ℕ) :
    ‖∑ i : Fin r, E (2*π*i.val*u)‖ * |sin (π*u)| ≤ 1 := by
  let z := E (2*π*u)
  have hz (i : ℕ) : E (2*π*(i:ℝ)*u) = z^i := by
    induction i with
    | zero => simp [z, E]
    | succ i ih =>
      rw [Nat.cast_succ, show 2*π*((i:ℝ)+1)*u = 2*π*i*u + 2*π*u by ring,
        eadd, ih, pow_succ]
  simp_rw [hz]
  have h := congrArg norm (geom_sum_mul z r)
  rw [norm_mul, ← Fin.sum_univ_eq_sum_range] at h
  have hs : ‖z - 1‖ = 2*|sin (π*u)| := by
    unfold z E
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    congr 3
    ring
  have hb : ‖z^r - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖z^r‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [z, norm_pow, enorm]
  rw [hs] at h
  nlinarith only [hb, h]

private lemma ksin (u : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    2*min u (1-u) ≤ |sin (π*u)| := by
  rcases le_or_gt u (1/2) with hu | hu
  · rw [min_eq_left (by linarith)]
    have h := le_sin_mul (show 0 ≤ 2*u by linarith) (show 2*u ≤ 1 by linarith)
    rw [show π/2*(2*u) = π*u by ring] at h
    exact h.trans (le_abs_self _)
  · rw [min_eq_right (by linarith)]
    have h := le_sin_mul (show 0 ≤ 2*(1-u) by linarith) (show 2*(1-u) ≤ 1 by linarith)
    rw [show π/2*(2*(1-u)) = π-π*u by ring, sin_pi_sub] at h
    exact h.trans (le_abs_self _)

set_option maxHeartbeats 700000 in
private lemma gridDist {m : ℕ} (hm : 0 < m) (j : ℤ) :
    |(j:ℝ)/m - (round ((j:ℝ)/m):ℝ)| =
    (min (Int.toNat (j % (m:ℤ))) (m - Int.toNat (j % (m:ℤ))) : ℕ) / (m:ℝ) := by
  let r := j % (m:ℤ)
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hmz.ne'
  have hr₁ : r < m := Int.emod_lt_of_pos _ hmz
  have he : j = r + (m:ℤ) * (j/(m:ℤ)) := by simpa [r, add_comm] using (Int.mul_ediv_add_emod j (m:ℤ)).symm
  have hp : (j:ℝ)/m = (r:ℝ)/m + (j/(m:ℤ):ℤ) := by
    nth_rw 1 [he]
    push_cast
    field_simp
  have hfloor : ⌊(r:ℝ)/m⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨
    div_nonneg (by exact_mod_cast hr₀) hmr.le, (div_lt_one hmr).mpr (by exact_mod_cast hr₁)⟩
  rw [hp, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub,
    abs_sub_round_eq_min, Int.fract, hfloor, Int.cast_zero, sub_zero]
  change _ = (↑(min r.toNat (m - r.toNat)) : ℝ) / m
  have hc : Int.toNat r ≤ m := by omega
  push_cast [Nat.cast_sub hc]
  rw [← min_div_div_right hmr.le, sub_div, div_self hmr.ne']
  have hcast := congrArg (fun n : ℤ => (n:ℝ)) (Int.natCast_toNat_eq_self.mpr hr₀)
  push_cast at hcast
  rw [hcast]

private lemma distanceSum (m : ℕ) (f : ℕ → ℝ) (_h0 : f 0 = 0)
    (hn : ∀ d, 0 ≤ f d) :
    (∑ a : Fin m, ∑ b : Fin m,
      f (Int.natAbs ((a.val : ℤ) - (b.val : ℤ)))) ≤
      ∑ d ∈ range m, (2*(m-d):ℝ) * f d := by
  let g : Fin m × Fin m → ℕ := fun ab =>
    Int.natAbs ((ab.1.val : ℤ) - (ab.2.val : ℤ))
  have hmapped : ∀ ab ∈ (univ : Finset (Fin m × Fin m)), g ab ∈ range m := by
    rintro ⟨a,b⟩ _
    have ha := a.isLt
    have hb := b.isLt
    apply mem_range.mpr
    dsimp [g]
    omega
  change (∑ a : Fin m, ∑ b : Fin m, (f ∘ g) (a,b)) ≤ _
  rw [← Finset.sum_product univ univ (f ∘ g), univ_product_univ, ← sum_fiberwise_of_maps_to hmapped (f ∘ g)]
  apply sum_le_sum
  intro d hd
  let S := (univ : Finset (Fin m × Fin m)).filter (fun ab => g ab = d)
  change (∑ ab ∈ S, f (g ab)) ≤ _
  calc
    _ = (S.card:ℝ)*f d := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun ab hab => congrArg f (mem_filter.mp hab).2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (hn _)
      have hdm := mem_range.mp hd
      have hcast : (m:ℝ) - d = ((m-d:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]
      rw [hcast]
      norm_cast
      let T := (range (m-d)) ×ˢ (univ : Finset Bool)
      let e : Fin m × Fin m → ℕ × Bool := fun ab =>
        (min ab.1.val ab.2.val, decide (ab.1.val ≤ ab.2.val))
      have hcard : S.card ≤ T.card := by
        apply card_le_card_of_injOn e
        · rintro ⟨a,b⟩ hab
          have heq : g (a,b) = d := (mem_filter.mp hab).2
          have ha := a.isLt
          have hb := b.isLt
          change (min a.val b.val, decide (a.val ≤ b.val)) ∈ T
          simp only [T, mem_product, mem_range, mem_univ, and_true]
          change Int.natAbs ((a.val:ℤ)-(b.val:ℤ)) = d at heq
          omega
        · rintro ⟨a,b⟩ hab ⟨c,k⟩ hck h
          have h1 : g (a,b) = d := (mem_filter.mp hab).2
          have h2 : g (c,k) = d := (mem_filter.mp hck).2
          have hmin := congrArg Prod.fst h
          have horder := congrArg Prod.snd h
          change decide (a.val ≤ b.val) = decide (c.val ≤ k.val) at horder
          change min a.val b.val = min c.val k.val at hmin
          change Int.natAbs ((a.val:ℤ)-(b.val:ℤ)) = d at h1
          change Int.natAbs ((c.val:ℤ)-(k.val:ℤ)) = d at h2
          have hord : a.val ≤ b.val ↔ c.val ≤ k.val := by simpa using horder
          have hfst : a.val = c.val := by omega
          have hsnd : b.val = k.val := by omega
          exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)
      simpa [T, card_product, Nat.mul_comm] using hcard

private noncomputable def K (m r : ℕ) (x : ℝ) : ℂ :=
  (1/(m:ℂ)) * ∑ t : Fin r, E (2*π*t.val*x/m)

private lemma kernel_le {m r : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : 0 < |x|) (hx' : |x| < m) :
    ‖K m r x‖ ≤ 1/(2*min |x| ((m:ℝ)-|x|)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let d := min |x| ((m:ℝ)-|x|)
  have hd : 0 < d := lt_min hx (by linarith)
  have h₀ := ksin (|x|/m) (by positivity) ((div_le_one hm').mpr hx'.le)
  rw [show 1 - |x| / ↑m = ((m:ℝ)-|x|)/m by rw [sub_div, div_self hm'.ne'], min_div_div_right hm'.le] at h₀
  have hsin : |sin (π*(|x|/m))| = |sin (π*(x/m))| := by
    by_cases h : 0 ≤ x
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), neg_div, mul_neg, sin_neg, abs_neg]
  rw [hsin] at h₀
  have hs : 2*d/m ≤ |sin (π*(x/m))| := by
    convert h₀ using 1
    unfold d
    ring
  have hgeom := kgeom (x/m) r
  simp_rw [show ∀ i : ℕ, 2*π*i*(x/m) = 2*π*i*x/m by intro i; ring] at hgeom
  have hb : ‖∑ t : Fin r, E (2*π*t.val*x/m)‖ * (2*d/m) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans hgeom
  unfold K
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_eq_div]
  apply (le_div_iff₀ (by positivity : 0 < 2*d)).mpr
  convert hb using 1
  ring

private lemma gridLip (x y : ℝ) :
    abs (|x - (round x : ℝ)| - |y - (round y : ℝ)|) ≤ |x-y| := by
  have h (a b : ℝ) : |a - (round a : ℝ)| ≤ |a-b| + |b - (round b : ℝ)| := by
    apply (round_le a (round b)).trans
    rw [show a - (round b : ℝ) = (a-b) + (b-(round b : ℝ)) by ring]
    exact abs_add_le _ _
  apply abs_le.mpr
  have h' := h y x
  rw [abs_sub_comm y x] at h'
  constructor <;> linarith [h x y]

private lemma minLip (c x y : ℝ) : |min c x - min c y| ≤ |x-y| := by
  simp only [min_def]
  split <;> split <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x-y), neg_le_abs (x-y)]

private noncomputable def v (m r : ℕ) (θ : ℝ) : ℝ :=
  (r:ℝ) - (∑ a : Fin m, ∑ b : Fin m,
    E (2*π*θ*((a.val:ℝ)-(b.val:ℝ))) * ((‖K m r ((a.val:ℝ)-(b.val:ℝ))‖^2 : ℝ):ℂ)).re

private noncomputable def major (m d : ℕ) : ℝ := if d = 0 then 0 else
  π * d / ((m:ℝ) * (2*min (d:ℝ) (m-d))^2)

private lemma major_nn (m d : ℕ) : 0 ≤ major m d := by
  unfold major
  split <;> positivity

private noncomputable def w (m r : ℕ) (x y t : ℝ) : ℂ :=
  (E (2*π*x*t)-E (2*π*y*t)) * ((‖K m r t‖^2:ℝ):ℂ)

set_option maxHeartbeats 700000 in
private lemma wBound (m r : ℕ) (hm : 0 < m) {x y : ℝ}
    (hxy : |x-y| ≤ 1/(2*m)) (a b : Fin m) :
    ‖w m r x y ((a.val:ℝ)-b.val)‖ ≤ major m (Int.natAbs ((a.val:ℤ)-(b.val:ℤ))) := by
  let d := Int.natAbs ((a.val:ℤ)-(b.val:ℤ))
  let t := (a.val:ℝ)-(b.val:ℝ)
  have ht : |t| = (d:ℝ) := by simp [t, d, Nat.cast_natAbs, Int.cast_sub]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hdm : d < m := by
    have ha := a.isLt
    have hb := b.isLt
    dsimp [d]
    omega
  change ‖(E (2*π*x*t)-E (2*π*y*t)) * ((‖K m r t‖^2:ℝ):ℂ)‖ ≤ major m d
  by_cases hd : d = 0
  · have ht0 : t = 0 := abs_eq_zero.mp (by simp [ht,hd])
    simp [ht0,hd,major]
  have hd0 : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hdl : (d:ℝ) < m := by exact_mod_cast hdm
  have hp := kernel_le (r := r) hm (by rw [ht]; exact hd0) (by rwa [ht])
  rw [ht] at hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    major, ite_eq_right hd]
  have he : ‖E (2*π*x*t)-E (2*π*y*t)‖ ≤ π*d/m := by
    refine (elip _ _).trans ?_
    rw [show 2*π*x*t-2*π*y*t = (2*π)*(x-y)*t by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*π), ht]
    calc
      _ ≤ (2*π)*(1/(2*m))*(d:ℝ) := by gcongr
      _ = _ := by field_simp
  have hmin : 0 < min (d:ℝ) (m-d) := lt_min hd0 (by linarith)
  calc
    _ ≤ (π*d/m) * (1/(2*min (d:ℝ) (m-d)))^2 :=
      mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _)
        (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 700000 in
private lemma vLip (m r : ℕ) (hm : 0 < m) {x y : ℝ} (hxy : |x-y| ≤ 1/(2*m)) :
    |v m r x - v m r y| ≤ ∑ d ∈ range m, (2*(m-d):ℝ)*major m d := by
  let W : Fin m → Fin m → ℂ := fun a b => w m r y x ((a.val:ℝ)-b.val)
  have he : v m r x - v m r y = (∑ a : Fin m, ∑ b : Fin m, W a b).re := by
    unfold v
    rw [show ∀ a b c : ℝ, (a-b)-(a-c) = c-b by intros; ring]
    rw [← Complex.sub_re, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    unfold W w
    rw [sub_mul]
  rw [he]
  calc
    _ ≤ ‖∑ a : Fin m, ∑ b : Fin m, W a b‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ a : Fin m, ‖∑ b : Fin m, W a b‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin m, ∑ b : Fin m, ‖W a b‖ :=
      sum_le_sum (fun a _ => norm_sum_le _ _)
    _ ≤ ∑ a : Fin m, ∑ b : Fin m, major m (Int.natAbs ((a.val:ℤ)-(b.val:ℤ))) :=
      sum_le_sum (fun a _ => sum_le_sum (fun b _ => wBound m r hm (show |y-x| ≤ 1/(2*m) by rwa [abs_sub_comm]) a b))
    _ ≤ _ := distanceSum m (major m) (by simp [major]) (major_nn m)

private lemma weightedMajor (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ range m, (2*(m-d):ℝ)*major m d) ≤ π * (harmonic m : ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hterm {d : ℕ} (hd : d < m) :
      (2*(m-d):ℝ)*major m d ≤ π/2 * ((d:ℝ)⁻¹ + ((m:ℝ)-d)⁻¹) := by
    by_cases he : d = 0
    · subst d
      simp [major]
      positivity
    have hd0 : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero he
    have hd' : (d:ℝ) < m := by exact_mod_cast hd
    have hdm : (0:ℝ) < m-d := sub_pos.mpr hd'
    unfold major
    rw [ite_eq_right he]
    rcases le_or_gt (d:ℝ) (m-d) with hc|hc
    · rw [min_eq_left hc]
      have h : (2*((m:ℝ)-d))* (π*d/(m*(2*d)^2)) ≤ π/2 * (d:ℝ)⁻¹ := by
        field_simp
        nlinarith [mul_nonneg (mul_nonneg pi_pos.le hd0.le) hd0.le]
      rw [mul_add]
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right hc.le]
      have h : (2*((m:ℝ)-d))* (π*d/(m*(2*(m-d))^2)) ≤ π/2 * ((m:ℝ)-d)⁻¹ := by
        field_simp
        nlinarith [mul_nonneg pi_pos.le (sq_nonneg (m-(d:ℝ)))]
      rw [mul_add]
      exact h.trans (le_add_of_nonneg_left (by positivity))
  have hh : (harmonic m : ℝ) = ∑ d ∈ range m, ((d:ℝ)+1)⁻¹ := by
    simp [harmonic, Rat.cast_sum]
  have h1 : ∑ d ∈ range m, (d:ℝ)⁻¹ ≤ (harmonic m : ℝ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [sum_range_succ', hh, sum_range_succ]
    push_cast
    simpa using (le_add_of_nonneg_right (a := ∑ d ∈ range k, ((d:ℝ)+1)⁻¹)
      (by positivity : 0 ≤ ((k:ℝ)+1)⁻¹))
  have h2 : ∑ d ∈ range m, ((m:ℝ)-d)⁻¹ = (harmonic m : ℝ) := by
    rw [hh, ← sum_range_reflect (fun d => ((m:ℝ)-d)⁻¹) m]
    apply sum_congr rfl
    intro d hd
    have hdm := mem_range.mp hd
    congr 1
    push_cast [Nat.cast_sub (show d ≤ m-1 by omega), Nat.cast_sub (show 1 ≤ m by omega)]
    ring
  refine (sum_le_sum (fun d hd => hterm (mem_range.mp hd))).trans ?_
  rw [← mul_sum, sum_add_distrib, h2]
  linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ π/2 by positivity)]

set_option maxHeartbeats 900000 in
private lemma gridValue (m r : ℕ) (j : ℤ) (hm : 1 ≤ m) (hr : r ≤ m) :
    v m r ((j:ℝ)/m) =
      (m:ℝ) * min (min ((r:ℝ)/m) (1-(r:ℝ)/m)) |(j:ℝ)/m - round ((j:ℝ)/m)| := by
  have hz := Conjectures.TriangleLogSaving.K022 m r j hm hr
  dsimp only at hz
  have h := congrArg Complex.re hz
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr' : (r:ℝ) ≤ m := by exact_mod_cast hr
  have hv : v m r ((j:ℝ)/m) =
      ((min (min r (m-r)) (min (Int.toNat (j % (m:ℤ))) (m-Int.toNat (j % (m:ℤ)))) : ℕ):ℝ) := by
    unfold v
    simp only [K, E]
    have hphase (d : ℝ) : 2*π*((j:ℝ)/m)*d = 2*π*(j:ℝ)*d/m := by ring
    simp_rw [hphase]
    exact h
  rw [hv, gridDist (show 0 < m by omega)]
  push_cast [Nat.cast_sub hr]
  rw [show 1 - (r:ℝ)/m = ((m:ℝ)-r)/m by rw [sub_div, div_self hm'.ne']]
  rw [min_div_div_right hm'.le, min_div_div_right hm'.le]
  field_simp

set_option maxHeartbeats 900000 in
theorem Conjectures.TriangleLogSaving.K031 : (∃ C : ℝ, 0 < C ∧
  ∀ (m r : ℕ) (θ : ℝ),
    1 ≤ m → r ≤ m →
    let P : Fin m → Fin m → ℂ := fun a b =>
      (1 / (m : ℂ)) * ∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))
    let VP : ℝ := (r : ℝ) -
      (∑ a : Fin m, ∑ b : Fin m,
        Complex.exp (Complex.I * ((2 * Real.pi * θ * ((a.1 : ℝ) - (b.1 : ℝ)) : ℝ) : ℂ)) *
          ((‖P a b‖ ^ 2 : ℝ) : ℂ)).re
    let distZ : ℝ := |θ - (round θ : ℝ)|
    |VP - (m : ℝ) * min (min ((r : ℝ) / (m : ℝ)) (1 - (r : ℝ) / (m : ℝ))) distZ|
      ≤ C * Real.log (2 * (m : ℝ))) := by
  refine ⟨4*π+1, by positivity, ?_⟩
  intro m r θ hm hr
  dsimp only
  let q : ℤ := round ((m:ℝ)*θ)
  let y : ℝ := (q:ℝ)/m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hdr : |θ-y| ≤ 1/(2*(m:ℝ)) := by
    unfold y
    rw [show θ-(q:ℝ)/m = ((m:ℝ)*θ-q)/m by field_simp]
    rw [abs_div, abs_of_nonneg hm'.le, show 1/(2*(m:ℝ)) = (1/2)/m by ring]
    exact div_le_div_of_nonneg_right (abs_sub_round _) hm'.le
  let F : ℝ → ℝ := fun x =>
    (m:ℝ) * min (min ((r:ℝ)/m) (1-(r:ℝ)/m)) |x - (round x : ℝ)|
  change |v m r θ - F θ| ≤ _
  have hF : |F y - F θ| ≤ 1/2 := by
    dsimp [F]
    rw [← mul_sub, abs_mul, abs_of_nonneg hm'.le]
    have ht : |y-θ| ≤ 1/(2*m) := by rwa [abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left ((minLip _ _ _).trans ((gridLip _ _).trans ht)) hm'.le).trans ?_
    field_simp
    rfl
  have hgrid : v m r y = F y := gridValue m r q hm hr
  rw [show v m r θ - F θ = (v m r θ - v m r y)+(F y - F θ) by rw [hgrid]; ring]
  have hθ := (vLip m r (show 0 < m by omega) hdr).trans (weightedMajor m (show 0 < m by omega))
  refine (abs_add_le _ _).trans ((add_le_add hθ hF).trans ?_)
  have hlm := log_le_log hm' (by linarith : (m:ℝ) ≤ 2*m)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl2 := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2*m by linarith)
  have lh : (1:ℝ)/2 ≤ log (2*m) := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith
  have h := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) pi_pos.le
  have hh := mul_le_mul_of_nonneg_left hlm pi_pos.le
  nlinarith only [h, hh, lh, mul_le_mul_of_nonneg_left lh (show 0 ≤ 2*π by positivity),
    mul_nonneg pi_pos.le (show 0 ≤ log (2*(m:ℝ)) by linarith)]

