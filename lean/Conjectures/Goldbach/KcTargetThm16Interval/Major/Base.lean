import Mathlib

/- Generic major-arc machinery for Prop 10.3(i) Step (3) (KcThm16.prop33_sharp).
Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base (Karalis-Cleveland Zenodo v4):
energies, refinement of the modulus, arcs, shifted kernel evaluation, Fourier expansion of the
smooth cutoff psi, box approximation of the residual phase, gcd-layer decomposition, and the
4-to-1 fiber energy bound for m * n <= 4 * N. -/
noncomputable section
open Finset
open scoped Classical
namespace KcThm16Maj
def ee (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
def eng (R : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  ∑ y ∈ range R, ‖∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J,
    if b*m*n % R = y then f b m n else 0‖^2
def cvx (I S : Finset ℕ) : Prop :=
  S ⊆ I ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ I, a ≤ x → x ≤ b → x ∈ S
def ch (Q : ℕ) (S : Finset ℕ) (w : ℕ → ℂ) (χ : DirichletCharacter ℂ Q) : ℂ :=
  ∑ n ∈ S, w n * χ (n : ZMod Q)
def divset (J : Finset ℕ) (d : ℕ) : Finset ℕ := (J.filter (fun n => d ∣ n)).image (fun n => n / d)
def layer (Q : ℕ) [NeZero Q] (A I J : Finset ℕ) (w u v : ℕ → ℂ) : ℝ :=
  (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
    ‖ch Q A w χ * ch Q I u χ * ch Q J v χ‖^2
def lay (R d : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ) : ℝ :=
  if h : R/d = 0 then 0 else
    letI : NeZero (R/d) := ⟨h⟩
    layer (R/d) A I (divset J d) w u (fun l => v (d*l))
end KcThm16Maj
end

noncomputable section
open Finset
open scoped Classical
namespace KcThm16Maj

theorem ee_plus (x y : ℝ) : ee (x+y) = ee x * ee y := by
  simp [ee, mul_add, Complex.exp_add]

theorem ee_size (x : ℝ) : ‖ee x‖ = 1 := by
  simp [ee, Complex.norm_exp]

theorem ee_mod (j : ℤ) (u R : ℕ) (hR : 0 < R) :
    ee (j * (u : ℝ) / R) = ee (j * ((u % R : ℕ) : ℝ) / R) := by
  have h : (u : ℝ) = ((u % R : ℕ) : ℝ) + R * ((u / R : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div u R).symm
  rw [show (j:ℝ)*u/R = j*((u % R : ℕ):ℝ)/R + ((j * (u / R : ℕ) : ℤ) : ℝ) by
        rw [Int.cast_mul, Int.cast_natCast]
        field_simp
        linear_combination (j:ℝ) * h, ee_plus]
  simp only [ee, Complex.ofReal_intCast, mul_comm _ (((j * (u / R : ℕ) : ℤ)) : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem refine_energy (H q : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ)
    (j : ℤ) (hH : 0 < H) (hq : 0 < q) :
    eng H A I J (fun b m n => f b m n * ee (j * (↑(b*m*n) : ℝ) / ↑(q*H))) ≤
    q * eng (q*H) A I J f := by
  let R := q*H
  have hR : 0 < R := Nat.mul_pos hq hH
  let G := fun y : ℕ => ∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J,
    if b*m*n % R = y then f b m n else 0
  let S := fun x => (range R).filter fun y => y % H = x
  have he (x : ℕ) :
      (∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, if b*m*n % H = x then
        f b m n * ee (j * (↑(b*m*n) : ℝ) / (R:ℝ)) else 0) =
      ∑ y ∈ S x, G y * ee (j * (y:ℝ) / (R:ℝ)) := by
    simp only [G, sum_mul]
    rw [sum_comm (s := S x)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm (s := S x)]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm (s := S x)]
    refine sum_congr rfl fun n _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, S, mem_filter, mem_range, Nat.mod_lt _ hR,
      true_and, Nat.mod_mod_of_dvd _ (show H ∣ R from dvd_mul_left H q)]
    rw [ee_mod j (b*m*n) R hR]
  have hs (x : ℕ) : (S x).card ≤ q := by
    rw [← card_range q]
    apply card_le_card_of_injOn (fun y => y / H)
    · intro y hy
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr (mem_range.mp (mem_filter.mp hy).1))
    · intro a ha b hb hab
      change a / H = b / H at hab
      calc
        a = a % H + H * (a / H) := (Nat.mod_add_div a H).symm
        _ = b % H + H * (b / H) := by rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2, hab]
        _ = b := Nat.mod_add_div b H
  have hm : ∀ y ∈ range R, y % H ∈ range H := fun y _ => mem_range.mpr (Nat.mod_lt _ hH)
  change _ ≤ (q:ℝ) * ∑ y ∈ range R, ‖G y‖^2
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  unfold eng
  refine sum_le_sum fun x _ => ?_
  change ‖∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, if b*m*n % H = x then
        f b m n * ee (j * (↑(b*m*n) : ℝ) / (R:ℝ)) else 0‖^2 ≤ _
  rw [he]
  calc
    _ ≤ (∑ y ∈ S x, ‖G y * ee (j * (y:ℝ) / (R:ℝ))‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ y ∈ S x, ‖G y‖)^2 := by simp [ee_size]
    _ ≤ ((S x).card : ℝ) * ∑ y ∈ S x, ‖G y‖^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (S x) (fun _ => (1:ℝ)) (fun y => ‖G y‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs x)) (by positivity)

end KcThm16Maj
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace KcThm16Maj
def arcs (W : ℝ) (Y : ℕ) : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 ⌊W⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * W / (Y : ℝ)}

theorem arc_bound (W : ℝ) (Y : ℕ) (hW : 1 ≤ W) (hY : 0 < Y) :
    volume.real (arcs W Y) ≤ 16 * W^3 / Y := by
  have hw : 0 ≤ W := by linarith
  let D := 2 * W / (Y : ℝ)
  have hd : 0 ≤ D := by unfold D; positivity
  let P := fun (q : ℕ) (j : ℤ) =>
    Set.Icc (0:ℝ) 1 ∩ Set.Icc ((j:ℝ)/q - D) ((j:ℝ)/q + D)
  let T := fun (q : ℕ) => Finset.Icc (-(q:ℤ)) (2 * (q:ℤ))
  let S := Finset.Icc 1 ⌊W⌋₊
  let U := fun q => ⋃ j ∈ T q, P q j
  have hsub : arcs W Y ⊆ ⋃ q ∈ S, U q := by
    rintro θ ⟨h0,h1,q,hq,j,hj,_,hh⟩
    obtain ⟨ha,hb⟩ := abs_le.mp (show |θ - (j:ℝ)/q| ≤ D from hh)
    exact Set.mem_iUnion₂.mpr ⟨q,hq,Set.mem_iUnion₂.mpr ⟨j,hj,⟨h0,h1⟩,by linarith,by linarith⟩⟩
  have hf : (⋃ q ∈ S, U q) ⊆ Set.Icc (0:ℝ) 1 := by
    apply Set.iUnion₂_subset
    intro q _
    exact Set.iUnion₂_subset fun j _ => Set.inter_subset_left
  have hp (q : ℕ) (j : ℤ) : volume.real (P q j) ≤ 2 * D := by
    refine (measureReal_mono (μ := volume)
      (show P q j ⊆ Set.Icc ((j:ℝ)/q - D) ((j:ℝ)/q + D) from Set.inter_subset_right)
      isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have hc : (S.card : ℝ) ≤ W := by
    simpa [S, Nat.card_Icc] using Nat.floor_le hw
  calc
    _ ≤ volume.real (⋃ q ∈ S, U q) :=
      measureReal_mono hsub (ne_of_lt ((measure_mono hf).trans_lt isCompact_Icc.measure_lt_top))
    _ ≤ ∑ q ∈ S, volume.real (U q) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ S, 4 * W * (2 * D) := by
      refine sum_le_sum fun q hq => (measureReal_biUnion_finset_le (μ := volume) (T q) (P q)).trans ?_
      refine (sum_le_sum fun j _ => hp q j).trans ?_
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hq' : (q:ℝ) ≤ W := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hw)
      have ht : (T q).card = 3*q+1 := by unfold T; rw [Int.card_Icc]; omega
      rw [ht]
      push_cast
      linarith
    _ ≤ W * (4 * W * (2 * D)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold D; ring
end KcThm16Maj
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace KcThm16Maj

theorem expand_eng (H : ℕ) (hH : 0 < H) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    (eng H A I J f : ℂ) =
      ∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, ∑ a ∈ A, ∑ r ∈ I, ∑ s ∈ J,
        if b*m*n % H = a*r*s % H then f b m n * conj (f a r s) else 0 := by
  unfold eng
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.mod_lt _ hH, ite_true,
    apply_ite (conj : ℂ → ℂ), map_zero, mul_ite, mul_zero]

theorem swap6 (A I J : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, ∑ a ∈ A, ∑ r ∈ I, ∑ s ∈ J, g a b m r n s) =
    ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g a b m r n s := by
  rw [sum_comm (s := A) (t := A)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s := A) (t := I)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s := J) (t := A)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

theorem integrate6 (A I J : Finset ℕ) (S : Set ℝ) (hS : S ⊆ Set.Icc 0 1)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ)
    (hg : ∀ a b m r n s, Continuous (g a b m r n s)) :
    (∫ t in S, ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g a b m r n s t) =
    ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, ∫ t in S, g a b m r n s t := by
  have aux (T : Finset ℕ) (k : ℕ → ℝ → ℂ) (hk : ∀ i, Continuous (k i)) :
      (∫ t in S, ∑ i ∈ T, k i t) = ∑ i ∈ T, ∫ t in S, k i t :=
    integral_finsetSum T fun i _ => ((hk i).integrableOn_Icc).mono_set hS
  rw [aux A]
  case hk => intro; fun_prop
  refine sum_congr rfl fun a _ => ?_
  rw [aux A]
  case hk => intro; fun_prop
  refine sum_congr rfl fun b _ => ?_
  rw [aux I]
  case hk => intro; fun_prop
  refine sum_congr rfl fun m _ => ?_
  rw [aux I]
  case hk => intro; fun_prop
  refine sum_congr rfl fun r _ => ?_
  rw [aux J]
  case hk => intro; fun_prop
  refine sum_congr rfl fun n _ => ?_
  exact aux J _ (hg a b m r n)
end KcThm16Maj
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace KcThm16Maj

def ker (S : Set ℝ) (ψ : ℝ → ℝ) (H Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if (H : ℤ) ∣ t then
    ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict S)
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

def kerRaw (S : Set ℝ) (H : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if (H : ℤ) ∣ t then
    MeasureTheory.integral (MeasureTheory.volume.restrict S)
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

theorem ker_eq_mul_kerRaw (S : Set ℝ) (ψ : ℝ → ℝ) (H Y : ℕ) (t : ℤ) (a b : ℕ) :
    ker S ψ H Y t a b =
      ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) * kerRaw S H t a b := by
  unfold ker kerRaw
  split_ifs <;> simp

set_option maxHeartbeats 900000 in
theorem kernel_eval_shift (S : Set ℝ) (H Y u v a b : ℕ) (k : ℤ)
    (hH : 0 < H) (hY : 0 < Y) (c d : ℂ) :
    c * conj d * ee ((k : ℝ) * (((u : ℤ) - v : ℤ) : ℝ) / (40 * (H : ℝ) * (Y : ℝ))) *
      kerRaw S H ((u : ℤ) - v) a b =
    ∫ θ in S, if u % H = v % H then
      (c * ee (θ * ((u : ℝ) / H - b) + (k : ℝ) * (u : ℝ) / (40 * (H : ℝ) * (Y : ℝ)))) *
      conj (d * ee (θ * ((v : ℝ) / H - a) + (k : ℝ) * (v : ℝ) / (40 * (H : ℝ) * (Y : ℝ))))
    else 0 := by
  have he : ((H : ℤ) ∣ (u : ℤ) - v) ↔ u % H = v % H :=
    Nat.modEq_iff_dvd.symm.trans eq_comm
  unfold kerRaw
  rw [if_congr he rfl rfl]
  by_cases h : u % H = v % H
  · have hq : ((((u : ℤ) - v) / H : ℤ) : ℂ) = ((u : ℂ) - v) / H := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hH.ne')]
      exact_mod_cast Int.ediv_mul_cancel (he.mpr h)
    rw [ite_eq_left h, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    rw [ite_eq_left h, map_mul, show ∀ x : ℝ, conj (ee x) = ee (-x) from by
      intro x
      simp [ee, ← Complex.exp_conj, Complex.conj_I, map_ofNat]]
    rw [mul_mul_mul_comm c _ (conj d), ← ee_plus, mul_assoc (c * conj d)]
    apply congrArg (fun z => c * conj d * z)
    unfold ee
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, hq, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat]
    have hHr : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
    have hYr : (Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne'
    field_simp
    ring
  · simp [h]

def phaseShift (H Y : ℕ) (w u v : ℕ → ℂ) (θ : ℝ) (k : ℤ) (b m n : ℕ) : ℂ :=
  w b * u m * v n * ee (θ * ((↑(b * m * n) : ℝ) / H - b) +
    (k : ℝ) * (↑(b * m * n) : ℝ) / (40 * (H : ℝ) * (Y : ℝ)))

theorem phaseShift_le (H Y q : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (j k : ℤ) (θ : ℝ) (hH : 0 < H) (hY : 0 < Y) (hq : 0 < q) :
    eng H A I J (phaseShift H Y w u v θ k) ≤
    q * eng (q * H) A I J (fun b m n => w b * ee (-θ * b) * u m * v n *
      ee (((θ - (j : ℝ) / q) + (k : ℝ) / (40 * (Y : ℝ))) * (↑(b * m * n) : ℝ) / H)) := by
  refine le_trans (le_of_eq ?_) (refine_energy H q A I J _ j hH hq)
  congr 1
  funext b m n
  unfold phaseShift
  have hHr : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hYr : (Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne'
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [show θ * ((↑(b * m * n) : ℝ) / H - b) +
        (k : ℝ) * (↑(b * m * n) : ℝ) / (40 * (H : ℝ) * (Y : ℝ)) =
        -θ * b + (((θ - (j : ℝ) / q) + (k : ℝ) / (40 * (Y : ℝ))) * (↑(b * m * n) : ℝ) / H) +
        j * (↑(b * m * n) : ℝ) / ↑(q * H) by push_cast; field_simp; ring,
      ee_plus, ee_plus]
  ring

/- Fourier expansion of the smooth cutoff psi on [-20, 20] with O(|k|^-4) decay. -/

private theorem contDiff_top_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private theorem iter_deriv_props {g : ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ x : ℝ, 5 ≤ |x| → g x = 0) :
    ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (deriv^[n] g) ∧ ∀ x : ℝ, 5 < |x| → (deriv^[n] g) x = 0 := by
  intro n
  induction n with
  | zero =>
    exact ⟨hg, fun x hx => hsupp x hx.le⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ']
      exact contDiff_top_deriv ih.1
    · intro x hx
      rw [Function.iterate_succ_apply']
      have hopen : IsOpen {y : ℝ | 5 < |y|} := isOpen_lt continuous_const continuous_abs
      have hev : deriv^[n] g =ᶠ[nhds x] (fun _ => (0 : ℂ)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨{y : ℝ | 5 < |y|}, hopen.mem_nhds hx, ih.2⟩
      rw [hev.deriv_eq, deriv_const]

private theorem fourierCoeffOn_deriv_step {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfa : f a = 0) (hfb : f b = 0) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn hab f n‖ =
      ((b - a) / (2 * Real.pi * |(n : ℝ)|)) * ‖fourierCoeffOn hab (deriv f) n‖ := by
  have h1 := fourierCoeffOn_of_hasDerivAt hab hn
    (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
    ((contDiff_top_deriv hf).continuous.intervalIntegrable a b)
  rw [hfa, hfb, sub_self, mul_zero, zero_sub] at h1
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2 : fourierCoeffOn hab f n =
      (-((b - a : ℝ) : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))) *
        fourierCoeffOn hab (deriv f) n := by
    rw [h1]
    push_cast
    ring
  rw [h2, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba]
  have hden : ‖(-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
  rw [hden]

private theorem fourierCoeffOn_norm_le {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖fourierCoeffOn hab f n‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hba)]
  have hint : ‖∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x‖ ≤
      max C 0 * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
    have hx' : x ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab.le] at hx
      exact ⟨hx.1.le, hx.2⟩
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact (hC x hx').trans (le_max_left _ _)
  calc (1 / (b - a)) * ‖∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x‖
      ≤ (1 / (b - a)) * (max C 0 * |b - a|) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = max C 0 := by rw [abs_of_pos hba]; field_simp

private theorem summable_inv_int_sq : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ⟨by simpa using hnat, by simp [hnat]⟩

set_option maxHeartbeats 800000 in
theorem cutoff_fourier {ψ : ℝ → ℝ}
    (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0) :
    ∃ c : ℤ → ℂ,
      Summable (fun k : ℤ => ‖c k‖ * (1 + |(k : ℝ)|) ^ 2) ∧
      ∀ x : ℝ, |x| ≤ 16 →
        HasSum (fun k : ℤ => c k * ee ((k : ℝ) * x / 40)) ((ψ x : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun x => ((ψ x : ℝ) : ℂ)
  have hg_diff : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hψ_diff
  have hg_supp : ∀ x : ℝ, 5 ≤ |x| → g x = 0 := fun x hx => by simp [g, hψ_supp x hx]
  have hiter := iter_deriv_props hg_diff hg_supp
  have hT : Fact ((0 : ℝ) < 40) := ⟨by norm_num⟩
  have hab : (-20 : ℝ) < (-20 : ℝ) + 40 := lt_add_of_pos_right (-20) hT.out
  let c : ℤ → ℂ := fourierCoeffOn hab g
  obtain ⟨M, hM0, hM⟩ := fourierCoeffOn_norm_le hab (hiter 4).1.continuous
  have hba : ((-20 : ℝ) + 40) - (-20 : ℝ) = 40 := by ring
  have h_end : ∀ j : ℕ, (deriv^[j] g) (-20) = 0 ∧ (deriv^[j] g) ((-20 : ℝ) + 40) = 0 := by
    intro j
    refine ⟨(hiter j).2 (-20) (by norm_num), (hiter j).2 ((-20 : ℝ) + 40) (by norm_num)⟩
  have hdecay : ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ (20 / Real.pi) ^ 4 * M / (n : ℝ) ^ 4 := by
    intro n hn
    have h0 := fourierCoeffOn_deriv_step hab (hiter 0).1 (h_end 0).1 (h_end 0).2 hn
    have h1 := fourierCoeffOn_deriv_step hab (hiter 1).1 (h_end 1).1 (h_end 1).2 hn
    have h2 := fourierCoeffOn_deriv_step hab (hiter 2).1 (h_end 2).1 (h_end 2).2 hn
    have h3 := fourierCoeffOn_deriv_step hab (hiter 3).1 (h_end 3).1 (h_end 3).2 hn
    have h4 : ‖c n‖ = (20 / (Real.pi * |(n : ℝ)|)) ^ 4 * ‖fourierCoeffOn hab (deriv^[4] g) n‖ := by
      simp only [c, Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h0 h1 h2 h3 ⊢
      rw [h0, h1, h2, h3, hba]
      have hratio : (40 : ℝ) / (2 * Real.pi * |(n : ℝ)|) = 20 / (Real.pi * |(n : ℝ)|) := by
        ring
      rw [hratio]
      ring
    rw [h4]
    have hpow : (20 / (Real.pi * |(n : ℝ)|)) ^ 4 = (20 / Real.pi) ^ 4 / (n : ℝ) ^ 4 := by
      rw [div_pow, mul_pow, show |(n : ℝ)| ^ 4 = (n : ℝ) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      ring
    rw [hpow]
    calc (20 / Real.pi) ^ 4 / (n : ℝ) ^ 4 * ‖fourierCoeffOn hab (deriv^[4] g) n‖
        ≤ (20 / Real.pi) ^ 4 / (n : ℝ) ^ 4 * M :=
          mul_le_mul_of_nonneg_left (hM n) (by positivity)
      _ = (20 / Real.pi) ^ 4 * M / (n : ℝ) ^ 4 := by ring
  let B : ℝ := 4 * (20 / Real.pi) ^ 4 * M
  have hB0 : 0 ≤ B := by positivity
  have hsum_dom : Summable (fun k : ℤ => B * ((1 : ℝ) / (k : ℝ) ^ 2) +
      if k = 0 then ‖c 0‖ else 0) := by
    refine (summable_inv_int_sq.mul_left B).add ?_
    exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by
      simp only [Finset.mem_singleton] at hk
      simp [hk])
  have hsum_w : Summable (fun k : ℤ => ‖c k‖ * (1 + |(k : ℝ)|) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum_dom
    by_cases hk : k = 0
    · subst hk
      simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, mul_zero, ite_true, zero_add, le_refl]
    · simp only [hk, ite_false, add_zero]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have hsq : (1 + |(k : ℝ)|) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
        have hle : 1 + |(k : ℝ)| ≤ 2 * |(k : ℝ)| := by linarith
        calc (1 + |(k : ℝ)|) ^ 2 ≤ (2 * |(k : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle 2
          _ = 4 * |(k : ℝ)| ^ 2 := by ring
          _ = 4 * (k : ℝ) ^ 2 := by rw [sq_abs]
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      calc ‖c k‖ * (1 + |(k : ℝ)|) ^ 2
          ≤ ((20 / Real.pi) ^ 4 * M / (k : ℝ) ^ 4) * (4 * (k : ℝ) ^ 2) :=
            mul_le_mul (hdecay k hk) hsq (by positivity) (by positivity)
        _ = B * (1 / (k : ℝ) ^ 2) := by
            dsimp only [B]
            have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
            field_simp
  have h0e : g (-20) = 0 ∧ g ((-20 : ℝ) + 40) = 0 := by
    simpa only [Function.iterate_zero, id_eq] using h_end 0
  have hFcont : Continuous (AddCircle.liftIoc (40 : ℝ) (-20 : ℝ) g) :=
    AddCircle.liftIoc_continuous (by rw [h0e.1, h0e.2]) hg_diff.continuous.continuousOn
  let F : C(AddCircle (40 : ℝ), ℂ) := ⟨AddCircle.liftIoc 40 (-20) g, hFcont⟩
  have hFcoeff : ∀ k : ℤ, fourierCoeff F k = c k := fun k => by
    change fourierCoeff (AddCircle.liftIoc (40 : ℝ) (-20 : ℝ) g) k = fourierCoeffOn hab g k
    exact fourierCoeff_liftIoc_eq g k
  have hsum_c : Summable (fourierCoeff F) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_w
    rw [hFcoeff k]
    have h1 : (1 : ℝ) ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (k : ℝ)]
    exact le_mul_of_one_le_right (norm_nonneg _) h1
  refine ⟨c, hsum_w, fun x hx => ?_⟩
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_c (x : AddCircle (40 : ℝ))
  have hxIoc : x ∈ Set.Ioc (-20 : ℝ) ((-20 : ℝ) + 40) := by
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    exact ⟨by linarith, by linarith⟩
  have hFx : F (x : AddCircle (40 : ℝ)) = ((ψ x : ℝ) : ℂ) := by
    change AddCircle.liftIoc (40 : ℝ) (-20 : ℝ) g (x : AddCircle (40 : ℝ)) = g x
    exact AddCircle.liftIoc_coe_apply hxIoc
  rw [hFx] at hpt
  refine hpt.congr_fun fun k => ?_
  rw [hFcoeff k, smul_eq_mul, fourier_coe_apply]
  congr 1
  unfold ee
  congr 1
  push_cast
  ring

end KcThm16Maj
end


/- Grid geometry and uniform approximation for the residual phase. -/
noncomputable section
open Finset
open scoped Classical

namespace KcThm16Maj

theorem box_ee_norm (x : ℝ) : ‖ee x‖ = 1 := by
  rw [ee, show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

theorem box_ee_sub (x y : ℝ) : ‖ee x - ee y‖ ≤ 8 * |x - y| := by
  have hmul : ee x = ee y * ee (x - y) := by
    rw [ee, ee, ee, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, ← mul_sub_one, norm_mul, box_ee_norm, one_mul, ee]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |Real.sin (2 * Real.pi * (x - y) / 2)|
        ≤ 2 * |2 * Real.pi * (x - y) / 2| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = 2 * Real.pi * |x - y| := by
      rw [show 2 * Real.pi * (x - y) / 2 = Real.pi * (x - y) by ring,
        abs_mul, abs_of_pos Real.pi_pos]
      ring
    _ ≤ _ := by gcongr; linarith [Real.pi_lt_four]

def box_index (K T n : ℕ) : ℕ := ⌊(K : ℝ) * ((n : ℝ) / (T : ℝ))⌋₊

def box_center (K i : ℕ) : ℝ := (i : ℝ) / K

theorem box_index_mono (K T : ℕ) : Monotone (box_index K T) := by
  intro a b hab
  unfold box_index
  apply Nat.floor_mono
  gcongr

theorem box_index_mem {K T n : ℕ} (hT : 0 < T) (hn : n ≤ 4 * T) :
    box_index K T n ∈ range (4 * K + 1) := by
  rw [mem_range, Nat.lt_succ_iff, box_index]
  apply Nat.floor_le_of_le
  push_cast
  rw [mul_comm (4 : ℝ)]
  have hn' : (n : ℝ) / T ≤ 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < T)).2
    exact_mod_cast hn
  gcongr

theorem box_center_bounds {K T n : ℕ} (hK : 0 < K) :
    0 ≤ box_center K (box_index K T n) ∧
    box_center K (box_index K T n) ≤ (n : ℝ) / T ∧
    (n : ℝ) / T - box_center K (box_index K T n) ≤ 1 / (K : ℝ) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hkn : (0 : ℝ) ≤ (K : ℝ) * ((n : ℝ) / T) := by positivity
  refine ⟨by unfold box_center; positivity, ?_, ?_⟩
  · rw [box_center, div_le_iff₀ hk, mul_comm]
    exact Nat.floor_le hkn
  · have h := Nat.lt_floor_add_one ((K : ℝ) * ((n : ℝ) / T))
    rw [box_center, sub_le_iff_le_add, ← add_div, le_div_iff₀ hk, mul_comm]
    exact (by simpa [box_index, add_comm] using h.le)

private theorem box_product_bound {x y z a b c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hax : a ≤ x) (hby : b ≤ y) (hcz : c ≤ z)
    (hx : x ≤ 4) (hy : y ≤ 4) (hz : z ≤ 4)
    (hx' : x-a ≤ t) (hy' : y-b ≤ t) (hz' : z-c ≤ t) :
    |x*y*z-a*b*c| ≤ 48*t := by
  have hx0 := ha.trans hax
  have hy0 := hb.trans hby
  have hz0 := hc.trans hcz
  have ht : 0 ≤ t := (sub_nonneg.mpr hax).trans hx'
  have hxyz : a*b*c ≤ x*y*z := by gcongr
  rw [abs_of_nonneg (sub_nonneg.mpr hxyz)]
  calc
    x*y*z-a*b*c = (x-a)*y*z + a*(y-b)*z + a*b*(z-c) := by ring
    _ ≤ t*4*4 + 4*t*4 + 4*4*t := by
      gcongr
      · exact hax.trans hx
      · exact hax.trans hx
      · exact hby.trans hy
    _ = _ := by ring

theorem box_phase_bound {H M N Y K b m n : ℕ} {W δ : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y) (hK : 0 < K) (hW : 0 ≤ W)
    (hMN : M*N ≤ H) (hb : b ≤ 4*Y) (hm : m ≤ 4*M) (hn : n ≤ 4*N)
    (hδ : |δ| ≤ 2*W / (Y : ℝ)) :
    ‖ee (δ * (↑(b * m * n) : ℝ) / H) -
      ee ((δ * (Y : ℝ) * M * N / H) * box_center K (box_index K Y b) *
        box_center K (box_index K M m) * box_center K (box_index K N n))‖ ≤
      768 * (W / K) := by
  have hH : (0 : ℝ) < H := by exact_mod_cast (Nat.mul_pos hM hN |>.trans_le hMN)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hMN' : (M : ℝ) * N ≤ H := by exact_mod_cast hMN
  let τ := δ * (Y : ℝ) * M * N / H
  have hτ : |τ| ≤ 2 * W := by
    dsimp [τ]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hY', abs_of_pos hM',
      abs_of_pos hN', abs_of_pos hH, div_le_iff₀ hH]
    calc
      |δ| * Y * M * N ≤ 2 * W * M * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_div_iff₀ hY').1 hδ) hM'.le) hN'.le
      _ = 2 * W * (M * N) := by ring
      _ ≤ _ := by gcongr
  let x := (b : ℝ) / Y
  let y := (m : ℝ) / M
  let z := (n : ℝ) / N
  have hx : x ≤ 4 := (div_le_iff₀ hY').2 (by exact_mod_cast hb)
  have hy : y ≤ 4 := (div_le_iff₀ hM').2 (by exact_mod_cast hm)
  have hz : z ≤ 4 := (div_le_iff₀ hN').2 (by exact_mod_cast hn)
  obtain ⟨ha, hax, hx'⟩ := box_center_bounds (T := Y) (n := b) hK
  obtain ⟨hb, hby, hy'⟩ := box_center_bounds (T := M) (n := m) hK
  obtain ⟨hc, hcz, hz'⟩ := box_center_bounds (T := N) (n := n) hK
  have he : δ * (↑(b * m * n) : ℝ) / H = τ * (x*y*z) := by
    dsimp [τ, x, y, z]
    push_cast
    field_simp
  rw [he]
  refine (box_ee_sub _ _).trans ?_
  rw [show δ * (Y : ℝ) * M * N / H * box_center K (box_index K Y b) *
      box_center K (box_index K M m) * box_center K (box_index K N n) =
      τ * (box_center K (box_index K Y b) * box_center K (box_index K M m) *
        box_center K (box_index K N n)) by dsimp [τ]; ring, ← mul_sub, abs_mul]
  calc
    _ ≤ 8 * (2*W * (48*(1 / (K : ℝ)))) := by
      gcongr
      exact box_product_bound ha hb hc hax hby hcz hx hy hz hx' hy' hz'
    _ = _ := by ring

end KcThm16Maj
end

noncomputable section
open Finset
open scoped Classical

namespace KcThm16Maj

private theorem box_sum_partition {α β : Type*} [DecidableEq β] (S : Finset α)
    (Q : Finset β) (g : α → β) (hg : ∀ p ∈ S, g p ∈ Q) (f : β → α → ℂ) :
    ∑ p ∈ S, f (g p) p = ∑ i ∈ Q, ∑ p ∈ S.filter (fun p => g p = i), f i p := by
  calc
    _ = ∑ i ∈ Q, ∑ p ∈ S.filter (fun p => g p = i), f (g p) p :=
      (Finset.sum_fiberwise_of_maps_to hg _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.1 hp).2]

private theorem box_energy_approx {α : Type*} (S : Finset α) (Q : Finset ℕ)
    (g : α → ℕ) (f f₀ : α → ℂ) (T : ℝ) (_hT : 0 ≤ T)
    (herr : ∀ p ∈ S, ‖f p - f₀ p‖ ≤ T) :
    (∑ y ∈ Q, ‖∑ p ∈ S.filter (fun p => g p = y), f p‖^2) ≤
      2 * (∑ y ∈ Q, ‖∑ p ∈ S.filter (fun p => g p = y), f₀ p‖^2) +
      2 * T^2 * (∑ y ∈ Q, ‖∑ _p ∈ S.filter (fun p => g p = y), (1 : ℂ)‖^2) := by
  calc
    _ ≤ ∑ y ∈ Q, (2 * ‖∑ p ∈ S.filter (fun p => g p = y), f₀ p‖^2 +
          2 * T^2 * ‖∑ _p ∈ S.filter (fun p => g p = y), (1 : ℂ)‖^2) := by
      apply Finset.sum_le_sum
      intro y hy
      let U := S.filter (fun p => g p = y)
      have hcount : ‖∑ _p ∈ U, (1 : ℂ)‖ = (U.card : ℝ) := by simp
      have hf₀ : ‖∑ p ∈ U, (f p - f₀ p)‖ ≤ T * (U.card : ℝ) := by
        calc
          _ ≤ ∑ p ∈ U, ‖f p - f₀ p‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ U, T := Finset.sum_le_sum fun p hp => herr p (Finset.mem_filter.1 hp).1
          _ = _ := by simp [nsmul_eq_mul, mul_comm]
      have hnorm : ‖∑ p ∈ U, f p‖ ≤ ‖∑ p ∈ U, f₀ p‖ + T * (U.card : ℝ) := by
        rw [show (∑ p ∈ U, f p) = (∑ p ∈ U, f₀ p) + (∑ p ∈ U, (f p - f₀ p)) by
          rw [Finset.sum_sub_distrib]; abel]
        exact (norm_add_le _ _).trans (add_le_add_right hf₀ _)
      change ‖∑ p ∈ U, f p‖^2 ≤ 2 * ‖∑ p ∈ U, f₀ p‖^2 + 2 * T^2 * ‖∑ _p ∈ U, (1 : ℂ)‖^2
      rw [hcount]
      calc
        _ ≤ (‖∑ p ∈ U, f₀ p‖ + T * (U.card : ℝ))^2 := by gcongr
        _ ≤ _ := by nlinarith only [sq_nonneg (‖∑ p ∈ U, f₀ p‖ - T * (U.card : ℝ))]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem box_energy_triangle {α : Type*} (Q : Finset α) (R : Finset ℕ)
    (f : α → ℕ → ℂ) (E : ℝ) (_hE : 0 ≤ E)
    (hf : ∀ i ∈ Q, (∑ y ∈ R, ‖f i y‖^2) ≤ E) :
    (∑ y ∈ R, ‖∑ i ∈ Q, f i y‖^2) ≤ (Q.card : ℝ)^2 * E := by
  calc
    _ ≤ ∑ y ∈ R, (Q.card : ℝ) * ∑ i ∈ Q, ‖f i y‖^2 := by
      apply Finset.sum_le_sum
      intro y hy
      calc
        _ ≤ (∑ i ∈ Q, ‖f i y‖)^2 := by gcongr; exact norm_sum_le _ _
        _ ≤ _ := sq_sum_le_card_mul_sum_sq
    _ = (Q.card : ℝ) * ∑ i ∈ Q, ∑ y ∈ R, ‖f i y‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Q.card : ℝ) * ∑ _i ∈ Q, E := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf)
      positivity
    _ = _ := by simp [nsmul_eq_mul]; ring

private abbrev BoxTriple := ℕ × ℕ × ℕ

private def box_triples (A I J : Finset ℕ) : Finset BoxTriple := A ×ˢ (I ×ˢ J)

private def box_fiber (R y : ℕ) (S : Finset BoxTriple) : Finset BoxTriple :=
  S.filter (fun p => p.1 * p.2.1 * p.2.2 % R = y)

private theorem box_eng_eq (R : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    eng R A I J f = ∑ y ∈ range R, ‖∑ p ∈ box_fiber R y (box_triples A I J),
      f p.1 p.2.1 p.2.2‖^2 := by
  simp only [eng, box_fiber, box_triples, Finset.sum_filter, Finset.sum_product]

private def box_key (K M N Y : ℕ) (p : BoxTriple) : BoxTriple :=
  (box_index K Y p.1, box_index K M p.2.1, box_index K N p.2.2)

private theorem box_key_fiber (R y K M N Y : ℕ) (A I J : Finset ℕ) (i : BoxTriple) :
    (box_fiber R y (box_triples A I J)).filter (fun p => box_key K M N Y p = i) =
      box_fiber R y (box_triples
        (A.filter (fun b => box_index K Y b = i.1))
        (I.filter (fun m => box_index K M m = i.2.1))
        (J.filter (fun n => box_index K N n = i.2.2))) := by
  rcases i with ⟨ib, im, in'⟩
  ext ⟨b,m,n⟩
  simp only [box_fiber, box_triples, box_key, Finset.mem_filter, Finset.mem_product,
    Prod.mk.injEq]
  tauto

theorem box_index_cvx (K T : ℕ) (I : Finset ℕ) (i : ℕ) :
    cvx I (I.filter (fun a => box_index K T a = i)) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb x hx hax hxb
  refine Finset.mem_filter.2 ⟨hx, le_antisymm ?_ ?_⟩
  · simpa only [(Finset.mem_filter.1 hb).2] using box_index_mono K T hxb
  · simpa only [(Finset.mem_filter.1 ha).2] using box_index_mono K T hax

theorem box_phase : ∃ C : ℝ, 0 < C ∧
    ∀ (H M N Y R K : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
      (W V E F δ : ℝ),
      0 < M → 0 < N → 0 < Y → 0 < K → 0 ≤ W → 0 ≤ V →
      0 ≤ E → 0 ≤ F → M * N ≤ H →
      A ⊆ Finset.Icc Y (4 * Y) → I ⊆ Finset.Ioc M (2 * M) →
      J ⊆ Finset.Ioc N (2 * N) →
      (∀ b ∈ A, ‖w b‖ ≤ 1) → (∀ m ∈ I, ‖u m‖ ≤ 1) →
      (∀ n ∈ J, ‖v n‖ ≤ V) → |δ| ≤ 2 * W / (Y : ℝ) →
      eng R A I J (fun _ _ _ => 1) ≤ F →
      (∀ a, cvx A a → ∀ i, cvx I i → ∀ j ⊆ J,
        eng R a i j (fun b m n => w b * u m * v n) ≤ E) →
      eng R A I J (fun b m n => w b * u m * v n * ee (δ * (↑(b * m * n) : ℝ) / H)) ≤
        C * ((K : ℝ)^6 * E + (W / K)^2 * V^2 * F) := by
  refine ⟨1200000, by norm_num, ?_⟩
  intro H M N Y R K A I J w u v W V E F δ hM hN hY hK hW hV hE hF hMN
    hA hI hJ hw hu hv hδ hcoll hbox
  let grid := range (4 * K + 1)
  let Q := box_triples grid grid grid
  let S := box_triples A I J
  let c : BoxTriple → ℂ := fun p => w p.1 * u p.2.1 * v p.2.2
  let phase : BoxTriple → ℂ := fun p => ee (δ * (↑(p.1 * p.2.1 * p.2.2) : ℝ) / H)
  let coeff : BoxTriple → ℂ := fun i =>
    ee ((δ * (Y : ℝ) * M * N / H) * box_center K i.1 * box_center K i.2.1 * box_center K i.2.2)
  let T := 768 * (W / (K : ℝ)) * V
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hmem {p : BoxTriple} (hp : p ∈ S) : p.1 ∈ A ∧ p.2.1 ∈ I ∧ p.2.2 ∈ J := by
    simpa only [S, box_triples, mem_product] using hp
  have hcoord {p : BoxTriple} (hp : p ∈ S) : p.1 ≤ 4*Y ∧ p.2.1 ≤ 4*M ∧ p.2.2 ≤ 4*N := by
    obtain ⟨hb, hm, hn⟩ := hmem hp
    have hm' := (mem_Ioc.1 (hI hm)).2
    have hn' := (mem_Ioc.1 (hJ hn)).2
    exact ⟨(mem_Icc.1 (hA hb)).2, by omega, by omega⟩
  have hkey {p : BoxTriple} (hp : p ∈ S) : box_key K M N Y p ∈ Q := by
    obtain ⟨hb, hm, hn⟩ := hcoord hp
    exact mem_product.2 ⟨box_index_mem hY hb, mem_product.2 ⟨box_index_mem hM hm, box_index_mem hN hn⟩⟩
  have herr (p : BoxTriple) (hp : p ∈ S) : ‖c p * phase p - c p * coeff (box_key K M N Y p)‖ ≤ T := by
    obtain ⟨hb, hm, hn⟩ := hmem hp
    obtain ⟨hb', hm', hn'⟩ := hcoord hp
    rw [← mul_sub, norm_mul]
    have hc : ‖c p‖ ≤ V := by
      dsimp [c]
      rw [norm_mul, norm_mul]
      calc
        ‖w p.1‖ * ‖u p.2.1‖ * ‖v p.2.2‖ ≤ 1 * 1 * V := by gcongr <;> first | exact hw _ hb | exact hu _ hm | exact hv _ hn
        _ = _ := by ring
    calc
      _ ≤ V * (768 * (W / (K : ℝ))) := by
        gcongr
        exact box_phase_bound hM hN hY hK hW hMN hb' hm' hn' hδ
      _ = T := by dsimp [T]; ring
  let a (i : BoxTriple) := A.filter (fun b => box_index K Y b = i.1)
  let m (i : BoxTriple) := I.filter (fun b => box_index K M b = i.2.1)
  let j (i : BoxTriple) := J.filter (fun b => box_index K N b = i.2.2)
  let G (i : BoxTriple) (y : ℕ) := coeff i * ∑ p ∈ box_fiber R y (box_triples (a i) (m i) (j i)), c p
  have hG (i : BoxTriple) : (∑ y ∈ range R, ‖G i y‖^2) ≤ E := by
    have h := hbox (a i) (box_index_cvx K Y A i.1) (m i) (box_index_cvx K M I i.2.1) (j i) (filter_subset _ _)
    rw [box_eng_eq] at h
    simpa only [G, coeff, norm_mul, box_ee_norm, one_mul, c] using h
  have hsum (y : ℕ) : (∑ p ∈ box_fiber R y S, c p * coeff (box_key K M N Y p)) =
      ∑ i ∈ Q, G i y := by
    calc
      _ = ∑ i ∈ Q, ∑ p ∈ (box_fiber R y S).filter (fun p => box_key K M N Y p = i), c p * coeff i :=
        box_sum_partition _ _ _ (fun p hp => hkey (mem_filter.1 hp).1) _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show S = box_triples A I J from rfl, box_key_fiber]
        simp only [G, Finset.mul_sum, a, m, j]
        exact Finset.sum_congr rfl fun p hp => mul_comm _ _
  have hgrid : (Q.card : ℝ) ^ 2 ≤ (5 : ℝ)^6 * (K : ℝ)^6 := by
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hcard : (Q.card : ℝ) = (4 * (K : ℝ) + 1)^3 := by
      simp only [Q, box_triples, grid, card_product, card_range, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hcard, ← pow_mul]
    norm_num only
    calc
      _ ≤ (5 * (K : ℝ))^6 := by
        gcongr
        linarith only [hK']
      _ = _ := by ring
  have hmodel : (∑ y ∈ range R, ‖∑ p ∈ box_fiber R y S, c p * coeff (box_key K M N Y p)‖^2) ≤
      (5 : ℝ)^6 * (K : ℝ)^6 * E := by
    simp_rw [hsum]
    exact (box_energy_triangle Q (range R) G E hE (fun i _ => hG i)).trans
      (mul_le_mul_of_nonneg_right hgrid hE)
  rw [box_eng_eq]
  rw [box_eng_eq] at hcoll
  calc
    _ ≤ 2 * (∑ y ∈ range R, ‖∑ p ∈ box_fiber R y S, c p * coeff (box_key K M N Y p)‖^2) +
        2 * T^2 * (∑ y ∈ range R, ‖∑ _p ∈ box_fiber R y S, (1 : ℂ)‖^2) :=
      box_energy_approx S (range R) (fun p => p.1 * p.2.1 * p.2.2 % R)
        (fun p => c p * phase p) (fun p => c p * coeff (box_key K M N Y p)) T hT herr
    _ ≤ 2 * ((5 : ℝ)^6 * (K : ℝ)^6 * E) + 2 * T^2 * F := by
      apply add_le_add (mul_le_mul_of_nonneg_left hmodel (by norm_num))
      exact mul_le_mul_of_nonneg_left hcoll (by positivity)
    _ = 31250 * ((K : ℝ)^6 * E) + 1179648 * ((W / K)^2 * V^2 * F) := by dsimp [T]; ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end KcThm16Maj


/- Orthogonality and the exact decomposition into gcd layers. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KcThm16Maj

lemma fiber_ite_and {p q : Prop} [Decidable p] [Decidable q] (z : ℂ) :
    (if p ∧ q then z else 0) = (if p then (if q then z else 0) else 0) := by
  split_ifs <;> tauto

lemma fiber_square_expand {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ S, f i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, star (f i) * f j := by
  rw [← Finset.sum_mul_sum, ← star_sum, mul_comm, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma fiber_residue_expand {ι : Type*} (S : Finset ι) (Q : ℕ)
    (k : ι → ℕ) (c : ι → ℂ) (hk : ∀ i ∈ S, k i < Q) :
    ((∑ y ∈ range Q, ‖∑ i ∈ S, if k i = y then c i else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, if k i = k j then star (c i) * c j else 0 := by
  simp only [Complex.ofReal_sum, fiber_square_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  calc
    _ = ∑ y ∈ range Q, if y = k i then
        (if k i = k j then star (c i) * c j else 0) else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases hi' : y = k i
      · subst y
        by_cases hj' : k i = k j
        · simp [hj']
        · simp [hj', Ne.symm hj']
      · simp [hi', Ne.symm hi']
    _ = _ := by simp [hk i hi]

lemma fiber_character_orthogonal {Q : ℕ} [NeZero Q] {a b : ℕ}
    (ha : a.Coprime Q) :
    (∑ χ : DirichletCharacter ℂ Q, star (χ (a : ZMod Q)) * χ (b : ZMod Q)) =
      if a % Q = b % Q then (Q.totient : ℂ) else 0 := by
  have hu : IsUnit (a : ZMod Q) := (ZMod.isUnit_iff_coprime a Q).2 ha
  have hz : ((a : ZMod Q) = (b : ZMod Q)) ↔ a % Q = b % Q :=
    ZMod.natCast_eq_natCast_iff' a b Q
  calc
    _ = ∑ χ : DirichletCharacter ℂ Q, χ ((a : ZMod Q)⁻¹) * χ (b : ZMod Q) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      obtain ⟨u, hu⟩ := hu
      rw [← hu, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    _ = _ := by
      simpa only [hz] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (b : ZMod Q)

lemma fiber_parseval_units {ι : Type*} {Q : ℕ} [NeZero Q] (S : Finset ι)
    (k : ι → ℕ) (c : ι → ℂ) (hU : ∀ i ∈ S, (k i).Coprime Q) :
    (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
      ‖∑ i ∈ S, c i * χ (k i : ZMod Q)‖ ^ 2 =
    ∑ y ∈ range Q, ‖∑ i ∈ S, if k i % Q = y then c i else 0‖ ^ 2 := by
  have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
  have ht : (Q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hQ).ne'
  have hsum :
      ((∑ χ : DirichletCharacter ℂ Q, ‖∑ i ∈ S, c i * χ (k i : ZMod Q)‖ ^ 2 : ℝ) : ℂ) =
      (Q.totient : ℂ) *
        ∑ i ∈ S, ∑ j ∈ S, if k i % Q = k j % Q then star (c i) * c j else 0 := by
    simp only [Complex.ofReal_sum, fiber_square_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    calc
      _ = (star (c i) * c j) * ∑ χ : DirichletCharacter ℂ Q,
          star (χ (k i : ZMod Q)) * χ (k j : ZMod Q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [star_mul]
        ring
      _ = _ := by
        rw [fiber_character_orthogonal (hU i hi)]
        split_ifs <;> ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hsum,
    fiber_residue_expand S Q (fun i => k i % Q) c
    (fun i _ => Nat.mod_lt _ hQ), ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

lemma fiber_parseval {ι : Type*} {Q : ℕ} [NeZero Q] (S : Finset ι)
    (k : ι → ℕ) (c : ι → ℂ) :
    (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
      ‖∑ i ∈ S, c i * χ (k i : ZMod Q)‖ ^ 2 =
    ∑ y ∈ range Q, ‖∑ i ∈ S,
      if (k i).Coprime Q ∧ k i % Q = y then c i else 0‖ ^ 2 := by
  let T := S.filter (fun i => (k i).Coprime Q)
  have hT : ∀ i ∈ T, (k i).Coprime Q := fun i hi => (Finset.mem_filter.mp hi).2
  have hχ (χ : DirichletCharacter ℂ Q) :
      (∑ i ∈ S, c i * χ (k i : ZMod Q)) = ∑ i ∈ T, c i * χ (k i : ZMod Q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (k i).Coprime Q
    · simp [h]
    · have hu : ¬ IsUnit (k i : ZMod Q) := fun u => h ((ZMod.isUnit_iff_coprime _ _).1 u)
      simp [h, MulChar.map_nonunit χ hu]
  have hy (y : ℕ) : (∑ i ∈ S, if (k i).Coprime Q ∧ k i % Q = y then c i else 0) =
      ∑ i ∈ T, if k i % Q = y then c i else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact fiber_ite_and (c i)
  simp_rw [hχ, hy]
  exact fiber_parseval_units T k c hT

end KcThm16Maj
end

noncomputable section
open Finset
open scoped Classical
namespace KcThm16Maj

lemma fiber_gcd_mod (R k : ℕ) : (k % R).gcd R = k.gcd R :=
  (Nat.gcd_rec R k).symm.trans (Nat.gcd_comm R k)

private lemma fiber_ch_three (Q : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) :
    ch Q A w χ * ch Q I u χ * ch Q J v χ =
    ∑ p ∈ A ×ˢ (I ×ˢ J), (w p.1 * u p.2.1 * v p.2.2) *
      χ ((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod Q) := by
  simp only [ch, Finset.sum_product, Nat.cast_mul, map_mul]
  rw [Finset.sum_mul_sum A I, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma fiber_layer_eq (R d : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (hR : 0 < R) (hdR : d ∣ R) (hA : ∀ b ∈ A, b.Coprime R)
    (hI : ∀ m ∈ I, m.Coprime R) :
    (∑ y ∈ (range R).filter (fun y => y.gcd R = d),
      ‖∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J,
        if b * m * n % R = y then w b * u m * v n else 0‖ ^ 2) =
      lay R d A I J w u v := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdR hR
  let Q := R / d
  have hRQ : d * Q = R := Nat.mul_div_cancel' hdR
  have hQ : 0 < Q := Nat.div_pos (Nat.le_of_dvd hR hdR) hd
  let _ : NeZero Q := ⟨hQ.ne'⟩
  have hcopR (b m : ℕ) (hb : b ∈ A) (hm : m ∈ I) : (b * m).Coprime R :=
    Nat.coprime_mul_iff_left.mpr ⟨hA b hb, hI m hm⟩
  have hgcd (b m n : ℕ) (hb : b ∈ A) (hm : m ∈ I) :
      (b * m * n % R).gcd R = n.gcd R :=
    (fiber_gcd_mod _ _).trans ((hcopR b m hb hm).gcd_mul_left_cancel n)
  have hgd (z : ℕ) (hz : z.Coprime Q) : (d * z).gcd R = d := by
    rw [← hRQ, Nat.gcd_mul_left, hz.gcd_eq_one, Nat.mul_one]
  have hdiv (y : ℕ) (hy : y.gcd R = d) : d * (y / d) = y :=
    Nat.mul_div_cancel' (hy ▸ Nat.gcd_dvd_left y R)
  have hdivinj : Set.InjOn (fun n : ℕ => n / d) ↑(J.filter fun n => d ∣ n) := by
    intro n hn n' hn' h
    have hnD := (Finset.mem_filter.mp hn).2
    have hnD' := (Finset.mem_filter.mp hn').2
    calc n = d * (n / d) := (Nat.mul_div_cancel' hnD).symm
         _ = d * (n' / d) := congrArg (d * ·) h
         _ = n' := Nat.mul_div_cancel' hnD'
  let F : ℕ → ℝ := fun y =>
    ‖∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J,
      if b * m * n % R = y then w b * u m * v n else 0‖ ^ 2
  let G : ℕ → ℝ := fun z =>
    ‖∑ b ∈ A, ∑ m ∈ I, ∑ l ∈ divset J d,
      if (b * m * l).Coprime Q ∧ b * m * l % Q = z
      then w b * u m * v (d * l) else 0‖ ^ 2
  have hFG (z : ℕ) (hz : z.Coprime Q) : F (d * z) = G z := by
    dsimp only [F, G]
    congr 2
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun m hm => ?_
    rw [divset, Finset.sum_image hdivinj, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hnD : d ∣ n
    · have hnd : d * (n / d) = n := Nat.mul_div_cancel' hnD
      have hmul : d * (b * m * (n / d)) = b * m * n := by
        calc
          _ = b * m * (d * (n / d)) := by ac_rfl
          _ = _ := by rw [hnd]
      have hmod : b * m * n % R = d * (b * m * (n / d) % Q) := by
        calc
          _ = (d * (b * m * (n / d))) % (d * Q) := by rw [hmul, hRQ]
          _ = _ := Nat.mul_mod_mul_left d _ _
      have hmodEq : b * m * n % R = d * z ↔ b * m * (n / d) % Q = z := by
        rw [hmod]
        exact ⟨Nat.mul_left_cancel hd, congrArg (d * ·)⟩
      by_cases hnz : b * m * (n / d) % Q = z
      · have hnC : (b * m * (n / d)).Coprime Q := by
          change (b * m * (n / d)).gcd Q = 1
          rw [← fiber_gcd_mod Q (b * m * (n / d)), hnz]
          exact hz.gcd_eq_one
        simp [hnD, hnd, hnC, hnz, hmodEq.mpr hnz]
      · simp [hnD, hnz, mt hmodEq.mp hnz]
    · have hnz : b * m * n % R ≠ d * z := by
        intro hnz
        have eq := hgcd b m n hb hm
        rw [hnz, hgd z hz] at eq
        exact hnD (by rw [eq]; exact Nat.gcd_dvd_left n R)
      simp [hnD, hnz]
  have hsplit : (∑ y ∈ (range R).filter (fun y => y.gcd R = d), F y) =
      ∑ z ∈ (range Q).filter (fun z => z.Coprime Q), G z := by
    refine Finset.sum_nbij' (fun y => y / d) (fun z => d * z) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      have hyR := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hyg := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · apply (Nat.mul_lt_mul_left hd).mp
        rwa [hdiv y hyg, hRQ]
      · have h := Nat.coprime_div_gcd_div_gcd
          (show 0 < y.gcd R by rwa [hyg])
        simpa only [hyg] using h
    · intro z hz
      have hzQ := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hgd z (Finset.mem_filter.mp hz).2⟩
      rw [← hRQ]
      exact (Nat.mul_lt_mul_left hd).mpr hzQ
    · intro y hy
      exact hdiv y (Finset.mem_filter.mp hy).2
    · intro z _
      exact Nat.mul_div_cancel_left z hd
    · intro y hy
      have hyg := (Finset.mem_filter.mp hy).2
      have h := Nat.coprime_div_gcd_div_gcd (show 0 < y.gcd R by rwa [hyg])
      have hyQ : (y / d).Coprime Q := by simpa only [hyg] using h
      simpa only [hdiv y hyg] using hFG (y / d) hyQ
  have hfilter : (∑ z ∈ (range Q).filter (fun z => z.Coprime Q), G z) =
      ∑ z ∈ range Q, G z := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hzc => ?_
    have hz' : ¬ z.Coprime Q := fun h => hzc (Finset.mem_filter.mpr ⟨hz, h⟩)
    have hz₀ : ∀ b m l : ℕ, ¬ ((b * m * l).Coprime Q ∧ b * m * l % Q = z) := by
      rintro b m l ⟨hC, hmod⟩
      apply hz'
      change z.gcd Q = 1
      rw [← hmod, fiber_gcd_mod]
      exact hC.gcd_eq_one
    simp [G, hz₀]
  change (∑ y ∈ (range R).filter (fun y => y.gcd R = d), F y) = _
  rw [hsplit, hfilter, lay, dite_eq_right (show R / d ≠ 0 from hQ.ne')]
  change (∑ z ∈ range Q, G z) = layer Q A I (divset J d) w u (fun l => v (d * l))
  unfold layer
  simp_rw [fiber_ch_three Q A I (divset J d) w u (fun l => v (d * l))]
  rw [fiber_parseval (A ×ˢ (I ×ˢ divset J d))
    (fun p : ℕ × (ℕ × ℕ) => p.1 * p.2.1 * p.2.2)
    (fun p : ℕ × (ℕ × ℕ) => w p.1 * u p.2.1 * v (d * p.2.2))]
  simp only [G, Finset.sum_product]

theorem fiber_eq (R : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
    (hR : 0 < R) (hA : ∀ b ∈ A, b.Coprime R) (hI : ∀ m ∈ I, m.Coprime R) :
    eng R A I J (fun b m n => w b * u m * v n) =
      ∑ d ∈ R.divisors, lay R d A I J w u v := by
  have hmaps : ∀ y ∈ range R, y.gcd R ∈ R.divisors := fun y _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hR.ne'⟩
  unfold eng
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun d hd =>
    fiber_layer_eq R d A I J w u v hR (Nat.mem_divisors.mp hd).1 hA hI

end KcThm16Maj
end

noncomputable section
open Finset
open scoped Classical
namespace KcThm16Maj

lemma fiber_sum_sq_le {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

private lemma fiber_product_representations (S : Finset (ℕ × ℕ)) (x : ℕ)
    (hx : 0 < x) : ((S.filter fun p => p.1 * p.2 = x).card) ≤ x.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    have he := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, hx.ne'⟩
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
    change a = a' at he
    subst a'
    have hp₁ := (Finset.mem_filter.mp hp).2
    have hp₂ := (Finset.mem_filter.mp hp').2
    change a * b = x at hp₁
    change a * b' = x at hp₂
    have ha : 0 < a := by
      apply Nat.pos_of_ne_zero
      intro ha
      have h : 0 = x := by simpa [ha] using hp₁
      exact hx.ne' h.symm
    exact Prod.ext rfl (Nat.mul_left_cancel ha (hp₁.trans hp₂.symm))

private lemma eq_of_mod_eq_and_pred_div_eq {Q x z : ℕ} (hQ : 0 < Q)
    (hx : 1 ≤ x) (hz : 1 ≤ z) (hmod : x % Q = z % Q) (hdiv : (x - 1) / Q = (z - 1) / Q) :
    x = z := by
  by_cases h0 : x % Q = 0
  · have hz0 : z % Q = 0 := hmod ▸ h0
    have hxq : x = Q * (x / Q) := by have := Nat.div_add_mod x Q; omega
    have hzq : z = Q * (z / Q) := by have := Nat.div_add_mod z Q; omega
    have hxq1 : 1 ≤ x / Q := Nat.pos_of_mul_pos_left (by omega : 0 < Q * (x / Q))
    have hzq1 : 1 ≤ z / Q := Nat.pos_of_mul_pos_left (by omega : 0 < Q * (z / Q))
    have hqlt : (Q - 1) / Q = 0 := Nat.div_eq_of_lt (by omega)
    have hx_pred : (x - 1) / Q = x / Q - 1 := by
      have heq : x - 1 = Q * (x / Q - 1) + (Q - 1) := by
        calc x - 1 = Q * (x / Q) - 1 := by rw [← hxq]
          _ = Q * (x / Q - 1 + 1) - 1 := by rw [Nat.sub_add_cancel hxq1]
          _ = Q * (x / Q - 1) + Q - 1 := by rw [mul_add, mul_one]
          _ = Q * (x / Q - 1) + (Q - 1) := by omega
      rw [heq, Nat.mul_add_div hQ, hqlt, add_zero]
    have hz_pred : (z - 1) / Q = z / Q - 1 := by
      have heq : z - 1 = Q * (z / Q - 1) + (Q - 1) := by
        calc z - 1 = Q * (z / Q) - 1 := by rw [← hzq]
          _ = Q * (z / Q - 1 + 1) - 1 := by rw [Nat.sub_add_cancel hzq1]
          _ = Q * (z / Q - 1) + Q - 1 := by rw [mul_add, mul_one]
          _ = Q * (z / Q - 1) + (Q - 1) := by omega
      rw [heq, Nat.mul_add_div hQ, hqlt, add_zero]
    have hqeq : x / Q = z / Q := by omega
    rw [hxq, hzq, hqeq]
  · have hxr : 1 ≤ x % Q := by omega
    have hzr : 1 ≤ z % Q := by omega
    have hxl : x % Q < Q := Nat.mod_lt x hQ
    have hzl : z % Q < Q := Nat.mod_lt z hQ
    have hxrlt : (x % Q - 1) / Q = 0 := Nat.div_eq_of_lt (by omega)
    have hzrlt : (z % Q - 1) / Q = 0 := Nat.div_eq_of_lt (by omega)
    have hx_pred : (x - 1) / Q = x / Q := by
      have heq : x - 1 = Q * (x / Q) + (x % Q - 1) := by
        have := Nat.div_add_mod x Q; omega
      rw [heq, Nat.mul_add_div hQ, hxrlt, add_zero]
    have hz_pred : (z - 1) / Q = z / Q := by
      have heq : z - 1 = Q * (z / Q) + (z % Q - 1) := by
        have := Nat.div_add_mod z Q; omega
      rw [heq, Nat.mul_add_div hQ, hzrlt, add_zero]
    have hqeq : x / Q = z / Q := by omega
    have h1 := Nat.div_add_mod x Q
    have h2 := Nat.div_add_mod z Q
    rw [← h1, ← h2, hqeq, hmod]

/-- 4-to-1 fiber energy bound for products `1 ≤ m * n ≤ 4 * Q` (Step 5(b) of Prop 10.3(i)). -/
lemma fiber_product_energy_bound (Q X : ℕ) (hQ : 0 < Q) (S : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (k : ℕ → ℕ) (V : ℝ) (hV : 0 ≤ V)
    (hc : ∀ p ∈ S, ‖c p‖ ≤ V)
    (hprod : ∀ p ∈ S, 1 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ X ∧ p.1 * p.2 ≤ 4 * Q)
    (hk : ∀ x, k x < Q) (hkmod : ∀ x, k x = k (x % Q)) (hinj : Set.InjOn k (Set.Iio Q)) :
    (∑ y ∈ range Q, ‖∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0‖ ^ 2) ≤
      4 * V ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 := by
  let T := (Icc 1 X).filter (fun x => x ≤ 4 * Q)
  have hT : ∀ p ∈ S, p.1 * p.2 ∈ T := by
    intro p hp
    obtain ⟨hlo, hhi, h4Q⟩ := hprod p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, h4Q⟩
  let F : ℕ → Finset ℕ := fun y => T.filter (fun x => k x = y)
  have hFcard : ∀ y ∈ range Q, (F y).card ≤ 4 := by
    intro y _
    rw [← Finset.card_range 4]
    refine Finset.card_le_card_of_injOn (fun x => (x - 1) / Q) ?_ ?_
    · intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxT).1).1
      have hx4 : x ≤ 4 * Q := (Finset.mem_filter.mp hxT).2
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hQ).mpr (by omega))
    · intro x hx z hz hdiv
      have hx' := Finset.mem_filter.mp hx
      have hz' := Finset.mem_filter.mp hz
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx'.1).1).1
      have hz1 : 1 ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz'.1).1).1
      have hkx : k (x % Q) = k (z % Q) := by
        rw [← hkmod x, ← hkmod z, hx'.2, hz'.2]
      have hmod : x % Q = z % Q := hinj (Nat.mod_lt x hQ) (Nat.mod_lt z hQ) hkx
      exact eq_of_mod_eq_and_pred_div_eq hQ hx1 hz1 hmod hdiv
  have hinner : ∀ y ∈ range Q,
      (∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0) =
      ∑ x ∈ F y, ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p := by
    intro y _
    rw [← Finset.sum_filter]
    have hmaps : ∀ p ∈ S.filter (fun p => k (p.1 * p.2) = y), p.1 * p.2 ∈ F y := by
      intro p hp
      obtain ⟨hpS, hky⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hT p hpS, hky⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1
    ext p
    simp only [Finset.mem_filter]
    have hkx : k x = y := (Finset.mem_filter.mp hx).2
    constructor
    · rintro ⟨⟨hpS, _⟩, hpx⟩; exact ⟨hpS, hpx⟩
    · rintro ⟨hpS, hpx⟩; exact ⟨⟨hpS, hpx ▸ hkx⟩, hpx⟩
  have hterm : ∀ x ∈ T,
      ‖∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p‖ ^ 2 ≤
        V ^ 2 * (x.divisors.card : ℝ) ^ 2 := by
    intro x hx
    have hx₀ : 0 < x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hnorm : ‖∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p‖ ≤
        (x.divisors.card : ℝ) * V := by
      calc
        _ ≤ ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), ‖c p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), V :=
          Finset.sum_le_sum fun p hp => hc p (Finset.mem_filter.mp hp).1
        _ = ((S.filter fun p => p.1 * p.2 = x).card : ℝ) * V := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast fiber_product_representations S x hx₀) hV
    rw [← mul_pow, mul_comm V]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _
  have hmapsT : ∀ x ∈ T, k x ∈ range Q := fun x _ => Finset.mem_range.mpr (hk x)
  calc
    (∑ y ∈ range Q, ‖∑ p ∈ S, if k (p.1 * p.2) = y then c p else 0‖ ^ 2)
        = ∑ y ∈ range Q, ‖∑ x ∈ F y, ∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p‖ ^ 2 :=
          Finset.sum_congr rfl fun y hy => by rw [hinner y hy]
    _ ≤ ∑ y ∈ range Q, ((F y).card : ℝ) *
          ∑ x ∈ F y, ‖∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p‖ ^ 2 :=
          Finset.sum_le_sum fun y _ => fiber_sum_sq_le (F y) _
    _ ≤ ∑ y ∈ range Q, (4 : ℝ) * ∑ x ∈ F y, V ^ 2 * (x.divisors.card : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          have h1 : ((F y).card : ℝ) ≤ 4 := by exact_mod_cast hFcard y hy
          have h2 : (∑ x ∈ F y, ‖∑ p ∈ S.filter (fun p => p.1 * p.2 = x), c p‖ ^ 2) ≤
              ∑ x ∈ F y, V ^ 2 * (x.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum fun x hx => hterm x (Finset.mem_filter.mp hx).1
          exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    _ = 4 * V ^ 2 * ∑ y ∈ range Q, ∑ x ∈ T.filter (fun x => k x = y), (x.divisors.card : ℝ) ^ 2 := by
          dsimp only [F]
          simp only [← Finset.mul_sum]
          ring
    _ = 4 * V ^ 2 * ∑ x ∈ T, (x.divisors.card : ℝ) ^ 2 := by
          rw [Finset.sum_fiberwise_of_maps_to hmapsT]
    _ ≤ 4 * V ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)

lemma fiber_mul_mod_inj {R b : ℕ} (hb : b.Coprime R) :
    Set.InjOn (fun x : ℕ => b * x % R) (Set.Iio R) := by
  intro x hx y hy h
  have hxy : (b : ZMod R) * (x : ZMod R) = (b : ZMod R) * (y : ZMod R) := by
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' (b*x) (b*y) R).2 h
  have hu : IsUnit (b : ZMod R) := (ZMod.isUnit_iff_coprime _ _).2 hb
  have hc := hu.mul_right_injective hxy
  have hm := (ZMod.natCast_eq_natCast_iff' x y R).mp hc
  exact (Nat.mod_eq_of_lt hx).symm.trans (hm.trans (Nat.mod_eq_of_lt hy))

end KcThm16Maj
end

noncomputable section
open Finset
open scoped Classical
namespace KcThm16Maj

lemma fiber_pair_bound (Q X : ℕ) [NeZero Q] (I J : Finset ℕ) (u v : ℕ → ℂ)
    (V : ℝ) (hV : 0 ≤ V) (hu : ∀ m ∈ I, ‖u m‖ ≤ 1) (hv : ∀ l ∈ J, ‖v l‖ ≤ V)
    (hmn : ∀ m ∈ I, ∀ l ∈ J, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l ≤ 4 * Q) :
    (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, ‖ch Q I u χ * ch Q J v χ‖ ^ 2 ≤
      4 * V ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  let S := I ×ˢ J
  let k : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let c : ℕ × ℕ → ℂ := fun p => u p.1 * v p.2
  have hχ (χ : DirichletCharacter ℂ Q) :
      ch Q I u χ * ch Q J v χ = ∑ p ∈ S, c p * χ (k p : ZMod Q) := by
    simp only [S, k, c, ch, Finset.sum_product, Nat.cast_mul, map_mul]
    rw [Finset.sum_mul_sum I J]
    exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun l hl => by ring
  simp_rw [hχ]
  rw [fiber_parseval S k c]
  let T := S.filter (fun p => (k p).Coprime Q)
  have hy (y : ℕ) : (∑ p ∈ S, if (k p).Coprime Q ∧ k p % Q = y then c p else 0) =
      ∑ p ∈ T, if k p % Q = y then c p else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact fiber_ite_and (c p)
  simp_rw [hy]
  refine fiber_product_energy_bound Q X hQ T c (fun x => x % Q) V hV ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    dsimp only [c]
    rw [norm_mul, ← one_mul V]
    exact mul_le_mul (hu p.1 hp'.1) (hv p.2 hp'.2) (norm_nonneg _) zero_le_one
  · intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact hmn p.1 hp'.1 p.2 hp'.2
  · intro x
    exact Nat.mod_lt x hQ
  · intro x
    exact (Nat.mod_mod x Q).symm
  · intro x hx y hy h
    simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h

lemma fiber_count_bound (R X : ℕ) (A I J : Finset ℕ)
    (hR : 0 < R) (hA : ∀ b ∈ A, b.Coprime R)
    (hmn : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ X ∧ m * n ≤ 4 * R) :
    eng R A I J (fun _ _ _ => 1) ≤
      4 * (A.card : ℝ) ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 := by
  let F : ℕ → ℕ → ℂ := fun b y =>
    ∑ m ∈ I, ∑ n ∈ J, if b * m * n % R = y then 1 else 0
  let D : ℝ := ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2
  have hfixed (b : ℕ) (hb : b ∈ A) : (∑ y ∈ range R, ‖F b y‖ ^ 2) ≤ 4 * D := by
    have hprod : ∀ p ∈ I ×ˢ J, 1 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ X ∧ p.1 * p.2 ≤ 4 * R := by
      intro p hp
      have h₁ := Finset.mem_product.mp hp
      exact hmn p.1 h₁.1 p.2 h₁.2
    have H := fiber_product_energy_bound R X hR (I ×ˢ J) (fun _ => 1) (fun x => b * x % R)
      1 zero_le_one (fun _ _ => by rw [norm_one]) hprod (fun x => Nat.mod_lt _ hR)
      (fun x => by simp only [Nat.mul_mod, Nat.mod_mod])
      (fiber_mul_mod_inj (hA b hb))
    simpa only [Finset.sum_product, one_pow, mul_one, F, D, mul_assoc] using H
  change (∑ y ∈ range R, ‖∑ b ∈ A, F b y‖ ^ 2) ≤ 4 * (A.card : ℝ) ^ 2 * D
  calc
    _ ≤ ∑ y ∈ range R, (A.card : ℝ) * ∑ b ∈ A, ‖F b y‖ ^ 2 :=
      Finset.sum_le_sum fun y hy => fiber_sum_sq_le A (fun b => F b y)
    _ = (A.card : ℝ) * ∑ b ∈ A, ∑ y ∈ range R, ‖F b y‖ ^ 2 := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm (s := range R) (t := A)]
    _ ≤ (A.card : ℝ) * ∑ b ∈ A, (4 * D) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfixed) (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end KcThm16Maj
end
