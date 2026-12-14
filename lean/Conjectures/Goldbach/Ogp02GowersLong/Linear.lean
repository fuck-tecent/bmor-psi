import Conjectures.Goldbach.Ogp02GowersLong.Window
import Conjectures.Goldbach.Ogp02GowersLong.Dispersion

noncomputable section
namespace OGPLongProof.Arc
open Finset
open scoped Classical

def linearSum (X : ℕ) (f : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 X, f n * addPhase (α*n)

theorem reindex (X : ℕ) (g : ℕ → ℂ) :
    ∑ n ∈ Icc 1 X, g n = ∑ j ∈ range X, g (j+1) := by
  symm
  refine sum_nbij' (fun j => j+1) (fun n => n-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_Icc.mpr ⟨by omega, mem_range.mp hj⟩
  · intro n hn
    have := mem_Icc.mp hn
    exact mem_range.mpr (by omega)
  · intro j _
    omega
  · intro n hn
    have := mem_Icc.mp hn
    omega

theorem shift_error (g : ℕ → ℂ) (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) (X k : ℕ) :
    ‖(∑ n ∈ Icc 1 X, g n) - ∑ v ∈ Icc 1 X, g (v+k)‖ ≤ 2 * (k:ℝ) := by
  rw [reindex, reindex]
  have he : (∑ j ∈ range X, g (j+1)) + (∑ i ∈ range k, g (X+i+1)) =
      (∑ i ∈ range k, g (i+1)) + ∑ j ∈ range X, g (j+1+k) := by
    have h := sum_range_add (fun i => g (i+1)) X k
    rw [add_comm X k, sum_range_add] at h
    rw [← h]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [show k+j+1 = j+1+k by omega]
  have hdiff : (∑ j ∈ range X, g (j+1)) - (∑ v ∈ range X, g (v+1+k)) =
      (∑ j ∈ range k, g (j+1)) - ∑ i ∈ range k, g (X+i+1) := by
    linear_combination (norm := abel) he
  have small (b : ℕ) : ‖∑ i ∈ range k, g (b+i+1)‖ ≤ (k:ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ range k, (1:ℝ) := sum_le_sum fun _ _ => hg _ (by omega)
      _ = _ := by simp
  have small0 := small 0
  simp only [zero_add] at small0
  rw [hdiff,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add small0 (small X))

theorem shifted_to_global (X D : ℕ) (f : ℕ → ℂ) (hf : B f) (α : ℝ) :
    D * ‖linearSum X f α‖ ≤
      (∑ v ∈ Icc 1 X, ‖∑ k ∈ Icc 1 D, f (v+k) * addPhase (α*k)‖) + D * (2 * (D:ℝ)) := by
  let g := fun n : ℕ => f n * addPhase (α*n)
  let A := linearSum X f α
  let S := fun k : ℕ => ∑ v ∈ Icc 1 X, g (v+k)
  have hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1 := by
    intro n hn
    unfold g
    rw [norm_mul,phase_norm,mul_one]
    exact hf.1 _ hn
  have err : ‖∑ k ∈ Icc 1 D, (A - S k)‖ ≤ D * (2 * (D:ℝ)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Icc 1 D, 2 * (D:ℝ) := by
        refine sum_le_sum fun k hk => (shift_error g hg X k).trans ?_
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hk).2) (by norm_num)
      _ = _ := by simp
  have up : ‖∑ k ∈ Icc 1 D, S k‖ ≤
      ∑ v ∈ Icc 1 X, ‖∑ k ∈ Icc 1 D, f (v+k) * addPhase (α*k)‖ := by
    unfold S
    rw [sum_comm]
    apply (norm_sum_le _ _).trans
    refine le_of_eq (sum_congr rfl fun v _ => ?_)
    have hv : (∑ k ∈ Icc 1 D, g (v+k)) =
        addPhase (α*v) * ∑ k ∈ Icc 1 D, f (v+k) * addPhase (α*k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      unfold g
      rw [Nat.cast_add, mul_add, phase_add]
      ring
    rw [hv,norm_mul,phase_norm,one_mul]
  have eq : D * ‖linearSum X f α‖ =
      ‖(∑ k ∈ Icc 1 D, S k) + (∑ k ∈ Icc 1 D, (A - S k))‖ := by
    rw [← sum_add_distrib]
    simp [A]
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add up err)

theorem phase_minor (X : ℕ) (f : ℕ → ℂ) (hf : B f) (α R : ℝ)
    (hR : 10000 ≤ R) (hx : 16 ≤ X) (hlog : 2 * R ≤ Real.log X)
    (hminor : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ R^5 → ∀ a : ℤ,
      R^5 / ((X:ℝ)/R) < |α - (a:ℝ) / q|) :
    ‖linearSum X f α‖ ≤ 10000 * X * (Real.log R / R) := by
  have hX : (16:ℝ) ≤ X := by exact_mod_cast hx
  have hX0 : (0:ℝ) < X := by linarith
  have hr : 0 < R := by linarith
  have hrl := Real.log_le_sub_one_of_pos hr
  have hr1 : 1 ≤ Real.log R := log_one (by linarith)
  let H := (X:ℝ)/R
  have hp : 0 < H := by unfold H; positivity
  have hrh : R ≤ Real.log H := by
    unfold H
    rw [Real.log_div hX0.ne' hr.ne']
    linarith
  have hh : 10 ≤ H := by linarith [Real.log_le_sub_one_of_pos hp]
  have hhx : H ≤ X := div_le_self hX0.le (by linarith)
  let D := ⌊H⌋₊
  have hdl : (D:ℝ) ≤ H := Nat.floor_le hp.le
  have hdh : H ≤ 2 * (D:ℝ) := by
    have := Nat.lt_floor_add_one H
    change H < (D:ℝ) + 1 at this
    linarith
  have hd : (0:ℝ) < D := by linarith
  have hdsc := discrete_minor (X:ℝ) H hh hhx f hf.1 hf.2 α (R^5) R (by positivity)
    hr rfl hrh hR hminor
  rw [Nat.floor_natCast] at hdsc
  have hb := (shifted_to_global X D f hf α).trans (add_le_add_left hdsc (D * (2 * (D:ℝ))))
  have herr : (D:ℝ) ≤ X * (Real.log R / R) := by
    apply hdl.trans
    unfold H
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hX0.le hr1) hr.le
  have hn : 0 ≤ X * (Real.log R / R) := hd.le.trans herr
  apply (mul_le_mul_iff_right₀ hd).mp
  apply hb.trans
  linarith only [mul_le_mul_of_nonneg_right hdh hn, mul_le_mul_of_nonneg_left herr hd.le,
    mul_nonneg hd.le hn]

end OGPLongProof.Arc

end

noncomputable section
namespace OGPLongProof.Arc
open Finset
open scoped Classical

theorem phase_int (a : ℤ) : addPhase (a:ℝ) = 1 := by
  unfold addPhase
  have h := Complex.exp_int_mul_two_pi_mul_I a
  rw [← h]
  congr 1
  push_cast
  ring

theorem phase_diff (x y : ℝ) : ‖addPhase (x+y) - addPhase x‖ ≤ 16 * |y| := by
  rw [phase_add, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  let z : ℂ := ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 8 * |y| := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  rcases le_or_gt ‖z‖ 1 with hl | hl
  · apply (Complex.norm_exp_sub_one_le hl).trans
    linarith
  · apply (norm_sub_le _ _).trans
    rw [phase_norm,norm_one]
    linarith

theorem rat_phase (a : ℤ) {q : ℕ} (hq : 0 < q) (u i : ℕ) :
    addPhase ((a:ℝ)/q * ((u+i*q : ℕ):ℝ)) = addPhase ((a:ℝ)/q * u) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h : (a:ℝ)/q * ((u+i*q:ℕ):ℝ) = a/q * u + ((a*i:ℤ):ℝ) := by
    push_cast
    field_simp
  rw [h,phase_add,phase_int,mul_one]

theorem fiber_sum (f : ℕ → ℂ) (a : ℤ) {q N j : ℕ}
    (hq : 0 < q) (hj : j < q) (hN : j < N) :
    let k := (N-1-j)/q + 1
    (∑ n ∈ (range N).filter (fun n => Nat.mod n q = j),
      f (n+1) * addPhase ((a:ℝ)/q * ((n+1:ℕ):ℝ))) =
      (∑ i ∈ range k, f (j+1+i*q)) * addPhase ((a:ℝ)/q * ((j+1:ℕ):ℝ)) := by
  intro k
  rw [sum_mul]
  symm
  refine sum_nbij' (fun i => j+i*q) (fun n => n/q) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hle : i ≤ (N-1-j)/q := Nat.le_of_lt_succ (mem_range.mp hi)
    have hh := (Nat.le_div_iff_mul_le hq).mp hle
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    exact (Nat.add_mul_mod_self_right j i q).trans (Nat.mod_eq_of_lt hj)
  · intro n hn
    obtain ⟨hn,hj'⟩ := mem_filter.mp hn
    have := mem_range.mp hn
    have hdiv := Nat.div_add_mod n q
    change n % q = j at hj'
    rw [hj', mul_comm] at hdiv
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr (by omega)))
  · intro i _
    rw [mul_comm i q, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hj, zero_add]
  · intro n hn
    obtain ⟨_,hm⟩ := mem_filter.mp hn
    rw [← hm,mul_comm (n/q)]
    exact Nat.mod_add_div n q
  · intro i _
    rw [show j+i*q+1 = j+1+i*q by omega,rat_phase a hq]

theorem rational_bound {X : ℕ} {Y : ℝ} {f : ℕ → ℂ} (hY : 0 < Y)
    (hsmall : ¬ LargeAP X f Y) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) {N : ℕ} (hN : N ≤ X) :
    ‖∑ n ∈ range N, f (n+1) * addPhase ((a:ℝ)/q * ((n+1:ℕ):ℝ))‖ ≤ q * ((X:ℝ)/Y) := by
  have hmap : ∀ i ∈ range N, Nat.mod i q ∈ range q :=
    fun i _ => mem_range.mpr (Nat.mod_lt i hq)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range q, (X:ℝ)/Y := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      by_cases hjN : j < N
      · rw [fiber_sum f a hq hj' hjN, norm_mul, phase_norm, mul_one]
        apply le_of_not_gt
        intro hbig
        apply hsmall
        refine ⟨j+1,q,(N-1-j)/q+1, Nat.succ_pos _,hq,Nat.succ_pos _,?_,hbig.le⟩
        rw [Nat.add_sub_cancel, mul_comm _ q]
        have hv := Nat.mul_div_le (N-1-j) q
        omega
      · have he : (range N).filter (fun i => Nat.mod i q = j) = ∅ := by
          refine eq_empty_of_forall_notMem fun i hi => ?_
          obtain ⟨hi,he⟩ := mem_filter.mp hi
          have hh := mem_range.mp hi
          have hl : Nat.mod i q < N := (Nat.mod_le i q).trans_lt hh
          rw [he] at hl
          exact hjN hl
        rw [he,sum_empty,norm_zero]
        positivity
    _ = _ := by simp

theorem major_bound {X : ℕ} {Y : ℝ} {f : ℕ → ℂ} (hY : 0 < Y)
    (hsmall : ¬ LargeAP X f Y) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) (α : ℝ) :
    ‖linearSum X f α‖ ≤ (1 + X * (16 * |α - (a:ℝ)/q|)) * (q * ((X:ℝ)/Y)) := by
  let β := α - (a:ℝ)/q
  let A := fun j : ℕ => addPhase (β * (j+1:ℕ))
  let g := fun j : ℕ => f (j+1) * addPhase ((a:ℝ)/q * ((j+1:ℕ):ℝ))
  have hsum : linearSum X f α = ∑ j ∈ range X, A j * g j := by
    unfold linearSum
    rw [reindex]
    refine sum_congr rfl fun j _ => ?_
    have he : α * ((j+1:ℕ):ℝ) = β * ((j+1:ℕ):ℝ) + (a:ℝ)/q * ((j+1:ℕ):ℝ) := by
      unfold β
      ring
    unfold A g
    rw [he,phase_add]
    ring
  rw [hsum]
  refine block_abel_bound A g X (by norm_num) (by positivity) (by positivity)
    (phase_norm _).le ?_ (fun _ hn => rational_bound hY hsmall a hq hn)
  intro i _
  unfold A
  rw [Nat.cast_succ (i+1), mul_add, mul_one]
  exact phase_diff _ β

theorem major_at_scale {X : ℕ} {f : ℕ → ℂ} {α R : ℝ} (hx : 16 ≤ X) (hr : 10000 ≤ R)
    (hlarge : 17 * X / R < ‖linearSum X f α‖) {q : ℕ} (hq : 1 ≤ q) (hqR : (q:ℝ) ≤ R^5)
    (a : ℤ) (hb : |α - (a:ℝ)/q| ≤ R^5 / ((X:ℝ)/R)) :
    LargeAP X f (R^12) := by
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hR0 : 0 < R := by linarith
  have hr1 : 1 ≤ R^6 := one_le_pow₀ (by linarith)
  by_contra hs
  have hh : 1 + X * (16 * |α - (a:ℝ)/q|) ≤ 17 * R^6 := by
    have he := mul_le_mul_of_nonneg_left hb hX0.le
    have heq : (X:ℝ) * (R^5 / ((X:ℝ)/R)) = R^6 := by field_simp
    rw [heq] at he
    linarith
  apply hlarge.not_ge
  apply (major_bound (by positivity) hs a hq α).trans
  calc
    _ ≤ 17 * R^6 * (R^5 * ((X:ℝ)/R^12)) := by
      exact mul_le_mul hh (mul_le_mul_of_nonneg_right hqR (by positivity)) (by positivity) (by positivity)
    _ = _ := by field_simp

end OGPLongProof.Arc

end

noncomputable section
namespace OGPLongProof
open Finset
open scoped Classical

theorem linear_inverse {X : ℕ} {f : ℕ → ℂ} (hx : 16 ≤ X) (hf : B f) {η : ℝ}
    (hη : 0 < η) (h1 : η ≤ 1) (α : ℝ) (hlarge : η^2 * X / 16 ≤ ‖Arc.linearSum X f α‖) :
    Real.log (Real.log X) ≤ 100000000 * height η ∨
      LargeAP X f (Real.exp (100000000 * height η)) := by
  let Z := 1000000 / η^2
  let R := Z^2
  have hx' : (16:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hz0 : 0 < Z := by unfold Z; positivity
  have hz : 1000000 ≤ Z := by
    unfold Z
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hη.le h1 2]
  have hr : 10000 ≤ R := by unfold R; nlinarith
  have hr0 : 0 < R := by linarith
  have he : η^2 * Z = 1000000 := by unfold Z; field_simp
  have hzlog : Real.log Z ≤ 1000000 - 2 * Real.log η := by
    unfold Z
    rw [Real.log_div (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000)]
  have hrlog : Real.log R ≤ 2000000 - 4 * Real.log η := by
    unfold R
    rw [Real.log_pow]
    norm_num
    linarith
  have heta := Real.log_nonpos hη.le h1
  rcases le_or_gt (Real.log X) (2 * R) with hl | hl
  · left
    have h := Real.log_le_log (by linarith [log_one hx'] : 0 < Real.log X) hl
    rw [Real.log_mul (by norm_num) hr0.ne'] at h
    unfold height
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log R ≤ 2 * Z := by
    unfold R
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hz0]
  have hid : η^2 * R = 1000000 * Z := by
    calc
      _ = η^2 * Z * Z := by unfold R; ring
      _ = _ := by rw [he]
  have hsave : 10000 * X * (Real.log R / R) < η^2 * X / 16 := by
    rw [← mul_div_assoc,div_lt_div_iff₀ hr0 (by norm_num)]
    have h : 10000 * Real.log R * 16 < η^2 * R := by linarith
    linarith only [mul_lt_mul_of_pos_right h hx0]
  have hbig : 17 * X / R < ‖Arc.linearSum X f α‖ := by
    apply lt_of_lt_of_le _ hlarge
    rw [div_lt_div_iff₀ hr0 (by norm_num)]
    have h : 17 * 16 < η^2 * R := by linarith
    linarith only [mul_lt_mul_of_pos_right h hx0]
  have hmajor : ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ R^5 ∧ ∃ a : ℤ,
      |α - (a:ℝ)/q| ≤ R^5 / ((X:ℝ)/R) := by
    by_contra hn
    push Not at hn
    exact hsave.not_ge (hlarge.trans (Arc.phase_minor X f hf α R hr hx hl.le hn))
  obtain ⟨q,hq,hqR,a,ha⟩ := hmajor
  right
  refine (Arc.major_at_scale hx hr hbig hq hqR a ha).mono (by positivity) ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  unfold height
  norm_num
  linarith

theorem detect_two : Detection 2 1 := by
  refine ⟨100000000, by norm_num, ?_⟩
  intro X f hx hf _ η hp hη
  have hx1 : 1 ≤ X := by omega
  have : NeZero (5*X) := ⟨by omega⟩
  obtain ⟨α,ha⟩ := fourier_extract hx1 hf hp hη (transfer le_rfl hx1 (by omega) f)
  rw [Real.rpow_one]
  exact linear_inverse hx hf hp (hη.trans (U_le_one hx1 hf)) α ha

theorem order_two : Bound 2 1 := detect_two.bound le_rfl

end OGPLongProof

end
