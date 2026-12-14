import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.FareyPhase
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSPacketAmplitude
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WideBlocks
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WangWeighted
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.FareyHigh
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.UniformSpectrum

private alias wangPackAddLeAddRight := add_le_add_right

/- SmoothSlice -/
section SourceSmoothSlice

namespace WangWide

open Finset GoldbachT12 GoldbachT12.L15 WangBoxBudget
noncomputable section

theorem phase_at_mul (m j : ℕ) (x : ℝ) :
    fourier (m*j : ℤ) (x : Torus) =
      phase (j : ℤ) (((m:ℝ)*x : ℝ) : Torus) := by
  unfold phase
  rw [fourier_coe_apply, fourier_coe_apply]
  push_cast
  ring_nf

theorem geom_sum_interval (m l r D : ℕ) (x : ℝ) (hr : r ≤ D) :
    ‖∑ j ∈ Ioc l r, fourier (m*j : ℤ) (x : Torus)‖ ≤
       geomMajorant D ((m:ℝ)*x) := by
  let y := (m:ℝ) * x
  let d := (r+1) - (l+1)
  have he : (∑ j ∈ Ioc l r, fourier (m*j : ℤ) (x : Torus)) =
      phase (↑(l+1 : ℕ) : ℤ) (y : Torus) * dirichletPrefix d (y : Torus) := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    simp_rw [phase_at_mul]
    simp only [Nat.cast_add, phase_add, dirichletPrefix, d, y, mul_sum]
  rw [he, norm_mul, norm_phase, one_mul, ← norm_dirichletBlock_eq]
  have hcap : ‖dirichletBlock d (y : Torus)‖ ≤ (D:ℝ) :=
    (norm_dirichletBlock_le _ _).trans (by exact_mod_cast (show d ≤ D by unfold d; omega))
  have hnorm : ‖(y : Torus)‖ = torusDist y := by simp [torusDist, AddCircle.norm_eq]
  change ‖dirichletBlock d (y : Torus)‖ ≤ geomMajorant D y
  unfold geomMajorant
  split
  · exact hcap
  next h =>
    have hd : 0 < torusDist y := lt_of_le_of_ne' (abs_nonneg _) h
    refine le_min hcap ((le_div_iff₀ (by positivity)).mpr ?_)
    have ha := norm_dirichletBlock_mul_norm_le d (y : Torus)
    rw [hnorm] at ha
    linarith only [ha]

theorem cut_eq_interval (m : ℕ) (l u o p : ℝ) (hm : 0 < m) (hl : 0 ≤ l)
    (hu : 0 ≤ u) (_ho : 0 ≤ o) (hp : 0 ≤ p) :
    (indices l u).filter (fun j => o < ((m*j : ℕ):ℝ) ∧ ((m*j : ℕ):ℝ) ≤ p) =
      Ioc ⌊max l (o / (m:ℝ))⌋₊ ⌊min u (p / (m:ℝ))⌋₊ := by
  have hm0 : 0 < (m : ℝ) := by positivity
  have hmx : 0 ≤ max l (o / (m:ℝ)) := le_max_of_le_left hl
  have hmi : 0 ≤ min u (p / (m:ℝ)) := le_min hu (by positivity)
  ext j
  simp only [indices, mem_filter, mem_Icc, mem_Ioc, Nat.floor_lt hmx, Nat.le_floor_iff hu,
    Nat.le_floor_iff hmi, max_lt_iff, le_min_iff, div_lt_iff₀ hm0, le_div_iff₀ hm0,
    Nat.cast_mul, mul_comm (m : ℝ) (j : ℝ)]
  constructor
  · exact fun ⟨⟨⟨_, g⟩, h⟩, a, b⟩ => ⟨⟨h,a⟩,g,b⟩
  · rintro ⟨⟨h,a⟩,g,b⟩
    have hj : 0 < (j:ℝ) := hl.trans_lt h
    exact ⟨⟨⟨Nat.cast_pos.mp hj,g⟩,h⟩,a,b⟩

theorem smooth_slice (x l u o p : ℝ) (m D : ℕ) (flag : Bool)
    (hm : 0 < m) (hl : 0 ≤ l) (hu : 0 ≤ u) (ho : 0 ≤ o) (hp : 0 ≤ p)
    (hcap : ⌊u⌋₊ ≤ D) (z : ℂ) :
    ‖∑ j ∈ indices l u,
      if o < ((m*j : ℕ):ℝ) ∧ ((m*j : ℕ):ℝ) ≤ p then
        z * (if flag then (Real.log j : ℂ) else (1 : ℂ)) * fourier (m*j : ℤ) (x : Torus)
      else 0‖ ≤
      ‖z‖ * (2 * (1 + Real.log D) * geomMajorant D ((m:ℝ)*x)) := by
  rw [← sum_filter, cut_eq_interval m l u o p hm hl hu ho hp]
  have hD : ⌊min u (p / (m:ℝ))⌋₊ ≤ D := (Nat.floor_mono (min_le_left _ _)).trans hcap
  simp_rw [mul_assoc z, ← mul_sum]
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (weighted_interval _ _ _ _ flag
    (geomMajorant_nonneg D ((m:ℝ)*x)) hD ?_) (norm_nonneg _)
  exact fun j hj => geom_sum_interval m _ j D x (hj.trans hD)

end
end WangWide

end SourceSmoothSlice

/- WideSpacing -/
section SourceWideSpacing

namespace WangWide
open Finset
noncomputable section

def height (X : ℝ) (q : ℕ) (β : ℝ) : ℝ :=
  (q : ℝ) * (1 + X * |β|)

theorem height_pos {X : ℝ} {q : ℕ} (hx : 0 ≤ X) (hq : 0 < q) (β : ℝ) :
    0 < height X q β := by
  unfold height
  positivity

set_option maxHeartbeats 1000000 in
private theorem choose_scale {X β : ℝ} {q : ℕ}
    (hx : 64 ≤ X) (hq : 0 < q) (hqx : (q : ℝ) ≤ Real.sqrt X)
    (hβ : |β| ≤ 2 / ((q : ℝ) * Real.sqrt X)) (hh : 8 ≤ height X q β) :
    ∃ s : ℝ, 4 ≤ s ∧ (q : ℝ) ≤ 2*s ∧ s ≤ Real.sqrt X + 2*X / height X q β ∧
      height X q β ≤ 8*s ∧ s * q * |β| ≤ 1 ∧ (s ≤ q ∨ 1 ≤ s * q * |β|) := by
  have hx0 : 0 < X := by linarith
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp := height_pos hx0.le hq β
  have hn := Real.sqrt_nonneg X
  have hs := Real.sq_sqrt hx0.le
  have hroot : 8 ≤ Real.sqrt X := by nlinarith
  by_cases hz : X * |β| ≤ 1
  · have hb : height X q β ≤ 2 * q := by
      unfold height
      nlinarith [mul_le_mul_of_nonneg_left hz hq0.le]
    refine ⟨q, by linarith, by linarith, hqx.trans (le_add_of_nonneg_right (by positivity)),
      by linarith, ?_, Or.inl le_rfl⟩
    have hqq : (q : ℝ) * q ≤ X := by nlinarith [sq_le_sq₀ hq0.le hn |>.mpr hqx]
    exact (mul_le_mul_of_nonneg_right hqq (abs_nonneg β)).trans hz
  · have hl : 1 < X * |β| := lt_of_not_ge hz
    have hb : 0 < |β| := pos_of_mul_pos_right (by linarith : 0 < X * |β|) hx0.le
    let s := 1 / ((q : ℝ) * |β|)
    have hs0 : 0 < s := by unfold s; positivity
    have hsq : s * q * |β| = 1 := by unfold s; field_simp
    have hr : Real.sqrt X ≤ 2 * s := by
      have hn0 : 0 < Real.sqrt X := by positivity
      have hc := (le_div_iff₀ (mul_pos hq0 hn0)).mp hβ
      unfold s
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      nlinarith only [hc]
    have hbnd : s * height X q β ≤ 2*X := by
      have h1 : 1 + X * |β| ≤ 2 * (X * |β|) := by linarith
      calc
        s * height X q β = s * (q : ℝ) * (1 + X * |β|) := by unfold height; ring
        _ ≤ s * (q : ℝ) * (2 * (X * |β|)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * X * (s * (q : ℝ) * |β|) := by ring
        _ = 2 * X := by rw [hsq, mul_one]
    have hx4 : X ≤ 4 * s^2 := by nlinarith
    refine ⟨s, by linarith, hqx.trans hr,
      ((le_div_iff₀ hp).mpr hbnd).trans (le_add_of_nonneg_left hn),
      ?_, hsq.le, Or.inr hsq.ge⟩
    apply le_of_mul_le_mul_left _ hs0
    nlinarith only [hbnd, hx4]

set_option maxHeartbeats 1000000 in
private theorem spacing {q m : ℕ} (k : ℤ) {β s : ℝ}
    (hq : 0 < q) (hc : k.natAbs.Coprime q) (hs : 4 ≤ s)
    (hq2 : (q : ℝ) ≤ 2*s) (hβ : s * q * |β| ≤ 1)
    (halt : s ≤ q ∨ 1 ≤ s * q * |β|)
    (hm : 1 ≤ m) (hms : (m : ℝ) ≤ s/2) (b : ℤ) :
    1 / (4*s) ≤ |(m : ℝ) * ((k : ℝ)/q + β) - b| := by
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs0 : 0 < s := by linarith
  let j : ℤ := m*k - b*q
  have he : (m : ℝ) * ((k : ℝ)/q + β) - b = (j : ℝ)/q + m*β := by
    unfold j
    push_cast
    field_simp
    ring
  rw [he]
  by_cases hj : j = 0
  · have hdiv : (q : ℤ) ∣ (m : ℤ)*k := ⟨b, by
      have h' := sub_eq_zero.mp hj
      simpa [mul_comm] using h'⟩
    have hd : q ∣ m * k.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdiv
    have hqm : q ≤ m := Nat.le_of_dvd hm (hc.symm.dvd_of_dvd_mul_right hd)
    have hqm' : (q : ℝ) ≤ m := by exact_mod_cast hqm
    have hlow : 1 ≤ s * q * |β| := halt.resolve_left (by linarith)
    rw [hj, Int.cast_zero, zero_div, zero_add, abs_mul, Nat.abs_cast, div_le_iff₀ (by positivity)]
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqm' hs0.le) (abs_nonneg β)
    nlinarith only [hlow, hx]
  · have hj1 : 1 / (q : ℝ) ≤ |(j : ℝ) / q| := by
      rw [abs_div, abs_of_pos hq0]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hj) hq0.le
    have herr : |(m : ℝ) * β| ≤ 1/(2 * (q : ℝ)) := by
      rw [abs_mul, Nat.abs_cast, le_div_iff₀ (by positivity)]
      have aux := mul_le_mul_of_nonneg_right hms (mul_nonneg hq0.le (abs_nonneg β))
      nlinarith only [hβ, aux]
    have htri := abs_sub_abs_le_abs_add ((j : ℝ) / q) ((m : ℝ) * β)
    have hr : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by ring
    refine (one_div_le_one_div_of_le (by positivity : 0 < 2 * (q : ℝ))
      (by linarith : 2 * (q : ℝ) ≤ 4*s)).trans ?_
    linarith only [hj1,herr,htri,hr]

theorem separating_scale {X β : ℝ} {q : ℕ} {k : ℤ}
    (hx : 64 ≤ X) (hq : 0 < q) (hqx : (q : ℝ) ≤ Real.sqrt X)
    (hc : k.natAbs.Coprime q)
    (hβ : |β| ≤ 2 / ((q : ℝ) * Real.sqrt X)) (hh : 8 ≤ height X q β) :
    ∃ t : ℕ, 6 ≤ t ∧ (t : ℝ) ≤ 3 * Real.sqrt X + 6*X / height X q β ∧
      height X q β ≤ 4*(t : ℝ) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ t/6 → ∀ b : ℤ,
        1 / (2 * (t : ℝ)) ≤ |(m : ℝ)*((k : ℝ)/q + β) - b| := by
  obtain ⟨s,hs,hq2,hup,hlo,hb,ha⟩ := choose_scale hx hq hqx hβ hh
  let t := 2 * ⌈s⌉₊
  have ht1 : 2*s ≤ (t : ℝ) := by
    unfold t
    push_cast
    linarith [Nat.le_ceil s]
  have ht2 : (t : ℝ) ≤ 3*s := by
    unfold t
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s)]
  have ht : 6 ≤ t := by exact_mod_cast (show (6:ℝ) ≤ t by linarith)
  refine ⟨t,ht,?_,by linarith,?_⟩
  · convert ht2.trans (mul_le_mul_of_nonneg_left hup (by norm_num : (0 : ℝ) ≤ 3)) using 1
    ring
  · intro m hm hmt b
    have ht3 : (m : ℝ) * 6 ≤ t := by exact_mod_cast (show m * 6 ≤ t by omega)
    refine (one_div_le_one_div_of_le (by linarith : 0 < 4*s)
      (by linarith : 4*s ≤ 2*(t : ℝ))).trans ?_
    exact spacing k hq hc hs hq2 hb ha hm (by linarith) b

end
end WangWide

end SourceWideSpacing

/- GeoScale -/
section SourceGeoScale

namespace WangWide
open Finset
noncomputable section

def ell (X : ℝ) := 1 + Real.log (9 * X)

theorem one_le_ell {X : ℝ} (hx : 1 ≤ X) : 1 ≤ ell X := by
  unfold ell
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

set_option maxHeartbeats 1200000 in
theorem geometric_sum_bound {X β : ℝ} {q : ℕ} {k : ℤ} (M D : ℕ)
    (hx : 64 ≤ X) (hq : 0 < q) (hqx : (q : ℝ) ≤ Real.sqrt X)
    (hc : k.natAbs.Coprime q)
    (hβ : |β| ≤ 2 / ((q : ℝ) * Real.sqrt X)) (hh : 8 ≤ height X q β) :
    (∑ m ∈ Icc 1 M, geomMajorant D ((m : ℝ) * (k / (q : ℝ) + β))) ≤
      288 * ell X * (M + Real.sqrt X + ((M : ℝ)*D + X) / height X q β) := by
  have hx0 : 0 < X := by linarith
  have hp := height_pos hx0.le hq β
  have he := one_le_ell (by linarith : 1 ≤ X)
  have he0 : 0 < ell X := by linarith
  obtain ⟨t,ht,hup,hlo,hsep⟩ := separating_scale hx hq hqx hc hβ hh
  refine (sum_blocks D M _ ht hsep).trans ?_
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have hxs : Real.sqrt X ≤ X := by
    nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg X]
  have h9 : (t : ℝ) ≤ 9 * X := by
    have hdx : 6*X / height X q β ≤ 6 * X :=
      div_le_self (by positivity) (by linarith)
    linarith
  have hlog : 1 + Real.log (t : ℝ) ≤ ell X :=
    wangPackAddLeAddRight (Real.log_le_log ht' h9) _
  have hmain : (M : ℝ)*D / t ≤ 4 * ((M : ℝ)*D / height X q β) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht' hp]
    nlinarith only [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (M : ℝ)*D)]
  have hterm : (t : ℝ) * (1 + Real.log t) ≤
      (3 * Real.sqrt X + 6*X / height X q β) * ell X :=
    mul_le_mul hup hlog (by linarith [Real.log_natCast_nonneg t]) (by positivity)
  have hterm' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) M)
  have hterm'' := hmain.trans (le_mul_of_one_le_right (by positivity) he)
  rw [add_div]
  rw [show 6 * X / height X q β = 6 * (X / height X q β) by ring] at hterm
  nlinarith only [hterm, hterm', hterm'', show 0 ≤ (M:ℝ)*ell X by positivity,
    show 0 ≤ Real.sqrt X * ell X by positivity,
    show 0 ≤ (M : ℝ)*D / height X q β * ell X by positivity]
end
end WangWide

end SourceGeoScale

/- GroupDivisors -/
section SourceGroupDivisors

namespace WangWide
open Finset WangBoxBudget GoldbachT12

theorem count_pairs {s t : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) :
    ((s ×ˢ t).filter (fun p => p.1*p.2 = m)).card ≤ m.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩, Nat.ne_of_gt hm⟩
  · rintro ⟨u,v⟩ huv ⟨a,b⟩ hab he
    change u = a at he
    subst a
    have h1 : u * v = m := (mem_filter.mp huv).2
    have h2 : u * b = m := (mem_filter.mp hab).2
    have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at h1; omega)
    rw [Nat.eq_of_mul_eq_mul_left hu (h1.trans h2.symm)]

theorem group_pairs {s t : Finset ℕ} {M : ℕ} (G : ℕ → ℝ) {T : ℝ}
    (hn : ∀ m : ℕ, 0 ≤ G m)
    (hM : ∀ u ∈ s, ∀ v ∈ t, u*v ∈ Icc 1 M)
    (hdiv : ∀ m ∈ Icc 1 M, (m.divisors.card : ℝ) ≤ T) :
    (∑ u ∈ s, ∑ v ∈ t, G (u*v)) ≤ T * ∑ m ∈ Icc 1 M, G m := by
  have hh : ∀ p ∈ s ×ˢ t, p.1*p.2 ∈ Icc 1 M := fun p hp =>
    hM _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
  rw [← sum_product (f := fun p => G (p.1*p.2)),
    ← sum_fiberwise_of_maps_to (g := fun p => p.1*p.2) hh, mul_sum]
  refine sum_le_sum fun m hm => ?_
  calc
    _ = ∑ _p ∈ (s ×ˢ t).filter (fun p => p.1*p.2 = m), G m :=
      sum_congr rfl fun p hp => congrArg G (mem_filter.mp hp).2
    _ ≤ T * G m := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hn m)
      exact (Nat.cast_le.mpr (count_pairs (mem_Icc.mp hm).1)).trans (hdiv _ hm)

theorem indices_mem {j : ℕ} {L U : ℝ} (hU : 0 ≤ U) (hj : j ∈ indices L U) :
    1 ≤ j ∧ (j : ℝ) ≤ U :=
  ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,
    (Nat.le_floor_iff hU).mp (mem_Icc.mp (mem_filter.mp hj).1).2⟩

theorem indices_masters {Y D₁ L U L₁ U₁ : ℝ} (hY : 1 ≤ Y) (_hD : 1 ≤ D₁)
    (hu : 0 ≤ U) (hu₁ : 0 ≤ U₁) (hu' : U ≤ 2*Y) (hu₁' : U₁ ≤ 2*D₁) :
    ∀ n ∈ indices L U, ∀ j ∈ indices L₁ U₁, n*j ∈ Icc 1 ⌊4*Y*D₁⌋₊ := by
  intro n hn j hj
  obtain ⟨hn1,hn2⟩ := indices_mem hu hn
  obtain ⟨hj1,hj2⟩ := indices_mem hu₁ hj
  refine mem_Icc.mpr ⟨by simpa using Nat.mul_le_mul hn1 hj1, Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  have := mul_le_mul (hn2.trans hu') (hj2.trans hu₁') (Nat.cast_nonneg _) (by linarith)
  linarith only [this]

theorem log_weight_le {u D : ℕ} (hu : 1 ≤ u) (huD : u ≤ D) (flag : Bool) :
    ‖(if flag then (Real.log u : ℂ) else (1:ℂ))‖ ≤ 1 + Real.log D := by
  split
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg u)]
    have h := Real.log_le_log (by positivity : 0 < (u:ℝ)) (Nat.cast_le.mpr huD)
    linarith only [h]
  · rw [norm_one]
    exact le_add_of_nonneg_right (Real.log_natCast_nonneg D)

set_option maxHeartbeats 800000 in
theorem box_envelope_raw (x : ℝ) {Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout : ℝ}
    {c : ℕ → ℂ} {W T : ℝ} (logs₁ logs₂ : Bool)
    (hY : 1 ≤ Y) (hD : 1 ≤ D₁) (hord : D₁ ≤ D₂)
    (hu : 0 ≤ U) (hu' : U ≤ 2*Y) (hu₁ : 0 ≤ U₁) (hu₁' : U₁ ≤ 2*D₁)
    (hl₂ : 0 ≤ L₂) (hu₂ : 0 ≤ U₂) (hu₂' : U₂ ≤ 2*D₂)
    (ho : 0 ≤ Lout) (hp : 0 ≤ Uout)
    (hW : 0 ≤ W) (hc : ∀ n, ‖c n‖ ≤ W)
    (hdiv : ∀ m ∈ Icc 1 ⌊4*Y*D₁⌋₊, (m.divisors.card : ℝ) ≤ T) :
    ‖box c L U L₁ U₁ L₂ U₂ Lout Uout logs₁ logs₂ (x : Torus)‖ ≤
      2 * W * (1 + Real.log (⌊2*D₂⌋₊ : ℕ))^2 *
        (T * ∑ m ∈ Icc 1 ⌊4*Y*D₁⌋₊, geomMajorant ⌊2*D₂⌋₊ ((m:ℝ)*x)) := by
  let D := ⌊2*D₂⌋₊
  let G (m : ℕ) := geomMajorant D ((m:ℝ)*x)
  have gn : ∀ m : ℕ, 0 ≤ G m := fun _ => geomMajorant_nonneg _ _
  have hpair := indices_masters (L := L) (L₁ := L₁) hY hD hu hu₁ hu' hu₁'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (group_pairs G gn hpair hdiv) (by positivity))
  unfold box
  simp only [mul_sum]
  apply norm_sum_le_of_le
  intro n hn
  apply norm_sum_le_of_le
  intro u hui
  have huD : u ≤ D := (mem_Icc.mp (mem_filter.mp hui).1).2.trans (Nat.floor_mono (by linarith))
  have hmul : 0 < n*u := (mem_Icc.mp (hpair n hn u hui)).1
  have hslice := smooth_slice x L₂ U₂ Lout Uout (n*u) D logs₂ hmul hl₂ hu₂ ho hp
    (Nat.floor_mono hu₂') (c n * (if logs₁ then (Real.log u : ℂ) else (1:ℂ)))
  rw [norm_mul] at hslice
  simp only [Nat.cast_mul] at hslice ⊢
  refine hslice.trans ?_
  have hlog := log_weight_le (indices_mem hu₁ hui).1 huD logs₁
  have hnn : 0 ≤ 1 + Real.log D := add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  change ‖c n‖ * _ * (2 * (1 + Real.log D) * geomMajorant D (((n:ℝ)*u)*x)) ≤
    2 * W * (1 + Real.log D)^2 * G (n*u)
  have hgn : 0 ≤ geomMajorant D (((n:ℝ)*u)*x) := geomMajorant_nonneg _ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (hc n) hlog (norm_nonneg _) hW)
    (mul_nonneg (mul_nonneg (by norm_num) hnn) hgn)).trans_eq ?_
  simp only [G, Nat.cast_mul]
  ring

end WangWide

end SourceGroupDivisors

/- LongPointwise -/
section SourceLongPointwise

namespace WangWide
open Finset WangBoxBudget GoldbachT12

theorem floor_log_le {D X : ℝ} (hD : 1 ≤ D) (_hX : 1 ≤ X) (hDX : D ≤ X*X) :
    1 + Real.log (⌊2*D⌋₊ : ℕ) ≤ 2 * ell X := by
  have hcap : 1 ≤ ⌊2*D⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hu : (⌊2*D⌋₊ : ℝ) ≤ (9*X)^2 :=
    (Nat.floor_le (show 0 ≤ 2*D by linarith)).trans (by nlinarith)
  have hl := Real.log_le_log (by positivity : (0:ℝ) < ↑⌊2*D⌋₊) hu
  rw [Real.log_pow] at hl
  push_cast at hl
  unfold ell
  linarith

set_option maxHeartbeats 700000 in
theorem long_lengths {Y D₁ D₂ K X z B : ℝ} (hY : 1 ≤ Y)
    (hD : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hK : 1 ≤ K) (hX : 1 ≤ X)
    (hprod : Y*D₁*D₂ ≤ K*X) (hz : 1/2 ≤ z) (hlong : X^(1-z) ≤ D₂) (hB : 0 < B) :
    (⌊4*Y*D₁⌋₊ : ℝ) + Real.sqrt X + ((⌊4*Y*D₁⌋₊ : ℝ)*⌊2*D₂⌋₊ + X)/B
      ≤ 9*K * (X^z + X/B) := by
  have hX0 : 0 < X := by linarith
  have hK0 : 0 < K := by linarith
  have hY0 : 0 < Y := by linarith
  have hD0 : 0 < D₁ := by linarith
  have hD20 : 0 < D₂ := by linarith
  have hv : 4*Y*D₁ ≤ 4*K*X^z := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hX0 (1-z))
    have he : X^z * X^(1-z) = X := by
      rw [← Real.rpow_add hX0, show z + (1-z) = 1 by ring, Real.rpow_one]
    rw [mul_assoc (4*K), he]
    have hh := mul_le_mul_of_nonneg_left hlong (by positivity : 0 ≤ 4*Y*D₁)
    linarith only [hh, hprod]
  have hm := Nat.floor_le (by positivity : 0 ≤ 4*Y*D₁)
  have hs : Real.sqrt X ≤ K*X^z := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hX hz).trans
      (le_mul_of_one_le_left (by positivity) hK)
  have hd := Nat.floor_le (by positivity : 0 ≤ 2*D₂)
  have hmd := mul_le_mul hm hd (by positivity) (by positivity)
  have hfrac : ((⌊4*Y*D₁⌋₊ : ℝ)*⌊2*D₂⌋₊ + X)/B ≤ 9*K*(X/B) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hB.le
    linarith only [hprod,hmd,le_mul_of_one_le_left hX0.le hK]
  linarith only [hm,hv,hs,hfrac, show 0 ≤ K*X^z by positivity]

theorem nat_sqrt_real {q X : ℕ} (hq : q ≤ Nat.sqrt X) : (q:ℝ) ≤ Real.sqrt X := by
  have hq' : q * q ≤ X := (Nat.mul_le_mul hq hq).trans (Nat.sqrt_le _)
  have hq'' : (q:ℝ)*q ≤ X := by exact_mod_cast hq'
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg X),Real.sqrt_nonneg (X:ℝ)]

set_option maxHeartbeats 1400000 in
theorem pointwise_long {X : ℕ} (ch : WideFareyChart X)
    (α : Torus) (hh : 8 ≤ ch.toFareyChart.height α)
    {K z Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout : ℝ}
    {c : ℕ → ℂ} {W T : ℝ} (logs₁ logs₂ : Bool)
    (hX : 64 ≤ (X:ℝ)) (hK : 1 ≤ K) (hKX : K ≤ X)
    (hz : 1/2 ≤ z) (hlong : (X:ℝ)^(1-z) ≤ D₂)
    (hY : 1 ≤ Y) (hD : 1 ≤ D₁) (hord : D₁ ≤ D₂)
    (hprod : Y*D₁*D₂ ≤ K*(X:ℝ))
    (hu : 0 ≤ U) (hu' : U ≤ 2*Y) (hu₁ : 0 ≤ U₁) (hu₁' : U₁ ≤ 2*D₁)
    (hl₂ : 0 ≤ L₂) (hu₂ : 0 ≤ U₂) (hu₂' : U₂ ≤ 2*D₂)
    (ho : 0 ≤ Lout) (hp : 0 ≤ Uout)
    (hW : 0 ≤ W) (hT : 0 ≤ T) (hc : ∀ n, ‖c n‖ ≤ W)
    (hdiv : ∀ m ∈ Icc 1 ⌊4*Y*D₁⌋₊, (m.divisors.card : ℝ) ≤ T) :
    ‖box c L U L₁ U₁ L₂ U₂ Lout Uout logs₁ logs₂ α‖ ≤
      (20736*K*W*T*(ell X)^3) * ((X:ℝ)^z + (X:ℝ) / ch.toFareyChart.height α) := by
  have hx1 : 1 ≤ (X:ℝ) := by linarith
  have hk0 : 0 < K := by linarith
  have hD₂ : 1 ≤ D₂ := hD.trans hord
  have hDX : D₂ ≤ (X:ℝ)*X :=
    (le_mul_of_one_le_left (by linarith : 0 ≤ D₂) (one_le_mul_of_one_le_of_one_le hY hD)).trans
      (hprod.trans (mul_le_mul_of_nonneg_right hKX (Nat.cast_nonneg X)))
  have he := one_le_ell hx1
  have he0 : 0 < ell X := by linarith
  have hb : 0 < ch.toFareyChart.height α := by linarith
  let x := (ch.numerator α : ℝ)/ch.denominator α + ch.offset α
  have hr := box_envelope_raw (L := L) (L₁ := L₁) x logs₁ logs₂ hY hD hord hu hu' hu₁ hu₁'
    hl₂ hu₂ hu₂' ho hp hW hc hdiv
  rw [show (x : Torus) = α from ch.represents α] at hr
  have hgeom := geometric_sum_bound ⌊4*Y*D₁⌋₊ ⌊2*D₂⌋₊ hX (ch.denominator_pos α)
    (nat_sqrt_real (ch.denominator_le α)) (ch.reduced α) (ch.offset_le α) hh
  have hg := hgeom.trans (mul_le_mul_of_nonneg_left
    (long_lengths hY hD hD₂ hK hx1 hprod hz hlong hb) (by positivity))
  have hlog := pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg ⌊2*D₂⌋₊])
    (floor_log_le hD₂ hx1 hDX) 2
  refine hr.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*W))
    (mul_le_mul_of_nonneg_left hg hT) ?_ (by positivity)).trans_eq ?_)
  · exact mul_nonneg hT (sum_nonneg fun _ _ => geomMajorant_nonneg _ _)
  · unfold height FareyChart.height
    ring

end WangWide

end SourceLongPointwise

/- LongLoss -/
section SourceLongLoss

namespace WangWide
open Filter Finset WangBoxBudget

theorem eventually_pow_ge {e : ℝ} (he : 0 < e) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, B ≤ (X:ℝ)^e :=
  tendsto_atTop.mp ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop) B

theorem eventually_divisors {t : ℝ} (ht : 0 < t) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ 4*X*(X:ℝ) →
      (m.divisors.card:ℝ) ≤ (X:ℝ)^t := by
  let e := t/4
  have he : 0 < e := by unfold e; linarith
  obtain ⟨B,hB,hd⟩ := divisor_bound he
  have hB0 : 0 < B := by linarith
  filter_upwards [eventually_pow_ge (show 0 < t/2 by linarith) (B*4^e),
    eventually_ge_atTop (1:ℕ)] with X hx hx1
  have hxp : 0 < (X:ℝ) := by positivity
  intro m hm hmx
  calc
    _ ≤ _ := hd m hm.ne'
    _ ≤ B * (4*X*(X:ℝ))^e :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmx he.le) hB0.le
    _ = B * 4^e * (X:ℝ)^(t/2) := by
      rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
        show t/2 = e + e by unfold e; ring, Real.rpow_add hxp]
      ring
    _ ≤ (X:ℝ)^(t/2) * (X:ℝ)^(t/2) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by rw [← Real.rpow_add hxp, show t/2+t/2=t by ring]

theorem log_le_ell {X : ℕ} (hx : 1 ≤ X) :
    (Nat.log 2 (3*X)+1 : ℝ) * Real.log 2 ≤ ell X := by
  have hk : 2^Nat.log 2 (3*X) ≤ 3*X :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : 3*X ≠ 0)).mp le_rfl
  have hkr : (2:ℝ)^Nat.log 2 (3*X) ≤ 3*X := by exact_mod_cast hk
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 (3*X))
    (hkr.trans (show 3*(X:ℝ) ≤ 9*X by linarith [Nat.cast_nonneg (α:=ℝ) X]))
  rw [Real.log_pow] at hl
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold ell
  linarith

theorem eventually_logs {t : ℝ} (ht : 0 < t) :
    ∀ᶠ X : ℕ in atTop, ell X ≤ (X:ℝ)^t ∧ (Nat.log 2 (3*X)+1:ℝ) ≤ (X:ℝ)^t := by
  let e := t/2
  have he : 0 < e := half_pos ht
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let B : ℝ := 1+9^e/e
  filter_upwards [eventually_pow_ge he B, eventually_pow_ge he (B/Real.log 2),
    eventually_ge_atTop (1:ℕ)] with X hx hx' hx1
  have hx1' : 1 ≤ (X:ℝ) := by exact_mod_cast hx1
  have hxp : 0 < (X:ℝ) := by positivity
  have hel : ell X ≤ B*(X:ℝ)^e := by
    have hl := Real.log_le_rpow_div (show 0 ≤ 9*(X:ℝ) by positivity) he
    rw [Real.mul_rpow (by positivity) (by positivity)] at hl
    have hone := Real.one_le_rpow hx1' he.le
    unfold ell B
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add hone hl
  have hpow : (X:ℝ)^t = (X:ℝ)^e * (X:ℝ)^e := by
    rw [← Real.rpow_add hxp, show e+e=t by unfold e; ring]
  rw [hpow]
  refine ⟨hel.trans (mul_le_mul_of_nonneg_right hx (by positivity)), ?_⟩
  apply le_of_mul_le_mul_right _ h2
  refine (log_le_ell hx1).trans (hel.trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hx') (by positivity)

end WangWide

end SourceLongLoss
