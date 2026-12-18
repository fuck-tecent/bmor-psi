import Conjectures.Erdos.P82.Part011

section SourceSeriesScales
namespace Bounty.Regular82.Series
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_scales {B c e : ℝ} (hB : 1 < B) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ K : ℝ in atTop, ∀ m : ℕ, (log K)^(B+2) ≤ m → (m:ℝ) ≤ 3*(log K)^(B+2) →
      let δ := (log K)^(-B)
      let α := (10:ℝ)^6 / δ^2
      let M := K/m
      let J := (log K)^(4*B+5)
      let R := (log K)^(10*B+20)
      let W := (log K)^(2*B+2)
      Bounds K M α δ W m R J c e := by
  filter_upwards [eventually_room hB hc he] with K hK
  intro m hm hm'
  obtain ⟨H, hc', he', hJ, hR⟩ := hK m hm hm'
  exact ⟨H, fun {_} hd => H.collision hc' hd, fun {_} hd => H.tests he' hJ hd,
    fun {_} hd => H.degree hR hd⟩
end
end Bounty.Regular82.Series
end SourceSeriesScales
section SourceTiltQE
namespace Bounty.Regular82.Tilt
open Real Parity Series Filter
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]
  {G : SimpleGraph V} {base : I → V → ℝ} {p : V → ℝ}
  {K M α δ W R J c e : ℝ} {T : ∀ h, Test I V h} {F : Event I V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem qe (b : Bounds K M α δ W (Fintype.card I) R J c e) (hα : α = 10^6 / δ^2)
    (hb : Law base) (ha : ∀ i x, base i x ≤ exp (-(c*K)))
    (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x ≤ 1)
    (hop : ∀ i j, i ≠ j → Op G (base i) (base j) (exp (-R)))
    (hext : ∀ j, Op G p (base j) (exp (-R)))
    (ht : ∀ h ∈ Finset.Icc 1 ⌊K/J⌋₊, small (window K M δ) base (T h) (exp (-(e*K))))
    (hF : ∀ ν, Feasible base ν (2 / (δ / 10000)) →
      ∀ n, distance M n ≤ δ * K → prob ν n (F n) ≤ exp (-4*K)) :
    Sampled base G p K M δ J T F :=
  sample b hα hb ha hn hp hop hext ht hF
    ((by norm_num : (1:ℝ)/3 ≤ 3/8).trans (Z_lower base G hb.nonneg hb.total b.toRoom))
    (fun h => room_marked G _ h b.toRoom)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_qe {B : ℝ} (hB : 1 < B) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ K : ℝ in atTop, ∀ (I V : Type) [Fintype I] [Fintype V]
      (G : SimpleGraph V) (base : I → V → ℝ) (p : V → ℝ)
      (T : ∀ h, Test I V h) (F : Event I V),
      let m := Fintype.card I
      let M := K / m
      let δ := (log K)^(-B)
      let J := (log K)^(4*B+5)
      let R := (log K)^(10*B+20)
      (log K)^(B+2) ≤ m → (m : ℝ) ≤ 3*(log K)^(B+2) →
      Law base → (∀ i x, base i x ≤ exp (-(c*K))) →
      (∀ x, 0 ≤ p x) → (∑ x, p x) ≤ 1 →
      (∀ i j, i ≠ j → Op G (base i) (base j) (exp (-R))) →
      (∀ j, Op G p (base j) (exp (-R))) →
      (∀ h ∈ Finset.Icc 1 ⌊K/J⌋₊, small (window K M δ) base (T h) (exp (-(e*K)))) →
      (∀ ν, Feasible base ν (2 / (δ / 10000)) →
        ∀ n, distance M n ≤ δ * K → prob ν n (F n) ≤ exp (-4*K)) →
      Sampled base G p K M δ J T F := by
  filter_upwards [eventually_scales hB hc he] with K hs
  intro I V _ _ G base p T F m M δ J R h₁ h₂ hb ha hn hp hop hext ht hF
  exact qe (hs m h₁ h₂) rfl hb ha hn hp hop hext ht hF
end
end Bounty.Regular82.Tilt
end SourceTiltQE
section SourceTiltChoice
namespace Bounty.Regular82.Tilt
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_count {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : x ≤ k) :
    ∃ N : ℕ, N ≤ k ∧ x ≤ Fintype.card (Bool × Fin N) ∧
      (Fintype.card (Bool × Fin N) : ℝ) ≤ 3 * x := by
  refine ⟨⌈x / 2⌉₊, Nat.ceil_le.mpr (by linarith), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul]
    norm_num
    linarith [Nat.le_ceil (x / 2)]
  · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul]
    norm_num
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x/2 by linarith)]
variable {A : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_power (hA : 1 ≤ A) (a b : ℕ) (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ (log (A * L))^(a:ℝ) ∧
      (log (A * L))^(a:ℝ) ≤ (log L)^(b:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop
    (max (log A) ((2:ℝ)^a)))] with L hL hlarge
  have hA' := zero_lt_one.trans_le hA
  have h1 : 1 ≤ log L := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := a)).trans
    ((le_max_right _ _).trans hlarge)
  have h2 : 1 ≤ log (A * L) := h1.trans (log_le_log hL (le_mul_of_one_le_left hL.le hA))
  have h3 : log (A * L) ≤ 2 * log L := by
    rw [log_mul hA'.ne' hL.ne']
    linarith [(le_max_left _ _).trans hlarge]
  rw [Real.rpow_natCast, Real.rpow_natCast]
  refine ⟨one_le_pow₀ h2, ?_⟩
  calc
    _ ≤ (2 * log L)^a := pow_le_pow_left₀ (zero_le_one.trans h2) h3 _
    _ = 2^a * log L ^ a := mul_pow _ _ _
    _ ≤ log L * log L ^ a := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlarge)
      (pow_nonneg (zero_le_one.trans h1) a)
    _ = log L ^ (a+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_class_count (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∃ N : ℕ, N ≤ ⌈(log L)^(83:ℝ)⌉₊ ∧
      (log (A*L))^((80:ℝ)+2) ≤ Fintype.card (Bool × Fin N) ∧
      (Fintype.card (Bool × Fin N):ℝ) ≤ 3 * (log (A*L))^((80:ℝ)+2) := by
  filter_upwards [eventually_power hA 82 83 (by decide)] with L hL
  have ht : 1 ≤ (log (A*L))^((80:ℝ)+2) ∧
      (log (A*L))^((80:ℝ)+2) ≤ (log L)^(83:ℝ) := by norm_num at hL ⊢; exact hL
  exact choose_count ht.1 (ht.2.trans (Nat.le_ceil _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_op (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop, exp (-((log L)^(840:ℝ))) ≤
      exp (-((log (A*L))^(10*(80:ℝ)+20))) := by
  filter_upwards [eventually_power hA 820 840 (by decide)] with L hL
  rw [exp_le_exp, neg_le_neg_iff]
  norm_num at hL ⊢
  exact hL.2
end
end Bounty.Regular82.Tilt
end SourceTiltChoice
section SourceTiltApplication
namespace Bounty.Regular82.Tilt
open Real Filter Parity MarkedQC Series
open scoped Classical
noncomputable section
section Selection
variable {V : Type} [Fintype V] {N : ℕ} {G : SimpleGraph V} {M δ J e A L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_of_sample {Q : Bool × Fin N → Set V} {a : Trial (Bool × Fin N) V}
    (hA : 1 ≤ A) (hL : 0 < L) (hl : 0 < log L) (hbound : A ≤ log L ^ 72)
    (hN : 0 < (Fintype.card (Bool × Fin N) : ℝ))
    (hM : M = A*L / Fintype.card (Bool × Fin N)) (hd : δ = (log (A*L))^(-(80 : ℝ)))
    (hb : Law (fun i => Condition.unif (Q i)))
    (hs : Trials (fun i => Condition.unif (Q i)) a (A * L) M δ J e)
    (s : Sampled (fun i => Condition.unif (Q i)) G (fun _ => 0) (A*L) M δ J
      (localTest a) (globalTest a)) :
    Selected G Q a A L := by
  obtain ⟨μ,n,X,_,hn,hx,hok,hinj,hdeg,_,hlocal,hglobal⟩ := s.witness hb
  have hg := good_of_pass (a := a) (hs n hn) hlocal hglobal
  have he : 0 < log (A*L) := hl.trans_le
    (log_le_log hL (le_mul_of_one_le_left hL.le hA))
  have hm : M * Fintype.card (Bool × Fin N) = A * L := by
    rw [hM, div_mul_cancel₀ _ hN.ne']
  rw [hd] at hn
  obtain ⟨ht,hc⟩ := ordinary_counts hA hL hl hbound hm hn
  rw [tol_exact he, hM] at hn
  refine ⟨n,X,hn,ht,?_,?_,hinj,hok,?_,hg⟩
  · rw [Int.natCast_mul, ← mul_assoc]
    exact hc
  · intro j
    have hp := hx j
    by_contra h
    simp [Condition.unif, Trace.uniform, h] at hp
  · rw [hd, tol_exact he] at hdeg
    exact hdeg
end Selection
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def MaySelect (A L c e : ℝ) (N : ℕ) : Prop :=
  let K := A * L
  let M := K / Fintype.card (Bool × Fin N)
  let δ := (log K)^(-(80 : ℝ))
  let J := (log K)^(4*(80:ℝ)+5)
  let R := (log K)^(10*(80:ℝ)+20)
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (Q : Bool × Fin N → Set V)
    (a : Trial (Bool × Fin N) V),
    (∀ i, exp (c*K) ≤ ((Q i).ncard : ℝ)) →
    (∀ i j, i ≠ j → Pool.NormLE (Q i) (Q j) (Pool.actualSign G) (exp (-R))) →
    Trials (fun i => Condition.unif (Q i)) a K M δ J e →
    Selected G Q a A L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_select {A c e : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop, ∃ N : ℕ, N ≤ ⌈(log L)^(83:ℝ)⌉₊ ∧
      (log (A*L))^((80:ℝ)+2) ≤ Fintype.card (Bool × Fin N) ∧
      (Fintype.card (Bool × Fin N):ℝ) ≤ 3 * (log (A*L))^((80:ℝ)+2) ∧
      MaySelect A L c e N := by
  have ha := zero_lt_one.trans_le hA
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_scales (by norm_num : (1:ℝ) < 80) hc he),
    eventually_class_count hA, eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    Scale.log_power_large 72 (by decide) A] with L hb hchoice hL hl hbound
  obtain ⟨N,hN,hlo,hhi⟩ := hchoice
  refine ⟨N,hN,hlo,hhi,?_⟩
  have b := hb (Fintype.card (Bool × Fin N)) hlo hhi
  unfold MaySelect
  intro K M δ J R V _ G Q a hs hop ht
  obtain ⟨hbase,hatom,hcross,hext⟩ := Condition.tilt_inputs Q hs hop
  have hpositive := zero_lt_one.trans_le b.mpos
  have hsample := qe (p := fun _ => 0) (F := globalTest a) (T := localTest a) b rfl hbase hatom
    (fun _ => le_rfl) (by simp) hcross hext
    (fun h _ => ht.local_bound hbase b.toRoom.Kpos.le b.δpos.le h) ht.global_bound
  exact selected_of_sample hA hL hl hbound hpositive rfl rfl hbase ht hsample
end
end Bounty.Regular82.Tilt
end SourceTiltApplication
section SourceSupport82Window
namespace Bounty.Regular82.Support82
open Filter Real CBS
noncomputable section
variable {A ξ L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Window (A ξ L : ℝ) : Prop where
  large : 1 ≤ A * L
  many : 3 ≤ cutoff A L
  marks : cutoff A L + 1 ≤ ⌊A * L / (log (A * L)) ^ ((4:ℝ) * 80 + 5)⌋₊
  density : 2 / ((log (A * L)) ^ (-(80:ℝ)) / 10000) ≤ ξ * L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_window (hA : 1 ≤ A) (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, Window A ξ L := by
  have ha := zero_lt_one.trans_le hA
  have ht : Tendsto (fun L : ℝ => A * L) atTop atTop := tendsto_id.const_mul_atTop ha
  filter_upwards [ht.eventually (eventually_gt_atTop 1), cutoff_large hA 0 3,
    ht.eventually (log_power 80 (20000 * A / ξ))] with L hk hc he
  have hl := log_pos hk
  simp only [pow_zero, mul_one] at hc
  refine ⟨hk.le, by exact_mod_cast hc, ?_, ?_⟩
  · rw [show (4:ℝ) * 80 + 5 = ((325:ℕ):ℝ) by norm_num, rpow_natCast]
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one]
    have hh : (cutoff A L : ℝ) ≤ A * L / (10 * log (A * L)^325) :=
      Nat.floor_le (div_nonneg (zero_le_one.trans hk.le) (by positivity))
    rw [mul_comm (10:ℝ), ← div_div] at hh
    linarith only [hh, hc]
  · rw [rpow_neg hl.le, show (80:ℝ) = ((80:ℕ):ℝ) by norm_num, rpow_natCast]
    change 20000 * A / ξ * log (A * L) ^ 80 ≤ A * L at he
    rw [div_mul_eq_mul_div, div_le_iff₀ hξ] at he
    have hd : 20000 * log (A * L) ^ 80 ≤ ξ * L := by
      apply le_of_mul_le_mul_left _ ha
      linarith only [he]
    refine le_trans (le_of_eq ?_) hd
    rw [div_div_eq_mul_div, div_inv_eq_mul]
    ring
end
end Bounty.Regular82.Support82
end SourceSupport82Window
section SourceSupport82Tests
namespace Bounty.Regular82.Support82
open Filter Real CBS
noncomputable section
variable {A ξ L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_poly (t k : ℕ) (ht : (t : ℝ) ≤ L) (hk : (k : ℝ) ≤ L^2) (hL : 9 ≤ L) :
    ((1 + t + 2*t^2 + t^3 + 2*t*k + t*k^2 : ℕ) : ℝ) + 1 ≤ L^6 := by
  have h : 1 ≤ L := by linarith only [hL]
  have hl := zero_lt_one.trans_le h
  have h₁ : 1 ≤ L^5 := one_le_pow₀ h
  have h₂ : L ≤ L^5 := le_self_pow₀ h (by decide)
  have h₃ : L^2 ≤ L^5 := pow_le_pow_right₀ h (by decide)
  have h₄ : L^3 ≤ L^5 := pow_le_pow_right₀ h (by decide)
  push_cast
  calc
    _ ≤ 1 + L + 2*L^2 + L^3 + 2*L*(L^2) + L*(L^2)^2 + 1 := by gcongr
    _ ≤ 9 * L^5 := by linarith only [h₁,h₂,h₃,h₄]
    _ ≤ L * L^5 := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_tests (hA : 1 ≤ A) (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, ∀ t k : ℕ, (t : ℝ) ≤ L → (k : ℝ) ≤ 2 * A * L →
      ((1 + t + 2*t^2 + t^3 + 2*t*k + t*k^2 : ℕ) : ℝ) + 1 ≤ exp (ξ * L / 4) := by
  filter_upwards [log_count hA, log_power 1 (24 / ξ), eventually_ge_atTop (9:ℝ)]
    with L hk he hL
  intro t k ht hk'
  refine (test_poly t k ht (hk'.trans hk) hL).trans ?_
  rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hξ] at he
  have hl : 0 < L := by linarith only [hL]
  calc
    _ = exp ((6:ℕ) * log L) := by rw [exp_nat_mul, exp_log hl]
    _ ≤ _ := by rw [exp_le_exp]; push_cast; linarith only [he]
end
end Bounty.Regular82.Support82
end SourceSupport82Tests
section SourceSpectrumExposed
namespace Bounty.Regular82.Spectrum
open Finset Function
open scoped Classical
noncomputable section
variable {I J X Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signMean (μ : X → ℝ) (U : X → Y → ℝ) (y : I → Y) (S : Finset I) : ℝ :=
  ∑ x, μ x * ∏ i ∈ S, U x (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exceptions (μ : J → X → ℝ) (U : X → Y → ℝ) (τ : ℝ) (y : I → Y) :
    Finset (Finset I) :=
  family (univ : Finset (J × Finset I)) Prod.snd
    (fun d y => τ < |signMean (μ d.1) U y d.2|) y
omit [Fintype I] [DecidableEq I] [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signMean_bound (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (U : X → Y → ℝ) (hu : ∀ x y, |U x y| ≤ 1) (y : I → Y) (S : Finset I) :
    |signMean μ U y S| ≤ 1 := by
  unfold signMean
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => ?_).trans hm.le)
  rw [abs_mul, abs_of_nonneg (hμ x), Finset.abs_prod]
  exact mul_le_of_le_one_right (hμ x)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hu _ _))
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signMean_pivot (μ : X → ℝ) (ν : Y → ℝ) (U : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hν : ∀ y, 0 ≤ ν y) (hu : ∀ x y, |U x y| ≤ 1)
    {R : ℝ} (hr : 0 ≤ R) (hop : op μ ν U R)
    (i : I) (y : I → Y) (S : Finset I) (hi : i ∈ S) :
    energy ν (fun z => signMean μ U (update y i z) S) ≤ R := by
  let f : X → ℝ := fun x => ∏ l ∈ S.erase i, U x (y l)
  have hf : ∀ x, |f x| ≤ 1 := by
    intro x
    unfold f
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hu _ _)
  have he : (fun z => signMean μ U (update y i z) S) = act μ (fun z x => U x z) f := by
    funext z
    unfold signMean act
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_prod_erase S _ hi, update_self]
    have hh : ∏ l ∈ S.erase i, U x (update y i z l) = f x :=
      prod_congr rfl fun l hl => by rw [update_of_ne (mem_erase.mp hl).1]
    rw [hh]
  rw [he]
  exact (hop.transpose hμ hν hr f).trans
    (mul_le_of_le_one_right hr (energy_le_one μ hμ hm _ hf))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exception_tail (μ : J → X → ℝ) (ν : Y → ℝ) (U : X → Y → ℝ)
    (hμ : ∀ j x, 0 ≤ μ j x) (hm : ∀ j, ∑ x, μ j x = 1)
    (hν : ∀ y, 0 ≤ ν y) (hn : ∑ y, ν y = 1)
    (hu : ∀ x y, |U x y| ≤ 1)
    {R τ : ℝ} (hr : 0 ≤ R) (hτ : 0 < τ) (hop : ∀ j, op (μ j) ν U R)
    (u : ℕ) :
    mass (joint (fun _ : I => ν)) (fun y =>
      ∃ P : Finset I, P.card = u ∧ pivots (exceptions μ U τ y) P)
      ≤ (Fintype.card I).choose u *
        ((Fintype.card J * (2 : ℝ) ^ Fintype.card I) * (R / τ^2)) ^ u := by
  let E : J × Finset I → (I → Y) → Prop :=
    fun d y => τ < |signMean (μ d.1) U y d.2|
  have hi : ∀ d ∈ (univ : Finset (J × Finset I)), ∀ i ∈ d.2, ∀ y : I → Y,
      mass ν (fun z => E d (update y i z)) ≤ R / τ^2 := by
    intro d _ i hi y
    exact mass_tail _ hν (fun z => signMean (μ d.1) U (update y i z) d.2) hτ
      (signMean_pivot _ _ _ (hμ d.1) (hm d.1) hν hu hr (hop d.1) i y d.2 hi)
  have ho : ∀ d ∈ (univ : Finset (J × Finset I)), ∀ i ∉ d.2, i ∉ (∅ : Finset I) →
      ∀ (y : I → Y) z, E d (update y i z) → E d y := by
    intro d _ i hi _ y z
    have he : signMean (μ d.1) U (update y i z) d.2 = signMean (μ d.1) U y d.2 := by
      unfold signMean
      refine sum_congr rfl fun x _ => congrArg (μ d.1 x * ·) (prod_congr rfl fun l hl => ?_)
      rw [update_of_ne (show l ≠ i by rintro rfl; contradiction)]
    dsimp [E]
    rw [he]
    exact id
  simpa [exceptions, E, Fintype.card_prod, Fintype.card_finset] using
    (pivot_tail (fun _ : I => ν) (fun _ => hν) (fun _ => hn)
      univ Prod.snd E ∅ (fun _ _ => disjoint_empty_right _) (by positivity) hi ho u)
end
end Bounty.Regular82.Spectrum
end SourceSpectrumExposed
section SourceSpectrumRows
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ} {J X Y : Type*} [Fintype J] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeff (b c : ℂ) (S : Finset (Copies r)) : ℂ :=
  (∏ i ∈ S, twist i c) * ∏ i ∈ Sᶜ, twist i b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_copies (r : ℕ) : Fintype.card (Copies r) = 2 * r := by
  simp [Copies, two_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_bound (b c : ℂ) (hc : ‖c‖ ≤ ‖b‖) (S : Finset (Copies r)) :
    ‖coeff b c S‖ ≤ ‖b‖ ^ (2 * r) := by
  simp only [coeff, norm_mul, norm_prod, twist_norm, prod_const]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc _)
    (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [← pow_add, card_add_card_compl, card_copies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_row (μ : X → ℝ) (U : X → Y → ℝ) (b c : ℂ) (y : Copies r → Y) :
    row μ (fun x v => b + c * (U x v : ℂ)) y =
      ∑ S : Finset (Copies r), coeff b c S * (signMean μ U y S : ℂ) := by
  unfold row
  have e (x : X) (i : Copies r) :
      twist i (b + c * (U x (y i) : ℂ)) = twist i c * (U x (y i) : ℂ) + twist i b := by
    rw [map_add, map_mul, twist_real, add_comm]
  simp_rw [e, Fintype.prod_add, signMean, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_prod, prod_mul_distrib]
  unfold coeff
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_signMean (μ : J → X → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hm : ∀ j, ∑ x, μ j x = 1) (U : X → Y → ℝ) (hu : ∀ x y, |U x y| ≤ 1)
    (j : J) (y : Copies r → Y) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ S : Finset (Copies r), |signMean (μ j) U y S| ≤
      (exceptions μ U τ y).card + (2 : ℝ) ^ (2*r) * τ := by
  let A := exceptions μ U τ y
  calc
    _ ≤ ∑ S : Finset (Copies r), ((if S ∈ A then 1 else 0 : ℝ) + τ) := by
      refine sum_le_sum fun S _ => ?_
      by_cases hs : S ∈ A
      · rw [ite_eq_left hs]
        exact (signMean_bound _ (hμ j) (hm j) U hu y S).trans (le_add_of_nonneg_right hτ)
      · rw [ite_eq_right hs, zero_add]
        by_contra! hh
        exact hs ((mem_family _ _ _ _ _).mpr ⟨(j,S), mem_univ _, hh, rfl⟩)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
        Fintype.card_finset, card_copies]
      simp [A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_row (μ : J → X → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hm : ∀ j, ∑ x, μ j x = 1) (U : X → Y → ℝ) (hu : ∀ x y, |U x y| ≤ 1)
    (j : J) (b c : ℂ) (hc : ‖c‖ ≤ ‖b‖) (y : Copies r → Y)
    {τ d : ℝ} (hτ : 0 ≤ τ) (hd : 0 ≤ d)
    (u : ℕ) (h : ∀ P : Finset (Copies r), P.card = u → ¬ pivots (exceptions μ U τ y) P) :
    ‖row (μ j) (fun x v => b + c * (U x v : ℂ)) y‖ ≤ ‖b‖ ^ (2*r) *
      (Real.exp ((2*r : ℕ) * Real.exp (-d) + u*d) + (2 : ℝ) ^ (2*r) * τ) := by
  rw [expand_row]
  refine (norm_sum_le _ _).trans ?_
  have hc' := pivot_exp _ u h hd
  rw [card_copies] at hc'
  calc
    _ ≤ ∑ S : Finset (Copies r), ‖b‖ ^ (2*r) * |signMean (μ j) U y S| := by
      refine sum_le_sum fun S _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (coeff_bound _ _ hc S) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (sum_signMean μ hμ hm U hu j y hτ).trans (add_le_add_left hc' _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trivial_row (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (G : X → Y → ℂ) {a : ℝ} (hg : ∀ x y, ‖G x y‖ ≤ a)
    (y : Copies r → Y) : ‖row μ G y‖ ≤ a ^ (2*r) := by
  unfold row
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, μ x * a ^ (2*r) := by
      refine sum_le_sum fun x _ => ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ x),
        norm_prod, twist_norm]
      refine mul_le_mul_of_nonneg_left ?_ (hμ x)
      refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hg x (y i))).trans ?_
      rw [prod_const, card_univ, card_copies]
    _ = _ := by rw [← sum_mul, hm, one_mul]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumRows
section SourceSpectrumNet
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {J X : Type*} [Fintype J] [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem net_tail (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (A : (J → ℝ) → Prop) (ha : ∀ θ, A θ → ∀ j, |θ j| ≤ Real.pi / 2)
    (F : X → (J → ℝ) → ℂ) (m : ℕ) {δ R a : ℝ}
    (hd : 0 < δ) (hm : Real.pi < m * δ) (hr : 0 ≤ R)
    (hlip : ∀ x θ φ, (∀ j, |θ j - φ j| ≤ δ) → ‖F x θ - F x φ‖ ≤ a)
    (htail : ∀ θ, A θ → mass μ (fun x => a < ‖F x θ‖) ≤ R) :
    mass μ (fun x => ∃ θ, A θ ∧ 2*a < ‖F x θ‖) ≤ (m : ℝ) ^ Fintype.card J * R := by
  let box (d : J → Fin m) (θ : J → ℝ) := ∀ j,
    (d j).val * δ ≤ θ j + Real.pi / 2 ∧ θ j + Real.pi / 2 < ((d j).val + 1) * δ
  let E (d : J → Fin m) (x : X) := ∃ θ, A θ ∧ box d θ ∧ 2*a < ‖F x θ‖
  have hE (d : J → Fin m) : mass μ (E d) ≤ R := by
    by_cases h : ∃ φ, A φ ∧ box d φ
    · obtain ⟨φ, hφ, hb⟩ := h
      refine (mass_mono μ hμ ?_).trans (htail φ hφ)
      rintro x ⟨θ, _, ht, hx⟩
      have hh : ∀ j, |θ j - φ j| ≤ δ := by
        intro j
        obtain ⟨h₁,h₂⟩ := hb j
        obtain ⟨h₃,h₄⟩ := ht j
        rw [abs_le]
        constructor <;> linarith
      have hle' := norm_le_norm_sub_add (F x θ) (F x φ)
      exact lt_of_not_ge (fun hbad => by linarith [hlip x θ φ hh])
    · have hn : ∀ x, ¬ E d x := by
        rintro x ⟨θ, hθ, hbox, _⟩
        exact h ⟨θ, hθ, hbox⟩
      simpa [mass, hn] using hr
  have hh := mass_union μ hμ univ E (fun d _ => hE d)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hh
  refine (mass_mono μ hμ ?_).trans hh
  rintro x ⟨θ, hθ, hx⟩
  let q (j : J) := (θ j + Real.pi / 2) / δ
  have hq (j : J) : 0 ≤ q j := div_nonneg
    (by linarith [(abs_le.mp (ha θ hθ j)).1]) hd.le
  have hq' (j : J) : ⌊q j⌋₊ < m := by
    rw [Nat.floor_lt (hq j)]
    exact (div_lt_iff₀ hd).mpr (by linarith [(abs_le.mp (ha θ hθ j)).2])
  refine ⟨fun j => ⟨⌊q j⌋₊, hq' j⟩, mem_univ _, θ, hθ, ?_, hx⟩
  intro j
  exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le (hq j)), (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (q j))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_tail (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (F : X → ℂ) (n : ℕ) {a M : ℝ} (ha : 0 < a)
    (h : (∑ x, μ x * ‖F x‖ ^ n) ≤ M) :
    mass μ (fun x => a < ‖F x‖) ≤ M / a ^ n := by
  rw [le_div_iff₀ (by positivity)]
  unfold mass
  rw [sum_mul]
  refine le_trans (sum_le_sum fun x _ => ?_) h
  split
  · next hx => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hx.le n) (hμ x)
  · rw [zero_mul]
    exact mul_nonneg (hμ x) (by positivity)
end
end Bounty.Regular82.Spectrum
end SourceSpectrumNet
section SourceSpectrumFar
namespace Bounty.Regular82.Spectrum
open Finset Angle
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowCost (r u : ℕ) (d τ : ℝ) : ℝ :=
  Real.exp ((2*r : ℕ) * Real.exp (-d) + u*d) + (2 : ℝ) ^ (2*r) * τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pivotCost (k r u : ℕ) (R τ : ℝ) : ℝ :=
  (2*r).choose u * ((k * (2 : ℝ) ^ (2*r)) * (R / τ^2)) ^ u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def momentBound (k r u : ℕ) (d τ R D W : ℝ) : ℝ :=
  Real.exp (-(1/64)*D) ^ (2*r) * rowCost r u d τ ^ k +
    pivotCost k r u R τ * W ^ (2*r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem momentBound_nonneg (k r u : ℕ) (d τ R D W : ℝ)
    (hτ : 0 ≤ τ) (hr : 0 ≤ R) (hw : 0 ≤ W) :
    0 ≤ momentBound k r u d τ R D W := by
  unfold momentBound rowCost pivotCost
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_bad {Y : Type*} [Fintype Y] (μ : Y → ℝ)
    (hμ : ∀ y, 0 ≤ μ y) (hn : ∑ y, μ y = 1)
    (E : Y → Prop) (f : Y → ℝ) {A B C : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : mass μ E ≤ C)
    (hgood : ∀ y, ¬ E y → f y ≤ A) (hbad : ∀ y, f y ≤ B) :
    (∑ y, μ y * f y) ≤ A + C * B := by
  calc
    _ ≤ ∑ y, (μ y * A + (if E y then μ y else 0) * B) := by
      refine sum_le_sum fun y _ => ?_
      split
      · exact (mul_le_mul_of_nonneg_left (hbad y) (hμ y)).trans
          (le_add_of_nonneg_left (mul_nonneg (hμ y) ha))
      · next hy => simpa using mul_le_mul_of_nonneg_left (hgood y hy) (hμ y)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hn, one_mul]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc hb)
variable {J X Y : Type*} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_product (μ : J → X → ℝ)
    (hμ : ∀ j x, 0 ≤ μ j x) (hm : ∀ j, ∑ x, μ j x = 1)
    (U : X → Y → ℝ) (hu : ∀ x y, |U x y| = 1)
    (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j ∧ p j ≤ 3/4)
    (hθ : ∀ j, |θ j| ≤ Real.pi / 2) {D : ℝ} (hD : D ≤ ∑ j, θ j ^ 2)
    {τ d : ℝ} (hτ : 0 ≤ τ) (hd : 0 ≤ d) (r u : ℕ) (y : Copies r → Y)
    (hy : ∀ P : Finset (Copies r), P.card = u → ¬ pivots (exceptions μ U τ y) P) :
    (∏ j, ‖row (μ j) (tilt U p θ j) y‖) ≤
      Real.exp (-(1/64)*D) ^ (2*r) * rowCost r u d τ ^ Fintype.card J := by
  have hb (j : J) : ‖b (p j) (θ j)‖ ≤ Real.exp (-(1/64)*θ j ^ 2) :=
    norm_b_decay _ _ (hp j).1 (hp j).2 ((hθ j).trans (half_le_self Real.pi_pos.le))
  have hc (j : J) : ‖c (p j) (θ j)‖ ≤ ‖b (p j) (θ j)‖ :=
    norm_c_le_b _ _ (by linarith [(hp j).1]) (by linarith [(hp j).2]) (hθ j)
  have hr : 0 ≤ rowCost r u d τ := by unfold rowCost; positivity
  calc
    _ ≤ ∏ j, Real.exp (-(1/64)*θ j ^ 2) ^ (2*r) * rowCost r u d τ := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      exact (good_row μ hμ hm U (fun x v => (hu x v).le) j _ _ (hc j) y hτ hd u hy).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb j) _) hr)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, prod_pow, ← Real.exp_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hD (by norm_num))) _) (pow_nonneg hr _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_moment (μ : J → X → ℝ) (ν : Y → ℝ) (χ : Y → ℝ) (U : X → Y → ℝ)
    (hμ : ∀ j x, 0 ≤ μ j x) (hm : ∀ j, ∑ x, μ j x = 1)
    (hν : ∀ y, 0 ≤ ν y) (hn : ∑ y, ν y = 1)
    (hc : ∀ y, |χ y| ≤ 1) (hu : ∀ x y, |U x y| = 1)
    {R τ d : ℝ} (hr : 0 ≤ R) (hτ : 0 < τ) (hd : 0 ≤ d)
    (hop : ∀ j, op (μ j) ν U R)
    (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j ∧ p j ≤ 3/4)
    (hθ : ∀ j, |θ j| ≤ Real.pi / 2) {D W : ℝ} (hD : D ≤ ∑ j, θ j ^ 2)
    (hw : amplification p ≤ W) (r u : ℕ) :
    (∑ x, joint μ x * ‖characteristic ν χ (tilt U p θ) x‖ ^ (2*r)) ≤
      momentBound (Fintype.card J) r u d τ R D W := by
  have hw' := (amplification_nonneg p).trans hw
  have hτ' := hτ.le
  have ht := exception_tail (I := Copies r) μ ν U hμ hm hν hn
    (fun x v => (hu x v).le) hr hτ hop u
  rw [card_copies] at ht
  refine (moment_exposed μ ν χ hν hc (tilt U p θ) r).trans ?_
  unfold momentBound pivotCost
  refine split_bad _ (joint_nonneg _ (fun _ => hν)) (joint_sum _ (fun _ => hn))
    _ _ (by unfold rowCost; positivity) (by positivity) ht ?_ ?_
  · intro y hy
    exact far_product μ hμ hm U hu p θ hp hθ hD hτ.le hd r u y (by simpa using hy)
  · intro y
    calc
      _ ≤ ∏ j, (1 + |2 * p j - 1|) ^ (2*r) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        exact trivial_row (μ j) (hμ j) (hm j) (tilt U p θ j)
          (fun x v => bit_bound _ _ _ (hu x v)) y
      _ ≤ _ := by
        rw [prod_pow]
        exact pow_le_pow_left₀ (amplification_nonneg p) hw _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_uniform (μ : J → X → ℝ) (ν : Y → ℝ) (χ : Y → ℝ) (U : X → Y → ℝ)
    (hμ : ∀ j x, 0 ≤ μ j x) (hm : ∀ j, ∑ x, μ j x = 1)
    (hν : ∀ y, 0 ≤ ν y) (hn : ∑ y, ν y = 1)
    (hc : ∀ y, |χ y| ≤ 1) (hu : ∀ x y, |U x y| = 1)
    {R τ d : ℝ} (hr : 0 ≤ R) (hτ : 0 < τ) (hd : 0 ≤ d)
    (hop : ∀ j, op (μ j) ν U R)
    (p : J → ℝ) (hp : ∀ j, 1/4 ≤ p j ∧ p j ≤ 3/4)
    (D : ℝ) {W : ℝ} (hw : amplification p ≤ W) (r u m : ℕ)
    {δ a : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hgrid : Real.pi < m * δ)
    (hnet : W * (Fintype.card J * δ) ≤ a) :
    mass (joint μ) (fun x => ∃ θ : J → ℝ,
      ((∀ j, |θ j| ≤ Real.pi / 2) ∧ D ≤ ∑ j, θ j ^ 2) ∧
        2*a < ‖characteristic ν χ (tilt U p θ) x‖) ≤
      (m : ℝ) ^ Fintype.card J *
        (momentBound (Fintype.card J) r u d τ R D W / a ^ (2*r)) := by
  have hw' := (amplification_nonneg p).trans hw
  refine net_tail _ (joint_nonneg μ hμ)
    (fun θ : J → ℝ => (∀ j, |θ j| ≤ Real.pi / 2) ∧ D ≤ ∑ j, θ j ^ 2) (fun _ h => h.1)
    (fun x θ => characteristic ν χ (tilt U p θ) x) m hδ hgrid
    (div_nonneg (momentBound_nonneg _ _ _ _ _ _ _ _ hτ.le hr hw') (by positivity)) ?_ ?_
  · intro x θ φ hh
    exact (characteristic_lip ν χ hν hn hc U hu p θ φ x hδ.le hh).trans
      ((mul_le_mul_of_nonneg_right hw (by positivity)).trans hnet)
  · intro θ h
    exact moment_tail _ (joint_nonneg μ hμ) _ _ ha
      (far_moment μ ν χ U hμ hm hν hn hc hu hr hτ hd hop p θ hp h.1 h.2 hw r u)
end
end Bounty.Regular82.Spectrum
end SourceSpectrumFar
section SourceSpectrumUniform
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {J I X Y F Z : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    [Fintype X] [Fintype Y] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def farBad (ν : I → Y → ℝ) (χ : Z → F → ℝ) (p : Y → F) (U : X → Y → ℝ)
    (P : Finset (J → ℝ)) (D a : ℝ) (x : J → X) : Prop :=
    ∃ i z, ∃ q ∈ P, ∃ θ : J → ℝ,
      ((∀ j, |θ j| ≤ Real.pi / 2) ∧ D ≤ ∑ j, θ j ^ 2) ∧
      2*a < ‖characteristic (ν i) (fun y => χ z (p y)) (tilt U q θ) x‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_bound (ν : I → Y → ℝ) (χ : Z → F → ℝ) (p : Y → F) (U : X → Y → ℝ)
    (P : Finset (J → ℝ)) (D a : ℝ) (x : J → X) (h : ¬farBad ν χ p U P D a x)
    (i : I) (z : Z) (q : J → ℝ) (hq : q ∈ P) (θ : J → ℝ)
    (hθ : ∀ j, |θ j| ≤ Real.pi / 2) (hD : D ≤ ∑ j, θ j ^ 2) :
    ‖∑ y, (↑(ν i y * χ z (p y)) : ℂ) *
      ∏ j, (Angle.b (q j) (θ j) + Angle.c (q j) (θ j) * (U (x j) y : ℂ))‖ ≤ 2*a := by
  have hh : ‖characteristic (ν i) (fun y => χ z (p y)) (tilt U q θ) x‖ ≤ 2*a :=
    le_of_not_gt fun he => h ⟨i,z,q,hq,θ,⟨hθ,hD⟩,he⟩
  simpa only [characteristic, tilt, bit, Complex.ofReal_mul] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_global (μ : J → X → ℝ) (ν : I → Y → ℝ)
    (χ : Z → F → ℝ) (p : Y → F) (U : X → Y → ℝ)
    (hμ : ∀ j x, 0 ≤ μ j x) (hm : ∀ j, ∑ x, μ j x = 1)
    (hν : ∀ i y, 0 ≤ ν i y) (hn : ∀ i, ∑ y, ν i y = 1)
    (hc : ∀ z v, |χ z v| ≤ 1) (hu : ∀ x y, |U x y| = 1)
    {R τ d : ℝ} (hr : 0 ≤ R) (hτ : 0 < τ) (hd : 0 ≤ d)
    (hop : ∀ i j, op (μ j) (ν i) U R)
    (P : Finset (J → ℝ)) (hp : ∀ q ∈ P, ∀ j, 1/4 ≤ q j ∧ q j ≤ 3/4)
    (D : ℝ) {W : ℝ} (hw : ∀ q ∈ P, amplification q ≤ W) (r u m : ℕ)
    {δ a : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hgrid : Real.pi < m * δ)
    (hnet : W * (Fintype.card J * δ) ≤ a) :
    mass (joint μ) (farBad ν χ p U P D a) ≤
      ((Fintype.card I : ℝ) * Fintype.card Z * P.card) *
      ((m : ℝ) ^ Fintype.card J *
        (momentBound (Fintype.card J) r u d τ R D W / a ^ (2*r))) := by
  let E (v : I × Z × (J → ℝ)) (x : J → X) :=
    ∃ θ : J → ℝ, ((∀ j, |θ j| ≤ Real.pi / 2) ∧ D ≤ ∑ j, θ j ^ 2) ∧
      2*a < ‖characteristic (ν v.1) (fun y => χ v.2.1 (p y)) (tilt U v.2.2 θ) x‖
  let B := (univ : Finset I) ×ˢ (univ : Finset Z) ×ˢ P
  let L := (m : ℝ) ^ Fintype.card J *
    (momentBound (Fintype.card J) r u d τ R D W / a ^ (2*r))
  have hB : ∀ v ∈ B, mass (joint μ) (E v) ≤ L := by
    rintro ⟨i,z,q⟩ hv
    have hq : q ∈ P := (mem_product.mp (mem_product.mp hv).2).2
    exact far_uniform μ (ν i) (fun y => χ z (p y)) U hμ hm (hν i) (hn i)
      (fun _ => hc _ _) hu hr hτ hd (hop i) q (hp q hq) D (hw q hq) r u m ha hδ hgrid hnet
  have h := mass_union (joint μ) (joint_nonneg μ hμ) B E hB
  have hcard : (B.card : ℝ) = (Fintype.card I : ℝ) * Fintype.card Z * P.card := by
    simp [B, mul_assoc]
  rw [hcard] at h
  refine (mass_mono _ (joint_nonneg μ hμ) ?_).trans h
  rintro x ⟨i,z,q,hq,hx⟩
  exact ⟨(i,z,q), mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, hq⟩⟩, hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tiltChoices (J : Type*) [Fintype J] [DecidableEq J] (t : ℕ) (ρ : ℝ) : Finset (J → ℝ) :=
  ((univ : Finset (J → Fin (t+1))).image (fun h j => (h j).val / (t : ℝ))).filter
    (fun q => ∀ j, |2 * q j - 1| ≤ ρ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_card (t : ℕ) (ρ : ℝ) :
    (tiltChoices J t ρ).card ≤ (t+1) ^ Fintype.card J := by
  unfold tiltChoices
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp [Fintype.card_fun]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_mem (t : ℕ) (ρ : ℝ) (h : J → ℕ) (hh : ∀ j, h j ≤ t)
    (hρ : ∀ j, |2 * (h j / (t : ℝ)) - 1| ≤ ρ) :
    (fun j => h j / (t : ℝ)) ∈ tiltChoices J t ρ :=
  mem_filter.mpr ⟨mem_image.mpr ⟨fun j => ⟨h j, Nat.lt_succ_of_le (hh j)⟩, mem_univ _, rfl⟩, hρ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_bounds {t : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1/2)
    (q : J → ℝ) (hq : q ∈ tiltChoices J t ρ) :
    (∀ j, 1/4 ≤ q j ∧ q j ≤ 3/4) ∧ amplification q ≤ Real.exp (Fintype.card J * ρ) := by
  have he : ∀ j, |2 * q j - 1| ≤ ρ := (mem_filter.mp hq).2
  constructor
  · intro j
    obtain ⟨h₁,h₂⟩ := abs_le.mp (he j)
    constructor <;> linarith
  · rw [Real.exp_nat_mul, ← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => by
      linarith [he j, Real.add_one_le_exp ρ])
end
end Bounty.Regular82.Spectrum
end SourceSpectrumUniform
section SourceMarkedFar
namespace Bounty.Regular82.MarkedQC
open Spectrum Bounty.Regular82.Tilt Real
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FarCost (A ξ η ρ L : ℝ) (t k z p : ℕ) : Prop :=
  ∃ r u m : ℕ, ∃ d τ δ : ℝ, 0 ≤ d ∧ 0 < τ ∧ 0 < δ ∧ π < m * δ ∧
    exp (k * ρ) * (k * δ) ≤ exp (-(log L)^27) / 2 ∧
    ((t : ℝ) * z * p) * ((m : ℝ) ^ k *
      (momentBound k r u d τ (exp (-ξ*L)) (η*L) (exp (k*ρ)) /
        (exp (-(log L)^27) / 2) ^ (2*r))) ≤ exp (-5*(A*L))
variable {I J X Y F Z : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y] [Fintype Z]
  {μ : J → X → ℝ} {A ξ η ρ L R d : ℝ} {z : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def farChecks (J : Type) [Fintype J] [DecidableEq J]
    (ν : I → Y → ℝ) (χ : Z → F → ℝ) (p : Y → F) (U : X → Y → ℝ)
    (η ρ L : ℝ) : Checks J X :=
  Checks.globalOnly (farBad ν χ p U (tiltChoices J (Fintype.card I) ρ)
    (η*L) (exp (-(log L)^27) / 2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_safe (ν : I → Y → ℝ) (χ : Z → F → ℝ) (p : Y → F) (U : X → Y → ℝ)
    (hν : Law ν) (hc : ∀ w x, |χ w x| = 1) (hu : ∀ x y, |U x y| = 1)
    (hop : ∀ j i, op (μ j) (ν i) U R)
    (hr : R ≤ exp (-(2 * ξ * L))) (hden : d ≤ ξ * L) (hρ : ρ ≤ 1/2)
    (hf : FarCost A ξ η ρ L (Fintype.card I) (Fintype.card J) (Fintype.card Z)
      (tiltChoices J (Fintype.card I) ρ).card) :
    (farChecks J ν χ p U η ρ L).Safe μ d 0 (exp (-5*(A*L))) z := by
  obtain ⟨r, u, m, b, τ, δ, hb, hτ, hδ, hgrid, hnet, hcost⟩ := hf
  refine Checks.Safe.globalOnly ?_
  intro μ' hμ'
  have hR : exp d * R ≤ exp (-ξ*L) := by
    refine (mul_le_mul_of_nonneg_left hr (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [hden]
  have hop' (i : I) (j : J) : op (μ' j) (ν i) U (exp (-ξ*L)) := by
    intro f
    exact ((hop j i).reweight (exp_pos d).le (hμ'.dom j) f).trans
      (mul_le_mul_of_nonneg_right hR (energy_nonneg _ (hν.nonneg i) _))
  exact (far_global μ' ν χ p U hμ'.nonneg hμ'.total hν.nonneg hν.total
    (fun w x => (hc w x).le) hu (exp_pos _).le hτ hb hop'
    (tiltChoices J (Fintype.card I) ρ) (fun q hq => (tilt_bounds hρ q hq).1)
    (η*L) (fun q hq => (tilt_bounds hρ q hq).2) r u m
    (half_pos (exp_pos _)) hδ hgrid hnet).trans hcost
end
end Bounty.Regular82.MarkedQC
end SourceMarkedFar
section SourceCBSFarEstimate
namespace Bounty.Regular82.CBS
open Real Spectrum
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_exp (n : ℕ) : (2:ℝ)^n ≤ exp (n:ℝ) := by
  have h : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_estimate (r u : ℕ) {d B : ℝ} (hd : 0 ≤ d)
    (hr : ((2*r:ℕ):ℝ) ≤ B/8) :
    rowCost r u d (exp (-B/8)) ≤ exp (((2*r:ℕ):ℝ)*exp (-d) + u*d + 1) := by
  refine exp_sum le_rfl ?_
  apply (mul_le_mul_of_nonneg_right (two_exp (2*r)) (exp_pos (-B/8)).le).trans
  rw [← exp_add,exp_le_exp]
  exact le_trans (show ((2*r:ℕ):ℝ) + -B/8 ≤ 0 by linarith only [hr]) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivot_estimate (k r u : ℕ) {X B W : ℝ}
    (hk : (k:ℝ) ≤ exp X) (hW : W ≤ X) :
    pivotCost k r u (exp (-B)) (exp (-B/8)) * exp W ^ (2*r) ≤
      exp (((2*r:ℕ):ℝ) + u*(X + ((2*r:ℕ):ℝ) - 3*B/4) + ((2*r:ℕ):ℝ)*X) := by
  have h1 : (↑((2*r).choose u):ℝ) ≤ exp ((2*r:ℕ):ℝ) := by
    apply le_trans _ (two_exp (2*r))
    exact_mod_cast Nat.choose_le_two_pow (2*r) u
  have h2 : ((k:ℝ) * 2^(2*r)) * (exp (-B) / exp (-B/8)^2) ≤
      exp (X + ((2*r:ℕ):ℝ) - 3*B/4) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hk (two_exp (2*r)) (by positivity)
      (by positivity)) (by positivity)).trans
    rw [sq, ← exp_add, ← exp_add, ← exp_sub, ← exp_add]
    exact (congrArg exp (by ring)).le
  rw [pivotCost,exp_add,exp_add,exp_nat_mul,exp_nat_mul]
  exact mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
      (by positivity)) (pow_le_pow_left₀ (by positivity) (exp_le_exp.mpr hW) _)
        (by positivity) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_estimate (k r u : ℕ) {X B T W d E : ℝ}
    (hk : (k:ℝ) ≤ exp X) (hW : W ≤ X) (hd : 0 ≤ d)
    (hr : ((2*r:ℕ):ℝ) ≤ B/8)
    (hgood : ((2*r:ℕ):ℝ) * (-(1/64)*T) +
      k * (((2*r:ℕ):ℝ)*exp (-d) + u*d + 1) ≤ E)
    (hbad : ((2*r:ℕ):ℝ) + u*(X + ((2*r:ℕ):ℝ) - 3*B/4) + ((2*r:ℕ):ℝ)*X ≤ E) :
    momentBound k r u d (exp (-B/8)) (exp (-B)) T (exp W) ≤ exp (E+1) := by
  apply exp_sum _ ((pivot_estimate k r u hk hW).trans (exp_le_exp.mpr hbad))
  apply le_trans _ (exp_le_exp.mpr hgood)
  rw [exp_add, exp_nat_mul, exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by unfold rowCost; positivity) (row_estimate r u hd hr) _) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem net_estimate (t z p k m r : ℕ) {S X Y M : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hS : S + 1 ≤ X) (ht : (t:ℝ) ≤ exp Y) (hz : (z:ℝ) ≤ exp Y)
    (hp : (p:ℝ) ≤ exp X ^ k) (hk : (k:ℝ) ≤ Y) (hm : (m:ℝ) ≤ exp (5*X))
    (hr : ((2*r:ℕ):ℝ) ≤ Y) (hM : 0 ≤ M) (hM' : M ≤ exp (-16*Y*X + 1)) :
    ((t:ℝ) * z * p) * ((m:ℝ)^k * (M / (exp (-S)/2)^(2*r))) ≤ exp (-3*Y) := by
  have hX' : 0 ≤ X := zero_le_one.trans hX
  have h1 : (exp (-S)/2)⁻¹ ≤ exp X := by
    rw [inv_div,div_eq_mul_inv,← exp_neg,neg_neg]
    apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by
      linarith only [Real.add_one_le_exp 1]) (exp_pos S).le)
    rw [← exp_add,exp_le_exp,add_comm]
    exact hS
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ (exp Y * exp Y * exp X ^ k) * (exp (5*X)^k *
          (exp (-16*Y*X + 1) * exp X ^ (2*r))) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul ht hz (by positivity) (by positivity))
        hp (by positivity) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hm _)
          (mul_le_mul hM' (pow_le_pow_left₀ (by positivity) h1 _) (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by
      simp only [← exp_nat_mul,← exp_add,exp_le_exp]
      linarith only [hY, mul_le_mul_of_nonneg_right hk hX',
        mul_le_mul_of_nonneg_right hr hX',
        le_mul_of_one_le_right (zero_le_one.trans hY) hX]
end
end Bounty.Regular82.CBS
end SourceCBSFarEstimate
section SourceCBSFarParam
namespace Bounty.Regular82.CBS
open Real Filter Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_constants {M ξ η : ℝ} (hM : 0 < M) (hξ : 0 < ξ) (hη : 0 < η) :
    ∃ α β d σ : ℝ, 0 < α ∧ 0 < β ∧ 0 < d ∧ 0 < σ ∧
      2 * α ≤ ξ / 8 ∧ σ ≤ ξ / 8 ∧ σ ≤ M / 2 ∧
      2048 * M * σ ≤ α * η ∧ 48 * M * σ ≤ ξ * β ∧
      256 * M * (2*α * exp (-d) + 2*β*d) ≤ α * η := by
  let α := ξ / 16
  let d := 1024 * M / η
  let β := α * η / (1024 * M * d)
  have ha : 0 < α := by unfold α; positivity
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < β := by unfold β; positivity
  let σ := min (min (ξ / 8) (M / 2)) (min (α * η / (2048*M)) (ξ * β / (48*M)))
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨h1,h2⟩ := le_min_iff.mp (show σ ≤ min (ξ/8) (M/2) from min_le_left _ _)
  obtain ⟨h3,h4⟩ := le_min_iff.mp (show σ ≤ min (α*η/(2048*M)) (ξ*β/(48*M))
    from min_le_right _ _)
  refine ⟨α,β,d,σ,ha,hb,hd,hσ,by unfold α; linarith,h1,h2,?_,?_,?_⟩
  · rw [mul_comm _ σ]
    exact (le_div_iff₀ (by positivity)).mp h3
  · rw [mul_comm _ σ]
    exact (le_div_iff₀ (by positivity)).mp h4
  · have h : exp (-d) ≤ 1/d := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le hd (by linarith only [add_one_le_exp d])
    have hb' : 1024*M*d*β = α*η := by unfold β; field_simp
    have ha' : 1024*M*(1/d) = η := by unfold d; field_simp
    have hz : 1024*M*exp (-d) ≤ η := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ha'
    linarith only [mul_le_mul_of_nonneg_left hz ha.le,hb']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rounds {α : ℝ} (ha : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∃ r : ℕ, α*L ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2*α*L := by
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (1:ℝ))]
      with L h
  change 1 ≤ α * L at h
  refine ⟨⌈α * L⌉₊, Nat.le_ceil _, ?_⟩
  linarith only [h,Nat.ceil_lt_add_one (zero_le_one.trans h)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_rounds {α : ℝ} (ha : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∃ r : ℕ, α*L ≤ ((2*r:ℕ):ℝ) ∧ ((2*r:ℕ):ℝ) ≤ 2*α*L := by
  filter_upwards [rounds (show 0 < α/2 by positivity)] with L h
  obtain ⟨r,hl,hu⟩ := h
  refine ⟨r,?_⟩
  push_cast
  constructor <;> linarith only [hl,hu]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M) :
    ∀ᶠ L : ℝ in atTop, 4 ≤ σ*L ∧ M*L ≤ exp (σ*L) ∧ (log L)^27 + 1 ≤ σ*L := by
  filter_upwards [(tendsto_id.const_mul_atTop hσ).eventually
    (eventually_ge_atTop (max (2*log M) 4)), log_power 1 (2/σ),
    log_power 27 (2/σ), eventually_gt_atTop (0:ℝ)] with L h h1 h2 hL
  change max (2*log M) 4 ≤ σ * L at h
  obtain ⟨hl,hr⟩ := max_le_iff.mp h
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hσ] at h1
  rw [div_mul_eq_mul_div,div_le_iff₀ hσ] at h2
  refine ⟨hr,?_,by linarith only [h2,hr]⟩
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hM.ne' hL.ne']
  linarith only [h1,hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_grid {X S K W : ℝ} (hX : 4 ≤ X) (hS : S + 1 ≤ X)
    (hK : 0 ≤ K) (hK' : K ≤ exp X) (hW : W ≤ X) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ π < m * δ ∧
       exp W * (K * δ) ≤ exp (-S)/2 ∧ (m:ℝ) ≤ exp (5*X) := by
  refine ⟨⌈exp (4*X)⌉₊,exp (-3*X),exp_pos _,?_,?_,?_⟩
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
    rw [← exp_add, show 4*X + -3*X = X by ring]
    linarith only [Real.pi_lt_four, hX, Real.add_one_le_exp X]
  · apply le_trans (mul_le_mul (exp_le_exp.mpr hW) (mul_le_mul_of_nonneg_right hK'
      (exp_pos (-3*X)).le) (mul_nonneg hK (exp_pos _).le) (exp_pos _).le)
    rw [← exp_add, ← exp_add, le_div_iff₀ (by norm_num)]
    have h2 : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
    apply (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hS]
  · apply (Nat.ceil_lt_add_one (exp_pos (4*X)).le).le.trans
    rw [show 5*X = 4*X + X by ring,exp_add]
    have h1 := one_le_exp_iff.mpr (show 0 ≤ 4*X by linarith only [hX])
    have h2 : 2 ≤ exp X := by linarith only [Real.add_one_le_exp X,hX]
    nlinarith only [h1,h2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_exponents {X Y B T x u d k : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hx' : x ≤ Y) (hk' : k ≤ Y) (hxB : x ≤ B/8) (hXB : X ≤ B/8)
    (hgood : 2048 * Y * X ≤ x * T) (hbad : 48 * Y * X ≤ B * u)
    (hloss : 256 * Y * (x*exp (-d) + u*d) ≤ x*T) :
    x * (-(1/64)*T) + k * (x*exp (-d) + u*d + 1) ≤ -16*Y*X ∧
    x + u * (X + x - 3*B/4) + x*X ≤ -16*Y*X := by
  have hX' := zero_le_one.trans hX
  have hY' := zero_le_one.trans hY
  have hy := le_mul_of_one_le_right hY' hX
  constructor
  · have h := mul_le_mul_of_nonneg_right hk' (show 0 ≤ x*exp (-d) + u*d + 1 by positivity)
    linarith only [h,hy,hgood,hloss,hY']
  · have hz : X + x - 3*B/4 ≤ -B/2 := by linarith only [hxB,hXB]
    linarith only [mul_le_mul_of_nonneg_left hz hu,hbad,hx',hy,
      mul_le_mul_of_nonneg_right hx' hX',hY']
end
end Bounty.Regular82.CBS
end SourceCBSFarParam
section SourceCBSFarGlobal
namespace Bounty.Regular82.CBS
open Real Spectrum Scale Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_bounds {L M α β ξ η d σ x u : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hξ : 0 < ξ) (hη : 0 < η) (hd : 0 ≤ d)
    (hα : 2 * α ≤ ξ / 8) (hσ : σ ≤ ξ / 8)
    (hgood : 2048 * M * σ ≤ α * η) (hbad : 48 * M * σ ≤ ξ * β)
    (hloss : 256 * M * (2*α * exp (-d) + 2*β*d) ≤ α * η)
    (hx : α*L ≤ x) (hx' : x ≤ 2*α*L)
    (hu : β*L ≤ u) (hu' : u ≤ 2*β*L) :
    x ≤ ξ*L/8 ∧ σ*L ≤ ξ*L/8 ∧
    2048 * (M*L) * (σ*L) ≤ x * (η*L) ∧
    48 * (M*L) * (σ*L) ≤ ξ*L * u ∧
    256 * (M*L) * (x*exp (-d) + u*d) ≤ x*(η*L) := by
  have h1 := mul_le_mul_of_nonneg_right hx (mul_pos hη hL).le
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hx',mul_le_mul_of_nonneg_right hα hL.le]
  · linarith only [mul_le_mul_of_nonneg_right hσ hL.le]
  · linarith only [h1,mul_le_mul_of_nonneg_right hgood (sq_nonneg L)]
  · linarith only [mul_le_mul_of_nonneg_left hu (mul_pos hξ hL).le,
      mul_le_mul_of_nonneg_right hbad (sq_nonneg L)]
  · have h2 := add_le_add (mul_le_mul_of_nonneg_right hx' (exp_pos (-d)).le)
      (mul_le_mul_of_nonneg_right hu' hd)
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 256*(M*L) by positivity),
      mul_le_mul_of_nonneg_right hloss (sq_nonneg L)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_all {A M D L σ : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hAM : 2*A ≤ M) (hDM : D ≤ M) (hσ : 0 < σ) (hX : 4 ≤ σ*L)
    (hY : M*L ≤ exp (σ*L)) (ht : (senders L : ℝ) ≤ L)
    {k z p : ℕ} (hk : (k:ℝ) ≤ 2*A*L) (hz : (z:ℝ) ≤ exp (D*L))
    (hp : p ≤ (senders L + 1)^k) :
    1 ≤ M*L ∧ (k:ℝ) ≤ M*L ∧ (k:ℝ) * (σ/M) ≤ σ*L ∧
    (senders L:ℝ) ≤ exp (M*L) ∧ (z:ℝ) ≤ exp (M*L) ∧
    (p:ℝ) ≤ exp (σ*L)^k ∧ -3*(M*L) ≤ -5*(A*L) := by
  have hL' := zero_lt_one.trans_le hL
  have hM : 0 < M := by linarith only [hAM,hA]
  have h1 := mul_le_mul_of_nonneg_right hAM hL'.le
  have h2 := le_mul_of_one_le_left hL'.le hA
  have h3 : (senders L:ℝ) + 1 ≤ M*L := by linarith only [h1,h2,hL,ht]
  refine ⟨by linarith only [h1,h2,hL],hk.trans h1,?_,?_,?_,?_,by linarith only [h1,h2,hL]⟩
  · apply (mul_le_mul_of_nonneg_right (hk.trans h1) (show 0 ≤ σ/M by positivity)).trans
    exact le_of_eq (by field_simp)
  · linarith only [h3,Real.add_one_le_exp (M*L)]
  · exact hz.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hDM hL'.le))
  · have hp' : (p:ℝ) ≤ ((senders L:ℝ)+1)^k := by exact_mod_cast hp
    exact hp'.trans (pow_le_pow_left₀ (by positivity) (h3.trans hY) k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_global_cost {A ξ η D : ℝ} (hA : 1 ≤ A)
    (hξ : 0 < ξ) (hη : 0 < η) (hD : 0 ≤ D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ ∀ᶠ L : ℝ in atTop, ∀ k z p : ℕ,
      (k:ℝ) ≤ 2*A*L → (z:ℝ) ≤ exp (D*L) → p ≤ (senders L + 1)^k →
      ∃ r u m : ℕ, ∃ d τ δ : ℝ, 0 ≤ d ∧ 0 < τ ∧ 0 < δ ∧ π < m * δ ∧
        exp (k*ρ) * (k*δ) ≤ exp (-(log L)^27)/2 ∧
        ((senders L:ℝ) * z * p) * ((m:ℝ)^k *
          (momentBound k r u d τ (exp (-ξ*L)) (η*L) (exp (k*ρ)) /
           (exp (-(log L)^27)/2)^(2*r))) ≤ exp (-5*(A*L)) := by
  let M := 2*A + D + ξ
  have hM : 0 < M := by unfold M; linarith only [hA,hD,hξ]
  have hAM : 2*A ≤ M := by unfold M; linarith only [hD,hξ]
  have hDM : D ≤ M := by unfold M; linarith only [hA,hξ]
  have hξM : ξ/8 ≤ M := by unfold M; linarith only [hA,hξ,hD]
  obtain ⟨α,β,d,σ,ha,hb,hd,hσ,haξ,hσξ,hσM,hg,hb',hl⟩ := far_constants hM hξ hη
  refine ⟨σ/M,by positivity,(div_le_iff₀ hM).mpr (by linarith only [hσM]),?_⟩
  filter_upwards [even_rounds ha,rounds hb,budget hσ hM,senders_upper,eventually_ge_atTop (1:ℝ)]
    with L hr hu h ht hL k z p hk hz hp
  obtain ⟨r,hr,hr'⟩ := hr
  obtain ⟨u,hu,hu'⟩ := hu
  obtain ⟨hX,hY,hS⟩ := h
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨hY',hk',hW,ht',hz',hp',hfin⟩ := grid_all hA hL hAM hDM hσ hX hY ht hk hz hp
  obtain ⟨m,δ,hδ,hπ,hnet,hm⟩ := far_grid hX hS (Nat.cast_nonneg k) (hk'.trans hY) hW
  obtain ⟨h1,h2,h3,h4,h5⟩ :=
    scaled_bounds hL' hM hξ hη hd.le haξ hσξ hg hb' hl hr hr' hu hu'
  have h6 : ((2*r:ℕ):ℝ) ≤ M*L := by
    linarith only [h1,mul_le_mul_of_nonneg_right hξM hL'.le]
  have hX' : 1 ≤ σ*L := by linarith only [hX]
  obtain ⟨hgood,hbad⟩ := far_exponents hX' hY' (Nat.cast_nonneg (2*r)) (Nat.cast_nonneg u)
    hd.le (Nat.cast_nonneg k) h6 hk' h1 h2 h3 h4 h5
  have hcost := moment_estimate k r u (hk'.trans hY) hW hd.le h1 hgood hbad
  refine ⟨r,u,m,d,exp (-(ξ*L)/8),δ,hd.le,exp_pos _,hδ,hπ,hnet,?_⟩
  rw [neg_mul ξ]
  apply le_trans _ (exp_le_exp.mpr hfin)
  exact net_estimate _ _ _ _ _ _ hX' hY' hS ht' hz' hp' hk' hm h6
    (momentBound_nonneg _ _ _ _ _ _ _ _ (exp_pos _).le (exp_pos _).le (exp_pos _).le) hcost
end
end Bounty.Regular82.CBS
end SourceCBSFarGlobal
section SourceTiltScale
namespace Bounty.Regular82.Tilt
open Real Filter Parity MarkedQC Support82
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure SuiteScale (A ξ η ρ D L : ℝ) : Prop extends Window A ξ L where
  log_large : 1 ≤ log (A * L)
  tilt_le : ρ ≤ 1/2
  far : ∀ k z p : ℕ, (k:ℝ) ≤ 2*A*L → (z:ℝ) ≤ exp (D*L) →
    p ≤ (Scale.senders L + 1)^k → FarCost A ξ η ρ L (Scale.senders L) k z p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_suite {A ξ η D : ℝ} (hA : 1 ≤ A) (hξ : 0 < ξ)
    (hη : 0 < η) (hD : 0 ≤ D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ L : ℝ in atTop, SuiteScale A ξ η ρ D L := by
  obtain ⟨ρ,hρ,hle,hfar⟩ := CBS.far_global_cost hA hξ hη hD
  refine ⟨ρ,hρ,?_⟩
  have ha := zero_lt_one.trans_le hA
  filter_upwards [eventually_window hA hξ, hfar, (tendsto_log_atTop.comp
    (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop 1)] with L hw hf hl
  exact ⟨hw,hl,hle,hf⟩
variable {A ξ η ρ D L : ℝ} {C : Type} [Fintype C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_count (s : SuiteScale A ξ η ρ D L)
    (hC : 0 < (Fintype.card C : ℝ)) {n : C → ℕ}
    (hn : distance (A*L / Fintype.card C) n ≤ (log (A*L))^(-(80:ℝ)) * (A*L)) :
    (Fintype.card (Pos n) : ℝ) ≤ 2 * A * L := by
  have ht := (total_distance n (div_mul_cancel₀ (A*L) hC.ne')).trans hn
  have hp : (log (A*L))^(-(80:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos s.log_large (by norm_num)
  linarith [mul_le_of_le_one_left (zero_le_one.trans s.large) hp, (abs_le.mp ht).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure SamplingScale (A c ξ η ρ D L : ℝ) (N : ℕ) : Prop
    extends SuiteScale A ξ η ρ D L where
  enough : 0 < (Fintype.card (Bool × Fin N) : ℝ)
  crop : N ≤ ⌈(log L)^(83:ℝ)⌉₊
  upper : (Fintype.card (Bool × Fin N):ℝ) ≤ 3 * (log (A*L))^((80:ℝ)+2)
  sender : (Scale.senders L : ℝ) ≤ L
  tests : ∀ t k : ℕ, (t : ℝ) ≤ L → (k : ℝ) ≤ 2 * A * L →
    ((1 + t + 2*t^2 + t^3 + 2*t*k + t*k^2 : ℕ) : ℝ) + 1 ≤ exp (ξ * L / 4)
  applyQE : MaySelect A L c (ξ/(4*A)) N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_sampling {A c ξ η D : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hξ : 0 < ξ)
    (hη : 0 < η) (hD : 0 ≤ D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ L : ℝ in atTop, ∃ N : ℕ, SamplingScale A c ξ η ρ D L N := by
  have ha := zero_lt_one.trans_le hA
  obtain ⟨ρ,hρ,hs⟩ := eventual_suite hA hξ hη hD
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hs, eventually_select hA hc (show 0 < ξ/(4*A) by positivity),
    eventually_tests hA hξ, CBS.senders_upper] with L hL hselect ht hsend
  obtain ⟨N,hN,hlo,hhi,hqe⟩ := hselect
  exact ⟨N,hL,lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL.log_large)
    _) hlo,hN,hhi,hsend,ht,hqe⟩
end
end Bounty.Regular82.Tilt
end SourceTiltScale
section SourceMarkedData
namespace Bounty.Regular82.MarkedQC
open Spectrum Finset Function
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure TestData (I X Y J D : Type) where
  ν : J → Y → ℝ
  U : X → Y → ℝ
  D₀ : Finset D
  T : Finset I
  S : D → J → Finset I
  f : D → (I → X) → (J → Y) → ℝ
namespace TestData
variable {I X Y J D : Type} [Fintype I] [Fintype Y] [Fintype J]
  [DecidableEq I] [DecidableEq J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Valid (a : TestData I X Y J D) : Prop where
  hν : ∀ j y, 0 ≤ a.ν j y
  hn : ∀ j, ∑ y, a.ν j y = 1
  hu : ∀ x y, |a.U x y| ≤ 1
  hf : ∀ d ∈ a.D₀, ∀ i ∉ a.T, ∀ x u y, a.f d (update x i u) y = a.f d x y
  hb : ∀ d ∈ a.D₀, ∀ x y, |a.f d x y| ≤ 1
variable (a : TestData I X Y J D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def W (d : D) := outside a.T (a.S d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hit (τ : ℝ) (d : D) (x : I → X) : Prop :=
  τ < |score a.ν a.U (a.S d) (a.f d) x|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def A (τ : ℝ) (x : I → X) := family a.D₀ a.W (a.hit τ) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Short (τ : ℝ) (h : ℕ) (x : I → X) : Prop :=
  ∃ V ∈ a.A τ x, V.Nonempty ∧ V.card < h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Many (τ : ℝ) (u : ℕ) (x : I → X) : Prop :=
  ∃ P : Finset I, P.card = u ∧ pivots (a.A τ x) P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Good (τ : ℝ) (h u : ℕ) (x : I → X) : Prop :=
  (∀ V ∈ a.A τ x, V.Nonempty → h ≤ V.card) ∧
  ((a.A τ x).card : ℝ) ≤ Real.exp 1 * (Fintype.card I + 1 : ℝ) ^ u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_of_avoid {τ : ℝ} {h u : ℕ} {x : I → X}
    (hs : ¬a.Short τ h x) (hm : ¬a.Many τ u x) : a.Good τ h u x := by
  exact ⟨fun V hv hn => le_of_not_gt fun hc => hs ⟨V, hv, hn, hc⟩,
    pivot_poly _ u fun P hp hw => hm ⟨P, hp, hw⟩⟩
end TestData
end
end Bounty.Regular82.MarkedQC
end SourceMarkedData
section SourceMarkedBounds
namespace Bounty.Regular82.MarkedQC
open Spectrum Bounty.Regular82.Tilt Finset Function
open scoped Classical
noncomputable section
variable {I X Y J D : Type} [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem agree_on (g : (I → X) → ℝ) (t : Finset I)
    (h : ∀ i ∉ t, ∀ x u, g (update x i u) = g x)
    (x y : I → X) (ha : ∀ i ∈ t, x i = y i) : g x = g y := by
  suffices ∀ s : Finset I, (∀ i ∈ s, i ∉ t) →
      ∀ z : I → X, (∀ i ∉ s, x i = z i) → g x = g z by
    refine this (univ \ t) (fun i hi => (mem_sdiff.mp hi).2) y ?_
    exact fun i hi => ha i (by simpa using hi)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ z hz
    exact congrArg g (funext fun i => hz i (notMem_empty i))
  | @insert i s _ ih =>
    intro hs z hz
    rw [← h i (hs i (mem_insert_self _ _)) z (x i)]
    apply ih (fun l hl => hs l (mem_insert_of_mem hl))
    intro l hl
    by_cases he : l = i
    · subst l
      rw [update_self]
    · rw [update_of_ne he]
      exact hz l (by simp [he, hl])
namespace TestData
variable [Fintype Y] [Fintype J] [DecidableEq J]
  {a : TestData I X Y J D} {τ : ℝ} {h u z : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def checks (a : TestData I X Y J D) (τ : ℝ) (h u : ℕ) : Checks I X where
  short := a.Short τ h
  many := a.Many τ u
  good := a.Good τ h u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_certificate [Fintype X] (hv : a.Valid) (hz : h + a.T.card ≤ z + 1)
    (x : I → X) (hx : a.Short τ h x) :
    ∃ t : Finset I, 1 ≤ t.card ∧ t.card ≤ z ∧
      ∀ y : I → X, (∀ i ∈ t, y i = x i) → a.Short τ h y := by
  obtain ⟨V, hV, hne, hc⟩ := hx
  obtain ⟨d, hd, hh, rfl⟩ := (mem_family _ _ _ _ _).mp hV
  refine ⟨a.W d ∪ a.T, ?_, ?_, ?_⟩
  · exact card_pos.mpr (hne.mono subset_union_left)
  · exact (card_union_le _ _).trans (by omega)
  · intro y hy
    refine ⟨a.W d, (mem_family _ _ _ _ _).mpr ⟨d, hd, ?_, rfl⟩, hne, hc⟩
    have he : score a.ν a.U (a.S d) (a.f d) y = score a.ν a.U (a.S d) (a.f d) x := by
      refine agree_on _ (a.W d ∪ a.T) ?_ y x hy
      intro i hi
      exact score_local _ _ _ _ _ (hv.hf d hd) i
        (fun hw => hi (mem_union.mpr (Or.inl hw))) (fun ht => hi (mem_union.mpr (Or.inr ht)))
    unfold hit
    rw [he]
    exact hh
variable [Fintype X] {μ : I → X → ℝ} {d p q R : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem safe (hv : a.Valid) (hμ : Law μ) (hr : 0 ≤ R) (hτ : 0 < τ)
    (hop : ∀ i j, op (μ i) (a.ν j) a.U R)
    (hz : h + a.T.card ≤ z + 1)
    (hp : a.D₀.card * (R / τ^2) ≤ p)
    (hq : (Fintype.card I).choose u * (a.D₀.card * (Real.exp d * R / τ^2)) ^ u ≤ q) :
    (a.checks τ h u).Safe μ d p q z := by
  refine ⟨?_, ?_, short_certificate hv hz, fun _ => a.good_of_avoid⟩
  · have hs := (marked_bounds μ a.ν a.U hμ.nonneg hμ.total hv.hν hv.hn hv.hu
      a.D₀ a.T a.S a.f hv.hf hv.hb hr hτ hop h u).1
    exact hs.trans ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)).trans hp)
  · intro μ' hf
    have hop' : ∀ i j, op (μ' i) (a.ν j) a.U (Real.exp d * R) :=
      fun i j => (hop i j).reweight (Real.exp_pos d).le (hf.dom i)
    exact (marked_bounds μ' a.ν a.U hf.nonneg hf.total hv.hν hv.hn hv.hu
      a.D₀ a.T a.S a.f hv.hf hv.hb (by positivity) hτ hop' h u).2.trans hq
end TestData
end
end Bounty.Regular82.MarkedQC
end SourceMarkedBounds
section SourceSpectrumRelations
namespace Bounty.Regular82.Spectrum
open Finset Function MarkedQC
open scoped Classical
noncomputable section
variable {I J Z H Y X F : Type} [Fintype I] [Fintype J] [Fintype Z] [AddCommGroup Z]
  [Fintype H] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def regData (J : Type) [Fintype J]
    (a : I → Z → ℝ) (τ : ℝ) (r : ℕ) (χ : Z → F → ℝ) (p : Y → F)
    (ν : Y → ℝ) (U : X → Y → ℝ) :
    TestData J X Y Unit (Z × Z × Finset J) where
  ν := fun _ => ν
  U := U
  D₀ := regularChoices J a τ r
  T := ∅
  S := fun d _ => d.2.2
  f := regularField χ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markData (a : I → Z → ℝ) (τ : ℝ) (r : ℕ) (χ : Z → F → ℝ) (p : Y → F)
    (ν : H → Y → ℝ) (U : X → Y → ℝ) (f : (J → X) → (H → Y) → ℝ) (T : Finset J) :
    TestData J X Y H (Z × (H → Finset J)) where
  ν := ν
  U := U
  D₀ := markedChoices J H a τ r
  T := T
  S := Prod.snd
  f := markedField χ p f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reg_valid (a : I → Z → ℝ) (τ : ℝ) (r : ℕ) (χ : Z → F → ℝ) (p : Y → F)
    (ν : Y → ℝ) (U : X → Y → ℝ)
    (hχ : ∀ z x, |χ z x| = 1) (hν : ∀ y, 0 ≤ ν y) (hn : ∑ y, ν y = 1)
    (hu : ∀ x y, |U x y| ≤ 1) : (regData J a τ r χ p ν U).Valid := by
  exact ⟨fun _ => hν, fun _ => hn, hu, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ => (hχ _ _).le⟩
omit [AddCommGroup Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_valid (a : I → Z → ℝ) (τ : ℝ) (r : ℕ) (χ : Z → F → ℝ) (p : Y → F)
    (ν : H → Y → ℝ) (U : X → Y → ℝ) (f : (J → X) → (H → Y) → ℝ) (T : Finset J)
    (hχ : ∀ z x, |χ z x| = 1) (hν : ∀ h y, 0 ≤ ν h y) (hn : ∀ h, ∑ y, ν h y = 1)
    (hu : ∀ x y, |U x y| ≤ 1) (hf : ∀ x y, |f x y| ≤ 1)
    (ht : ∀ i ∉ T, ∀ x u y, f (update x i u) y = f x y) :
    (markData a τ r χ p ν U f T).Valid := by
  refine ⟨hν,hn,hu,?_,?_⟩
  · intro d _ i hi x u y
    simp only [markData, markedField, ht i hi]
  · intro d _ x y
    simp only [markData, markedField, abs_mul, Finset.abs_prod, hχ, prod_const_one, mul_one]
    exact hf x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reg_relations (a : I → Z → ℝ) (τ : ℝ) (r : ℕ) (χ : Z → F → ℝ) (p : Y → F)
    (ν : Y → ℝ) (U : X → Y → ℝ)
    (hχ : ∀ z x, |χ z x| = 1) (hn : ∑ y, ν y = 1) (hτ : τ < 1)
    (x : J → X) (v : Finset J → Z)
    (hv : ∀ A : Finset J, ∃ b : ℝ, |b| = 1 ∧
      ∀ y, ∏ j ∈ A, U (x j) y = b * χ (v A) (p y)) :
    ∀ A : Finset J, A.card ≤ 2*r → ∀ z ∈ large a τ, ∀ w ∈ large a τ,
      v A = z + w → A ∈ (regData J a τ r χ p ν U).A τ x := by
  intro A hA z hz w hw hzw
  let d : Z × Z × Finset J := (z,w,A)
  have hm : d ∈ regularChoices J a τ r :=
    mem_product.mpr ⟨hz, mem_product.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, hA⟩⟩⟩
  obtain ⟨b, hb, he⟩ := hv A
  rw [hzw] at he
  unfold TestData.A family
  refine mem_image.mpr ⟨d, mem_filter.mpr ⟨hm, ?_⟩, ?_⟩
  · exact hτ.trans_eq (regularScore_full χ p hχ ν hn U x d b hb he).symm
  · ext j
    simp [TestData.W, regData, outside, d]
omit [AddCommGroup Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_relations (a : I → Z → ℝ) (τ : ℝ) (r : ℕ) (χ : Z → F → ℝ) (p : Y → F)
    (ν : H → Y → ℝ) (U : X → Y → ℝ) (f : (J → X) → (H → Y) → ℝ) (T : Finset J)
    (x : J → X) :
    ∀ B : H → Finset J, (∀ i, (B i).card ≤ 2*r) → ∀ z ∈ large a τ,
      τ < |Transform.mcoeff ν p χ (fun j => U (x j)) (f x) B z| →
      univ.biUnion B \ T ∈ (markData a τ r χ p ν U f T).A τ x := by
  intro B hB z hz hm
  let d : Z × (H → Finset J) := (z,B)
  have hd : d ∈ markedChoices J H a τ r :=
    mem_product.mpr ⟨hz, Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _, hB i⟩⟩
  unfold TestData.A family
  refine mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, ?_⟩, rfl⟩
  change τ < |score ν U d.2 (markedField χ p f d) x|
  rw [markedScore]
  have he : Transform.mcoeff ν p χ (fun j => U (x j)) (f x) B z =
      ∑ y : H → Y, joint ν y * f x y * ∏ h, (χ d.1 (p (y h)) *
        ∏ j ∈ d.2 h, U (x j) (y h)) := by
    unfold Transform.mcoeff
    refine sum_congr rfl fun y _ => ?_
    simp only [joint, d, prod_mul_distrib]
    ring
  rwa [← he]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumRelations
section SourceMarkedTests
namespace Bounty.Regular82.MarkedQC
open Spectrum Real
open scoped Classical
noncomputable section
variable {I J Λ X Y Z F : Type} [Fintype I] [Fintype J] [Fintype Λ] [Fintype Z]
  [AddCommGroup Z] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def suite (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : Y → F) (ν : I → Y → ℝ)
    (U : X → Y → ℝ) (i₀ : I) (tests : Λ → Query J I X Y)
    (τ : ℝ) (r h u : ℕ) (η ρ L : ℝ) : Checks J X :=
  let reg := (regData J a τ r χ p (ν i₀) U).checks τ h u
  let marks := fun l : Λ => (markData a τ r χ p (fun i : ↥(tests l).idx => ν i.val) U
    (tests l).f (tests l).T).checks τ h u
  reg.join ((Checks.all marks).join (farChecks J ν χ p U η ρ L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_good {a : I → Z → ℝ} {χ : Z → F → ℝ} {p : Y → F} {ν : I → Y → ℝ}
    {U : X → Y → ℝ} {i₀ : I} {tests : Λ → Query J I X Y}
    {τ : ℝ} {r h u : ℕ} {η ρ L : ℝ} {x : J → X} :
    (suite a χ p ν U i₀ tests τ r h u η ρ L).good x ↔
      (regData J a τ r χ p (ν i₀) U).Good τ h u x ∧
      (∀ l, (markData a τ r χ p (fun i : ↥(tests l).idx => ν i.val) U
        (tests l).f (tests l).T).Good τ h u x) ∧
      ¬ farBad ν χ p U (tiltChoices J (Fintype.card I) ρ) (η*L)
        (exp (-(log L)^27) / 2) x :=
  Iff.rfl
end
end Bounty.Regular82.MarkedQC
end SourceMarkedTests
section SourceSupport82Safe
namespace Bounty.Regular82.Support82.Budget
open Finset Real Spectrum MarkedQC Function
open scoped Classical
noncomputable section
variable {I J Z H Y X F : Type} [Fintype I] [Fintype J] [Fintype Z] [AddCommGroup Z]
  [Fintype H] [Fintype Y] [Fintype X]
  {A ξ δ L R d : ℝ} {g u r h z : ℕ} {μ : J → X → ℝ}
  (b : Budget A ξ δ L g u r)
include b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reg_safe (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : Y → F) (ν : Y → ℝ) (U : X → Y → ℝ)
    (ht : (Fintype.card I : ℝ) ≤ L) (hm : ∀ i, ∑ w, |a i w|^g ≤ exp (ξ * L / 100))
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L))) (hden : d ≤ ξ * L)
    (hχ : ∀ w x, |χ w x| = 1) (hν : ∀ y, 0 ≤ ν y) (hn : ∑ y, ν y = 1)
    (hu : ∀ x y, |U x y| ≤ 1) (hμ : Tilt.Law μ)
    (hop : ∀ j, op (μ j) ν U R) (hz : h + 1 ≤ z) :
    let τ := exp (-(δ * L))
    ((regData J a τ r χ p ν U).checks τ h u).Safe μ d
      (exp (-(ξ * L) / 2)) (exp (-6 * (A * L) - ξ * L)) z := by
  intro τ
  obtain ⟨hp, hq⟩ := b.regular_cost a ht hm hk hR hr hden
  exact TestData.safe (reg_valid (J := J) a τ r χ p ν U hχ hν hn hu) hμ hR (exp_pos _)
    (fun j _ => hop j) (by simp only [regData, card_empty]; omega) hp hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_safe (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : Y → F)
    (ν : H → Y → ℝ) (U : X → Y → ℝ) (f : (J → X) → (H → Y) → ℝ) (T : Finset J)
    (ht : (Fintype.card I : ℝ) ≤ L) (hm : ∀ i, ∑ w, |a i w|^g ≤ exp (ξ * L / 100))
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L) (hH : Fintype.card H ≤ 3)
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L))) (hden : d ≤ ξ * L)
    (hχ : ∀ w x, |χ w x| = 1) (hν : ∀ i y, 0 ≤ ν i y) (hn : ∀ i, ∑ y, ν i y = 1)
    (hu : ∀ x y, |U x y| ≤ 1) (hμ : Tilt.Law μ)
    (hop : ∀ j i, op (μ j) (ν i) U R) (hz : h + 1 ≤ z) (hT : T.card ≤ 2)
    (hf : ∀ x y, |f x y| ≤ 1)
    (hloc : ∀ i ∉ T, ∀ x v y, f (update x i v) y = f x y) :
    let τ := exp (-(δ * L))
    ((markData a τ r χ p ν U f T).checks τ h u).Safe μ d
      (exp (-(ξ * L) / 2)) (exp (-6 * (A * L) - ξ * L)) z := by
  intro τ
  obtain ⟨hp, hq⟩ := b.marked_cost a ht hm hk hH hR hr hden
  exact TestData.safe (mark_valid a τ r χ p ν U f T hχ hν hn hu hf hloc) hμ hR (exp_pos _)
    hop (by change h + T.card ≤ z + 1; omega) hp hq
end
end Bounty.Regular82.Support82.Budget
end SourceSupport82Safe
section SourceMarkedSuite
namespace Bounty.Regular82.MarkedQC
open Spectrum Bounty.Regular82.Tilt Real Support82
open scoped Classical
noncomputable section
variable {I J Λ X Y Z F : Type} [Fintype I] [Fintype J] [Fintype Λ] [Fintype Z]
  [AddCommGroup Z] [Fintype Y]
variable [Fintype X] {A ξ δ L R d η ρ : ℝ} {g u r h z : ℕ} {μ : J → X → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_decision {H D : Type} [Fintype H] {τ p q : ℝ}
    {t : TestData J X Y H D} (hs : (t.checks τ h u).Safe μ d p q z)
    (e : DecidableEq H) :
    letI : DecidableEq H := e
    (t.checks τ h u).Safe μ d p q z := by
  have he : e = Classical.typeDecidableEq H := Subsingleton.elim _ _
  subst e
  exact hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_safe (b : Budget A ξ δ L g u r)
    (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : Y → F) (ν : I → Y → ℝ)
    (U : X → Y → ℝ) (i₀ : I) (tests : Λ → Query J I X Y)
    (ht : (Fintype.card I : ℝ) ≤ L) (hm : ∀ i, ∑ w, |a i w|^g ≤ exp (ξ * L / 100))
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L))) (hden : d ≤ ξ * L)
    (hχ : ∀ w x, |χ w x| = 1) (hν : Law ν)
    (hu : ∀ x y, |U x y| = 1) (hμ : Law μ)
    (hop : ∀ j i, op (μ j) (ν i) U R) (hz : h + 1 ≤ z)
    (hc : (Fintype.card Λ : ℝ) + 1 ≤ exp (ξ * L / 4))
    (hK : 1 ≤ A * L) (hρ : ρ ≤ 1/2)
    (hf : FarCost A ξ η ρ L (Fintype.card I) (Fintype.card J) (Fintype.card Z)
      (tiltChoices J (Fintype.card I) ρ).card) :
    (suite a χ p ν U i₀ tests (exp (-(δ*L))) r h u η ρ L).Safe μ d
      (exp (-((ξ / (4*A)) * (A*L)))) (exp (-4*(A*L))) z := by
  let τ := exp (-(δ * L))
  have hreg := b.reg_safe a χ p (ν i₀) U ht hm hk hR hr hden hχ
    (hν.nonneg i₀) (hν.total i₀) (fun x y => (hu x y).le) hμ (fun j => hop j i₀) hz
  let marks := fun l : Λ => (markData a τ r χ p (fun i : ↥(tests l).idx => ν i.val) U
    (tests l).f (tests l).T).checks τ h u
  have hmark (l : Λ) : (marks l).Safe μ d
      (exp (-(ξ * L) / 2)) (exp (-6 * (A * L) - ξ * L)) z := by
    let q := tests l
    have hs := b.mark_safe a χ p (fun i : ↥q.idx => ν i.val) U q.f q.T ht hm hk q.arity
      hR hr hden hχ (fun i => hν.nonneg i.val) (fun i => hν.total i.val)
      (fun x y => (hu x y).le) hμ (fun j i => hop j i.val) hz q.hT q.hf q.fixed
    exact change_decision hs (inferInstance : DecidableEq ↥q.idx)
  have hall := Checks.Safe.all hμ hmark
  have hfar := far_safe (z := z) ν χ p U hν hχ hu hop hr hden hρ hf
  refine (Checks.Safe.join hμ hreg (Checks.Safe.join hμ hall hfar)).mono ?_ ?_ le_rfl
  · exact le_trans (le_of_eq (by ring)) (all_local hc b.Apos)
  · exact le_trans (le_of_eq (by ring)) (all_global hc b.ξpos.le b.Lpos.le hK le_rfl)
end
end Bounty.Regular82.MarkedQC
end SourceMarkedSuite
section SourceTiltSuite
namespace Bounty.Regular82.Tilt
open Real Filter Parity MarkedQC Support82
open scoped Classical
noncomputable section
variable {A ξ η ρ D L δ R : ℝ} {g u r : ℕ}
  {C I V Y Z F : Type} [Fintype C] [Fintype I] [Fintype V] [Fintype Y]
  [Fintype Z] [AddCommGroup Z] {base : C → V → ℝ}
  {Λ : (C → ℕ) → Type} [∀ n, Fintype (Λ n)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_trials (b : Budget A ξ δ L g u r) (s : SuiteScale A ξ η ρ D L)
    (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : Y → F) (ν : I → Y → ℝ)
    (U : V → Y → ℝ) (i₀ : I) (tests : ∀ n, Λ n → Query (Pos n) I V Y)
    (hC : 0 < (Fintype.card C : ℝ)) (ht : Fintype.card I = Scale.senders L)
    (ht' : (Fintype.card I : ℝ) ≤ L) (hz : (Fintype.card Z : ℝ) ≤ exp (D*L))
    (hm : ∀ i, ∑ w, |a i w|^g ≤ exp (ξ * L / 100))
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L)))
    (hχ : ∀ w x, |χ w x| = 1) (hν : Law ν) (hu : ∀ x y, |U x y| = 1)
    (hb : Law base) (hop : ∀ j i, Spectrum.op (base j) (ν i) U R)
    (hc : ∀ n, (Fintype.card (Pos n) : ℝ) ≤ 2 * A * L →
      (Fintype.card (Λ n) : ℝ) + 1 ≤ exp (ξ * L / 4)) :
    Trials base (fun n => suite a χ p ν U i₀ (tests n) (exp (-(δ*L))) r (CBS.cutoff A L)
      u η ρ L) (A*L) (A*L / Fintype.card C) ((log (A*L))^(-(80:ℝ)))
      ((log (A*L))^(4*(80:ℝ)+5)) (ξ/(4*A)) := by
  intro n hn
  have hk := suite_count s hC hn
  have hf (J : Type) [Fintype J] (hk' : (Fintype.card J : ℝ) ≤ 2 * A * L) :
      FarCost A ξ η ρ L (Fintype.card I) (Fintype.card J) (Fintype.card Z)
      (Spectrum.tiltChoices J (Fintype.card I) ρ).card := by
    rw [ht]
    exact s.far _ _ _ hk' hz (Spectrum.tilt_card _ _)
  have hv := suite_safe b a χ p ν U i₀ (tests n) ht' hm hk hR hr s.density hχ hν hu
    (lawAt_law hb n) (fun j i => hop j.1 i) s.marks (hc n hk) s.large s.tilt_le (hf (Pos n) hk)
  convert! hv using 1
end
end Bounty.Regular82.Tilt
end SourceTiltSuite
section SourceTiltFinal
namespace Bounty.Regular82.Tilt
open Real Filter Parity MarkedQC Support82
open scoped Classical
noncomputable section
variable {A c ξ η ρ D L δ R : ℝ} {g u r N : ℕ}
  {I V Z F : Type} [Fintype I] [Fintype V] [Fintype Z] [AddCommGroup Z]
  {G : SimpleGraph V} {Q : Bool × Fin N → Set V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_for_moments (b : Budget A ξ δ L g u r) (s : SamplingScale A c ξ η ρ D L N)
    (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : V → F) (ν : I → V → ℝ)
    (U : V → V → ℝ) (i₀ : I)
    (ref : Bool → V → V → ZMod 2) (bank : V → Prop)
    (ht : Fintype.card I = Scale.senders L) (hz : (Fintype.card Z : ℝ) ≤ exp (D*L))
    (hm : ∀ i, ∑ w, |a i w|^g ≤ exp (ξ * L / 100))
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L)))
    (hχ : ∀ w x, |χ w x| = 1) (hν : Law ν) (hu : ∀ x y, |U x y| = 1)
    (hop : ∀ j i, Spectrum.op (Condition.unif (Q j)) (ν i) U R)
    (hs : ∀ i, exp (c*(A*L)) ≤ ((Q i).ncard : ℝ))
    (hact : ∀ i j, i ≠ j → Pool.NormLE (Q i) (Q j) (Pool.actualSign G)
      (exp (-((log (A*L))^(10*(80:ℝ)+20))))) :
    Selected G Q (fun n => suite a χ p ν U i₀
      (Moment.query (I := I) G ref (ordinarySide (n := n)) bank)
      (exp (-(δ*L))) r (CBS.cutoff A L) u η ρ L) A L := by
  have hb := (Condition.tilt_inputs Q hs hact).1
  have ht' : (Fintype.card I : ℝ) ≤ L := by rw [ht]; exact s.sender
  apply s.applyQE V G Q _ hs hact
  refine suite_trials (Λ := fun n => Moment.Test I (Pos n)) b s.toSuiteScale a χ p ν U i₀
    (fun n => Moment.query G ref (ordinarySide (n := n)) bank) s.enough ht ht' hz hm hR hr
    hχ hν hu hb hop ?_
  intro n hk
  rw [Moment.test_card]
  exact s.tests _ _ ht' hk
end
end Bounty.Regular82.Tilt
end SourceTiltFinal
section SourceConditionRef
namespace Bounty.Regular82.Condition
open Real Filter Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gpFraction (L : ℝ) := exp (-(L / log L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def opCost (ξ L : ℝ) := exp (-ξ * L / 4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wordCost (ξ L : ℝ) := exp (-ξ * L / 8)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem countWords (q : ℕ) :
    (Fintype.card (Bank.Word q) : ℝ) = exp ((2 * q) * log 2) := by
  simp only [Bank.Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2:ℝ) * q = ((q*2:ℕ) : ℝ) by push_cast; ring,
    exp_nat_mul, exp_log (by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem countWords_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, (Fintype.card (Bank.Word (width L)) : ℝ) ≤ exp (ξ * L / 16) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), (raw_tendsto 8).eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (64 / ξ)))] with L hL hw he
  have h1 := (le_max_left _ _).trans he
  have h2 := (le_max_right _ _).trans (he.trans (le_self_pow₀ h1 (by decide : 8 ≠ (0:ℕ))))
  have hp : 0 < log L := by linarith
  rw [countWords, exp_le_exp]
  calc
    _ ≤ 2 * (width L : ℝ) * 1 := by
      gcongr
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ 4 * raw L 8 := by linarith only [width_high hw]
    _ ≤ _ := by
      unfold raw
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hξ).mp h2) hL.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_lean {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, L / log L ≤ ξ * L / 32 ∧ 16 ≤ ξ * L / 32 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (512 / ξ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (32 / ξ))] with L hL hL' he
  have hp := (by positivity : 0 < 32 / ξ).trans_le he
  refine ⟨(div_le_iff₀ hp).mpr ?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hξ).mp he) hL.le]
  · linarith only [(div_le_iff₀ hξ).mp hL']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_cost {ξ L : ℝ} (_hξ : 0 < ξ) (_hL : 0 < L)
    (_he : 0 < log L) (h : L / log L ≤ ξ * L / 32) (h' : 16 ≤ ξ * L / 32)
    (hw : (Fintype.card (Bank.Word (width L)) : ℝ) ≤ exp (ξ * L / 16)) :
    4 * opCost ξ L ≤ wordCost ξ L * √((gpFraction L / 2) * (gpFraction L / 2)) ∧
    opCost ξ L ≤ wordCost ξ L * √((gpFraction L / 8) *
      ((1 - wordCost ξ L) / Fintype.card (Bank.Word (width L)))) := by
  have ea : 0 < gpFraction L := exp_pos _
  have eb : 0 < wordCost ξ L := exp_pos _
  have ez : wordCost ξ L ≤ 1/2 := by
    unfold wordCost
    rw [show -ξ * L / 8 = -(ξ * L / 8) by ring, exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [add_one_le_exp (ξ*L/8)]
  have e16 : 16 ≤ exp (ξ * L / 32) := by linarith [add_one_le_exp (ξ*L/32)]
  have hs : 16 * wordCost ξ L * Fintype.card (Bank.Word (width L)) ≤ gpFraction L := by
    calc
      _ ≤ exp (ξ*L/32) * wordCost ξ L * exp (ξ*L/16) := by gcongr
      _ ≤ _ := by
        unfold wordCost gpFraction
        rw [← exp_add, ← exp_add, exp_le_exp]
        linarith only [h]
  have h0 : opCost ξ L = wordCost ξ L * wordCost ξ L := by
    unfold opCost wordCost
    rw [← exp_add]
    congr 1
    ring
  rw [h0]
  have hc : 1 ≤ (Fintype.card (Bank.Word (width L)) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Bank.Word (width L)) from Fintype.card_pos)
  constructor
  · rw [Real.sqrt_mul_self (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 16 * wordCost ξ L by positivity)
    have h2 : 4 * wordCost ξ L ≤ gpFraction L / 2 := by linarith only [hs,h1,eb]
    linarith only [mul_le_mul_of_nonneg_left h2 eb.le]
  · apply mul_le_mul_of_nonneg_left _ eb.le
    apply Real.le_sqrt_of_sq_le
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h2 : wordCost ξ L ^ 2 ≤ wordCost ξ L := by nlinarith
    calc
      _ ≤ wordCost ξ L * Fintype.card (Bank.Word (width L)) := by gcongr
      _ ≤ gpFraction L / 8 * (1 / 2) := by linarith only [hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end
end Bounty.Regular82.Condition
end SourceConditionRef
section SourceConditionSizes
namespace Bounty.Regular82.Condition
open Real Filter Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sideSize (σ L : ℝ) := exp (L * (1 - σ / 64))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gpSize (σ L : ℝ) := exp (L * (1 - σ / 32))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def classSize (A L : ℝ) := exp ((1/(2*A)) * (A*L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def qeBound (A L : ℝ) := exp (-((log (A*L))^(10*(80:ℝ)+20)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sides_size {A σ : ℝ} (hA : 1 ≤ A) (hs : 0 < σ) (hs' : σ < 1/4) :
    ∀ᶠ L : ℝ in atTop, gpSize σ L ≤ sideSize σ L / 8 ∧
      classSize A L ≤ gpFraction L / 8 * sideSize σ L ∧ exp (L/2) ≤ sideSize σ L := by
  filter_upwards [eventually_ge_atTop (64:ℝ), eventually_ge_atTop (512/σ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 8)] with L hL hL' he
  have hl : 0 < L := by linarith
  have ha := zero_lt_one.trans_le hA
  have hm : L / log L ≤ L / 8 := div_le_div_of_nonneg_left hl.le (by norm_num) he
  have hn : 8 ≤ exp 8 := by linarith [add_one_le_exp (8:ℝ)]
  have h : L * σ ≤ L / 4 := by linarith only [mul_le_mul_of_nonneg_left hs'.le hl.le]
  unfold sideSize gpSize classSize gpFraction
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [(div_le_iff₀ hs).mp hL']
  · rw [div_mul_eq_mul_div (exp (-(L / log L))), le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp,
      show (1 / (2*A)) * (A*L) = L / 2 by field_simp]
    linarith only [h,hm,hL]
  · rw [exp_le_exp]
    linarith only [h,hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nClass_bound :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, N ≤ ⌈(log L)^(83:ℝ)⌉₊ → (N : ℝ) ≤ L := by
  filter_upwards [(raw_tendsto 83).eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with L h he
  intro N hN
  have he' : 0 < log L := by linarith
  unfold raw at h
  have hm := (le_div_iff₀ (by positivity)).mp h
  have hc : (N : ℝ) ≤ (⌈(log L)^(83:ℝ)⌉₊ : ℝ) := by exact_mod_cast hN
  rw [show (83:ℝ) = (↑(83:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hc
  linarith only [hc,hm,one_le_pow₀ he (n := 83),
    Nat.ceil_lt_add_one (by positivity : 0 ≤ (log L)^83)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_bound :
    ∀ᶠ L : ℝ in atTop, 0 < senders L ∧ (senders L : ℝ) ≤ L := by
  filter_upwards [senders_tendsto.eventually (eventually_gt_atTop 0),
    tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    (raw_tendsto 24).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop (0 : ℝ)] with L ht he hr hL
  have h : 2 ≤ (log L)^24 := he.trans (le_self_pow₀ (by linarith) (by decide))
  have h' : raw L 24 ≤ L / 2 := div_le_div_of_nonneg_left hL.le (by norm_num) h
  exact ⟨ht,by linarith only [senders_high hr,h']⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_penalty :
    ∀ᶠ L : ℝ in atTop, exp (-√L) ≤ 1/16 := by
  filter_upwards [eventually_ge_atTop (256:ℝ)] with L hL
  have hs : 16 ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (√L)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gp_comparison {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop,
      exp (-((log L)^(1100:ℝ))) ≤ qeBound A L ∧
      3 * exp (-(log L)^1098 / 8) ≤ qeBound A L := by
  filter_upwards [Tilt.eventually_op hA,
    tendsto_log_atTop.eventually (eventually_ge_atTop 64)] with L ht he
  have h1 : 1 ≤ log L := by linarith
  have h2 : 1 ≤ (log L) ^ 840 := one_le_pow₀ h1
  have h3 : (log L) ^ 840 * 64 ≤ (log L)^1098 :=
    (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ (log L)^840)).trans
      ((pow_succ _ _).symm.le.trans (pow_le_pow_right₀ h1 (by decide)))
  have hr : exp (-((log L)^840)) ≤ qeBound A L := by
    norm_num at ht
    unfold qeBound
    norm_num
    exact ht
  constructor
  · refine le_trans ?_ hr
    rw [exp_le_exp, neg_le_neg_iff,
      show (1100:ℝ) = (↑(1100:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_right₀ h1 (by decide)
  · have h4 : 3 ≤ exp 2 := by linarith [add_one_le_exp (2:ℝ)]
    refine (mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans (le_trans ?_ hr)
    rw [← exp_add, exp_le_exp]
    linarith only [h2,h3]
end
end Bounty.Regular82.Condition
end SourceConditionSizes
section SourceConditionSmall
namespace Bounty.Regular82.Condition
open Real Filter Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def alpha (L : ℝ) := exp (-(log L)^1098)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def theta (L : ℝ) := exp (-(log L)^1098 / 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def column (L : ℝ) := exp (-(log L)^1098 / 4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tiny (L : ℝ) := exp (-(log L)^1098 / 8)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prior (L : ℝ) := exp (-(log L)^1099)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def momentLimit (L : ℝ) := ((1/5000:ℝ) * width L)^2 / 128
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_power_le (c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, (log L)^k ≤ c * L := by
  filter_upwards [(raw_tendsto k).eventually (eventually_ge_atTop (1/c)),
    tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with L hl he
  unfold raw at hl
  linarith only [(div_le_div_iff₀ hc (pow_pos he k)).mp hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_tiny : ∀ᶠ L : ℝ in atTop, tiny L ≤ 1 / (64 * L^2) := by
  filter_upwards [eventually_ge_atTop (8:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 32)] with L hL he
  have hp : 0 < L := by linarith
  have hp' : 1 ≤ log L := by linarith
  have hh : 32 * log L ≤ log L ^ 1098 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (he.trans (le_self_pow₀ hp' (by decide))) (by linarith)
  calc
    _ ≤ exp (-(4 * log L)) := exp_le_exp.mpr (by linarith)
    _ = 1 / L^4 := by
      rw [exp_neg, one_div, show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hp]
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      calc
        _ ≤ L^2 * L^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_small {L : ℝ} (h : 4 ≤ log L) :
    prior L ≤ alpha L * tiny L ∧ prior L ≤ theta L / 32 := by
  have h1 : 1 ≤ log L := by linarith
  have hp : 4 ≤ log L ^ 1098 := h.trans (le_self_pow₀ h1 (by decide))
  have h2 : 4 * log L ^ 1098 ≤ log L ^ 1099 := by
    rw [pow_succ' (log L) 1098]
    exact mul_le_mul_of_nonneg_right h (by linarith)
  constructor
  · unfold prior alpha tiny
    rw [← exp_add, exp_le_exp]
    linarith
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32)]
    have hl : (32:ℝ) ≤ exp 10 := by
      have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show 2 ≤ exp 1 by linarith [add_one_le_exp (1:ℝ)]) 10
      rw [← exp_nat_mul] at hx
      norm_num at hx
      linarith
    unfold prior theta
    calc
      _ ≤ exp (-(log L)^1099) * exp 10 := by gcongr
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem variance_fits :
    ∀ᶠ L : ℝ in atTop, 0 < momentLimit L ∧
      (senders L : ℝ)^2 + (senders L : ℝ)^3 * (8 * ((log L)^4 / L)) ≤ momentLimit L / 8 := by
  filter_upwards [variance_small 8 ((1/5000)^2 / (128*8)) (by norm_num) (by norm_num),
    width_tendsto.eventually (eventually_gt_atTop 0)] with L hv hw
  unfold momentLimit
  exact ⟨by positivity, hv.trans_eq (by ring)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem word_factor {t : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (h : (t:ℝ) * δ ≤ 1/2) :
    (1 + δ)^t ≤ (2 : ℝ) := by
  calc
    _ ≤ (exp δ)^t := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using add_one_le_exp δ) _
    _ = exp (t * δ) := (exp_nat_mul _ _).symm
    _ ≤ exp (1/2) := exp_le_exp.mpr h
    _ ≤ _ := by
      have h' := add_one_le_exp (-(1/2):ℝ)
      rw [exp_neg] at h'
      have hh := mul_le_mul_of_nonneg_right h' (exp_pos (1/2)).le
      rw [inv_mul_cancel₀ (exp_pos _).ne'] at hh
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem risk_factor {t L x η α : ℝ} (hL : 1 ≤ L) (ht : 0 ≤ t) (ht' : t ≤ L)
    (hx : x ≤ η) (hη : 0 ≤ η) (hα : 0 < α) (hc : η ≤ α * (1 / (64 * L ^ 2))) :
    (t^2 * x + 3 * t * η) / α ≤ 1/8 := by
  rw [div_le_iff₀ hα]
  have hp : 0 < L := by linarith
  calc
    _ ≤ L ^ 2 * η + 3 * L ^ 2 * η := by
      refine add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg t) |>.trans ?_) ?_
      · gcongr
      · have h := ht'.trans (le_self_pow₀ hL (by decide : 2 ≠ (0:ℕ)))
        gcongr
    _ = 4 * L ^ 2 * η := by ring
    _ ≤ 4 * L ^ 2 * (α * (1 / (64 * L ^ 2))) := by gcongr
    _ = α / 16 := by field_simp; ring
    _ ≤ _ := by linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem data_factor {t : ℕ} {L δ ξ η H D x f r : ℝ}
    (hL : 1 ≤ L) (ht : (t:ℝ) ≤ L) (hδ : 0 ≤ δ) (hd : δ ≤ 1 / (64 * L^2))
    (hf : f ≤ 1/16) (hξ : 0 ≤ ξ) (he : ξ ≤ 1/32)
    (hr : r ≤ 1/16) (hH : 0 < H) (hD : D ≤ H/8)
    (hx : x ≤ η) (hη : 0 ≤ η) (hc : η ≤ alpha L * (1 / (64 * L ^ 2))) :
    (1 + δ)^t * f + 16 * ξ ^ 2 + 16 * ξ ^ 2 + r + D / H +
      ((t:ℝ)^2 * x + 3 * t * η) / alpha L < 1 := by
  have hp : 0 < L := by linarith
  have hfac : (t:ℝ) * δ ≤ 1/2 := by
    calc
      _ ≤ L * (1 / (64 * L ^ 2)) := by gcongr
      _ = 1 / (64 * L) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hf (pow_nonneg (by positivity : 0 ≤ 1+δ) t)
  have h2 := word_factor hδ hfac
  have h3 := pow_le_pow_left₀ hξ he 2
  have h4 : D / H ≤ 1/8 := (div_le_iff₀ hH).mpr (by linarith)
  have h5 := risk_factor hL (Nat.cast_nonneg t) ht hx hη (exp_pos _) hc
  unfold alpha at *
  linarith only [h1,h2,h3,h4,h5,hr]
end
end Bounty.Regular82.Condition
end SourceConditionSmall
section SourceConditionCaps
namespace Bounty.Regular82.Condition
open Real Filter Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Caps (ξ L : ℝ) : Prop where
  large : 1 ≤ L
  tiny_bound : tiny L ≤ 1 / (64 * L^2)
  flat : wordCost ξ L ≤ 1 / (64 * L^2)
  op : opCost ξ L ≤ 1 / 32
  negligible : wordCost ξ L ≤ tiny L
  edits : prior L ≤ alpha L * (1 / (64 * L^2))
  atoms : (exp (L / 2))⁻¹ ≤ prior L
  trim : 2 * (16 * prior L) ≤ theta L
  trim_again : ∀ n : ℕ, (n:ℝ) ≤ L → 2 * n * theta L ≤ column L
  retained : prior L + alpha L / theta L ≤ 1/8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem theta_eq (L : ℝ) : theta L = column L * column L := by
  unfold theta column
  rw [← exp_add]
  apply congrArg Real.exp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_column (L : ℝ) : √(column L) = tiny L := by
  unfold column tiny
  rw [show -(log L)^1098 / 4 = -(log L)^1098 / 8 + -(log L)^1098 / 8 by ring,
    Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inv_bound {L : ℝ} (hL : 1 ≤ L) : 1 / (64 * L^2) ≤ 1 / (64:ℝ) :=
  one_div_le_one_div_of_le (by norm_num) (by nlinarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem caps_of_growth {ξ L : ℝ} (hL : 1 ≤ L) (he : 4 ≤ log L)
    (hm : (log L)^1099 ≤ (1/2) * L) (hn : (log L)^1099 ≤ ξ / 8 * L)
    (ht : tiny L ≤ 1 / (64 * L^2)) : Caps ξ L := by
  have he' : 1 ≤ log L := by linarith
  have hp : 1 ≤ (log L)^1099 := one_le_pow₀ he'
  have h := prior_small he
  have h₁ : wordCost ξ L ≤ prior L := exp_le_exp.mpr (by linarith only [hn])
  have h₂ : opCost ξ L ≤ wordCost ξ L := exp_le_exp.mpr (by linarith only [hp,hn])
  have h₃ : prior L ≤ alpha L * (1 / (64 * L^2)) :=
    h.1.trans (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  have hα : alpha L ≤ 1 := exp_le_one_iff.mpr (by
    have : 0 ≤ (log L)^1098 := by positivity
    exact neg_nonpos.mpr this)
  have h₄ : prior L ≤ tiny L :=
    h.1.trans (mul_le_of_le_one_left (exp_pos _).le hα)
  have hθ : theta L ≤ column L := exp_le_exp.mpr (by
    have : 0 ≤ (log L)^1098 := by positivity
    linarith only [this])
  have hc : column L ≤ tiny L := exp_le_exp.mpr (by
    have : 0 ≤ (log L)^1098 := by positivity
    linarith only [this])
  have hf := h₁.trans h₄
  have hs := inv_bound hL
  refine ⟨hL, ht, hf.trans ht, ?_, hf, h₃, ?_, ?_, ?_, ?_⟩
  · linarith only [h₂,hf,ht,hs]
  · rw [← exp_neg]; exact exp_le_exp.mpr (by linarith only [hm])
  · linarith only [h.2]
  · intro n hn'
    have hl : 0 < L := by linarith only [hL]
    have hx : 2 * n * column L ≤ 1 := by
      calc
        _ ≤ 2 * L * (1 / (64 * L^2)) := by
          exact mul_le_mul (by gcongr) (hc.trans ht) (exp_pos _).le (by positivity)
        _ = 1 / (32 * L) := by field_simp; norm_num
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [theta_eq, ← mul_assoc]
    exact mul_le_of_le_one_left (exp_pos _).le hx
  · have hαθ : alpha L / theta L = theta L := by
      unfold alpha theta
      rw [← exp_sub]
      apply congrArg Real.exp
      ring
    rw [hαθ]
    linarith only [h₄,ht,hs,hθ,hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_caps {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ L : ℝ in atTop, Caps ξ L := by
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    log_power_le (1/2) (by norm_num) 1099, log_power_le (ξ/8) (by positivity) 1099,
    small_tiny] with L hL he hm hn ht
  exact caps_of_growth hL he hm hn ht
end
end Bounty.Regular82.Condition
end SourceConditionCaps
section SourceConditionScale
namespace Bounty.Regular82.Condition
open Real Filter Scale
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gamma (L : ℝ) := 8 * ((log L)^4 / L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Allowed (A σ ξ L : ℝ) : Prop where
  positive : 0 < senders L
  moment : 0 < momentLimit L
  flat : wordCost ξ L < 1
  budget : ∀ y f : ℝ, sideSize σ L ≤ y → f ≤ 1/16 →
    (1 + wordCost ξ L) ^ senders L * f + 16 * opCost ξ L ^ 2 + 16 * opCost ξ L ^ 2 +
      prior L + ((senders L : ℝ)^2 + (senders L : ℝ)^3 * gamma L) / momentLimit L +
      ((senders L : ℝ)^2 * y⁻¹ + 3 * senders L * prior L) / alpha L < 1
  retained : prior L + alpha L / theta L ≤ 1/8
  class_bound : classSize A L ≤ gpFraction L / 8 * sideSize σ L
  word_bound : opCost ξ L ≤ wordCost ξ L * √((gpFraction L / 8) *
    ((1 - wordCost ξ L) / Fintype.card (Bank.Word (width L))))
  gp_norm : exp (-((log L)^(1100:ℝ))) ≤ qeBound A L
  classes : ∀ N : ℕ, N ≤ ⌈(log L)^(83:ℝ)⌉₊ →
    ClassBudget N (sideSize σ L) (gpSize σ L) (gpFraction L) (opCost ξ L)
      (prior L) (theta L) (column L) (wordCost ξ L) (qeBound A L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_allowed {A σ ξ : ℝ} (hA : 1 ≤ A) (hs : 0 < σ)
    (hs' : σ < 1/4) (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, Allowed A σ ξ L := by
  filter_upwards [eventually_caps hξ, sides_size hA hs hs', sender_bound, variance_fits,
    countWords_le hξ, ratio_lean hξ, nClass_bound, gp_comparison hA,
    tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with L hc hsize ht hv
      hw hr hn hg he
  have hl := zero_lt_one.trans_le hc.large
  have hr' := restrict_cost hξ hl he hr.1 hr.2 hw
  have hf : wordCost ξ L < 1 := lt_of_le_of_lt (hc.flat.trans (inv_bound hc.large)) (by norm_num)
  refine ⟨ht.1,hv.1,hf,?_,hc.retained,hsize.2.1,hr'.2,hg.1,?_⟩
  · intro y f hy hgood
    have ha : y⁻¹ ≤ prior L := by
      have he' := hsize.2.2.trans hy
      have h := one_div_le_one_div_of_le (exp_pos _) he'
      rw [one_div,one_div] at h
      exact h.trans hc.atoms
    have hp : prior L ≤ 1/16 := by
      have hα : alpha L ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h := hc.edits.trans
        (mul_le_of_le_one_left (by positivity) hα)
      exact (h.trans (inv_bound hc.large)).trans (by norm_num)
    exact data_factor hc.large ht.2 (exp_pos _).le hc.flat hgood (exp_pos _).le hc.op
      hp hv.1 hv.2 ha (exp_pos _).le hc.edits
  · intro N hN
    refine ⟨exp_pos _,hsize.1,exp_pos _,(exp_pos _).le,(exp_pos _).le,
      exp_pos _,hc.trim,exp_pos _,hc.trim_again N (hn N hN),(exp_pos _).le,hr'.1,?_⟩
    rw [sqrt_column]
    exact le_trans (by linarith only [hc.negligible] :
      wordCost ξ L + 2 * tiny L ≤ 3 * tiny L) hg.2
end
end Bounty.Regular82.Condition
end SourceConditionScale
