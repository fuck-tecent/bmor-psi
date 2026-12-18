import Conjectures.TriangleLogSaving.Lc3.FinishLC
import Conjectures.Goldbach.EstermannAlmostAllPolylog

open Filter Finset Asymptotics
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators Topology
namespace LC3
noncomputable section
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem Hpos (M : ℕ) : 0 < H M := by unfold H; positivity
theorem Ht : Tendsto H atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
theorem Nt : Tendsto N atTop atTop := by
  apply tendsto_atTop_mono (fun M => ?_) Ht
  unfold N
  omega
theorem Npos (M : ℕ) : 1 < N M := by have := Hpos M; unfold N; omega
theorem Nhalf (M : ℕ) : N M / 2 = 2*H M := by unfold N; omega
theorem halfNt : Tendsto (fun M => N M / 2) atTop atTop := by
  apply tendsto_atTop_mono (fun M => ?_) Ht
  rw [Nhalf]
  omega

theorem eventually_unit : ∀ᶠ M in atTop, ∀ x ∈ C M, IsUnit ((n M x : ℕ) : ZMod 73) := by
  have ht : Tendsto (fun M => (N M : ℝ)^((23:ℝ)/1000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp Nt)
  filter_upwards [ht.eventually (eventually_ge_atTop (73:ℝ))] with M hM x hx
  rw [isUnit_iff_ne_zero]
  intro h
  have hd : 73 ∣ n M x := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hm := Nat.minFac_le_of_dvd (show 2 ≤ 73 by decide) hd
  have hrough := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have hc : ((n M x).minFac : ℝ) ≤ 73 := by exact_mod_cast hm
  linarith

theorem P_sub_C : ∀ᶠ M in atTop, P M ⊆ C M := by
  refine Eventually.of_forall fun M x hx => ?_
  obtain ⟨hxG, hp⟩ := Finset.mem_filter.mp hx
  have hn : N M < 2*n M x := by rw [show n M x = N M/2+2*x+1 by rfl,Nhalf]; unfold N; omega
  have hfour : 4 ≤ (N M : ℝ) := by
    exact_mod_cast (show 4 ≤ N M by have := Hpos M; unfold N; omega)
  have hs : Real.sqrt (N M) ≤ (N M : ℝ)/2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ (N M : ℝ) by positivity)
    have hs' : 2 ≤ Real.sqrt (N M) := by nlinarith [Real.sqrt_nonneg (N M)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (Real.sqrt_nonneg (N M))]
  have hLt : (N M : ℝ)^((23:ℝ)/1000) ≤ (N M : ℝ)/2 :=
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (N M : ℝ) by linarith)
      (by norm_num : (23:ℝ)/1000 ≤ 1/2)).trans (by simpa [Real.sqrt_eq_rpow] using hs)
  have hn' : (N M : ℝ) < 2 * (n M x : ℝ) := by exact_mod_cast hn
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxG, by rw [hp.minFac_eq]; linarith⟩,
    fun hh => (Finset.mem_sdiff.mp hh).2 hx⟩

theorem theta_ratio : Tendsto (fun n : ℕ => (Chebyshev.theta (n : ℝ) - (n:ℝ))/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨M,_,x₀,hx₀,h⟩ := GoldbachMajorArc.prime_progression_error 1 1 one_pos one_pos
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hr : Tendsto (fun n : ℕ => M * (Real.log n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul hlog.inv_tendsto_atTop
  have hs : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp hcast)
  have hhlim : Tendsto (fun n : ℕ => M * (Real.log n)⁻¹ + 2*(Real.log n / Real.sqrt n))
      atTop (𝓝 0) := by simpa using hr.add ((tendsto_const_nhds (x := (2:ℝ))).mul hs)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hhlim
  filter_upwards [hcast.eventually (eventually_ge_atTop x₀),
    hlog.eventually (eventually_ge_atTop 1)] with n hn hl
  have hp : 0 < (n:ℝ) := lt_trans zero_lt_one (lt_of_lt_of_le hx₀ hn)
  have hp' : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hp
  have hh := h n 1 0 hn (by decide) (by simpa only [Nat.cast_one,Real.rpow_one] using hl)
    (by decide) (by decide)
  have htheta : GoldbachMajorArc.classMass (n+1) 1 0 = Chebyshev.theta (n : ℝ) := by
    simp only [GoldbachMajorArc.classMass, Nat.mod_one, Finset.filter_true,
      GoldbachMajorArc.primeWeight, ← Finset.sum_filter, Chebyshev.theta, Nat.floor_natCast]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨fun ⟨h,hp⟩ => ⟨⟨hp.pos, by omega⟩, hp⟩, fun ⟨⟨_,h⟩,hp⟩ => ⟨by omega,hp⟩⟩
  rw [htheta] at hh
  have hh' : |Chebyshev.theta n - (n:ℝ)| ≤
      M * n * (Real.log n)⁻¹ + 2 * Real.sqrt n * Real.log n := by
    simpa [Nat.totient_one, Real.rpow_neg_one] using hh
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine hh'.trans_eq ?_
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

theorem theta_window : ∀ᶠ M in atTop, (N M : ℝ)/4 ≤
    Chebyshev.theta (N M) - Chebyshev.theta (N M / 2 : ℕ) := by
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp theta_ratio).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/10))
  filter_upwards [Nt.eventually ht, halfNt.eventually ht] with M h1 h2
  simp only [Real.norm_eq_abs] at h1 h2
  have hN : 0 < (N M : ℝ) := by have := Npos M; positivity
  have hh : 0 < (N M / 2 : ℕ) := by rw [Nhalf]; exact Nat.mul_pos (by decide) (Hpos M)
  have hh' : 0 < ((N M / 2 : ℕ) : ℝ) := by exact_mod_cast hh
  have hhalf : ((N M / 2 : ℕ) : ℝ) = (N M : ℝ)/2 := by rw [Nhalf]; unfold N; push_cast; ring
  rw [abs_div, abs_of_pos hN, div_lt_iff₀ hN] at h1
  rw [abs_div, abs_of_pos hh', div_lt_iff₀ hh', hhalf] at h2
  rw [hhalf]
  linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]

theorem P_logsum (M : ℕ) :
    ∑ x ∈ P M, Real.log (n M x) =
    Chebyshev.theta (N M) - Chebyshev.theta (N M / 2 : ℕ) := by
  classical
  let T := (Finset.Ioc (N M/2) (N M)).filter Nat.Prime
  have heq : ∑ x ∈ P M, Real.log (n M x) = ∑ p ∈ T, Real.log p := by
    apply Finset.sum_bij (fun x _ => n M x)
    · intro x hx
      obtain ⟨hxG, hxP⟩ := Finset.mem_filter.mp hx
      have hG := Finset.mem_range.mp hxG
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hxP⟩
      · rw [show n M x = N M/2+2*x+1 by rfl]
        omega
      · rw [show n M x = N M/2+2*x+1 by rfl,Nhalf]
        unfold N
        omega
    · intro x hx y hy hxy
      change N M/2+2*x+1 = N M/2+2*y+1 at hxy
      omega
    · intro p hp
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpLo,hpHi⟩ := Finset.mem_Ioc.mp hpI
      have hH := Hpos M
      have h₀ : N M/2 = 2*H M := Nhalf M
      have h₁ : p ≠ 2 := by omega
      have hodd := hpP.odd_of_ne_two h₁
      obtain ⟨j,hj⟩ := hodd
      refine ⟨j-H M,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,?_⟩
      · unfold N at hpHi
        omega
      · have h : n M (j-H M) = p := by
          rw [show n M (j-H M) = N M/2+2*(j-H M)+1 by rfl,h₀]
          omega
        exact h ▸ hpP
      · rw [show n M (j-H M) = N M/2+2*(j-H M)+1 by rfl,h₀]
        omega
    · intros; rfl
  rw [heq]
  have hle : N M/2 ≤ N M := Nat.div_le_self _ _
  have hsplit :
      ((Finset.Ioc 0 (N M / 2)).filter Nat.Prime) ∪ T =
        (Finset.Ioc 0 (N M)).filter Nat.Prime := by
    ext p
    simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  have hdis :
      Disjoint ((Finset.Ioc 0 (N M/2)).filter Nat.Prime) T := by
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₁).1).2
    have h' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₂).1).1
    omega
  simp only [Chebyshev.theta, Nat.floor_natCast]
  rw [← hsplit, Finset.sum_union hdis]
  ring

theorem eventually_count : ∀ᶠ M in atTop,
    (1/4:ℝ)*(N M : ℝ) / Real.log (N M) ≤ (C M).card := by
  filter_upwards [theta_window, P_sub_C] with M hw hsub
  have hN : 0 < Real.log (N M) := Real.log_pos (by exact_mod_cast Npos M)
  have hb : ∑ x ∈ P M, Real.log (n M x) ≤ (P M).card * Real.log (N M) := by
    calc
      _ ≤ ∑ _x ∈ P M, Real.log (N M) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        have hn : 0 < n M x := by unfold n; omega
        have hle : n M x ≤ N M := by rw [show n M x = N M/2+2*x+1 by rfl,Nhalf]; unfold N; omega
        exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hle)
      _ = _ := by simp
  rw [← P_logsum M] at hw
  apply (div_le_iff₀ hN).mpr
  have hcard : ((P M).card : ℝ) ≤ (C M).card := by exact_mod_cast Finset.card_le_card hsub
  exact (by linarith : (1/4:ℝ)*(N M : ℝ) ≤ (P M).card * Real.log (N M)).trans
    (mul_le_mul_of_nonneg_right hcard hN.le)

theorem final_of_tagged
    (tagged : ∀ e : ℝ, 0 < e → ∀ᶠ M : ℕ in atTop,
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 → ∀ a : (Fin (M/B M) → Bool) → Bool,
        ‖∑ x ∈ C M, if a (tag M (B M) x) then χ ((n M x : ℕ) : ZMod 73) else 0‖
          ≤ e*(N M : ℝ)/Real.log (N M)) :
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
      0 < (C M).card ∧
        |(((Finset.univ : Finset (shifts M)).sup fun τ => (S M τ ∩ C M).card : ℕ) : ℝ) /
          (C M).card - 3/72| < ε := by
  intro ε he
  have h : ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧
      0 < (C M).card ∧
        |(((Finset.univ : Finset (shifts M)).sup fun τ => (S M τ ∩ C M).card : ℕ) : ℝ) /
          (C M).card - 3/72| < ε := by
    filter_upwards [eventually_ge_atTop (1:ℕ), eventually_count, eventually_unit,
      tagged (ε*(1/4)/144) (by positivity)] with M h1 hc hu ht
    exact ⟨h1, frozen_step M ε (1/4) he (by norm_num) hc (Npos M) hu ht⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact ⟨m,(hm _ le_rfl).1, fun M hM => (hm M hM).2⟩

/-- The frozen proposition, reduced to the uniform nonprincipal-character estimate. -/
theorem exact_frozen
    (tagged : ∀ e : ℝ, 0 < e → ∀ᶠ M : ℕ in atTop,
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 → ∀ a : (Fin (M/B M) → Bool) → Bool,
        ‖∑ x ∈ C M, if a (tag M (B M) x) then χ ((n M x : ℕ) : ZMod 73) else 0‖
          ≤ e*(N M : ℝ)/Real.log (N M)) :
    open scoped Classical in
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
    let H : ℕ := 2^M
    let N := 4*H
    let G := Finset.range H
    let n := fun x : ℕ => N/2+2*x+1
    let P := G.filter fun x => (n x).Prime
    let R := G.filter fun x => N < (n x).minFac^4
    let a : ℝ := 23/1000
    let C := (G.filter fun x => (N:ℝ)^a < ((n x).minFac:ℝ)) \ (R \ P)
    let B := 2*((⌊(Real.log N)^((1:ℝ)/10)⌋₊ - 1)/2)+1
    let m := M/B
    let tag := fun (x : ℕ) (j : Fin m) =>
     decide (B < 2*((Finset.range B).filter fun i => x.testBit (j.val*B+i) = true).card)
    let Ω := (Finset.univ : Finset ((Fin m → Bool) → Fin 73))
    let S := fun τ : (Fin m → Bool) → Fin 73 => G.filter fun x =>
     (n x + 73 - (τ (tag x)).val) % 73 ∈ ({1,3,5} : Finset ℕ)
    0 < C.card ∧ |(((Ω.sup fun τ => (S τ ∩ C).card) : ℕ):ℝ)/C.card - 3/72| < ε :=
  final_of_tagged tagged

end
end LC3

