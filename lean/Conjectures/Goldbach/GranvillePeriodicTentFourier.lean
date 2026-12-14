import Mathlib

lemma granTentZero (K : ℕ) (A : ℤ → ℂ) :
    (∫ z : ℝ in (0:ℝ)..1, ∑ k ∈ Finset.Icc (-(K:ℤ)) (K:ℤ),
      A k * Complex.exp (((2*Real.pi*(k:ℝ)*z:ℝ):ℂ)*Complex.I)) = A 0 := by
  let F (k : ℤ) (z : ℝ) := A k * Complex.exp (((2*Real.pi*(k:ℝ)*z:ℝ):ℂ)*Complex.I)
  rw [intervalIntegral.integral_finsetSum (f:=F) (fun k _ =>
    (by unfold F;fun_prop : Continuous (F k)).intervalIntegrable _ _)]
  rw [Finset.sum_eq_single (0:ℤ)]
  · simp [F]
  · intro k _ hk
    let c : ℂ := (k:ℂ) * (2 * Real.pi * Complex.I)
    have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
    have e : F k = fun z : ℝ => A k * Complex.exp (c*z) := by
      funext z
      unfold F c
      push_cast
      ring_nf
    rw [e,intervalIntegral.integral_const_mul,integral_exp_mul_complex hc]
    simp [c,Complex.exp_int_mul_two_pi_mul_I]
  · simp

lemma granTentApprox (W : ℝ → ℝ) (cont : Continuous W) (per : Function.Periodic W 1)
    (granTentZero : ∀ (K : ℕ) (A : ℤ → ℂ),
      (∫ z : ℝ in (0:ℝ)..1, ∑ k ∈ Finset.Icc (-(K:ℤ)) (K:ℤ),
        A k * Complex.exp (((2*Real.pi*(k:ℝ)*z:ℝ):ℂ)*Complex.I)) = A 0) :
    let μ : ℝ := intervalIntegral W 0 1 MeasureTheory.volume
    ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (A : ℤ → ℂ),
      ‖A 0 - (μ : ℂ)‖ ≤ ε ∧ ∀ z : ℝ,
        ‖(W z : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          A k * Complex.exp (((2 * Real.pi * (k : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤ ε := by
  classical
  intro μ ε hε
  have p : Function.Periodic (fun x => (W x : ℂ)) 1 := fun x => by simp [per x]
  let F : C(UnitAddCircle, ℂ) :=
    ⟨p.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp cont)⟩
  let S := Submodule.span ℂ (Set.range (@fourier 1))
  have h : F ∈ closure (S : Set C(UnitAddCircle, ℂ)) := by
    change F ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,b⟩ := Metric.mem_closure_iff.mp h ε hε
  obtain ⟨a,e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (show g ∈ S from hg)
  let K := a.support.sup Int.natAbs
  let I := Finset.Icc (-(K:ℤ)) (K:ℤ)
  have sub : a.support ⊆ I := by
    intro k hk
    have t : k.natAbs ≤ K := Finset.le_sup (f:=Int.natAbs) hk
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have eq : g = ∑ k ∈ I, a k • (@fourier 1 k) := by
    rw [← e,Finsupp.sum]
    apply Finset.sum_subset sub
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,zero_smul]
  let G (z : ℝ) := ∑ k ∈ I, a k * Complex.exp
    (((2 * Real.pi * (k : ℝ) * z : ℝ) : ℂ) * Complex.I)
  have error (z : ℝ) : ‖(W z : ℂ) - G z‖ ≤ ε := by
    have t := (F-g).norm_coe_le_norm (z : UnitAddCircle)
    rw [dist_eq_norm] at b
    have r := t.trans b.le
    rw [ContinuousMap.sub_apply,eq,ContinuousMap.sum_apply] at r
    have w : F z = (W z : ℂ) := rfl
    rw [w] at r
    have ge : G z = ∑ k ∈ I, (a k • (@fourier 1 k)) (z : UnitAddCircle) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ContinuousMap.smul_apply,smul_eq_mul,fourier_coe_apply]
      push_cast
      ring_nf
    rwa [ge]
  refine ⟨K,a,?_,error⟩
  have cG : Continuous G := by unfold G; fun_prop
  have cW : Continuous (fun x => (W x:ℂ)) := Complex.continuous_ofReal.comp cont
  have m : (μ : ℂ) = ∫ z in (0:ℝ)..1, (W z : ℂ) := intervalIntegral.integral_ofReal.symm
  have n : (∫ z in (0:ℝ)..1, G z) = a 0 := granTentZero K a
  rw [norm_sub_rev,m,← n,← intervalIntegral.integral_sub
    (cW.intervalIntegrable _ _) (cG.intervalIntegrable _ _)]
  have z := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (f:=fun z => (W z : ℂ)-G z) (fun x _ => error x)
  simpa using z

theorem Conjectures.Goldbach.GranvillePeriodicTentFourier : (by
  classical
  exact ∀ H : ℕ, 5 ≤ H →
    let W := fun (t : ℝ) =>
      max (0 : ℝ) (min 1 (2 - H * |t - ((⌊t + 1 / 2⌋ : ℤ) : ℝ)|))
    Continuous W ∧ Function.Periodic W 1 ∧
    (∀ z : ℝ, 0 ≤ W z ∧ W z ≤ 1) ∧
    (∀ (z : ℝ) (m : ℤ), |z - (m : ℝ)| ≤ 1 / (H : ℝ) → W z = 1) ∧
    (∀ z : ℝ, (∀ m : ℤ, 2 / (H : ℝ) ≤ |z - (m : ℝ)|) → W z = 0) ∧
    let μ : ℝ := intervalIntegral W 0 1 MeasureTheory.volume
    0 ≤ μ ∧ μ ≤ 4 / (H : ℝ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (A : ℤ → ℂ),
      ‖A 0 - (μ : ℂ)‖ ≤ ε ∧ ∀ z : ℝ,
        ‖(W z : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          A k * Complex.exp (((2 * Real.pi * (k : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤ ε) := by
  classical
  intro H hH W
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let D (x : ℝ) := |x - (round x : ℝ)|
  have dc : Continuous D := by
    have side (x y : ℝ) : D x - D y ≤ |x-y| := by
      have a := round_le x (round y)
      have b := abs_add_le (x-y) (y-(round y : ℝ))
      rw [sub_add_sub_cancel] at b
      unfold D
      linarith
    have l : LipschitzWith 1 D := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
      exact ⟨side x y,by rw [abs_sub_comm]; exact side y x⟩
    exact l.continuous
  have rep (x : ℝ) : W x = max 0 (min 1 (2 - H * D x)) := by
    simp only [W,D,round_eq]
  have cont : Continuous W := by
    rw [show W = fun x => max 0 (min 1 (2 - H * D x)) from funext rep]
    exact continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul dc)))
  have per : Function.Periodic W 1 := by
    intro z
    rw [rep,rep]
    simp [D,round_add_one]
  have rng (z : ℝ) : 0 ≤ W z ∧ W z ≤ 1 := by
    rw [rep]
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have vanish (z : ℝ) (hz : ∀ m : ℤ, 2 / (H : ℝ) ≤ |z - (m : ℝ)|) : W z = 0 := by
    have u : 2 ≤ D z * H := (div_le_iff₀ hp).mp (hz (round z))
    rw [rep,max_eq_left ((min_le_right _ _).trans (by nlinarith : 2-H*D z ≤ 0))]
  refine ⟨cont,per,rng,?_,vanish,?_⟩
  · intro z m hz
    have u : D z * H ≤ 1 := (le_div_iff₀ hp).mp ((round_le z m).trans hz)
    rw [rep,min_eq_left (by nlinarith : (1:ℝ) ≤ 2-H*D z),max_eq_right zero_le_one]
  dsimp only
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun z _ => (rng z).1),?_,?_⟩
  · let t := 2 / (H : ℝ)
    have tp : 0 ≤ t := by unfold t; positivity
    have th : t ≤ 1-t := by
      have ht : t ≤ 1/2 := (div_le_iff₀ hp).mpr (by
        have hh : (5:ℝ) ≤ H := by exact_mod_cast hH
        linarith)
      linarith
    have bound (a b : ℝ) (hab : a ≤ b) : intervalIntegral W a b MeasureTheory.volume ≤ b-a := by
      have q := intervalIntegral.integral_mono_on hab (cont.intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b) (fun z _ => (rng z).2)
        (μ := MeasureTheory.volume)
      simpa using q
    have middle : intervalIntegral W t (1-t) MeasureTheory.volume = 0 := by
      have e : Set.EqOn W (fun _ => 0) (Set.uIcc t (1-t)) := by
        rw [Set.uIcc_of_le th]
        intro z hz
        apply vanish
        intro m
        change t ≤ _
        rcases le_or_gt m 0 with hm|hm
        · have u : (m:ℝ) ≤ 0 := by exact_mod_cast hm
          exact le_trans (by linarith [hz.1] : t ≤ z-m) (le_abs_self _)
        have u : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        exact le_trans (by linarith [hz.2] : t ≤ -(z-m)) (neg_le_abs _)
      rw [intervalIntegral.integral_congr e]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 t)
      (cont.intervalIntegrable t 1),← intervalIntegral.integral_add_adjacent_intervals
        (cont.intervalIntegrable t (1-t)) (cont.intervalIntegrable (1-t) 1),middle]
    have q : 4 / (H:ℝ) = 2*t := by unfold t; ring
    linarith [bound 0 t tp,bound (1-t) 1 (by linarith)]
  exact granTentApprox W cont per granTentZero
