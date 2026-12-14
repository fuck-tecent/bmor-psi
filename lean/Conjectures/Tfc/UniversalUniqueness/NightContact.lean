import Conjectures.Tfc.Tf079Part01

-- Low order contact and radial comparison using TF079 Part 01.
noncomputable section
namespace ShellSign

variable {γ a b s t x y : ℝ}

private def slope (γ x : ℝ) := γ * x ^ (γ - 1)

private lemma secant (γ : ℝ) (P : 0 < x) (H : x ≤ y) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ y ^ γ - x ^ γ = slope γ z * (y - x) := by
  rcases H.eq_or_lt with rfl | h
  · exact ⟨x, le_rfl, le_rfl, by simp⟩
  have D (t : ℝ) (ht : x ≤ t) : HasDerivAt (fun r : ℝ => r ^ γ) (slope γ t) t :=
    Real.hasDerivAt_rpow_const (.inl (P.trans_le ht).ne')
  obtain ⟨z, hz, E⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun r hr => (D r hr.1).continuousAt.continuousWithinAt) (fun r hr => D r hr.1.le)
  exact ⟨z, hz.1.le, hz.2.le, by rw [E, div_mul_cancel₀ _ (sub_pos.mpr h).ne']⟩

private lemma chord (G : γ < 0) (P : 0 < s) (H : s ≤ t) (U : t ≤ 1) :
    ∃ k c : ℝ, k ≤ γ ∧ 0 < c ∧ k + c ≤ 1 ∧
      (∀ x : ℝ, s ≤ x → x ≤ t → x ^ γ ≤ k*x+c) ∧
      (∀ x : ℝ, 0 < x → x ≤ s ∨ t ≤ x → k*x+c ≤ x ^ γ) := by
  obtain ⟨z, L, R, E⟩ := secant γ P H
  let k := slope γ z
  let c := s ^ γ - k*s
  have M {u v : ℝ} (p : 0 < u) (h : u ≤ v) : slope γ u ≤ slope γ v :=
    mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos p h (by linarith)) G.le
  have Z := P.trans_le L
  have K : k ≤ γ := by simpa [slope, k] using M Z (R.trans U)
  have C : 0 < c := sub_pos.mpr ((mul_neg_of_neg_of_pos (K.trans_lt G) P).trans
    (Real.rpow_pos_of_pos P γ))
  have A : s ^ γ = k*s+c := by unfold c; ring
  have B : t ^ γ = k*t+c := by change t ^ γ - s ^ γ = k * (t - s) at E; linarith only [A, E]
  have left {u v : ℝ} (p : 0 < u) (h : u ≤ v) (l : v ≤ z) :
      v ^ γ - u ^ γ ≤ k * (v - u) := by
    obtain ⟨r, i, j, e⟩ := secant γ p h
    exact e.trans_le (mul_le_mul_of_nonneg_right (M (p.trans_le i) (j.trans l)) (sub_nonneg.mpr h))
  have right {u v : ℝ} (l : z ≤ u) (h : u ≤ v) : k * (v - u) ≤ v ^ γ - u ^ γ := by
    obtain ⟨r, i, _, e⟩ := secant γ (Z.trans_le l) h
    exact (mul_le_mul_of_nonneg_right (M Z (l.trans i)) (sub_nonneg.mpr h)).trans_eq e.symm
  refine ⟨k, c, K, C, ?_, ?_, ?_⟩
  · have e := right R U
    rw [Real.one_rpow] at e
    linarith only [e, B]
  · intro r l h
    rcases le_total r z with i | i
    · linarith only [A, left P l i]
    · linarith only [B, right i h]
  · intro r p h
    rcases h with i | i
    · linarith only [A, left p i L]
    · linarith only [B, right R i]

variable {n : ℕ} {X f u : Fin n → ℝ}

private lemma endpoints (P : ∀ i, 0 < X i) (A : a = ∑ i, X i * f i) (ha : 1 < a) :
    ∃ i j, i ≤ j ∧ 0 < f i ∧ 0 < f j ∧ ∀ r, 0 < f r → i ≤ r ∧ r ≤ j := by
  let S := Finset.univ.filter fun r => 0 < f r
  have mem (r) : r ∈ S ↔ 0 < f r := by simp [S]
  have E : S.Nonempty := by
    by_contra h
    have H : a ≤ 0 := A.trans_le (Finset.sum_nonpos fun r _ =>
      mul_nonpos_of_nonneg_of_nonpos (P r).le (le_of_not_gt fun e => h ⟨r, (mem r).mpr e⟩))
    exact (zero_lt_one.trans ha).not_ge H
  have I := Finset.min'_mem S E
  have J := Finset.max'_mem S E
  exact ⟨_, _, Finset.min'_le S _ J, (mem _).mp I, (mem _).mp J, fun r h =>
    ⟨Finset.min'_le S _ ((mem _).mpr h), Finset.le_max' S _ ((mem _).mpr h)⟩⟩

private lemma lastPos (hX : StrictMono X) (P : ∀ i, 0 < X i) (U : ∀ i, X i ≤ 1)
    (G : γ < 0) (A : a = ∑ i, X i * f i) (B : b = ∑ i, (X i)^γ * f i)
    (ha : 1 < a) (hab : b < a) (O : ∀ i j, i < j → f i < 0 → 0 < f j → False) : False := by
  obtain ⟨_, j, _, _, J, D⟩ := endpoints P A ha
  have G' : γ - 1 ≤ 0 := by linarith
  let k := (X j) ^ (γ - 1)
  have K : 1 ≤ k := by simpa [k] using Real.rpow_le_rpow_of_nonpos (P j) (U j) G'
  suffices k*a ≤ b from hab.not_ge ((le_mul_of_one_le_left (zero_lt_one.trans ha).le K).trans this)
  rw [A, B, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_assoc]
  rcases lt_trichotomy (f r) 0 with h | h | h
  · have e := le_of_not_gt fun e => O r j e h J
    have l : (X r)^γ ≤ k*X r := by
      rw [← div_le_iff₀ (P r), ← Real.rpow_sub_one (P r).ne']
      exact Real.rpow_le_rpow_of_nonpos (P j) (hX.monotone e) G'
    exact mul_le_mul_of_nonpos_right l h.le
  · simp [h]
  · have l : k*X r ≤ (X r)^γ := by
      rw [← le_div_iff₀ (P r), ← Real.rpow_sub_one (P r).ne']
      exact Real.rpow_le_rpow_of_nonpos (P r) (hX.monotone (D r h).2) G'
    exact mul_le_mul_of_nonneg_right l h.le

private lemma lastNeg (hX : StrictMono X) (P : ∀ i, 0 < X i) (U : ∀ i, X i ≤ 1)
    (G : γ < 0) (A : a = ∑ i, X i * f i) (B : b = ∑ i, (X i)^γ * f i)
    (ha : 1 < a) (hd : γ*(a-1)+1-b < 0)
    (O : ∀ i j k, i < j → j < k → 0 < f i → f j < 0 → 0 < f k → False)
    (F : ∑ i, f i ≤ 1) : False := by
  obtain ⟨i, j, L, I, J, D⟩ := endpoints P A ha
  obtain ⟨k, c, K, C, H, M, N⟩ := chord G (P i) (hX.monotone L) (U j)
  have e : b ≤ k*a+c*(∑ r, f r) := by
    rw [A, B, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_assoc, ← add_mul]
    rcases lt_trichotomy (f r) 0 with h | h | h
    · refine mul_le_mul_of_nonpos_right (N _ (P r) ?_) h.le
      rcases le_or_gt r i with a | a
      · exact Or.inl (hX.monotone a)
      exact Or.inr (hX.monotone (le_of_not_gt fun b => O i r j a b I h J))
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (M _ (hX.monotone (D r h).1)
        (hX.monotone (D r h).2)) h.le
  linarith only [e, H, mul_le_mul_of_nonneg_left F C.le,
    mul_le_mul_of_nonneg_right K (sub_nonneg.mpr ha.le), hd]

theorem exclude (hX : StrictMono X) (P : ∀ i, 0 < X i) (U : ∀ i, X i ≤ 1)
    (G : γ < 0) (A : a = -(∑ i, X i * u i)) (B : b = -(∑ i, (X i)^γ * u i))
    (ha : 1 < a) (hab : b < a) (hd : γ*(a-1)+1-b < 0)
    (signs : (∀ i j, i < j → 0 < u i → u j < 0 → False) ∨
      ((∀ i j k, i < j → j < k → 0 < (-u) i → (-u) j < 0 → 0 < (-u) k → False) ∧
        (∑ i, (-u) i) ≤ 1)) : False := by
  have a' : a = ∑ i, X i * (-u) i := by simp [A]
  have b' : b = ∑ i, (X i)^γ * (-u) i := by simp [B]
  rcases signs with h | ⟨h, t⟩
  · apply lastPos hX P U G a' b' ha hab
    simpa using h
  exact lastNeg hX P U G a' b' ha hd h t

end ShellSign
end

noncomputable section
namespace RankOne
open TF079Planar

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {A : Form V} {d : V →ₗ[ℝ] ℝ} {κ : ℝ} {ψ : V}

theorem tangent (S : ∀ x y, A x y = A y x)
    (T : ∀ x, d x = 0 → 0 ≤ A x x) (N : ∃ h, A h h < 0) :
    IndexOne A ∧ ∀ e, Null A e → d e = 0 := by
  obtain ⟨h, H⟩ := N
  have D : d h ≠ 0 := fun e => H.not_ge (T h e)
  have aux (x : V) (E : A h x = 0) :
      0 ≤ (d h)^2 * A x x + (d x)^2 * A h h := by
    have B := T (d h • x - d x • h) (by rw [map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mul_comm, sub_self])
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, S x h, E] at B
    linarith only [B]
  constructor
  · refine ⟨h, H, fun x E => ?_⟩
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero D)
    linarith only [aux x E, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (d x)) H.le]
  · intro e E
    by_contra he
    have B := aux e ((S h e).trans (E h))
    rw [E e, mul_zero, zero_add] at B
    exact (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero he) H).not_ge B

theorem index (S : ∀ x y, A x y = A y x)
    (P : ∀ x, 0 ≤ A x x + κ*d x*d x) (N : ∃ h, A h h < 0) :
    IndexOne A ∧ ∀ e, Null A e → d e = 0 :=
  tangent S (fun x E => by simpa [E] using P x) N

theorem nonpos (K : 0 < κ) (S : ∀ x y, A x y = A y x)
    (P : ∀ x, 0 ≤ A x x + κ*d x*d x) (N : ∃ h, A h h < 0)
    (E : ∀ x, A ψ x = d x) : 1 + κ*d ψ ≤ 0 := by
  obtain ⟨h, H⟩ := N
  let s := 1 + κ*d ψ
  let y := s • h - (κ*d h) • ψ
  have B : A y y + κ*d y*d y = s^2 * A h h - κ*s*(d h)^2 := by
    simp only [y, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, S h ψ, E]
    unfold s
    ring
  refine le_of_not_gt fun L => ?_
  have Z : s^2 * A h h < κ*s*(d h)^2 :=
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero L.ne') H).trans_le
      (mul_nonneg (mul_pos K L).le (sq_nonneg _))
  exact (sub_neg.mpr Z).not_ge ((P y).trans_eq B)

theorem negative (K : 0 < κ) (S : ∀ x y, A x y = A y x)
    (P : ∀ x, 0 ≤ A x x + κ*d x*d x) (N : ∃ h, A h h < 0)
    (E : ∀ x, A ψ x = d x) (Z : 1 + κ*d ψ ≠ 0) : 1 + κ*d ψ < 0 :=
  (nonpos K S P N E).lt_of_ne Z

theorem polar (S : ∀ x y, A x y = A y x) (P : ∀ x, 0 ≤ A x x + κ*d x*d x)
    {x : V} (H : A x x + κ*d x*d x = 0) (y : V) : A x y + κ*d x*d y = 0 := by
  let q := A y y + κ*d y*d y
  let c := A x y + κ*d x*d y
  have B (t : ℝ) : 0 ≤ q + t*(2*c) := by
    have p := P (y + t • x)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, S y x] at p
    unfold q c
    linarith only [p, congrArg (fun r : ℝ => t^2 * r) H]
  by_contra h
  have b := B (-(q+1)/(2*c))
  rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h)] at b
  linarith only [b]

theorem null (E : ∀ x, A ψ x = d x) (Z : 1 + κ*d ψ ≠ 0)
    (I : ∀ x, Null A x → x = 0) {x : V}
    (H : ∀ y, A x y + κ*d x*d y = 0) : x = 0 := by
  have B : x + (κ*d x) • ψ = 0 := by
    apply I
    intro y
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, E, H]
  have D := congrArg d B
  rw [map_add, map_smul, smul_eq_mul, map_zero] at D
  have F : d x = 0 := (mul_eq_zero.mp (show (1 + κ*d ψ)*d x = 0 by linarith only [D])).resolve_left Z
  simpa [F] using B

theorem strict (S : ∀ x y, A x y = A y x) (P : ∀ x, 0 ≤ A x x + κ*d x*d x)
    (E : ∀ x, A ψ x = d x) (Z : 1 + κ*d ψ ≠ 0)
    (I : ∀ x, Null A x → x = 0) :
    ∀ x, x ≠ 0 → 0 < A x x + κ*d x*d x :=
  fun x X => (P x).lt_of_ne fun h => X (null E Z I (polar S P h.symm))

theorem solve (E : ∀ x, A ψ x = d x) (Z : 1 + κ*d ψ ≠ 0) (y x : V) :
    let z := y - (κ*d y/(1 + κ*d ψ)) • ψ
    A z x + κ*d z*d x = A y x := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, E]
  field_simp
  ring

theorem critical (E : ∀ x, A ψ x = d x) (Z : 1 + κ*d ψ = 0) :
    ψ ≠ 0 ∧ ∀ x, A ψ x + κ*d ψ*d x = 0 := by
  constructor
  · intro h
    simp [h] at Z
  · intro x
    rw [E, ← one_add_mul, Z, zero_mul]

theorem strict_iff (S : ∀ x y, A x y = A y x) (P : ∀ x, 0 ≤ A x x + κ*d x*d x)
    (E : ∀ x, A ψ x = d x) (I : ∀ x, Null A x → x = 0) :
    (∀ x, x ≠ 0 → 0 < A x x + κ*d x*d x) ↔ 1 + κ*d ψ ≠ 0 := by
  refine ⟨fun H Z => ?_, fun Z => strict S P E Z I⟩
  obtain ⟨n, e⟩ := critical E Z
  exact (H ψ n).ne' (e ψ)

section Scale
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {h : X} {v : X →L[ℝ] ℝ}

theorem scale {C B : X → ℝ} {η l : ℝ} (η₀ : η ≠ 0) (B₀ : B h ≠ 0) (l₀ : l ≠ 0)
    (L : l = 2*C h/(η*B h)) (K : κ = 2*(η-1)/(η*(l*B h)))
    (D : HasFDerivAt C v h) (T : HasFDerivAt B ((2/l) • v) h) :
    HasFDerivAt (fun x => 2*C x/(η*B x)) ((-(κ*l)) • v) h := by
  have I := (hasDerivAt_inv (mul_ne_zero η₀ B₀)).comp_hasFDerivAt
    (f := fun x => η*B x) h (T.const_mul η)
  have A : (2*C h) • (-((η*B h)^2)⁻¹ • (η • ((2/l) • v))) +
      (η*B h)⁻¹ • ((2:ℝ) • v) = (-(κ*l)) • v := by
    ext y
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← (eq_div_iff (mul_ne_zero η₀ B₀)).mp L, K]
    field_simp
    ring
  rw [← A]
  exact (D.const_mul 2).mul I

theorem residual {F T : X → W} {l : X → ℝ} {F' T' : X →L[ℝ] W}
    (D : HasFDerivAt F F' h) (E : HasFDerivAt T T' h)
    (L : HasFDerivAt l ((-(κ*l h)) • v) h) :
    HasFDerivAt (fun x => F x - l x • T x)
      (F' - l h • T' + κ • v.smulRight (l h • T h)) h := by
  convert D.sub (L.smul E) using 1
  ext y
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

end Scale
end RankOne
end

noncomputable section
open TF079Planar Filter Topology Metric Finset
namespace ContactShell
variable {n m : ℕ}

def kernel (q a : Vals n) (b : Vals m) : Op m :=
  mix (fun j => free (q j)) a b

lemma moving {s : ℕ → Vals n} {q : Vals n} (hs : Tendsto s atTop (𝓝 q))
    (a : Vals n) (b : Vals m) : Moves (fun l => kernel (s l) a b) (kernel q a b) := by
  intro l hl u v hv
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [kernel, obs_sum, free,Matrix.of_apply]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ => ?_))
  exact (((tendsto_pi_nhds.mp hs j).comp hl).pow _).mul
    (tendsto_const_nhds.mul (tendsto_pi_nhds.mp hv k))

lemma unit_choice {q a : Vals n} {b : Vals m} {t : ℝ}
    (hq : ∀ j, 0 < q j) (hl : ∀ j, q j < 1) (hs : ∀ j, j ≠ 0 → q j < q 0)
    (ha : ∀ j, 0 ≤ a j) (h0 : 0 < a 0) (hb : ∀ i, 0 ≤ b i) (ht : 0 < t)
    (hi : IndexOne (dualForm (kernel q a b) t))
    (hn : ∃ f, Null (dualForm (kernel q a b) t) f ∧ f ≠ 0) :
    ∃ f : Vals m, f ∈ sphere (0:Vals m) 1 ∧ kernel q a b f = t • f ∧ RowNoThree f ∧
      (∑ i, (q 0)⁻¹ ^ i.val * b i * f i) ≤ 0 := by
  obtain ⟨f,hf,hne,hno,hfar⟩ := free_select q a b t hq hl hs ha h0 hb ht hi hn
  let c := ‖f‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hne)
  refine ⟨c • f, ?_, ?_, row_scale hno hc.le, ?_⟩
  · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  · unfold kernel
    rw [map_smul,hf,smul_comm]
  simpa only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm c] using
    mul_nonpos_of_nonneg_of_nonpos hc.le hfar

theorem free_zero (q a : Vals n) (b : Vals m) (t : ℝ)
    (hq : ∀ j, 0 ≤ q j) (hp : 0 < q 0) (hl : ∀ j, q j < 1)
    (hs : ∀ j, j ≠ 0 → q j < q 0)
    (ha : ∀ j, 0 ≤ a j) (h0 : 0 < a 0) (hb : ∀ i, 0 ≤ b i) (ht : 0 < t)
    (hi : IndexOne (dualForm (kernel q a b) t))
    (hn : ∃ f, Null (dualForm (kernel q a b) t) f ∧ f ≠ 0) :
    ∃ f : Vals m, kernel q a b f = t • f ∧ f ≠ 0 ∧ RowNoThree f ∧
      (∑ i, (q 0)⁻¹ ^ i.val * b i * f i) ≤ 0 := by
  obtain ⟨ε,_,ep,et⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let s : ℕ → Vals n := fun r j => max (q j) (min (q 0 / 2) (ε r))
  have hδ (r) : min (q 0 / 2) (ε r) < q 0 :=
    lt_of_le_of_lt (min_le_left ..) (half_lt_self hp)
  have se (r) : s r 0 = q 0 := max_eq_left (hδ r).le
  have sp (r j) : 0 < s r j := lt_max_of_lt_right (lt_min (half_pos hp) (ep r))
  have sl (r j) : s r j < 1 := max_lt (hl j) ((hδ r).trans (hl _))
  have ss (r j) (ne : j ≠ 0) : s r j < s r 0 := by
    rw [se]; exact max_lt (hs _ ne) (hδ r)
  have st : Tendsto s atTop (𝓝 q) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_const_nhds (x:=q j)).max
      ((tendsto_const_nhds (x:=q 0 / 2)).min et)
    rwa [min_eq_right (half_pos hp).le, max_eq_left (hq j)] at h
  have step (r : ℕ) : ∃ l ≥ r, ∃ z : ℝ, dist z t < ε r ∧ ∃ f : Vals m,
      f ∈ sphere (0:Vals m) 1 ∧ kernel (s l) a b f = z • f ∧ RowNoThree f ∧
      (∑ i, (q 0)⁻¹ ^ i.val * b i * f i) ≤ 0 := by
    obtain ⟨l,h,z,hz,d,idx,hn'⟩ := crossing_window (moving st a b)
      (dual_symm (free_mix_symm q a b))
      (fun l => dual_symm (free_mix_symm (s l) a b)) ht hi hn (ep r) r
    refine ⟨l,h,z,d,?_⟩
    simpa only [se] using unit_choice (sp l) (sl l) (ss l) ha h0 hb hz idx hn'
  choose l hl' z hz u hu hmode hrow hfar using step
  have zt : Tendsto z atTop (𝓝 t) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [et.eventually (gt_mem_nhds hδ)] with r hr
    exact (hz r).trans hr
  obtain ⟨f,hf,φ,hφ,hlim⟩ := (isCompact_sphere (0:Vals m) 1).tendsto_subseq hu
  have lt' : Tendsto (l ∘ φ) atTop atTop :=
    (tendsto_atTop_mono (f:=id) hl' tendsto_id).comp hφ.tendsto_atTop
  have hf' : f ≠ 0 := by
    rw [mem_sphere,dist_zero_right] at hf
    exact norm_ne_zero_iff.mp (hf.trans_ne one_ne_zero)
  refine ⟨f,?_,hf',row_closed hlim (fun j => hrow (φ j)),?_⟩
  · exact tendsto_nhds_unique (moving st a b lt' hlim)
      (((zt.comp hφ.tendsto_atTop).smul hlim).congr (fun j => (hmode (φ j)).symm))
  exact le_of_tendsto (tendsto_finsetSum _ (fun i _ =>
    tendsto_const_nhds.mul (tendsto_pi_nhds.mp hlim i))) (Eventually.of_forall fun j => hfar (φ j))

end ContactShell
end

noncomputable section
open TF079Planar Finset
namespace ContactShell

variable {m n : ℕ}

def GoodSide (u : Fin m → ℝ) : Prop :=
    (∀ i j, i < j → 0 < u i → u j < 0 → False) ∨
    ((∀ i j k, i < j → j < k → 0 < (-u) i → (-u) j < 0 → 0 < (-u) k → False) ∧
    ∑ i, (-u) i ≤ 1)

def drop (w : Vals m) (u : Fin m → ℝ) (x : Vals m) (i : Fin m) : ℝ :=
  w i.castSucc * x i.castSucc - w (Fin.last m) * x (Fin.last m) * u i

def put (w : Vals m) (y : Fin m → ℝ) (c : ℝ) : Vals m :=
  fun i => Fin.snoc (α := fun _ => ℝ) y c i / w i

lemma drop_put (w : Vals m) (hw : ∀ i, 0 < w i) (u y : Fin m → ℝ) (c : ℝ) :
    drop w u (put w y c) = fun i => y i - c * u i := by
  funext i
  simp only [drop, put, Fin.snoc_last, Fin.snoc_castSucc,
    mul_div_cancel₀ _ (hw _).ne']

lemma pull_index {B : Form (Fin m → ℝ)} {C : Form (Vals m)}
    {w : Vals m} {u : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (eq : ∀ x y, C x y = B (drop w u x) (drop w u y)) (hi : IndexOne B) :
    IndexOne C ∧ (∃ x, Null C x ∧ x ≠ 0) := by
  obtain ⟨z,hz,h⟩ := hi
  have hz' : drop w u (put w z 0) = z := by rw [drop_put _ hw]; simp
  have hu : drop w u (put w u 1) = 0 := by rw [drop_put _ hw]; ext; simp
  constructor
  · refine ⟨put w z 0, ?_, fun x hx => ?_⟩
    · rwa [eq, hz']
    · rw [eq, hz'] at hx
      rw [eq]
      exact h _ hx
  · refine ⟨put w u 1, fun y => ?_, fun h0 => ?_⟩
    · rw [eq, hu, map_zero, LinearMap.zero_apply]
    have := congrFun h0 (Fin.last m)
    simp [put, (hw _).ne'] at this

lemma drop_null {B : Form (Fin m → ℝ)} {C : Form (Vals m)}
    {w : Vals m} {u : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (eq : ∀ x y, C x y = B (drop w u x) (drop w u y))
    (hinv : ∀ x, Null B x → x = 0) (x : Vals m) (hx : Null C x) :
    ∀ i : Fin m, w i.castSucc * x i.castSucc = w (Fin.last m) * x (Fin.last m) * u i := by
  have h : drop w u x = 0 := by
    apply hinv
    intro y
    have hy : drop w u (put w y 0) = y := by rw [drop_put _ hw]; simp
    rw [← hy, ← eq]; exact hx _
  exact fun i => sub_eq_zero.mp (congrFun h i)

lemma orient {w : Vals m} {u : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (x : Vals m) (hx : x ≠ 0) (no : RowNoThree x)
    (hm : ∑ i, w i * x i ≤ 0)
    (he : ∀ i : Fin m, w i.castSucc * x i.castSucc = w (Fin.last m) * x (Fin.last m) * u i) :
    GoodSide u := by
  let c := w (Fin.last m) * x (Fin.last m)
  have hn : c ≠ 0 := by
    intro hc
    apply hx
    funext i
    apply Fin.lastCases (motive := fun j => x j = (0 : Vals m) j) _ _ i
    · exact (mul_eq_zero.mp hc).resolve_left (hw _).ne'
    intro j
    have z := he j
    change _ = c * _ at z
    rw [hc, zero_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (hw _).ne'
  rcases hn.lt_or_gt with neg|pos
  · right
    have id (j : Fin m) : w j.castSucc * x j.castSucc = (-c) * (-u) j := by
      rw [he, Pi.neg_apply, neg_mul_neg]
    have cp := neg_pos.mpr neg
    have yes (i : Fin m) (h : 0 < (-u) i) : 0 < x i.castSucc :=
      pos_of_mul_pos_right ((id i).symm ▸ mul_pos cp h : 0 < w i.castSucc * x i.castSucc) (hw _).le
    constructor
    · intro i j k ij jk pi nj pk
      have h : w j.castSucc * x j.castSucc < 0 := by rw [id]; exact mul_neg_of_pos_of_neg cp nj
      exact no _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr ij)
        (Fin.castSucc_lt_castSucc_iff.mpr jk) (yes i pi)
        (neg_of_mul_neg_right h (hw _).le) (yes k pk)
    · rw [Fin.sum_univ_castSucc] at hm
      change (∑ i : Fin m, w i.castSucc * x i.castSucc) + c ≤ 0 at hm
      simp_rw [id] at hm
      rw [← mul_sum] at hm
      apply le_of_mul_le_mul_left _ cp
      linarith
  left
  intro i j ij pi nj
  have h : 0 < w i.castSucc * x i.castSucc := by rw [he]; exact mul_pos pos pi
  have g : w j.castSucc * x j.castSucc < 0 := by rw [he]; exact mul_neg_of_pos_of_neg pos nj
  exact no _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr ij) (Fin.castSucc_lt_last j)
    (pos_of_mul_pos_right h (hw _).le) (neg_of_mul_neg_right g (hw _).le)
    (pos_of_mul_pos_right pos (hw _).le)

theorem bordered (q a : Vals n) (b : Vals m) (u : Fin m → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hp : 0 < q 0) (hl : ∀ j, q j < 1) (hs : ∀ j, j ≠ 0 → q j < q 0)
    (ha : ∀ j, 0 ≤ a j) (h0 : 0 < a 0) (hb : ∀ i, 0 < b i)
    (B : Form (Fin m → ℝ)) (hi : IndexOne B) (hinv : ∀ x, Null B x → x = 0)
    (eq : let w : Vals m := fun i => (q 0)⁻¹ ^ i.val * b i
          ∀ x y, dualForm (mix (fun j => free (q j)) a b) 1 x y =
            B (drop w u x) (drop w u y)) : GoodSide u := by
  let w : Vals m := fun i => (q 0)⁻¹ ^ i.val * b i
  have hw : ∀ i, 0 < w i := fun i => mul_pos (pow_pos (inv_pos.mpr hp) _) (hb i)
  obtain ⟨hI,hN⟩ := pull_index (u:=u) hw eq hi
  obtain ⟨x,hx,hne,hno,hsum⟩ := free_zero q a b 1 hq hp hl hs ha h0
    (fun i => (hb i).le) one_pos hI hN
  exact orient hw x hne hno hsum (drop_null (u:=u) hw eq hinv x ((dual_null_iff x).mpr hx))

end ContactShell
end

noncomputable section
open TF079Planar Finset
namespace ContactShell
variable {n m : ℕ}

def extra (x : Vals n) (c : ℝ) : Vals (n+1) := Fin.snoc (α := fun _ => ℝ) x c
@[simp] lemma old (x : Vals n) (c : ℝ) (i : Sites n) : extra x c i.castSucc = x i :=
  Fin.snoc_castSucc _ _ _
@[simp] lemma tip (x : Vals n) (c : ℝ) : extra x c (Fin.last _) = c :=
  Fin.snoc_last _ _
@[simp] lemma first (x : Vals n) (c : ℝ) : extra x c 0 = x 0 := old _ _ 0

lemma extend_rates (q : Vals n)
    (hq : ∀ j, 0 ≤ q j) (hp : 0 < q 0) (hl : ∀ j, q j < 1)
    (hs : ∀ j, j ≠ 0 → q j < q 0) :
    (∀ j, 0 ≤ extra q 0 j) ∧ (∀ j, extra q 0 j < 1) ∧
      (∀ j, j ≠ 0 → extra q 0 j < extra q 0 0) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    induction j using Fin.lastCases
    · simp
    · simpa using hq _
  · intro j
    induction j using Fin.lastCases
    · simp
    · simpa using hl _
  intro j ne
  induction j using Fin.lastCases
  · simpa using hp
  · rename_i i
    simpa using hs i (fun h => ne (h ▸ rfl))

def coef (q a : Vals n) (i k : Sites m) : ℝ :=
  q 0 ^ i.val * q 0 ^ k.val * ∑ j, a j * q j ^ Nat.dist i.val k.val

lemma add_channel (q a : Vals n) (c : ℝ) (i k : Sites m) :
    coef (extra q 0) (extra a c) i k =
      coef q a i k + if k = i then c * (q 0 ^ i.val)^2 else 0 := by
  unfold coef
  rw [Fin.sum_univ_castSucc]
  simp only [old,tip,first]
  by_cases h : k = i
  · subst k; simp; ring
  have hn : Nat.dist i.val k.val ≠ 0 := by
    intro e; exact h (Fin.ext (Nat.eq_of_dist_eq_zero e).symm)
  rw [zero_pow hn, ite_eq_right h, mul_zero, add_zero,add_zero]

def gram (q a : Vals n) (D x y : Vals m) : ℝ :=
    ∑ i, (D i * x i - ∑ k, coef q a i k * x k) * y i

lemma shift (q a : Vals n) (D : Vals m) (c : ℝ) (x y : Vals m) :
    gram (extra q 0) (extra a c) (fun i => D i + c * (q 0 ^ i.val)^2) x y =
    gram q a D x y := by
  apply sum_congr rfl
  intro i _
  have hx : (∑ k, coef (extra q 0) (extra a c) i k * x k) =
      (∑ k, coef q a i k * x k) + c * (q 0 ^ i.val)^2 * x i := by
    simp [add_channel,add_mul,sum_add_distrib,ite_mul]
  rw [hx]
  ring

lemma big (q : Vals n) (hp : 0 < q 0) (D : Vals m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, 0 < D i + c * (q 0 ^ i.val)^2 := by
  let f : Vals m := fun i => |D i| / (q 0 ^ i.val)^2
  have hn : ∀ i, 0 ≤ f i := fun i => div_nonneg (abs_nonneg _) (sq_nonneg _)
  refine ⟨(∑ i, f i) + 1, add_nonneg (sum_nonneg fun i _ => hn i) zero_le_one, ?_⟩
  intro i
  have h : f i < (∑ k, f k) + 1 :=
    lt_of_le_of_lt (single_le_sum (f:=f) (fun k _ => hn k) (mem_univ i)) (lt_add_one _)
  have p := sq_pos_of_pos (pow_pos hp i.val)
  have h' : |D i| < ((∑ i, f i) + 1) * (q 0 ^ i.val)^2 := (div_lt_iff₀ p).mp h
  linarith [neg_le_abs (D i)]

lemma kernel_sum (q a : Vals n) (w x : Vals m) (i : Sites m) :
    kernel q a (fun k => q 0 ^ k.val * w k) x i =
    w i * ∑ k, coef q a i k * (w k * x k) := by
  simp only [kernel,obs_sum,free,Matrix.of_apply,coef,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma normalized (q a : Vals n) (D : Vals m) (hD : ∀ i, 0 < D i)
    (x y : Vals m) :
    let w := fun i => (Real.sqrt (D i))⁻¹
    dualForm (kernel q a (fun k => q 0 ^ k.val * w k)) 1 x y =
      gram q a D (fun i => w i * x i) (fun i => w i * y i) := by
  intro w
  rw [dual_apply,one_mul,dotProduct,dotProduct,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [kernel_sum]
  have h : D i * w i ^ 2 = 1 := by
    unfold w
    rw [inv_pow,Real.sq_sqrt (hD i).le,mul_inv_cancel₀ (hD i).ne']
  linear_combination -x i * y i * h

def residue (u : Fin m → ℝ) (x : Vals m) (i : Fin m) :=
  x i.castSucc - x (Fin.last m) * u i

theorem select_any_diagonal (q a : Vals n) (D : Vals m) (u : Fin m → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hp : 0 < q 0) (hl : ∀ j, q j < 1)
    (hs : ∀ j, j ≠ 0 → q j < q 0) (ha : ∀ j, 0 ≤ a j) (h0 : 0 < a 0)
    (B : Form (Fin m → ℝ)) (hi : IndexOne B) (hinv : ∀ x, Null B x → x = 0)
    (eq : ∀ x y, gram q a D x y = B (residue u x) (residue u y)) :
    GoodSide u := by
  obtain ⟨c,hc,hD⟩ := big q hp D
  let E : Vals m := fun i => D i + c * (q 0 ^ i.val)^2
  let w : Vals m := fun i => (Real.sqrt (E i))⁻¹
  let b : Vals m := fun i => (extra q 0 0)^i.val * w i
  have hb (i) : 0 < b i := by
    unfold b w E
    rw [first]
    exact mul_pos (pow_pos hp _) (inv_pos.mpr (Real.sqrt_pos.mpr (hD i)))
  have hA (j) : 0 ≤ extra a c j := by
    induction j using Fin.lastCases
    · simpa using hc
    · simpa using ha _
  obtain ⟨hQ,hL,hS⟩ := extend_rates q hq hp hl hs
  refine bordered (extra q 0) (extra a c) b u hQ (by simpa using hp) hL hS hA
    (by simpa using h0) hb B hi hinv ?_
  have ww : (fun i : Sites m => (extra q 0 0)⁻¹ ^ i.val * b i) = w := by
    funext i
    rw [show b i = (extra q 0 0)^i.val * w i from rfl, first, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]
  dsimp only
  intro x y
  rw [ww]
  exact (normalized (extra q 0) (extra a c) E hD x y).trans
    ((shift q a D c (fun i => w i*x i) (fun i => w i*y i)).trans (eq _ _))

end ContactShell
end

noncomputable section
open TF079Planar Finset
namespace ContactShell
variable {n m : ℕ}

def cut (x : Vals m) (i : Fin m) := x i.castSucc

def face (q a : Vals n) (x : Fin m → ℝ) :=
  ∑ i : Fin m, coef q a i.castSucc (Fin.last m) * x i

def block (q a : Vals n) (D x y : Fin m → ℝ) : ℝ :=
  ∑ i, (D i * x i - ∑ k, coef q a i.castSucc k.castSucc * x k) * y i

lemma coef_symm (q a : Vals n) (i j : Sites m) : coef q a i j = coef q a j i := by
  unfold coef
  rw [mul_comm _ (q 0 ^ j.val), Nat.dist_comm]

lemma split (q a : Vals n) (D : Fin m → ℝ) (c : ℝ) (x y : Vals m) :
    gram q a (Fin.snoc (α:=fun _ => ℝ) D c) x y =
      block q a D (cut x) (cut y) - x (Fin.last m) * face q a (cut y)
      - y (Fin.last m) * face q a (cut x)
      + (c - coef q a (Fin.last m) (Fin.last m)) * x (Fin.last m) * y (Fin.last m) := by
  have h1 : (∑ i : Fin m,
       (Fin.snoc (α:=fun _ => ℝ) D c i.castSucc * x i.castSucc
       - ∑ k, coef q a i.castSucc k * x k) * y i.castSucc) =
       block q a D (cut x) (cut y) - x (Fin.last m) * face q a (cut y) := by
    unfold block face
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc, Fin.sum_univ_castSucc]
    unfold cut
    ring
  have h2 : (∑ k : Sites m, coef q a (Fin.last m) k * x k) =
      face q a (cut x) + coef q a (Fin.last m) (Fin.last m) * x (Fin.last m) := by
    rw [Fin.sum_univ_castSucc]
    apply congrArg (· + _)
    exact sum_congr rfl fun i _ => congrArg (· * _) (coef_symm _ _ _ _)
  unfold gram
  rw [Fin.sum_univ_castSucc, h1, h2, Fin.snoc_last]
  ring

lemma eliminate (q a : Vals n) (D u : Fin m → ℝ) (B : Form (Fin m → ℝ))
    (hB : ∀ x y, block q a D x y = B x y)
    (symm : ∀ x y, B x y = B y x)
    (hu : ∀ x, B u x = face q a x) (x y : Vals m) :
    gram q a (Fin.snoc (α:=fun _ => ℝ) D (coef q a (Fin.last m) (Fin.last m) + B u u)) x y =
      B (residue u x) (residue u y) := by
  have h (v : Vals m) : residue u v = cut v - v (Fin.last m) • u := rfl
  rw [split,hB,h x,h y]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [symm (cut x) u,hu (cut x),hu (cut y)]
  ring

theorem from_column (q a : Vals n) (D u : Fin m → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hp : 0 < q 0) (hl : ∀ j, q j < 1)
    (hs : ∀ j, j ≠ 0 → q j < q 0) (ha : ∀ j, 0 ≤ a j) (h0 : 0 < a 0)
    (B : Form (Fin m → ℝ)) (hi : IndexOne B) (hinv : ∀ x, Null B x → x = 0)
    (hB : ∀ x y, block q a D x y = B x y)
    (symm : ∀ x y, B x y = B y x)
    (hu : ∀ x, B u x = face q a x) : GoodSide u :=
  select_any_diagonal q a _ u hq hp hl hs ha h0 B hi hinv (eliminate q a D u B hB symm hu)

end ContactShell
end

noncomputable section
open TF079Planar Filter Topology Finset
namespace ContactShell

def expo (m n : ℝ) := (n - 1)/(m - 1)
def law (m n x : ℝ) := (m*(n-1)*x + n*(1-m)*x^(expo m n))/(n-m)
def jet (m n x : ℝ) := ((m-1)*m*(n-1)*x + (n-1)*n*(1-m)*x^(expo m n))/(n-m)

def leftMoment (m n v w : ℝ) := (w-(n-1)*v)/(m*(n-1))
def rightMoment (m n v w : ℝ) := ((m-1)*v-w)/(n*(1-m))

variable {m n : ℝ}
lemma relations (hm : 0 < m) (hl : m < 1) (hn : 1 < n) (x : ℝ) :
    leftMoment m n (law m n x) (jet m n x) = -x ∧
    rightMoment m n (law m n x) (jet m n x) = -(x^(expo m n)) := by
  have np := zero_lt_one.trans hn
  have nm := sub_pos.mpr (hl.trans hn)
  have mp := sub_pos.mpr hl
  have nn := sub_pos.mpr hn
  unfold leftMoment rightMoment law jet
  constructor <;> field_simp <;> ring

lemma sum_relations (hm : 0 < m) (hl : m < 1) (hn : 1 < n)
    {d : ℕ} (X u : Fin d → ℝ) :
    let v := ∑ i, law m n (X i) * u i
    let w := ∑ i, jet m n (X i) * u i
    leftMoment m n v w = -(∑ i, X i * u i) ∧
    rightMoment m n v w = -(∑ i, (X i)^(expo m n) * u i) := by
  dsimp only
  constructor
  · unfold leftMoment
    rw [mul_sum,← sum_sub_distrib, Finset.sum_div, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have h := (relations hm hl hn (X i)).1
    unfold leftMoment at h
    rw [← neg_mul,← h]
    ring
  · unfold rightMoment
    rw [mul_sum,← sum_sub_distrib, Finset.sum_div, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have h := (relations hm hl hn (X i)).2
    unfold rightMoment at h
    rw [← neg_mul,← h]
    ring

structure Grid where
  d : ℕ
  k : ℕ
  q : Vals k
  a : Vals k
  D : Fin d → ℝ
  u : Fin d → ℝ
  X : Fin d → ℝ
  B : Form (Fin d → ℝ)
  hq : ∀ j, 0 ≤ q j
  hp : 0 < q 0
  hl : ∀ j, q j < 1
  hs : ∀ j, j ≠ 0 → q j < q 0
  ha : ∀ j, 0 ≤ a j
  h0 : 0 < a 0
  hi : IndexOne B
  hinv : ∀ x, Null B x → x = 0
  hB : ∀ x y, block q a D x y = B x y
  symm : ∀ x y, B x y = B y x
  hu : ∀ x, B u x = face q a x
  hX : StrictMono X
  P : ∀ i, 0 < X i
  U : ∀ i, X i ≤ 1

namespace Grid

def v (g : Grid) (m n : ℝ) := ∑ i, law m n (g.X i) * g.u i
def w (g : Grid) (m n : ℝ) := ∑ i, jet m n (g.X i) * g.u i

theorem forbidden (g : Grid) (hm : 0 < m) (hl : m < 1) (hn : 1 < n)
    (ha : 1 < leftMoment m n (g.v m n) (g.w m n))
    (hab : rightMoment m n (g.v m n) (g.w m n) < leftMoment m n (g.v m n) (g.w m n))
    (hd : expo m n * (leftMoment m n (g.v m n) (g.w m n) - 1) + 1 -
      rightMoment m n (g.v m n) (g.w m n) < 0) : False := by
  have signs := from_column g.q g.a g.D g.u g.hq g.hp g.hl g.hs g.ha g.h0 g.B
    g.hi g.hinv g.hB g.symm g.hu
  have h := sum_relations hm hl hn g.X g.u
  have neg : expo m n < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr hl)
  exact ShellSign.exclude g.hX g.P g.U neg h.1 h.2 ha hab hd signs

end Grid

lemma sharp (hm : 0 < m) (hl : m < 1) (hn : 1 < n) :
    leftMoment m n (-1) 0 = 1/m ∧ rightMoment m n (-1) 0 = 1/n ∧
    expo m n * (1/m - 1) + 1 - 1/n < 0 := by
  have np := zero_lt_one.trans hn
  have mp := sub_pos.mpr hl
  have mm := sub_neg.mpr hl
  have nn := sub_pos.mpr hn
  have eq : expo m n * (1/m - 1) + 1 - 1/n = (n-1)*(1/n-1/m) := by
    unfold expo
    field_simp [mm.ne]
    ring
  rw [eq]
  exact ⟨by unfold leftMoment; field_simp; ring,
    by unfold rightMoment; field_simp; ring,
    mul_neg_of_pos_of_neg nn (sub_neg.mpr (one_div_lt_one_div_of_lt hm (hl.trans hn)))⟩

theorem no_contact {ι : Type*} {l : Filter ι} [l.NeBot] (g : ι → Grid)
    (hm : 0 < m) (hl : m < 1) (hn : 1 < n)
    (hv : Tendsto (fun i => (g i).v m n) l (𝓝 (-1)))
    (hw : Tendsto (fun i => (g i).w m n) l (𝓝 0)) : False := by
  let a (i : ι) := leftMoment m n ((g i).v m n) ((g i).w m n)
  let b (i : ι) := rightMoment m n ((g i).v m n) ((g i).w m n)
  obtain ⟨ea,eb,hd⟩ := sharp hm hl hn
  have ta : Tendsto a l (𝓝 (1/m)) := by
    rw [← ea]; exact (hw.sub (hv.const_mul _)).div_const _
  have tb : Tendsto b l (𝓝 (1/n)) := by
    rw [← eb]; exact ((hv.const_mul _).sub hw).div_const _
  have td : Tendsto (fun i => expo m n * (a i - 1) + 1 - b i) l
      (𝓝 (expo m n * (1/m - 1) + 1 - 1/n)) :=
    (((ta.sub_const _).const_mul _).add_const _).sub tb
  have one : 1 < 1/m := (lt_div_iff₀ hm).mpr (by simpa using hl)
  have A := ta.eventually (lt_mem_nhds one)
  have B := tb.eventually_lt ta (one_div_lt_one_div_of_lt hm (hl.trans hn))
  obtain ⟨i,ai,bi,di⟩ := (A.and (B.and (td.eventually (gt_mem_nhds hd)))).exists
  exact (g i).forbidden hm hl hn ai bi di

end ContactShell

namespace ContactShell
variable {m n z : ℝ}

theorem powers (hl : m < 1) (hz : 0 < z) :
    (z^(m-1))^(expo m n) = z^(n-1) := by
  unfold expo
  rw [← Real.rpow_mul hz.le, mul_div_cancel₀ _ (sub_neg.mpr hl).ne]

theorem grid_weights {s : ℕ} {h : Fin s → ℝ} (hl : m < 1)
    (ha : StrictAnti h) (hb : ∀ i, 1 ≤ h i) :
    StrictMono (fun i => h i ^ (m-1)) ∧
     (∀ i, 0 < h i ^ (m-1)) ∧ (∀ i, h i ^ (m-1) ≤ 1) := by
  have pos := fun i => zero_lt_one.trans_le (hb i)
  refine ⟨fun i j ij => Real.rpow_lt_rpow_of_neg (pos j) (ha ij) (sub_neg.mpr hl),
    fun i => Real.rpow_pos_of_pos (pos i) _, fun i => ?_⟩
  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (hb i) (sub_neg.mpr hl).le

end ContactShell
end

noncomputable section
open TF079Planar Filter Topology Finset
namespace ContactShell

section Finite
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem transfer (B : ℝ → Form V) (u : V)
    (hc : Continuous fun p : ℝ × V × V => B p.1 p.2.1 p.2.2)
    (hs : ∀ t x y, B t x y = B t y x)
    (hneg : ∀ t ∈ Set.Icc (0:ℝ) 1, B t u u < 0)
    (hi : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z, Null (B t) z → z = 0)
    (h1 : ∀ z, B 1 u z = 0 → 0 ≤ B 1 z z) : IndexOne (B 0) := by
  refine ⟨u,hneg 0 (Set.left_mem_Icc.mpr zero_le_one), fun z hz => ?_⟩
  by_contra! h
  have done : ∀ v, B 1 u v = 0 → v ≠ 0 → 0 < B 1 v v := by
    intro v hv ne
    apply lt_of_not_ge
    intro e
    have m := Set.right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    exact ne (hi 1 m v (null_tangent (hs 1) (hneg 1 m) h1 hv e))
  obtain ⟨t,ht,_,v,null,ne⟩ := finite_crossing B hc hs zero_le_one u hneg ⟨z,hz,h⟩ done
  exact ne (hi t ht v null)

theorem solveForm (B : Form V) (hi : ∀ z, Null B z → z = 0) (v : V →ₗ[ℝ] ℝ) :
    ∃ z, ∀ x, B z x = v x := by
  have eq : Module.finrank ℝ V = Module.finrank ℝ (V →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
  have inj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact hi z (fun x => by rw [hz]; rfl)
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj v
  exact ⟨z, fun x => by rw [hz]⟩

end Finite

variable {m n : ℝ}

def column {d : ℕ} (f : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, f i * z i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c v := by simp [mul_sum, mul_left_comm c]

lemma column_sub {d : ℕ} (f y z : Fin d → ℝ) :
    column (f-y) z = column f z - column y z := by simp [column, sub_mul, sum_sub_distrib]

namespace Grid
def Stable (g : Grid) (C : ℝ) : Prop :=
    ∀ y f, (∀ x, g.B y x = column f x) → |face g.q g.a y| ≤ C * ‖f‖

theorem test (g : Grid) {C : ℝ} (st : g.Stable C) (f y e : Fin g.d → ℝ)
    (h : ∀ x, g.B y x = column (f-e) x) :
    |column f g.u - face g.q g.a y| ≤ C * ‖e‖ := by
  obtain ⟨z,hz⟩ := solveForm g.B g.hinv (column e)
  have eq : column f g.u - face g.q g.a y = face g.q g.a z := by
    rw [← g.hu,← g.hu, g.symm g.u y,g.symm g.u z,h,hz,column_sub]
    ring
  rw [eq]
  exact st z e hz

theorem stable_lift (g : Grid) {E : Type*} [NormedAddCommGroup E]
    (A : E → E) (lift : (Fin g.d → ℝ) → E) (M K δ : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (small : M * δ ≤ 1/2)
    (lower : ∀ x, ‖x‖ ≤ M * ‖A x‖)
    (bd : ∀ y, |face g.q g.a y| ≤ K * ‖lift y‖)
    (cons : ∀ y f, (∀ x, g.B y x = column f x) →
      ‖A (lift y)‖ ≤ ‖f‖ + δ * ‖lift y‖) :
    g.Stable (2*M*K) := by
  intro y f eq
  have p := (lower (lift y)).trans (mul_le_mul_of_nonneg_left (cons y f eq) hM)
  have q := mul_le_mul_of_nonneg_right small (norm_nonneg (lift y))
  have le : ‖lift y‖ ≤ 2*M*‖f‖ := by linarith only [p,q]
  exact (bd y).trans ((mul_le_mul_of_nonneg_left le hK).trans_eq (by ring))

end Grid
variable {ι : Type*} {l : Filter ι}

def Consistent (l : Filter ι) (g : ι → Grid) (f : ∀ i, Fin (g i).d → ℝ) (v : ℝ) : Prop :=
  ∃ y e : ∀ i, Fin (g i).d → ℝ,
    (∀ᶠ i in l, ∀ x, (g i).B (y i) x = column (f i - e i) x) ∧
    Tendsto (fun i => ‖e i‖) l (𝓝 0) ∧
    Tendsto (fun i => face (g i).q (g i).a (y i)) l (𝓝 v)

theorem convergence {g : ι → Grid} {f : ∀ i, Fin (g i).d → ℝ} {C v : ℝ}
    (st : ∀ᶠ i in l, (g i).Stable C)
    (app : Consistent l g f v) :
    Tendsto (fun i => column (f i) (g i).u) l (𝓝 v) := by
  obtain ⟨y,e,he,ht,hv⟩ := app
  have h : Tendsto (fun i => column (f i) (g i).u - face (g i).q (g i).a (y i)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => C * ‖e i‖) ?_ (by simpa using ht.const_mul C)
    filter_upwards [st,he] with i hi hi'
    rw [Real.norm_eq_abs]
    exact (g i).test hi (f i) (y i) (e i) hi'
  simpa using h.add hv

theorem trace_obstruction [l.NeBot] {g : ι → Grid} {C : ℝ}
    (hm : 0 < m) (hl : m < 1) (hn : 1 < n) (st : ∀ᶠ i in l, (g i).Stable C)
    (hV : Consistent l g (fun i j => law m n ((g i).X j)) (-1))
    (hL : Consistent l g (fun i j => jet m n ((g i).X j)) 0) : False :=
  no_contact g hm hl hn (convergence st hV) (convergence st hL)
end ContactShell
end

noncomputable section
open Spectral079.Chart Filter Topology
namespace ContactDilation
variable {ι : Type*} {l : Filter ι} {M : E →L[ℝ] ℝ}

def Pos (M : E →L[ℝ] ℝ) : Prop := ∀ f : E, (∀ r, 0 ≤ f r) → 0 ≤ M f

lemma estimate (hm : Pos M) (g k : E) (hk : ∀ r, 0 ≤ k r) :
    |M (g*k)| ≤ ‖g‖ * M k := by
  have aux (x : E) (h : ∀ r, x r ≤ ‖g‖ * k r) : M x ≤ ‖g‖ * M k := by
    have p := hm (‖g‖ • k - x) (fun r => sub_nonneg.mpr (h r))
    simpa [map_sub,map_smul] using p
  rw [abs_le]
  constructor
  · rw [neg_le,←map_neg]
    apply aux
    intro r
    rw [ContinuousMap.neg_apply, ContinuousMap.mul_apply, ←neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (g.norm_coe_le_norm r)) (hk r)
  apply aux
  intro r
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (g.norm_coe_le_norm r)) (hk r)

variable {h F H D ψ : E} {T : E →L[ℝ] E} {δ : ι → ℝ} {u f c k z : ι → E}

lemma tiny (hm : Pos M) (hd : ∀ i, 0 < δ i) (hu : ∀ i r, h r ≤ u i r)
    {L : ℝ} (hb : Tendsto (fun i => (M (u i) - M h) / δ i) l (𝓝 L))
    (he : Tendsto z l (𝓝 0)) :
    Tendsto (fun i => M (z i * (u i-h)) / δ i) l (𝓝 0) := by
  refine squeeze_zero_norm' (a:=fun i => ‖z i‖ * ((M (u i)-M h)/δ i)) ?_
    (by simpa using he.norm.mul hb)
  refine Eventually.of_forall fun i => ?_
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd i),←mul_div_assoc,←map_sub]
  exact div_le_div_of_nonneg_right (estimate hm _ _ (fun r => sub_nonneg.mpr (hu i r))) (hd i).le

def Symmetric (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) : Prop :=
  ∀ x y : E, M (x*T y) = M (T x*y)

lemma energy_id (sym : Symmetric M T) (h u c : E) :
    M (u*T u)-M (h*T h)-2*M (c*(u-h)) =
      M ((T u+T h-(2:ℝ) • c)*(u-h)) := by
  rw [show (T u + T h - (2:ℝ) • c) * (u-h) =
     (u*T u - h*T h) + (T h*u - h*T u) - (2:ℝ) • (c*(u-h)) by
       ext; simp; ring]
  rw [map_sub,map_add,map_sub,map_sub,map_smul,sym h u,sub_self,add_zero]
  rfl

lemma mixed_id (sym : Symmetric M T) (hh : F = T h) (u f c k z : E)
    (hsec : f-F = k*(u-h)) :
    M (z*f)-M (z*T u)-M (c*(u-h)) =
      M ((z*k - T z - c)*(u-h)) := by
  rw [sub_mul,sub_mul, mul_assoc z, ←hsec, map_sub M, map_sub M, ←sym, hh, map_sub T]
  simp only [mul_sub,map_sub]
  ring

variable {L N S α : ℝ}

theorem contact [l.NeBot] (hm : Pos M) (sym : Symmetric M T) (hd : ∀ i, 0 < δ i)
    (hu : ∀ i r, h r ≤ u i r)
    (hb : Tendsto (fun i => (M (u i) - M h) / δ i) l (𝓝 L))
    (su : Tendsto u l (𝓝 h)) (sc : Tendsto c l (𝓝 (T h)))
    (localPart : Tendsto (fun i => M (c i * (u i - h)) / δ i) l (𝓝 (N*M H-S*H 1)))
    (interaction : Tendsto (fun i => (M (u i*T (u i))-M (h*T h))/δ i) l
      (𝓝 ((N+α)*M (h*T h)-2*S*(h 1*T h 1)))) :
    N*M H-(N+α)/2*M (h*T h) = S*(H 1-h 1*T h 1) := by
  have ht : Tendsto (fun i => T (u i)+T h-(2:ℝ) • c i) l (𝓝 0) := by
    have e : T h+T h-(2:ℝ) • T h = 0 := by rw [two_smul,sub_self]
    rw [←e]
    exact (((T.continuous.tendsto h).comp su).add_const _).sub (sc.const_smul _)
  have hz := tiny hm hd hu hb ht
  have w := interaction.sub (localPart.const_mul 2)
  have z0 : (N+α)*M (h*T h)-2*S*(h 1*T h 1)-2*(N*M H-S*H 1)=0 := by
    refine tendsto_nhds_unique (w.congr ?_) hz
    intro i
    rw [←energy_id sym,sub_div _ (2*_),mul_div_assoc]
  linarith only [z0]

lemma trace [l.NeBot] (hm : Pos M) (sym : Symmetric M T) (hd : ∀ i, 0 < δ i)
    (hu : ∀ i r, h r ≤ u i r)
    (hb : Tendsto (fun i => (M (u i) - M h) / δ i) l (𝓝 L))
    (hh : F = T h) (he : ψ*D - T ψ = F)
    (hz : Tendsto z l (𝓝 ψ)) (hc : Tendsto c l (𝓝 F)) (hk : Tendsto k l (𝓝 D))
    (sec : ∀ i, f i - F = k i * (u i-h))
    {a b d : ℝ}
    (loc : Tendsto (fun i => M (c i*(u i-h))/δ i) l (𝓝 a))
    (law : Tendsto (fun i => (M (z i*f i)-M (ψ*F))/δ i) l (𝓝 b))
    (bil : Tendsto (fun i => (M (z i*T (u i))-M (ψ*F))/δ i) l (𝓝 d)) :
    a=b-d := by
  have ht : Tendsto (fun i => z i * k i - T (z i) - c i) l (𝓝 0) := by
    have t := ((hz.mul hk).sub ((T.continuous.tendsto ψ).comp hz)).sub hc
    rwa [he,sub_self] at t
  have e := tiny hm hd hu hb ht
  have eq : b-d-a=0 := by
    refine tendsto_nhds_unique (((law.sub bil).sub loc).congr ?_) e
    intro i
    rw [←mixed_id sym hh _ _ _ _ _ (sec i), ← sub_div, ← sub_div]
    ring
  linarith

end ContactDilation
end

noncomputable section
open Spectral079.Chart Filter Topology ContactDilation ContactShell
namespace Contact
variable {N α S m n κ : ℝ} {M : E →L[ℝ] ℝ} {T : E →L[ℝ] E}

structure Shrink (N α S : ℝ) (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) where
  r : ℕ → E → E
  δ : ℕ → ℝ
  pos : ∀ i, 0 < δ i
  cont : ∀ f, Tendsto (fun i => r i f) atTop (𝓝 f)
  down : ∀ g : E, Antitone g → ∀ i x, g x ≤ r i g x
  mul : ∀ i x y, r i (x*y) = r i x * r i y
  mass : ∀ f, Tendsto (fun i => (M (r i f) - M f) / δ i) atTop (𝓝 (N*M f-S*f 1))
  pair : ∀ f g, Tendsto (fun i => (M (r i f*T (r i g)) - M (f*T g)) / δ i)
    atTop (𝓝 ((N+α)*M (f*T g)-S*(f 1*T g 1+g 1*T f 1)))

namespace Shrink
variable (s : Shrink N α S M T) {h H D : E}

def Secants (h H D : E) : Prop := ∃ c k : ℕ → E,
    Tendsto c atTop (𝓝 (T h)) ∧ Tendsto k atTop (𝓝 D) ∧
    (∀ i, s.r i H - H = c i * (s.r i h-h)) ∧
    (∀ i, s.r i (T h) - T h = k i * (s.r i h-h))

theorem edge (hm : Pos M) (sym : Symmetric M T) (anti : Antitone h)
    (sec : s.Secants h H D) :
    N*M H-(N+α)/2*M (h*T h) = S*(H 1-h 1*T h 1) := by
  obtain ⟨c,_,sc,_,ec,_⟩ := sec
  apply ContactDilation.contact (N:=N) (α:=α) (S:=S) (H:=H) hm sym s.pos (s.down h anti) (s.mass h) (s.cont h) sc
  · refine (s.mass H).congr fun i => ?_
    rw [←map_sub,ec]
  · simpa only [← two_mul,←mul_assoc,mul_comm S (2:ℝ)] using s.pair h h

theorem formula (hm : Pos M) (sym : Symmetric M T) (anti : Antitone h)
    (sec : s.Secants h H D) (ψ : E) (he : ψ * D - T ψ = T h) :
    N*M H-S*H 1=S*h 1*T ψ 1-α*M (ψ*T h) := by
  obtain ⟨c,k,sc,sk,ec,ek⟩ := sec
  have L : Tendsto (fun i => M (c i*(s.r i h-h))/s.δ i) atTop (𝓝 (N*M H-S*H 1)) := by
    refine (s.mass H).congr fun i => ?_
    rw [← map_sub,ec]
  have z := ContactDilation.trace hm sym s.pos (s.down h anti) (s.mass h) rfl he
    (s.cont ψ) sc sk ek L (by simpa only [s.mul] using s.mass (ψ * T h)) (s.pair ψ h)
  change N*M H-S*H 1=N*M (ψ*T h)-S*(ψ 1*T h 1)-
    ((N+α)*M (ψ*T h)-S*(ψ 1*T h 1+h 1*T ψ 1)) at z
  linarith only [z]

end Shrink

def Approximation (T : E →L[ℝ] E) (D h : E) (m : ℝ) : Prop :=
  ∃ (g : ℕ → Grid) (x : ∀ i, Fin (g i).d → Segment) (C : ℝ),
    (∀ᶠ i in atTop, (g i).Stable C) ∧
    (∀ i j, (g i).X j = h (x i j) ^ (m-1)) ∧
    ∀ v : E, Consistent atTop g (fun i j => (D*v-T v) (x i j)) (T v 1)

variable {D h H : E}

theorem forbid (hm : 0 < m) (hl : m < 1) (hn : 1 < n)
    (hV : ∀ r, T h r = law m n ((h r)^(m-1)))
    (hL : ∀ r, D r * h r = jet m n ((h r)^(m-1)))
    (h1 : T h 1 = 1)
    (app : Approximation T D h m) (ψ : E) (he : ψ * D - T ψ = T h) :
    T ψ 1 ≠ -1 := by
  intro hψ
  obtain ⟨g,x,C,hc,hx,hg⟩ := app
  have one := hg ψ
  have two := hg (h+ψ)
  have eq : D * ψ - T ψ = T h := by rwa [mul_comm]
  have eq' : D * (h+ψ) - T (h+ψ) = D*h := by rw [mul_add,map_add,show D * ψ = T h + T ψ from sub_eq_iff_eq_add.mp eq]; abel
  have e2 : T (h+ψ) 1 = 0 := by rw [map_add,ContinuousMap.add_apply,h1,hψ]; norm_num
  rw [eq,hψ] at one
  rw [eq',e2] at two
  apply trace_obstruction hm hl hn hc
  · simpa only [hx,hV] using one
  · simpa only [hx,ContinuousMap.mul_apply,hL] using two

theorem schur (hm : 0 < m) (hl : m < 1) (hn : 1 < n)
    (hV : ∀ r, T h r = law m n ((h r)^(m-1)))
    (hL : ∀ r, D r * h r = jet m n ((h r)^(m-1)))
    (h1 : h 1 = 1) (b1 : T h 1 = 1) (c1 : H 1 = 1)
    (app : Approximation T D h m) (ψ : E) (he : ψ * D - T ψ = T h)
    (s : Shrink N α S M T) (hs : 0 < S) (p : Pos M) (sym : Symmetric M T)
    (anti : Antitone h) (sec : s.Secants h H D)
    (hk : κ*(N*M H) = α) : 1+κ*M (ψ*T h) ≠ 0 := by
  intro z
  have e := s.formula p sym anti sec ψ he
  rw [h1,c1] at e
  have t : α*M (ψ*T h) = -(N*M H) := by
    rw [← hk,mul_comm κ, mul_assoc, show κ*M (ψ*T h) = -1 by linarith only [z]]
    ring
  apply forbid hm hl hn hV hL b1 app ψ he
  apply mul_left_cancel₀ hs.ne'
  rw [t] at e
  linarith only [e]
end Contact
end

noncomputable section
open MeasureTheory Filter Set Metric Spectral079
namespace ContactBody
variable {N : ℕ} {α R γ l r : ℝ} {w : C(ℝ,ℝ)}
variable {L J K : Gal.H N R →L[ℝ] Gal.H N R}
variable {X Y : Space N → ℝ} {S : Set (Space N)}

theorem kernel (hN : 1 ≤ N) (ha : 0 < α) (haN : α < min 2 (N:ℝ))
    (hR : 0 < R) (hw : ∀ x, 0 < w x)
    (hact : Gal.Act w α L) (hs : L.toLinearMap.IsSymmetric) (hi : Gal.Negative L)
    (hc : IsCompactOperator K) (hp : ∀ f, J (L f) + K f = f)
    (hg : γ < 0) (hl : 0 < l)
    (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (hb : ∀ x ∈ S, l ≤ X x ∧ X x ≤ r ∧ Y x = (X x)^γ)
    (ho : ∀ x ∈ S, ∀ y ∈ S, X x < X y → ‖x‖ < ‖y‖)
    (hn : ∀ c : ℝ, ∀ᵐ x ∂coreMeasure N R, X x ≠ c)
    (hx : MemLp X 2 (coreMeasure N R)) (hy : MemLp Y 2 (coreMeasure N R))
    (hm : ∀ f, L f = 0 → (∫ x, X x * f.val x ∂coreMeasure N R) = 0 ∧
                         (∫ x, Y x * f.val x ∂coreMeasure N R) = 0)
    (f : Gal.H N R) (hf : L f = 0) : f = 0 := by
  by_contra ne
  obtain ⟨W,c,hpos,hW⟩ := Gal.multiplier N hR w hw
  have grid := Gal.grid_of_shell (Gal.shell_of_weak (Gal.weak_of_expand TF079Angular.angular_expansion))
  have hmod := grid N α R hN ha haN hR w hw W L hW hact
  have nul := Gal.almost_of_free TF079Planar.free_select hpos hs hi ⟨f,hf,ne⟩ hmod
  obtain ⟨g,norm,zero,mass,D,hD,cross⟩ := Osc.limit_mode hc hp nul
  obtain ⟨a,b⟩ := hm g zero
  have mem := Lp.memLp g.val
  have SD : ∀ᵐ x ∂coreMeasure N R, x ∈ S ∩ D := hS.and hD
  have z : g.val =ᵐ[coreMeasure N R] 0 := by
    refine Osc.two_weights hg hl SD (fun x h => hb x h.1) hn
      (hx.integrable_mul mem) (hy.integrable_mul mem)
      (mem.integrable (by norm_num)) a b mass ?_
    intro x hx y hy z hz i j
    exact cross x hx.2 y hy.2 z hz.2 (ho x hx.1 y hy.1 i) (ho y hy.1 z hz.1 j)
  have g0 : g = 0 := Subtype.ext (Lp.ext (z.trans (Lp.coeFn_zero _ _ _).symm))
  rw [g0,norm_zero] at norm
  exact zero_ne_one norm

theorem parametrix (hN : 1 ≤ N) (ha : 0 < α) (haN : α < (N:ℝ))
    (hR : 0 < R) (hw : ∀ x, 0 < w x) (hact : Gal.Act w α L) :
    L.toLinearMap.IsSymmetric ∧
    ∃ J K : Gal.H N R →L[ℝ] Gal.H N R,
      IsCompactOperator K ∧ ∀ f, J (L f) + K f = f := by
  let v : C(ℝ,ℝ) := ⟨fun t => (w t)⁻¹, w.continuous.inv₀ (fun t => (hw t).ne')⟩
  obtain ⟨J,-,-,hJ⟩ := Gal.multiplier N hR v (fun t => inv_pos.mpr (hw t))
  obtain ⟨W,c,hpos,hW⟩ := Gal.multiplier N hR w hw
  obtain ⟨T,hTs,hTc,hT⟩ := actual_riesz hN ha haN R
  have he : L = W - T := by
    ext f
    filter_upwards [hact f, hW f, hT f, Lp.coeFn_sub (W f).val (T f).val] with x hl hm ht hs
    change (L f).val x = ((W f).val - (T f).val) x
    rw [hl, hs, Pi.sub_apply, hm, ht]
    rfl
  rw [he]
  refine ⟨hpos.1.sub hTs, J, J.comp T, hTc.clm_comp J, ?_⟩
  intro f
  change J (W f - T f) + J (T f) = f
  rw [map_sub, sub_add_cancel]
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hJ (W f), hW f] with x hj hf
  rw [hj, hf]
  exact inv_mul_cancel_left₀ (hw _).ne' _

theorem weights (hg : γ < 0) (hl : 0 < l)
    (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (hb : ∀ x ∈ S, l ≤ X x ∧ X x ≤ r ∧ Y x = (X x)^γ)
    (hx : AEMeasurable X (coreMeasure N R)) :
    MemLp X 2 (coreMeasure N R) ∧ MemLp Y 2 (coreMeasure N R) := by
  refine ⟨MemLp.of_bound hx.aestronglyMeasurable r ?_, ?_⟩
  · filter_upwards [hS] with x h
    rw [Real.norm_eq_abs, abs_of_pos (hl.trans_le (hb x h).1)]
    exact (hb x h).2.1
  · have hy : AEMeasurable Y (coreMeasure N R) :=
      (hx.pow_const γ).congr (hS.mono fun x h => (hb x h).2.2.symm)
    refine MemLp.of_bound hy.aestronglyMeasurable (l^γ) ?_
    filter_upwards [hS] with x h
    rw [(hb x h).2.2, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hl.trans_le (hb x h).1) _)]
    exact Real.rpow_le_rpow_of_nonpos hl (hb x h).1 hg.le

theorem radial_measurable (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (hb : ∀ x ∈ S, l ≤ X x ∧ X x ≤ r)
    (ho : ∀ x ∈ S, ∀ y ∈ S, X x < X y → ‖x‖ < ‖y‖) :
    AEMeasurable X (coreMeasure N R) := by
  let E (t : ℝ) := insert l (X '' {x | x ∈ S ∧ ‖x‖ ≤ t})
  have hE (t : ℝ) : (E t).Nonempty := ⟨l, Set.mem_insert _ _⟩
  have bE (t : ℝ) : BddAbove (E t) := by
    refine ⟨max l r, ?_⟩
    rintro y (rfl | ⟨z,hz,rfl⟩)
    · exact le_max_left _ _
    · exact (hb z hz.1).2.trans (le_max_right _ _)
  let F (t : ℝ) := sSup (E t)
  have hF : Monotone F := by
    intro a b hab
    apply csSup_le_csSup (bE b) (hE a)
    apply insert_subset_insert
    exact Set.image_mono fun x hx => ⟨hx.1,hx.2.trans hab⟩
  refine (hF.measurable.comp measurable_norm).aemeasurable.congr ?_
  filter_upwards [hS] with x hx
  change sSup (E ‖x‖) = X x
  refine le_antisymm (csSup_le (hE _) ?_) (le_csSup (bE _) ?_)
  · rintro y (rfl | ⟨z,hz,rfl⟩)
    · exact (hb x hx).1
    · exact le_of_not_gt fun h => hz.2.not_gt (ho x hx z hz.1 h)
  · exact Set.mem_insert_of_mem _ ⟨x,⟨hx,le_rfl⟩,rfl⟩

theorem iso (hN : 1 ≤ N) (ha : 0 < α) (haN : α < min 2 (N:ℝ))
    (hR : 0 < R) (hw : ∀ x, 0 < w x)
    (hact : Gal.Act w α L) (hi : Gal.Negative L)
    (hg : γ < 0) (hl : 0 < l)
    (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (hb : ∀ x ∈ S, l ≤ X x ∧ X x ≤ r ∧ Y x = (X x)^γ)
    (ho : ∀ x ∈ S, ∀ y ∈ S, X x < X y ↔ ‖x‖ < ‖y‖)
    (hm : ∀ f, L f = 0 → (∫ x, X x * f.val x ∂coreMeasure N R) = 0 ∧
                         (∫ x, Y x * f.val x ∂coreMeasure N R) = 0) :
    ∃ E : Gal.H N R ≃L[ℝ] Gal.H N R, ∀ f, E f = L f := by
  obtain ⟨hs,J,K,hc,hp⟩ := parametrix hN ha (haN.trans_le (min_le_right _ _)) hR hw hact
  have hlt := fun x hx y hy => (ho x hx y hy).mp
  have hmeas := radial_measurable hS (fun x hx => ⟨(hb x hx).1,(hb x hx).2.1⟩) hlt
  obtain ⟨hx,hy⟩ := weights hg hl hS hb hmeas
  have hn := Osc.no_level hN hS (fun x hx y hy => (ho x hx y hy).mpr)
  have hk := kernel hN ha haN hR hw hact hs hi hc hp hg hl hS hb hlt hn hx hy hm
  exact invert_of_closed L hs (compact_closed L J K hc hp hk) hk

variable {a b c d t : ℝ} {ρ : Gal.H N R}

theorem tangent (hs : L.toLinearMap.IsSymmetric)
    (hx : MemLp X 2 (coreMeasure N R)) (hy : MemLp Y 2 (coreMeasure N R))
    (htan : ∀ f, (∫ x, (a * X x + b * Y x) * f.val x ∂coreMeasure N R) = 0 →
      0 ≤ inner ℝ f (L f))
    (hneg : ∃ g, inner ℝ g (L g) < 0)
    (hρ : ∀ᵐ x ∂coreMeasure N R, (L ρ).val x = c * X x + d * Y x) (hne : a*d ≠ c*b) :
    Gal.Negative L ∧
    ∀ f, L f = 0 → (∫ x, X x * f.val x ∂coreMeasure N R) = 0 ∧
                    (∫ x, Y x * f.val x ∂coreMeasure N R) = 0 := by
  let H := radial (coreMeasure N R)
  let A := moment H X hx
  let B := moment H Y hy
  let F : H →ₗ[ℝ] ℝ := a • A + b • B
  have ht (f : H) (hf : F f = 0) : 0 ≤ inner ℝ f (L f) := by
    apply htan
    simp only [add_mul, mul_assoc]
    have iX : Integrable (fun x => X x * f.val x) (coreMeasure N R) := hx.integrable_mul (Lp.memLp _)
    have iY : Integrable (fun x => Y x * f.val x) (coreMeasure N R) := hy.integrable_mul (Lp.memLp _)
    rw [integral_add (iX.const_mul a) (iY.const_mul b),
         integral_const_mul, integral_const_mul, ← moment_apply H X hx, ← moment_apply H Y hy]
    exact hf
  refine ⟨Gal.of_index hs hneg (negative_rank_one _ F ht), ?_⟩
  obtain ⟨g,hg⟩ := hneg
  intro f hf
  have h1 : a * A f + b * B f = 0 := null_tangent L.toLinearMap hs F ht g hg f hf
  have h2 : inner ℝ f (L ρ) = c * A f + d * B f := pairing_of_ae H hx hy c d (L ρ) hρ f
  rw [← hs.apply_clm, hf, inner_zero_left] at h2
  rw [← moment_apply H X hx, ← moment_apply H Y hy]
  have hx0 : (a*d - c*b) * A f = 0 := by
    linarith only [congrArg (d * ·) h1, congrArg (b * ·) h2]
  have hy0 : (a*d - c*b) * B f = 0 := by
    linarith only [congrArg (c * ·) h1, congrArg (a * ·) h2]
  exact ⟨(mul_eq_zero.mp hx0).resolve_left (sub_ne_zero.mpr hne),
    (mul_eq_zero.mp hy0).resolve_left (sub_ne_zero.mpr hne)⟩

def Scaled (w : C(ℝ,ℝ)) (α t : ℝ) (L : Gal.H N R →L[ℝ] Gal.H N R) : Prop :=
  ∀ f, ∀ᵐ x ∂coreMeasure N R,
    (L f).val x = w ‖x‖ * f.val x - t * Osc.field α R f.val x

theorem unscale (ht : 0 < t) (hw : ∀ r, 0 < w r) (hact : Scaled w α t L) :
    ∃ v : C(ℝ,ℝ), (∀ r, 0 < v r) ∧ Gal.Act v α (t⁻¹ • L) := by
  refine ⟨t⁻¹ • w, fun r => mul_pos (inv_pos.mpr ht) (hw r), ?_⟩
  intro f
  filter_upwards [hact f, Lp.coeFn_smul t⁻¹ (L f).val] with x ha hs
  change (t⁻¹ • (L f).val) x = (t⁻¹ * w ‖x‖) * f.val x - _
  rw [hs, Pi.smul_apply, smul_eq_mul, ha, mul_sub, inv_mul_cancel_left₀ ht.ne', mul_assoc]

theorem scale_index {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →L[ℝ] H} (ht : 0 < t) (hs : (t⁻¹ • L).toLinearMap.IsSymmetric) :
    L.toLinearMap.IsSymmetric ∧ (Gal.Negative L → Gal.Negative (t⁻¹ • L)) := by
  have hLs : L.toLinearMap.IsSymmetric := by
    intro x y
    have e := hs.apply_clm x y
    change inner ℝ (t⁻¹ • L x) y = inner ℝ x (t⁻¹ • L y) at e
    rw [real_inner_smul_left,real_inner_smul_right] at e
    exact mul_left_cancel₀ (inv_ne_zero ht.ne') e
  refine ⟨hLs, ?_⟩
  intro hi
  have hi' : Gal.Negative (t⁻¹ • L) := by
    obtain ⟨g,hg',hgr⟩ := hi
    refine ⟨g, ?_, ?_⟩
    · change inner ℝ g (t⁻¹ • L g) < 0
      rw [real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr ht) hg'
    · intro x he
      change inner ℝ g (t⁻¹ • L x) = 0 at he
      rw [real_inner_smul_right] at he
      change 0 ≤ inner ℝ x (t⁻¹ • L x)
      rw [real_inner_smul_right]
      exact mul_nonneg (inv_pos.mpr ht).le (hgr x ((mul_eq_zero.mp he).resolve_left (inv_ne_zero ht.ne')))
  exact hi'

theorem scaled_iso (hN : 1 ≤ N) (ha : 0 < α) (haN : α < min 2 (N:ℝ))
    (hR : 0 < R) (hw : ∀ x, 0 < w x) (ht : 0 < t) (hact : Scaled w α t L)
    (hg : γ < 0) (hl : 0 < l)
    (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (hb : ∀ x ∈ S, l ≤ X x ∧ X x ≤ r ∧ Y x = (X x)^γ)
    (ho : ∀ x ∈ S, ∀ y ∈ S, X x < X y ↔ ‖x‖ < ‖y‖)
    (htan : ∀ f, (∫ x, (a * X x + b * Y x) * f.val x ∂coreMeasure N R) = 0 →
      0 ≤ inner ℝ f (L f))
    (hneg : ∃ g, inner ℝ g (L g) < 0)
    (hρ : ∀ᵐ x ∂coreMeasure N R, (L ρ).val x = c * X x + d * Y x) (hne : a*d ≠ c*b) :
    L.toLinearMap.IsSymmetric ∧ Gal.Negative L ∧
      ∃ E : Gal.H N R ≃L[ℝ] Gal.H N R, ∀ f, E f = L f := by
  obtain ⟨v,hv,hM⟩ := unscale ht hw hact
  have hs := (parametrix hN ha (haN.trans_le (min_le_right _ _)) hR hv hM).1
  obtain ⟨hLs,sm⟩ := scale_index ht hs
  have hmeas := radial_measurable hS (fun x hx => ⟨(hb x hx).1,(hb x hx).2.1⟩)
    (fun x hx y hy => (ho x hx y hy).mp)
  obtain ⟨hx,hy⟩ := weights hg hl hS hb hmeas
  obtain ⟨hi,hm⟩ := tangent hLs hx hy htan hneg hρ hne
  refine ⟨hLs, hi, ?_⟩
  have hi' := sm hi
  obtain ⟨E,hE⟩ := iso hN ha haN hR hv hM hi' hg hl hS hb ho
    (fun f he => hm f ((smul_eq_zero.mp (show t⁻¹ • L f = 0 from he)).resolve_left (inv_ne_zero ht.ne')))
  have hscl (f : Gal.H N R) : t • E f = L f := by
    rw [hE, smul_apply, smul_inv_smul₀ ht.ne']
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro f hf
    apply E.injective
    change L f = 0 at hf
    rw [hE, smul_apply, hf, smul_zero, map_zero]
  have hr : LinearMap.range L.toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun x => ⟨E.symm (t⁻¹ • x), ?_⟩
    change L _ = x
    rw [← hscl, E.apply_symm_apply, smul_inv_smul₀ ht.ne']
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, fun _ => rfl⟩

variable {m n : ℝ}

def force (m n a b u : ℝ) := a * u^(m-1) + b * u^(n-1)

def slope (m n a b u : ℝ) := a * (m-1) * u^(m-2) + b * (n-1) * u^(n-2)

theorem on_profile (hact : Scaled w α t L)
    (hp : ∀ᵐ x ∂coreMeasure N R, 0 < ρ.val x)
    (hw : ∀ᵐ x ∂coreMeasure N R, w ‖x‖ = slope m n a b (ρ.val x))
    (he : ∀ᵐ x ∂coreMeasure N R, t * Osc.field α R ρ.val x = force m n a b (ρ.val x)) :
    ∀ᵐ x ∂coreMeasure N R, (L ρ).val x =
      (a*(m-2)) * weight m ρ.val x + (b*(n-2)) * weight n ρ.val x := by
  filter_upwards [hp,hact ρ,hw,he] with x hx hL hs heq
  have hpw (s : ℝ) : (ρ.val x)^(s-2) * ρ.val x = (ρ.val x)^(s-1) := by
    rw [← Real.rpow_add_one hx.ne', show s-2+1=s-1 by ring]
  rw [hL, hs, heq, slope, add_mul, mul_assoc, mul_assoc (b * (n-1)), hpw, hpw]
  unfold force weight
  ring

theorem powers (hm : m < 1) (hn : 1 < n) (hl : 0 < l) (hr : 0 < r)
    (hB : ∀ x ∈ S, l ≤ ρ.val x ∧ ρ.val x ≤ r)
    (ho : ∀ x ∈ S, ∀ y ∈ S, ρ.val y < ρ.val x ↔ ‖x‖ < ‖y‖) :
    ∃ γ l' r' : ℝ, γ < 0 ∧ 0 < l' ∧
      (∀ x ∈ S, l' ≤ weight m ρ.val x ∧ weight m ρ.val x ≤ r' ∧
        weight n ρ.val x = (weight m ρ.val x)^γ) ∧
      (∀ x ∈ S, ∀ y ∈ S, weight m ρ.val x < weight m ρ.val y ↔ ‖x‖ < ‖y‖) := by
  have hm' := sub_neg.mpr hm
  have hp (x : Space N) (hx : x ∈ S) := hl.trans_le (hB x hx).1
  refine ⟨(n-1)/(m-1), r^(m-1), l^(m-1), div_neg_of_pos_of_neg (sub_pos.mpr hn) hm',
    Real.rpow_pos_of_pos hr _, ?_, ?_⟩
  · intro x hx
    refine ⟨Real.rpow_le_rpow_of_nonpos (hp x hx) (hB x hx).2 hm'.le,
      Real.rpow_le_rpow_of_nonpos hl (hB x hx).1 hm'.le, ?_⟩
    unfold weight
    rw [← Real.rpow_mul (hp x hx).le, mul_div_cancel₀ _ hm'.ne]
  · intro x hx y hy
    exact (Real.rpow_lt_rpow_iff_of_neg (hp x hx) (hp y hy) hm').trans (ho x hx y hy)

theorem profile_negative (hR : 0 < R) (hm : m < 1) (hn : n ≤ 2)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hx : MemLp (weight m ρ.val) 2 (coreMeasure N R))
    (hy : MemLp (weight n ρ.val) 2 (coreMeasure N R))
    (hp : ∀ᵐ x ∂coreMeasure N R, 0 < ρ.val x)
    (hρ : ∀ᵐ x ∂coreMeasure N R, (L ρ).val x =
      (a*(m-2)) * weight m ρ.val x + (b*(n-2)) * weight n ρ.val x) :
    inner ℝ ρ (L ρ) < 0 := by
  let H := radial (coreMeasure N R)
  have hmo (s : ℝ) (hs : MemLp (weight s ρ.val) 2 (coreMeasure N R)) :
      0 < moment H (weight s ρ.val) hs ρ := by
    exact moment_pos H (core_pos hR) _ hs
      (hp.mono fun _ h => Real.rpow_pos_of_pos h _) ρ hp
  rw [pairing_of_ae H hx hy _ _ (L ρ) hρ ρ]
  exact add_neg_of_neg_of_nonpos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (sub_neg.mpr (hm.trans one_lt_two))) (hmo m hx))
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hn))
      (hmo n hy).le)

theorem state (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < min 2 (N:ℝ))
    (hR : 0 < R) (hw : ∀ x, 0 < w x) (ht : 0 < t) (hact : Scaled w α t L)
    (hm : m < 1) (hn : 1 < n) (hn2 : n ≤ 2) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hr : 0 < r) (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (hB : ∀ x ∈ S, l ≤ ρ.val x ∧ ρ.val x ≤ r)
    (ho : ∀ x ∈ S, ∀ y ∈ S, ρ.val y < ρ.val x ↔ ‖x‖ < ‖y‖)
    (hs : ∀ᵐ x ∂coreMeasure N R, w ‖x‖ = slope m n a b (ρ.val x))
    (he : ∀ᵐ x ∂coreMeasure N R, t * Osc.field α R ρ.val x = force m n a b (ρ.val x))
    (htan : ∀ f, (∫ x, force m n a b (ρ.val x) * f.val x ∂coreMeasure N R) = 0 →
      0 ≤ inner ℝ f (L f)) :
    L.toLinearMap.IsSymmetric ∧ Gal.Negative L ∧
      ∃ E : Gal.H N R ≃L[ℝ] Gal.H N R, ∀ f, E f = L f := by
  have hp := hS.mono fun x hx => hl.trans_le (hB x hx).1
  have hρ := on_profile hact hp hs he
  obtain ⟨γ,l',r',hg,hl',hB',ho'⟩ := powers hm hn hl hr hB ho
  have hmeas := radial_measurable hS (fun x hx => ⟨(hB' x hx).1,(hB' x hx).2.1⟩)
    (fun x hx y hy => (ho' x hx y hy).mp)
  obtain ⟨hx,hy⟩ := weights hg hl' hS hB' hmeas
  have hneg := profile_negative hR hm hn2 ha hb.le hx hy hp hρ
  have hne : a * (b*(n-2)) ≠ (a*(m-2)) * b := by
    apply ne_of_gt
    linarith only [mul_pos (mul_pos ha hb) (sub_pos.mpr (hm.trans hn))]
  exact scaled_iso hN hα hαN hR hw ht hact hg hl' hS hB' ho' htan ⟨ρ,hneg⟩ hρ hne

def expo (m n : ℝ) := (n - 1)/(m - 1)
def law (m n x : ℝ) := (m*(n-1)*x + n*(1-m)*x^(expo m n))/(n-m)
def jet (m n x : ℝ) := ((m-1)*m*(n-1)*x + (n-1)*n*(1-m)*x^(expo m n))/(n-m)

def left (m n : ℝ) := m*(n-1)/(n-m)
def right (m n : ℝ) := n*(1-m)/(n-m)

theorem normalize {z : ℝ} (hm : m < 1) (hz : 0 < z) :
    force m n (left m n) (right m n) z = law m n (z^(m-1)) ∧
    slope m n (left m n) (right m n) z * z = jet m n (z^(m-1)) := by
  have hpow : (z^(m-1))^(expo m n) = z^(n-1) := by
    unfold expo
    rw [← Real.rpow_mul hz.le, mul_div_cancel₀ _ (sub_neg.mpr hm).ne]
  have hpw (s : ℝ) : z^(s-2) * z = z^(s-1) := by
    rw [← Real.rpow_add_one hz.ne', show s-2+1=s-1 by ring]
  constructor
  · rw [law, hpow]
    unfold force left right
    ring
  · rw [jet, hpow, slope, add_mul, mul_assoc, mul_assoc (right m n * (n-1)), hpw, hpw]
    unfold left right
    ring

theorem normalized_state (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < min 2 (N:ℝ))
    (hR : 0 < R) (hw : ∀ x, 0 < w x) (ht : 0 < t) (hact : Scaled w α t L)
    (h0 : 0 < m) (hm : m < 1) (hn : 1 < n) (hn2 : n ≤ 2)
    (hl : 0 < l) (hr : 0 < r) (hS : ∀ᵐ x ∂coreMeasure N R, x ∈ S)
    (hB : ∀ x ∈ S, l ≤ ρ.val x ∧ ρ.val x ≤ r)
    (ho : ∀ x ∈ S, ∀ y ∈ S, ρ.val y < ρ.val x ↔ ‖x‖ < ‖y‖)
    (hj : ∀ᵐ x ∂coreMeasure N R, w ‖x‖ * ρ.val x = jet m n ((ρ.val x)^(m-1)))
    (he : ∀ᵐ x ∂coreMeasure N R, t * Osc.field α R ρ.val x = law m n ((ρ.val x)^(m-1)))
    (htan : ∀ f, (∫ x, law m n ((ρ.val x)^(m-1)) * f.val x ∂coreMeasure N R) = 0 →
      0 ≤ inner ℝ f (L f)) :
    L.toLinearMap.IsSymmetric ∧ Gal.Negative L ∧
      ∃ E : Gal.H N R ≃L[ℝ] Gal.H N R, ∀ f, E f = L f := by
  have hp := hS.mono fun x hx => hl.trans_le (hB x hx).1
  have hden := sub_pos.mpr (hm.trans hn)
  have ha : 0 < left m n := div_pos (mul_pos h0 (sub_pos.mpr hn)) hden
  have hb : 0 < right m n := div_pos (mul_pos (zero_lt_one.trans hn) (sub_pos.mpr hm)) hden
  refine state hN hα hαN hR hw ht hact hm hn hn2 ha hb hl hr hS hB ho ?_ ?_ ?_
  · filter_upwards [hp,hj] with x hx heq
    exact mul_right_cancel₀ hx.ne' (heq.trans (normalize hm hx).2.symm)
  · filter_upwards [hp,he] with x hx heq
    exact heq.trans (normalize hm hx).1.symm
  · intro f hf
    apply htan
    refine Eq.trans (integral_congr_ae ?_) hf
    filter_upwards [hp] with x hx
    rw [(normalize (n:=n) hm hx).1]

section ContinuousProfile
open Chart

def clamp (r : ℝ) : Segment :=
  ⟨min |r| 1, le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩

theorem clamp_cont : Continuous clamp :=
  (continuous_abs.min continuous_const).subtype_mk _

theorem clamp_norm (x : Space N) : clamp ‖x‖ = coord x := by
  apply Subtype.ext
  change min |‖x‖| 1 = min ‖x‖ 1
  rw [abs_of_nonneg (norm_nonneg _)]

def extend (D : E) : C(ℝ,ℝ) := ⟨fun r => D (clamp r), D.continuous.comp clamp_cont⟩

theorem extend_norm (D : E) (x : Space N) : extend D ‖x‖ = D (coord x) :=
  congrArg D (clamp_norm x)

theorem mem_profile (N : ℕ) (f : E) :
    MemLp (fun x : Space N => f (coord x)) 2 (coreMeasure N 1) :=
  MemLp.of_bound (f.continuous.comp coord_cont).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x => f.norm_coe_le_norm (coord x))

def lift (N : ℕ) (f : E) : Gal.H N 1 :=
  ⟨(mem_profile N f).toLp _, ⟨extend f,
    (mem_profile N f).coeFn_toLp.trans (Eventually.of_forall fun x => (extend_norm f x).symm)⟩⟩

theorem lift_ae (N : ℕ) (f : E) :
    ∀ᵐ x ∂coreMeasure N 1, (lift N f).val x = f (coord x) :=
  (mem_profile N f).coeFn_toLp

theorem lift_zero (N : ℕ) : lift N 0 = 0 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [lift_ae N 0, Lp.coeFn_zero ℝ 2 (coreMeasure N 1)] with x h h0
  rw [h, Submodule.coe_zero, h0]
  rfl

theorem lift_injective (hN : 1 ≤ N) : Function.Injective (lift N) := by
  intro f g h
  have hz : ∀ᵐ x ∂coreMeasure N 1, f (coord x) = g (coord x) := by
    filter_upwards [lift_ae N f,lift_ae N g] with x hf hg
    rw [← hf,← hg,h]
  ext r
  refine forall_of_ae hN zero_lt_one (P:=fun r => f r = g r)
    (isClosed_eq f.continuous g.continuous) ?_ r
  simpa only [index,inv_one,one_smul] using hz

def Samples (N : ℕ) (α : ℝ) (T : E →L[ℝ] E) : Prop :=
  ∀ f : E, ∀ᵐ x ∂coreMeasure N 1, T f (coord x) =
    Osc.field α 1 (fun y => f (coord y)) x

theorem samples_of_chart {p : TfcTf000.Parameters} (hp : p.IsAdmissible)
    {e : Space p.N} (he : ‖e‖ = 1) {T : E →L[ℝ] E} (hT : Chart.Samples p e T) :
    Samples p.N p.alpha T := by
  intro f
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have h := Chart.conv_eval hp he hT zero_lt_one f hx
  simpa only [index, inv_one, one_smul, Real.one_rpow, one_mul, Osc.field] using h.symm

variable {D : E} {T : E →L[ℝ] E} {A : Gal.H N 1 →L[ℝ] Gal.H N 1}

theorem intertwine (ha : Scaled (extend D) α t A) (hs : Samples N α T) (f : E) :
    A (lift N f) = lift N (D * f - t • T f) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ha (lift N f), lift_ae N f, lift_ae N (D * f - t • T f), hs f]
    with x hx hf hg hT
  have hfield : Osc.field α 1 (lift N f).val x =
      Osc.field α 1 (fun y => f (coord y)) x := by
    apply integral_congr_ae
    filter_upwards [lift_ae N f] with y hy
    rw [hy]
  rw [hx, hg, hf, extend_norm, hfield, ← hT]
  rfl

theorem continuous_iso (hN : 1 ≤ N) (hd : ∀ r, 0 < D r)
    (hc : IsCompactOperator T) (ha : Scaled (extend D) α t A) (hs : Samples N α T)
    (hk : ∀ f, A f = 0 → f = 0) :
    ∃ B : E ≃L[ℝ] E, ∀ f, B f = D * f - t • T f := by
  let U : E →L[ℝ] E := t • T
  have hu : IsCompactOperator U := hc.smul t
  have hinj (f : E) (hf : D * f = U f) : f = 0 := by
    apply lift_injective hN
    rw [lift_zero]
    apply hk
    rw [intertwine ha hs, show D * f - t • T f = 0 from sub_eq_zero.mpr hf, lift_zero]
  have hbij := fredholm D (fun r => (hd r).ne') U hu hinj
  let B : E →L[ℝ] E := ContinuousLinearMap.mul ℝ E D - U
  have hB : Function.Bijective B.toLinearMap := hbij
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hB.1)
    (LinearMap.range_eq_top.mpr hB.2), fun _ => rfl⟩
end ContinuousProfile

section Duality
open Chart

def mass (N : ℕ) (f : E) := ∫ x, |f (coord x)| ∂coreMeasure N 1

theorem lift_pair (N : ℕ) (f g : E) :
    inner ℝ (lift N f) (lift N g) =
      ∫ x, f (coord x) * g (coord x) ∂coreMeasure N 1 := by
  change inner ℝ (lift N f).val (lift N g).val = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae N f, lift_ae N g] with x hf hg
  rw [Real.inner_apply,hf,hg]

theorem mass_test (N : ℕ) (f g : E) :
    inner ℝ (lift N f) (lift N g) ≤ ‖f‖ * mass N g := by
  rw [lift_pair,mass,← integral_const_mul]
  refine integral_mono_ae (Ji N (f*g)) ((Ji N g).abs.const_mul _) ?_
  filter_upwards with x
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (coord x)) (abs_nonneg _)

theorem mass_dual (N : ℕ) (f : E) {C : ℝ}
    (h : ∀ g : E, ‖g‖ ≤ 1 → inner ℝ (lift N g) (lift N f) ≤ C) :
    mass N f ≤ C := by
  let μ := coreMeasure N 1
  have bound (ε : ℝ) (he : 0 < ε) : mass N f ≤ C + μ.real univ * ε := by
    have hp (x : Segment) : 0 < |f x| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) he
    let g : E := ⟨fun x => f x / (|f x| + ε),
      f.continuous.div (f.continuous.abs.add continuous_const) (fun x => (hp x).ne')⟩
    have hg : ‖g‖ ≤ 1 := by
      apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro x
      change ‖f x / (|f x| + ε)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp x),div_le_one (hp x)]
      exact le_add_of_nonneg_right he.le
    have h1 := h g hg
    rw [lift_pair] at h1
    have h2 : Integrable (fun x => g (coord x) * f (coord x)) μ := Ji N (g*f)
    apply le_trans _ (add_le_add_left h1 (μ.real univ * ε))
    rw [← smul_eq_mul, ← integral_const, ← integral_add h2 (integrable_const ε)]
    apply integral_mono_ae (Ji N f).abs (h2.add (integrable_const ε))
    filter_upwards with x
    let r := f (coord x)
    change |r| ≤ r / (|r| + ε) * r + ε
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ (hp (coord x))]
    nlinarith only [sq_abs r,sq_nonneg ε]
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (μ.real univ)
  have hl := ht.const_add C
  rw [mul_zero, add_zero] at hl
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hl
    (fun n => bound (1/((n:ℝ)+1)) (by positivity))

theorem mass_bound {A : Gal.H N 1 →L[ℝ] Gal.H N 1}
    (hs : A.toLinearMap.IsSymmetric) (B : E ≃L[ℝ] E)
    (hB : ∀ f, A (lift N f) = lift N (B f)) (f : E) :
    mass N f ≤ ‖B.symm.toContinuousLinearMap‖ * mass N (B f) := by
  apply mass_dual N f
  intro g hg
  have hnorm : ‖B.symm g‖ ≤ ‖B.symm.toContinuousLinearMap‖ :=
    (B.symm.toContinuousLinearMap.le_opNorm g).trans
      (mul_le_of_le_one_right (norm_nonneg _) hg)
  have hm : 0 ≤ mass N (B f) := integral_nonneg (fun _ => abs_nonneg _)
  rw [← B.apply_symm_apply g, ← hB, hs.apply_clm, hB]
  exact (mass_test N (B.symm g) (B f)).trans (mul_le_mul_of_nonneg_right hnorm hm)

end Duality

section Stationary
open Chart
variable {h D V : E} {T : E →L[ℝ] E} {A : Gal.H N 1 →L[ℝ] Gal.H N 1}

theorem jet_pos {z : ℝ} (h0 : 0 < m) (hm : m < 1) (hn : 1 < n) (hz : 1 ≤ z) :
    0 < jet m n (z^(m-1)) := by
  have hpow : (z^(m-1))^(expo m n) = z^(n-1) := by
    unfold expo
    rw [← Real.rpow_mul (zero_le_one.trans hz), mul_div_cancel₀ _ (sub_neg.mpr hm).ne]
  have hX : z^(m-1) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz (sub_neg.mpr hm).le
  have hY : 1 ≤ z^(n-1) := Real.one_le_rpow hz (sub_pos.mpr hn).le
  have hlt : m * z^(m-1) < n * z^(n-1) :=
    (mul_le_of_le_one_right h0.le hX).trans_lt
      ((hm.trans hn).trans_le (le_mul_of_one_le_right (zero_lt_one.trans hn).le hY))
  rw [jet,hpow]
  apply div_pos _ (sub_pos.mpr (hm.trans hn))
  convert mul_pos (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hm)) (sub_pos.mpr hlt) using 1
  ring

theorem law_pos {x : ℝ} (h0 : 0 < m) (hm : m < 1) (hn : 1 < n) (hx : 0 < x) :
    0 < law m n x :=
  div_pos (add_pos (mul_pos (mul_pos h0 (sub_pos.mpr hn)) hx)
    (mul_pos (mul_pos (zero_lt_one.trans hn) (sub_pos.mpr hm)) (Real.rpow_pos_of_pos hx _)))
    (sub_pos.mpr (hm.trans hn))

theorem bounded_tangent (hv : ∀ r, 0 < V r)
    (ht : ∀ f, bounded f → (∫ x, V (coord x) * f.val x ∂coreMeasure N 1) = 0 →
      0 ≤ inner ℝ f (A f)) (f : Gal.H N 1)
    (hf : (∫ x, V (coord x) * f.val x ∂coreMeasure N 1) = 0) :
    0 ≤ inner ℝ f (A f) := by
  let H := radial (coreMeasure N 1)
  let F := moment H _ (mem_profile N V)
  have hc : Continuous F := continuous_const.inner continuous_subtype_val
  have hb : bounded (lift N 1) := by
    refine ⟨1,?_⟩
    filter_upwards [lift_ae N 1] with x hx
    simp [hx]
  have hp : 0 < F (lift N 1) := by
    apply moment_pos H (core_pos zero_lt_one) _ (mem_profile N V)
      (Eventually.of_forall fun x => hv (coord x))
    filter_upwards [lift_ae N 1] with x hx
    simp [hx]
  refine extend_tangent F hc _ hb hp.ne' A ?_ f ?_
  · intro g hg he
    apply ht g hg
    exact (moment_apply H _ (mem_profile N V) g).symm.trans he
  · exact (moment_apply H _ (mem_profile N V) f).trans hf

theorem exists_scaled (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ))
    (hR : 0 < R) (hw : ∀ x, 0 < w x) (t : ℝ) :
    ∃ L : Gal.H N R →L[ℝ] Gal.H N R, Scaled w α t L := by
  obtain ⟨W,-,-,hW⟩ := Gal.multiplier N hR w hw
  obtain ⟨K,-,-,hK⟩ := actual_riesz hN hα hαN R
  refine ⟨W - t • K, ?_⟩
  intro f
  filter_upwards [hW f,hK f,Lp.coeFn_sub (W f).val (t • (K f).val),Lp.coeFn_smul t (K f).val]
    with x hW' hK' hs hm
  change ((W f).val - t • (K f).val) x = _
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul, hW', hK']
  rfl

theorem body (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < min 2 (N:ℝ))
    (h0 : 0 < m) (hm : m < 1) (hn : 1 < n) (hn2 : n ≤ 2)
    (ht : 0 < t) (hs : Samples N α T) (hc : IsCompactOperator T)
    (hf : ∀ r, 1 ≤ h r) (hanti : StrictAnti h)
    (hj : ∀ r, D r * h r = jet m n ((h r)^(m-1)))
    (he : ∀ r, t * T h r = law m n ((h r)^(m-1)))
    (ha : Scaled (extend D) α t A)
    (htan : ∀ f, bounded f → (∫ x, T h (coord x) * f.val x ∂coreMeasure N 1) = 0 →
      0 ≤ inner ℝ f (A f)) :
    A.toLinearMap.IsSymmetric ∧ Gal.Negative A ∧
    (∃ U : Gal.H N 1 ≃L[ℝ] Gal.H N 1, ∀ f, U f = A f) ∧
    ∃ B : E ≃L[ℝ] E, (∀ f, B f = D * f - t • T f) ∧
      (∀ f, A (lift N f) = lift N (B f)) ∧
      ∀ f, mass N f ≤ ‖B.symm.toContinuousLinearMap‖ * mass N (B f) := by
  have hp (r) := zero_lt_one.trans_le (hf r)
  have hd (r) : 0 < D r := by
    have hi := jet_pos h0 hm hn (hf r)
    rw [← hj] at hi
    exact pos_of_mul_pos_left hi (hp r).le
  have hv (r) : 0 < T h r := by
    have hi := law_pos h0 hm hn (Real.rpow_pos_of_pos (hp r) (m-1))
    rw [← he] at hi
    exact pos_of_mul_pos_right hi ht.le
  let S := {x : Space N | ‖x‖ < 1 ∧ (lift N h).val x = h (coord x)}
  have hS : ∀ᵐ x ∂coreMeasure N 1, x ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_ball, lift_ae N h] with x hx hx'
    exact ⟨mem_ball_zero_iff.mp hx,hx'⟩
  have hb (x : Space N) (hx : x ∈ S) : 1 ≤ (lift N h).val x ∧ (lift N h).val x ≤ ‖h‖ + 1 := by
    rw [hx.2]
    exact ⟨hf _,(le_abs_self _).trans ((h.norm_coe_le_norm _).trans
      (le_add_of_nonneg_right zero_le_one))⟩
  have ho (x : Space N) (hx : x ∈ S) (y : Space N) (hy : y ∈ S) :
      (lift N h).val y < (lift N h).val x ↔ ‖x‖ < ‖y‖ := by
    rw [hx.2,hy.2,hanti.lt_iff_gt]
    change min ‖x‖ 1 < min ‖y‖ 1 ↔ _
    rw [min_eq_left hx.1.le,min_eq_left hy.1.le]
  have he' : ∀ᵐ x ∂coreMeasure N 1,
      t * Osc.field α 1 (lift N h).val x = law m n (((lift N h).val x)^(m-1)) := by
    filter_upwards [lift_ae N h,hs h] with x hx hx'
    rw [hx,← he,hx']
    apply congrArg (t * ·)
    apply integral_congr_ae
    filter_upwards [lift_ae N h] with y hy
    rw [hy]
  have hj' : ∀ᵐ x ∂coreMeasure N 1,
      extend D ‖x‖ * (lift N h).val x = jet m n (((lift N h).val x)^(m-1)) := by
    filter_upwards [lift_ae N h] with x hx
    rw [extend_norm,hx,hj]
  have ht' (f : Gal.H N 1)
      (hk : (∫ x, law m n (((lift N h).val x)^(m-1)) * f.val x ∂coreMeasure N 1) = 0) :
      0 ≤ inner ℝ f (A f) := by
    apply bounded_tangent hv htan
    apply (mul_eq_zero.mp _).resolve_left ht.ne'
    rw [← integral_const_mul]
    refine Eq.trans (integral_congr_ae ?_) hk
    filter_upwards [lift_ae N h] with x hx
    rw [← mul_assoc, he,hx]
  obtain ⟨hAs,hi,U,hU⟩ := normalized_state hN hα hαN zero_lt_one
    (fun x => hd (clamp x)) ht ha h0 hm hn hn2 zero_lt_one (by positivity : 0 < ‖h‖+1)
    hS hb ho hj' he' ht'
  have hk (f : Gal.H N 1) (hz : A f = 0) : f = 0 :=
    U.injective ((hU f).trans (hz.trans (map_zero U).symm))
  obtain ⟨B,hB⟩ := continuous_iso hN hd hc ha hs hk
  have hint (f : E) : A (lift N f) = lift N (B f) := by
    rw [hB,intertwine ha hs]
  exact ⟨hAs,hi,⟨U,hU⟩,B,hB,hint,mass_bound hAs B hint⟩
end Stationary

section Direct
open Chart
variable {h : E} {T : E →L[ℝ] E} {A : Gal.H N 1 →L[ℝ] Gal.H N 1}

def diagonal (m n : ℝ) (h : E) (hf : ∀ r, 1 ≤ h r) : E :=
  ⟨fun r => slope m n (left m n) (right m n) (h r), by
    have hp (x) := (zero_lt_one.trans_le (hf x)).ne'
    exact (continuous_const.mul (h.continuous.rpow_const (fun x => Or.inl (hp x)))).add
      (continuous_const.mul (h.continuous.rpow_const (fun x => Or.inl (hp x))))⟩

theorem diagonal_jet (hm : m < 1) (n : ℝ) (hf : ∀ r, 1 ≤ h r) (r : Segment) :
    diagonal m n h hf r * h r = jet m n ((h r)^(m-1)) :=
  (normalize hm (zero_lt_one.trans_le (hf r))).2

def quadratic (N : ℕ) (α t : ℝ) (D : E) (f : Gal.H N 1) : ℝ :=
  ∫ x, f.val x * (D (coord x) * f.val x - t * Osc.field α 1 f.val x) ∂coreMeasure N 1

theorem quadratic_eq {D : E} (ha : Scaled (extend D) α t A) (f : Gal.H N 1) :
    inner ℝ f (A f) = quadratic N α t D f := by
  change inner ℝ f.val (A f).val = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha f] with x hx
  rw [Real.inner_apply, hx, extend_norm]

theorem direct (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < min 2 (N:ℝ))
    (h0 : 0 < m) (hm : m < 1) (hn : 1 < n) (hn2 : n ≤ 2)
    (ht : 0 < t) (hs : Samples N α T) (hc : IsCompactOperator T)
    (hf : ∀ r, 1 ≤ h r) (hanti : StrictAnti h)
    (he : ∀ r, t * T h r = law m n ((h r)^(m-1)))
    (htan : ∀ f, bounded f → (∫ x, T h (coord x) * f.val x ∂coreMeasure N 1) = 0 →
      0 ≤ quadratic N α t (diagonal m n h hf) f) :
    let D := diagonal m n h hf
    ∃ A : Gal.H N 1 →L[ℝ] Gal.H N 1, Scaled (extend D) α t A ∧
    A.toLinearMap.IsSymmetric ∧ Gal.Negative A ∧
    (∃ U : Gal.H N 1 ≃L[ℝ] Gal.H N 1, ∀ f, U f = A f) ∧
    ∃ B : E ≃L[ℝ] E, (∀ f, B f = D * f - t • T f) ∧
      (∀ f, A (lift N f) = lift N (B f)) ∧
      ∀ f, mass N f ≤ ‖B.symm.toContinuousLinearMap‖ * mass N (B f) := by
  intro D
  have hd (r : Segment) : 0 < D r := by
    have hj := jet_pos h0 hm hn (hf r)
    rw [← diagonal_jet hm n hf] at hj
    exact pos_of_mul_pos_left hj (zero_le_one.trans (hf r))
  have hw : ∀ r, 0 < extend D r := fun r => hd (clamp r)
  obtain ⟨A,ha⟩ := exists_scaled hN hα (hαN.trans_le (min_le_right _ _)) zero_lt_one hw t
  refine ⟨A,ha,body hN hα hαN h0 hm hn hn2 ht hs hc hf hanti (diagonal_jet hm n hf) he ha ?_⟩
  intro f hb hz
  rw [quadratic_eq ha]
  exact htan f hb hz
end Direct

end ContactBody
end

noncomputable section
open Spectral079 Spectral079.Chart MeasureTheory ContactBody
namespace Contact
variable {N : ℕ} {α m n t S κ : ℝ} {M : E →L[ℝ] ℝ} {T : E →L[ℝ] E} {h D F H : E}

def moment (M : E →L[ℝ] ℝ) (F : E) : E →L[ℝ] ℝ :=
  M.comp (ContinuousLinearMap.mul ℝ E F)

theorem moment_eq (M : E →L[ℝ] ℝ) (F v : E) : moment M F v = M (v * F) := by
  rw [mul_comm];rfl

def derivative (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) (h D : E) (κ : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.mul ℝ E D - T + κ • (moment M (T h)).smulRight (T h)

lemma apply_derivative (M : E →L[ℝ] ℝ) (T : E →L[ℝ] E) (h D : E) (κ : ℝ) (x : E) :
    derivative M T h D κ x = D*x-T x+(κ*moment M (T h) x) • (T h) := by
  rw [mul_smul]; rfl

theorem invert (B : E ≃L[ℝ] E) (d : E →L[ℝ] ℝ) (L : E →L[ℝ] E) (ψ : E)
    (eq : ∀ x, L x = B x + (κ*d x) • B ψ) (ne : 1+κ*d ψ ≠ 0) :
    Function.Bijective L := by
  have c (x : E) : L x = B (x + (κ*d x) • ψ) := by rw [eq,map_add,map_smul]
  constructor
  · have ker : ∀ x, L x = 0 → x = 0 := by
      intro x hx
      rw [c,EmbeddingLike.map_eq_zero_iff] at hx
      have h : d x = 0 := by
        have e := congrArg d hx
        rw [map_add,map_smul,smul_eq_mul,map_zero] at e
        apply (mul_eq_zero.mp (show (1+κ*d ψ)*d x = 0 by linarith only [e])).resolve_left ne
      simpa [h] using hx
    intro x y e
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,e,sub_self]))
  intro y
  let z := B.symm y
  let a := κ*d z/(1+κ*d ψ)
  have e : κ*d (z-a • ψ) = a := by
    rw [map_sub,map_smul,smul_eq_mul]
    have ha : a*(1+κ*d ψ) = κ*d z := div_mul_cancel₀ _ ne
    linarith only [ha]
  exact ⟨z - a • ψ, by rw [c,e,sub_add_cancel]; exact B.apply_symm_apply y⟩

lemma positive (aver : Averages N M) : ContactDilation.Pos M := by
  intro f hf
  rw [aver]
  exact integral_nonneg (fun _ => hf _)

lemma symmetric {A : Gal.H N 1 →L[ℝ] Gal.H N 1} (aver : Averages N M)
    (hs : A.toLinearMap.IsSymmetric)
    (B : E ≃L[ℝ] E) (hB : ∀ x, B x = D * x - T x)
    (lifted : ∀ x, A (lift N x) = lift N (B x)) : ContactDilation.Symmetric M T := by
  have v (x y : E) : inner ℝ (lift N x) (lift N y) = M (x * y) := by
    rw [lift_pair,aver]; rfl
  intro x y
  have id := hs.apply_clm (lift N x) (lift N y)
  rw [lifted,lifted,v,v,hB,hB,sub_mul,mul_sub,map_sub,map_sub,
    show D*x*y=x*(D*y) by ring] at id
  linarith only [id]

lemma law_unity (hl : m < 1) (hn : 1 < n) :
    ContactShell.law m n 1 = 1 := by
  unfold ContactShell.law
  rw [Real.one_rpow,div_eq_iff (sub_pos.mpr (hl.trans hn)).ne']
  ring

theorem regular (hN : 1 ≤ N) (hα : 0 < α) (haN : α < min 2 (N:ℝ))
    (h0 : 0 < m) (hm : m < 1) (hn : 1 < n) (hn2 : n ≤ 2)
    (ht : 0 < t) (hs : ContactBody.Samples N α T) (hc : IsCompactOperator T)
    (aver : Averages N M) (hf : ∀ r, 1 ≤ h r) (hanti : StrictAnti h)
    (he : ∀ r, t * T h r = ContactBody.law m n ((h r)^(m-1)))
    (htan : ∀ f, bounded f → (∫ x, T h (coord x) * f.val x ∂coreMeasure N 1) = 0 →
      0 ≤ quadratic N α t (diagonal m n h hf) f)
    (h1 : h 1 = 1) (c1 : H 1 = 1) (hk : κ*((N:ℝ)*M H) = α)
    (s : Shrink N α S M (t • T)) (hp : 0 < S)
    (sec : s.Secants h H (diagonal m n h hf))
    (app : Approximation (t • T) (diagonal m n h hf) h m) :
    Function.Bijective (derivative M (t • T) h (diagonal m n h hf) κ) := by
  let D := diagonal m n h hf
  let J := t • T
  obtain ⟨A,_,ha,_,_,B,hB,bridge,_⟩ :=
    direct hN hα haN h0 hm hn hn2 ht hs hc hf hanti he htan
  have act (x : E) : B x = D*x-J x := hB x
  have sym := symmetric aver ha B act bridge
  let ψ := B.symm (J h)
  have hψ : ψ*D-J ψ = J h := by rw [mul_comm,←act]; exact B.apply_symm_apply _
  have hV (r) : J h r = ContactShell.law m n ((h r)^(m-1)) := he r
  have hd (r) : D r * h r = ContactShell.jet m n ((h r)^(m-1)) :=
    diagonal_jet hm n hf r
  have e : J h 1 = 1 := by rw [hV,h1,Real.one_rpow,law_unity hm hn]
  have ne := schur h0 hm hn hV hd h1 e c1 app ψ hψ s hp (positive aver) sym hanti.antitone sec hk
  refine invert (κ:=κ) B (moment M (J h)) _ ψ ?_ (by rwa [moment_eq])
  intro x
  rw [apply_derivative,act x]
  change D*x-J x+(κ*moment M (J h) x) • J h = _
  rw [show B ψ = J h from B.apply_symm_apply _]

end Contact
end

noncomputable section
open MeasureTheory Filter Topology Set Metric Spectral079 Spectral079.Chart
open TfcTf000 (Parameters rieszKernel)

namespace ContactScale
variable {N : ℕ} {a : Parameters} {r : ℝ} {M : E →L[ℝ] ℝ} {T : E →L[ℝ] E}

def unit (r : ℝ) : Segment :=
  ⟨max 0 (min r 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

def dil (r : ℝ) (f : E) : E :=
  ⟨fun t => f (unit r * t), f.continuous.comp (continuous_const.mul continuous_id)⟩

def skin (N : ℕ) (r : ℝ) : Set (Space N) := ball 0 1 \ ball 0 r

def area (N : ℕ) : ℝ := (N:ℝ) * volume.real (ball (0 : Space N) 1)

def edge (N : ℕ) (r : ℝ) (f : E) :=
  ∫ x in skin N r, f (coord x)

theorem near : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin

theorem dil_index (hr : 0 < r) (hr' : r ≤ 1) (f : E) {x : Space N}
    (hx : x ∈ ball (0 : Space N) r) : dil r f (index r x) = f (coord x) := by
  apply congrArg f
  apply Subtype.ext
  change max 0 (min r 1) * (index r x : ℝ) = min ‖x‖ 1
  rw [min_eq_left hr', max_eq_right hr.le, index_norm hr hx, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le, mul_inv_cancel_left₀ hr.ne',
    min_eq_left ((mem_ball_zero_iff.mp hx).le.trans hr')]

theorem scale_one (hr : 0 < r) (hr' : r ≤ 1) (f : E) :
    (∫ x, f (coord x) ∂coreMeasure N r) =
      r^(N:ℝ) * ∫ x, dil r f (coord x) ∂coreMeasure N 1 := by
  rw [← set_scale hr (fun x : Space N => dil r f (coord x))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact (dil_index hr hr' f hx).symm

theorem meas_skin (N : ℕ) (r : ℝ) : MeasurableSet (skin N r) :=
  measurableSet_ball.diff measurableSet_ball

theorem skin_sub (N : ℕ) (r : ℝ) : skin N r ⊆ ball 0 1 := fun _ hx => hx.1

theorem vol (N : ℕ) (hr : 0 < r) (hr' : r ≤ 1) :
    volume.real (skin N r) = (1-r^(N:ℝ))*volume.real (ball (0 : Space N) 1) := by
  have hv := set_scale hr (fun _ : Space N => (1:ℝ))
  simp only [coreMeasure,setIntegral_const,smul_eq_mul,mul_one] at hv
  rw [skin, measureReal_sdiff (ball_subset_ball hr') measurableSet_ball
    measure_ball_lt_top.ne, hv, sub_mul,one_mul]

theorem slope_pow (p : ℝ) :
    Tendsto (fun r : ℝ => (1-r^p)/(1-r)) (𝓝[<] 1) (𝓝 p) := by
  have h := (Real.hasDerivAt_rpow_const (x:=1) (p:=p)
    (Or.inl one_ne_zero)).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)
  rw [Real.one_rpow,mul_one] at h
  apply h.congr'
  filter_upwards with r
  rw [slope_def_field]
  simp only [Real.one_rpow]
  exact (neg_div_neg_eq _ _).symm.trans (by rw [neg_sub,neg_sub])

theorem vol_limit (N : ℕ) :
    Tendsto (fun r : ℝ => volume.real (skin N r)/(1-r)) (𝓝[<] 1) (𝓝 (area N)) := by
  apply ((slope_pow (N:ℝ)).mul_const (volume.real (ball (0 : Space N) 1))).congr'
  filter_upwards [near] with r hr
  rw [vol N hr.1 hr.2.le, div_mul_eq_mul_div]

theorem pow_limit (p : ℝ) :
    Tendsto (fun r : ℝ => r^p) (𝓝[<] 1) (𝓝 1) := by
  have h := (Real.hasDerivAt_rpow_const (x:=1) (p:=p)
    (Or.inl one_ne_zero)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simpa only [Real.one_rpow] using h

theorem cut_limit {p A B : ℝ} {F G : ℝ → ℝ}
    (hg : Tendsto (fun r => G r / (1-r)) (𝓝[<] 1) (𝓝 B))
    (he : ∀ᶠ r in 𝓝[<] (1:ℝ), A = r^p * F r + G r) :
    Tendsto (fun r => (F r-A)/(1-r)) (𝓝[<] 1) (𝓝 (p*A - B)) := by
  have h := (((slope_pow p).mul_const A).sub hg).div (pow_limit p) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [near,he] with r hr h
  have hn := (Real.rpow_pos_of_pos hr.1 p).ne'
  have hd := (sub_pos.mpr hr.2).ne'
  rw [Pi.div_apply,h]
  field_simp
  ring

theorem skin_finite (N : ℕ) (r : ℝ) : volume (skin N r) < ⊤ :=
  (measure_mono (skin_sub N r)).trans_lt measure_ball_lt_top

theorem vol_pos (hN : 1 ≤ N) (hr : 0 < r) (hr' : r < 1) :
    0 < volume.real (skin N r) := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  rw [vol N hr hr'.le]
  exact mul_pos (sub_pos.mpr (Real.rpow_lt_one hr.le hr' hpos))
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)

theorem thin_limit (hN : 1 ≤ N) {u : ℝ → Space N → ℝ} {z : ℝ}
    (hi : ∀ᶠ r in 𝓝[<] (1:ℝ), IntegrableOn (u r) (skin N r) volume)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[<] (1:ℝ),
      ∀ᵐ x ∂volume.restrict (skin N r), ‖u r x - z‖ ≤ ε) :
    Tendsto (fun r => (∫ x in skin N r, u r x)/(1-r)) (𝓝[<] 1) (𝓝 (area N * z)) := by
  have hzero : Tendsto (fun r => (∫ x in skin N r, u r x - z) / volume.real (skin N r))
      (𝓝[<] 1) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [near,hu (ε/2) (half_pos hε)] with r hr h
    rw [dist_zero_right,norm_div,Real.norm_of_nonneg measureReal_nonneg]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact (div_le_iff₀ (vol_pos hN hr.1 hr.2)).mpr
      (norm_setIntegral_le_of_norm_le_const_ae (skin_finite N r) h)
  have hh := (vol_limit N).mul (hzero.add_const z)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [near,hi] with r hr hi'
  have hp := (vol_pos hN hr.1 hr.2).ne'
  have hd := (sub_pos.mpr hr.2).ne'
  rw [integral_sub hi' (integrableOn_const (skin_finite N r).ne),setIntegral_const,smul_eq_mul]
  field_simp
  ring

theorem edge_limit (hN : 1 ≤ N) (f : E) :
    Tendsto (fun r => edge N r f / (1-r)) (𝓝[<] 1) (𝓝 (area N * f 1)) := by
  apply thin_limit (u:=fun _ x => f (coord x)) hN
  · exact Eventually.of_forall fun r => (Ji N f).mono_measure
      (Measure.restrict_mono (skin_sub N r) le_rfl)
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousAt_iff.mp (f.continuousAt (x:=1)) ε hε
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (sub_lt_self (1:ℝ) hδ))] with r hr
  filter_upwards [ae_restrict_mem (meas_skin N r)] with x hx
  rw [← dist_eq_norm]
  apply (hf _).le
  have hu := mem_ball_zero_iff.mp hx.1
  have hl : r ≤ ‖x‖ := le_of_not_gt fun h => hx.2 (mem_ball_zero_iff.mpr h)
  change dist (min ‖x‖ 1) (1:ℝ) < δ
  rw [min_eq_left hu.le,Real.dist_eq,abs_of_neg (sub_neg.mpr hu)]
  linarith only [hr,hl]

theorem single (hN : 1 ≤ N) (hm : Averages N M) (f : E) :
    Tendsto (fun r => (M (dil r f) - M f)/(1-r)) (𝓝[<] 1)
      (𝓝 ((N:ℝ)*M f - area N * f 1)) := by
  refine cut_limit (edge_limit hN f) ?_
  filter_upwards [near] with r hr
  rw [hm, hm, ← scale_one hr.1 hr.2.le, edge, skin,
    setIntegral_sdiff measurableSet_ball (Ji N f) (ball_subset_ball hr.2.le)]
  unfold coreMeasure
  ring

theorem unit_val (hr : 0 < r) (hr' : r ≤ 1) (s : Segment) :
    (↑(unit r * s) : ℝ) = r * (s:ℝ) := by
  change max 0 (min r 1) * (s:ℝ) = _
  rw [min_eq_left hr',max_eq_right hr.le]

theorem move_left (hr : 0 < r) (hr' : r ≤ 1) (s : Segment) : unit r * s ≤ s := by
  change (↑(unit r*s) : ℝ) ≤ (s:ℝ)
  rw [unit_val hr hr']
  exact mul_le_of_le_one_left s.property.1 hr'

theorem dil_limit (f : E) : Tendsto (fun r => dil r f) (𝓝[<] 1) (𝓝 f) := by
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
    f.continuous) ε hε
  filter_upwards [near,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (sub_lt_self (1:ℝ) hδ))] with r hr hr'
  intro s
  change dist (f s) (f (unit r*s)) < ε
  apply hf
  change dist (s:ℝ) (↑(unit r*s):ℝ) < δ
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (↑(unit r*s):ℝ) ≤ (s:ℝ) from
    move_left hr.1 hr.2.le s)),unit_val hr.1 hr.2.le]
  have hu := mul_le_of_le_one_right (sub_pos.mpr hr.2).le s.property.2
  linarith only [hr',hu]

theorem dil_mul (r : ℝ) (f g : E) : dil r (f*g) = dil r f * dil r g := rfl

def box (a : Parameters) (s d : Set (Space a.N)) (f g : E) :=
  ∫ x in s, f (coord x) * ∫ y in d, rieszKernel a.N a.alpha (x-y) * g (coord y)

theorem kernel_round (ha : a.IsAdmissible) : Round (rieszKernel a.N a.alpha) := by
  rw [TfcTf000.rieszKernel_eq_norm_rpow ha.alpha_lt_N]
  intro x y hxy
  dsimp
  rw [hxy]

theorem box_int (ha : a.IsAdmissible) {s d : Set (Space a.N)} (hs : s ⊆ ball 0 1)
    (hd : d ⊆ ball 0 1) (f g : E) :
    Integrable (fun z : Space a.N × Space a.N =>
      f (coord z.1) * (rieszKernel a.N a.alpha (z.1 - z.2) * g (coord z.2)))
      ((volume.restrict s).prod (volume.restrict d)) := by
  have hk := translated_bound (R:=(1:ℝ)) (TfcTf000.rieszKernel_measurable a.N a.alpha)
    (TfcTf000.rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N) (kernel_round ha)
    (TfcTf000.rieszKernel_integrableOn_ball ha.1 ha.alpha_pos ha.alpha_lt_N (2*1)) zero_lt_one
  apply Integrable.mono_measure _ (Measure.prod_mono (Measure.restrict_mono hs le_rfl)
    (Measure.restrict_mono hd le_rfl))
  exact (hk.pair (Ji a.N g)).bdd_mul
    (f.continuous.comp (coord_cont.comp continuous_fst)).aestronglyMeasurable
    (Eventually.of_forall fun z => f.norm_coe_le_norm (coord z.1))

theorem box_outer (ha : a.IsAdmissible) {d : Set (Space a.N)} (hd : d ⊆ ball 0 1)
    (f g : E) :
    IntegrableOn (fun x => f (coord x) * ∫ y in d,
      rieszKernel a.N a.alpha (x-y) * g (coord y)) (ball 0 1) volume := by
  have hint := (box_int ha (Subset.refl _) hd f g).integral_prod_left
  simp only [integral_const_mul] at hint
  exact hint

theorem box_swap (ha : a.IsAdmissible) {s d : Set (Space a.N)} (hs : s ⊆ ball 0 1)
    (hd : d ⊆ ball 0 1) (f g : E) :
    box a s d f g = box a d s g f := by
  unfold box
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (box_int ha hs hd f g)]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [kernel_round ha (norm_sub_rev x y)]
  ring

variable {e : Space a.N}

theorem box_full (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    {s : Set (Space a.N)} (hs : s ⊆ ball 0 1) (f g : E) :
    box a s (ball 0 1) f g = ∫ x in s, (f * T g) (coord x) := by
  apply integral_congr_ae
  have hx : ∀ᵐ x ∂volume.restrict s, x ∈ ball (0 : Space a.N) 1 :=
    ae_mono (Measure.restrict_mono hs le_rfl) (ae_restrict_mem measurableSet_ball)
  filter_upwards [hx] with x hx'
  have h := conv_eval ha he hT one_pos g hx'
  simp only [index,inv_one,one_smul,Real.one_rpow,one_mul] at h
  exact congrArg (f (coord x) * ·) h

theorem box_scaled (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (hr : 0 < r) (hr' : r ≤ 1) (f g : E) :
    box a (ball 0 r) (ball 0 r) f g =
      r^((a.N:ℝ)+a.alpha) * M (dil r f * T (dil r g)) := by
  rw [hm,add_comm (a.N:ℝ),Real.rpow_add hr,mul_assoc,
    ← set_scale hr (fun x : Space a.N => (dil r f * T (dil r g)) (coord x)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hz : (∫ y in ball 0 r, rieszKernel a.N a.alpha (x-y) * g (coord y)) =
      r^a.alpha * T (dil r g) (index r x) := by
    refine Eq.trans (integral_congr_ae ?_) (conv_eval ha he hT hr (dil r g) hx)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [dil_index hr hr' g hy]
  change _ = r^a.alpha * (dil r f (index r x) * T (dil r g) (index r x))
  rw [hz,dil_index hr hr' f hx,mul_left_comm]

theorem box_split (ha : a.IsAdmissible) (hr : r ≤ 1)
    {d : Set (Space a.N)} (hd : d ⊆ ball 0 1) (f g : E) :
    box a (skin a.N r) d f g = box a (ball 0 1) d f g - box a (ball 0 r) d f g :=
  setIntegral_sdiff measurableSet_ball (box_outer ha hd f g) (ball_subset_ball hr)

theorem box_expansion (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (hr : 0 < r) (hr' : r ≤ 1) (f g : E) :
    M (f * T g) =
      r^((a.N:ℝ)+a.alpha) * M (dil r f * T (dil r g)) +
       (edge a.N r (f * T g) + edge a.N r (g * T f) -
          box a (skin a.N r) (skin a.N r) f g) := by
  have hsub := skin_sub a.N r
  have hin : ball (0 : Space a.N) r ⊆ ball 0 1 := ball_subset_ball hr'
  have eq0 : box a (ball 0 1) (ball 0 1) f g = M (f * T g) := by
    rw [hm]
    exact box_full ha he hT (Subset.refl _) f g
  have eq1 : box a (skin a.N r) (ball 0 1) f g = edge a.N r (f * T g) :=
    box_full ha he hT hsub f g
  have eq2 : box a (skin a.N r) (ball 0 1) g f = edge a.N r (g * T f) :=
    box_full ha he hT hsub g f
  rw [← eq0, ← eq1, ← eq2, ← box_scaled ha he hT hm hr hr', box_split ha hr' hsub,
    box_swap ha (Subset.refl _) hsub f g, box_swap ha hin hsub f g,
    box_split ha hr' hin, box_swap ha (Subset.refl _) hin g f,
    box_swap ha hin hin g f, box_split ha hr' (Subset.refl _) f g]
  ring

theorem symmetric (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (f g : E) : M (f * T g) = M (T f * g) := by
  rw [mul_comm (T f),hm,hm]
  exact (box_full ha he hT (Subset.refl _) f g).symm.trans
    ((box_swap ha (Subset.refl _) (Subset.refl _) f g).trans
      (box_full ha he hT (Subset.refl _) g f))

theorem positive (hm : Averages N M) (f : E) (hf : ∀ x, 0 ≤ f x) : 0 ≤ M f := by
  rw [hm]
  exact integral_nonneg fun _ => hf _

theorem kernel_tails {K : Space N → ℝ} (hm : Measurable K) (hn : ∀ x, 0 ≤ K x)
    (hr : Round K) (hi : Integrable K (coreMeasure N (2*1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ᵐ x ∂coreMeasure N 1,
      Integrable (fun y => K (x-y) - min (K (x-y)) (n:ℝ)) (coreMeasure N 1) ∧
      (∫ y, K (x-y) - min (K (x-y)) (n:ℝ) ∂coreMeasure N 1) ≤ ε := by
  let ν := coreMeasure N (2*1)
  let P (n : ℕ) (x : Space N) := min (K x) (n:ℝ)
  let L (n : ℕ) (x : Space N) := K x - P n x
  have hmP (n : ℕ) : Measurable (P n) := hm.min measurable_const
  have hnP (n : ℕ) (x : Space N) : 0 ≤ P n x := le_min (hn _) (by positivity)
  have hiP (n : ℕ) : Integrable (P n) ν := hi.mono' (hmP n).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hnP n x)]; exact min_le_left _ _)
  have hnL (n : ℕ) (x : Space N) : 0 ≤ L n x := sub_nonneg.mpr (min_le_left _ _)
  have hrL (n : ℕ) : Round (L n) := by
    intro x y hxy
    unfold L P
    rw [hr hxy]
  have hiL (n : ℕ) : Integrable (L n) ν := hi.sub (hiP n)
  have hL : Tendsto (fun n => ∫ x, L n x ∂ν) atTop (𝓝 0) := by
    have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => L n x) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
      filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K x))] with n hnx
      exact (sub_eq_zero.mpr (min_eq_left hnx).symm).symm
    have hb (n : ℕ) : ∀ᵐ x ∂ν, ‖L n x‖ ≤ K x := by
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (hnL n x)]
      exact sub_le_self _ (hnP n x)
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence K
      (fun n => (hiL n).aestronglyMeasurable) hi hb hlim
  obtain ⟨n,h⟩ := (hL.eventually_lt_const (half_pos hε)).exists
  have hd := translated_bound (hm.sub (hmP n)) (hnL n) (hrL n) (hiL n) (half_pos hε)
  have hh : (∫ x, L n x ∂ν) + ε/2 ≤ ε := by linarith only [h]
  exact ⟨n,hd.rows.mono fun _ hx => ⟨hx.1,hx.2.trans hh⟩⟩

theorem vol_zero (N : ℕ) :
    Tendsto (fun r => volume.real (skin N r)) (𝓝[<] 1) (𝓝 0) := by
  have h := ((pow_limit (N:ℝ)).const_sub 1).mul_const
    (volume.real (ball (0 : Space N) 1))
  rw [sub_self,zero_mul] at h
  apply h.congr'
  filter_upwards [near] with r hr
  exact (vol N hr.1 hr.2.le).symm

theorem small_rows (ha : a.IsAdmissible) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ᵐ x ∂coreMeasure a.N 1,
      (∫ y in skin a.N r, rieszKernel a.N a.alpha (x-y)) ≤ ε := by
  let K := rieszKernel a.N a.alpha
  obtain ⟨n,htail⟩ := kernel_tails (TfcTf000.rieszKernel_measurable a.N a.alpha)
    (TfcTf000.rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N) (kernel_round ha)
    (TfcTf000.rieszKernel_integrableOn_ball ha.1 ha.alpha_pos ha.alpha_lt_N (2*1)) (half_pos hε)
  have h := (vol_zero a.N).mul_const (n:ℝ)
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const (half_pos hε)] with r hr
  filter_upwards [htail] with x hx
  let L (y : Space a.N) := K (x-y) - min (K (x-y)) (n:ℝ)
  have hi : IntegrableOn L (ball 0 1) volume := hx.1
  have hs := skin_sub a.N r
  have hd := hi.mono_set hs
  have hc : IntegrableOn (fun _ : Space a.N => (n:ℝ)) (skin a.N r) volume :=
    integrableOn_const (skin_finite a.N r).ne
  have hpos (y : Space a.N) : 0 ≤ L y := sub_nonneg.mpr (min_le_left _ _)
  have hb : (∫ y in skin a.N r, L y) ≤ ε/2 :=
    (setIntegral_mono_set hi (Eventually.of_forall hpos) (Eventually.of_forall hs)).trans hx.2
  have hiK : IntegrableOn (fun y => K (x-y)) (ball 0 1) volume := Vrow ha x
  refine le_trans (setIntegral_mono_on (hiK.mono_set hs) (hd.add hc) (meas_skin _ _) ?_) ?_
  · intro y _
    change K (x-y) ≤ L y + n
    unfold L
    linarith only [min_le_right (K (x-y)) (n:ℝ)]
  · simp only [Pi.add_apply]
    rw [integral_add hd hc, setIntegral_const,smul_eq_mul]
    linarith only [hb,hr]

theorem small_shell (ha : a.IsAdmissible) (f g : E) :
    Tendsto (fun r => box a (skin a.N r) (skin a.N r) f g / (1-r))
      (𝓝[<] 1) (𝓝 0) := by
  let K := rieszKernel a.N a.alpha
  let u := fun r (x : Space a.N) =>
    f (coord x) * ∫ y in skin a.N r, K (x-y) * g (coord y)
  have hint (r : ℝ) : IntegrableOn (u r) (skin a.N r) volume :=
    (box_outer ha (skin_sub _ _) f g).mono_set (skin_sub _ _)
  have hnorm (r : ℝ) (x : Space a.N) :
      ‖u r x‖ ≤ (‖f‖ * ‖g‖) * ∫ y in skin a.N r, K (x-y) := by
    have hrow : IntegrableOn (fun y => K (x-y)) (ball 0 1) volume := Vrow ha x
    have hprod : IntegrableOn (fun y => K (x-y) * g (coord y)) (ball 0 1) volume := Vint ha x g
    have hs := skin_sub a.N r
    unfold u
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (f.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hprod.mono_set hs).norm ((hrow.mono_set hs).const_mul ‖g‖) ?_)
    filter_upwards with y
    have hky : 0 ≤ K (x-y) := TfcTf000.rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _
    rw [norm_mul,Real.norm_of_nonneg hky,mul_comm]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) hky
  have ht := thin_limit (z:=0) ha.1 (Eventually.of_forall hint)
  rw [mul_zero] at ht
  apply ht
  intro ε hε
  let C := ‖f‖ * ‖g‖
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have he : 0 < ε / (C+1) := div_pos hε (by positivity)
  filter_upwards [small_rows ha he] with r hr
  filter_upwards [ae_mono (Measure.restrict_mono (skin_sub a.N r) le_rfl) hr] with x hx
  rw [sub_zero]
  refine (hnorm _ _).trans ((mul_le_mul_of_nonneg_left hx hC).trans ?_)
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
    (mul_div_cancel₀ _ (show C+1 ≠ 0 by positivity))

theorem interaction (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (f g : E) :
    Tendsto (fun r => (M (dil r f * T (dil r g)) - M (f * T g))/(1-r))
      (𝓝[<] 1) (𝓝 (((a.N:ℝ)+a.alpha) * M (f * T g) -
        area a.N * (f 1 * T g 1 + g 1 * T f 1))) := by
  have h := ((edge_limit ha.1 (f * T g)).add (edge_limit ha.1 (g * T f))).sub
    (small_shell ha f g)
  simp only [ContinuousMap.mul_apply,sub_zero,← mul_add,← add_div,← sub_div] at h
  refine cut_limit h ?_
  filter_upwards [near] with r hr
  exact box_expansion ha he hT hm hr.1 hr.2.le f g

theorem self_interaction (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (f : E) :
    Tendsto (fun r => (M (dil r f * T (dil r f)) - M (f * T f))/(1-r))
      (𝓝[<] 1) (𝓝 (((a.N:ℝ)+a.alpha) * M (f * T f) -
        2 * area a.N * (f 1 * T f 1))) := by
  have h := interaction ha he hT hm f f
  rw [← two_mul, mul_left_comm (area a.N), ← mul_assoc] at h
  exact h

theorem interaction_smul (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (t : ℝ) (f g : E) :
    let U := t • T
    Tendsto (fun r => (M (dil r f * U (dil r g)) - M (f * U g))/(1-r))
      (𝓝[<] 1) (𝓝 (((a.N:ℝ)+a.alpha) * M (f * U g) -
        area a.N * (f 1 * U g 1 + g 1 * U f 1))) := by
  intro U
  have heq (x y : E) : M (x * U y) = t * M (x * T y) := by
    change M (x * (t • T y)) = _
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have h := (interaction ha he hT hm f g).const_mul t
  have hval : t * (((a.N:ℝ) + a.alpha) * M (f * T g) - area a.N * (f 1 * T g 1 + g 1 * T f 1)) =
      ((a.N:ℝ) + a.alpha) * M (f * U g) - area a.N * (f 1 * U g 1 + g 1 * U f 1) := by
    rw [heq, show U g 1 = t * T g 1 from rfl, show U f 1 = t * T f 1 from rfl]
    ring
  rw [hval] at h
  apply h.congr'
  filter_upwards with r
  rw [heq, heq, ← mul_sub, mul_div_assoc]

theorem self_smul (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (t : ℝ) (f : E) :
    let U := t • T
    Tendsto (fun r => (M (dil r f * U (dil r f)) - M (f * U f))/(1-r))
      (𝓝[<] 1) (𝓝 (((a.N:ℝ)+a.alpha) * M (f * U f) - 2 * area a.N * (f 1 * U f 1))) := by
  intro U
  have h := interaction_smul ha he hT hm t f f
  dsimp only at h
  rw [← two_mul,mul_left_comm (area a.N),← mul_assoc] at h
  exact h

theorem symmetric_smul (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (t : ℝ) (f g : E) :
    M (f * (t • T) g) = M ((t • T) f * g) := by
  change M (f * (t • T g)) = M ((t • T f) * g)
  rw [mul_smul_comm,smul_mul_assoc,map_smul,map_smul,symmetric ha he hT hm]

theorem area_pos (hN : 1 ≤ N) : 0 < area N :=
  mul_pos (by exact_mod_cast (show 0 < N from hN))
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)

theorem dil_down (r : ℝ) (f : E) (hf : Antitone f) (x : Segment) :
    f x ≤ dil r f x := by
  apply hf
  change (↑(unit r) : ℝ) * (x:ℝ) ≤ (x:ℝ)
  exact mul_le_of_le_one_left x.property.1 (unit r).property.2

def rise (i : ℕ) : ℝ := 1 - 1/((i:ℝ)+2)

theorem rise_pos (i : ℕ) : 0 < rise i := by
  unfold rise
  apply sub_pos.mpr
  exact (div_lt_one (by positivity : 0 < (i:ℝ)+2)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])

theorem rise_lt (i : ℕ) : rise i < 1 :=
  sub_lt_self _ (by positivity)

theorem rise_tend : Tendsto rise atTop (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall rise_lt⟩
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun i : ℕ => 1/((i:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one, add_assoc,one_add_one_eq_two] using h
  unfold rise
  simpa only [sub_zero] using ht.const_sub 1

end ContactScale
end

noncomputable section
open Spectral079.Chart Filter Topology
namespace ContactSecant

def H (m n s : ℝ) := ((n-1)*s^m + (1-m)*s^n)/(n-m)
def F (m n s : ℝ) := (m*(n-1)*s^(m-1) + n*(1-m)*s^(n-1))/(n-m)
def ell (m n s : ℝ) :=
  ((m-1)*m*(n-1)*s^(m-1-1) + (n-1)*n*(1-m)*s^(n-1-1))/(n-m)

lemma derivH (m n : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (H m n) (F m n s) s := by
  have d (p : ℝ) := Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')
  unfold H F
  convert (((d m).const_mul (n-1)).add ((d n).const_mul (1-m))).div_const (n-m) using 1
  ring

lemma derivF (m n : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (F m n) (ell m n s) s := by
  have d (p : ℝ) := Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')
  unfold F ell
  convert (((d (m-1)).const_mul (m*(n-1))).add
    ((d (n-1)).const_mul (n*(1-m)))).div_const (n-m) using 1
  ring

def clip (s : ℝ) := max (1/2 : ℝ) s

lemma clip_eq {s : ℝ} (hs : 1 ≤ s) : clip s = s :=
  max_eq_right (le_trans (by norm_num) hs)

private lemma blend (a b p q d : ℝ) :
    Continuous (fun s => (a*(clip s)^p+b*(clip s)^q)/d) := by
  have c (k : ℝ) : Continuous fun s => (clip s)^k :=
    (continuous_const.max continuous_id).rpow_const
      (fun _ => Or.inl (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)).ne')
  exact ((continuous_const.mul (c p)).add (continuous_const.mul (c q))).div_const _

lemma contH (m n : ℝ) : Continuous (fun s => H m n (clip s)) :=
  blend (n-1) (1-m) m n (n-m)
lemma contF (m n : ℝ) : Continuous (fun s => F m n (clip s)) :=
  blend (m*(n-1)) (n*(1-m)) (m-1) (n-1) (n-m)
lemma contL (m n : ℝ) : Continuous (fun s => ell m n (clip s)) :=
  blend ((m-1)*m*(n-1)) ((n-1)*n*(1-m)) (m-1-1) (n-1-1) (n-m)

def makeH (m n : ℝ) (h : E) : E :=
  ⟨fun r => H m n (clip (h r)), (contH m n).comp h.continuous⟩
def makeF (m n : ℝ) (h : E) : E :=
  ⟨fun r => F m n (clip (h r)), (contF m n).comp h.continuous⟩
def makeL (m n : ℝ) (h : E) : E :=
  ⟨fun r => ell m n (clip (h r)), (contL m n).comp h.continuous⟩

variable {h : E} {r : Segment}

lemma makeH_apply (m n : ℝ) (hh : 1 ≤ h r) : makeH m n h r = H m n (h r) :=
  congrArg (H m n) (clip_eq hh)
lemma makeF_apply (m n : ℝ) (hh : 1 ≤ h r) : makeF m n h r = F m n (h r) :=
  congrArg (F m n) (clip_eq hh)
lemma makeL_apply (m n : ℝ) (hh : 1 ≤ h r) : makeL m n h r = ell m n (h r) :=
  congrArg (ell m n) (clip_eq hh)

def expo (m n : ℝ) := (n-1)/(m-1)
def law (m n x : ℝ) := (m*(n-1)*x + n*(1-m)*x^(expo m n))/(n-m)
def jet (m n x : ℝ) :=
  ((m-1)*m*(n-1)*x + (n-1)*n*(1-m)*x^(expo m n))/(n-m)

variable {m n : ℝ}

private lemma power {s : ℝ} (hs : 0 < s) (hm : m < 1) (n : ℝ) :
    (s^(m-1))^(expo m n) = s^(n-1) := by
  rw [← Real.rpow_mul hs.le, expo, mul_div_cancel₀ _ (sub_ne_zero.mpr hm.ne)]

lemma makeF_law (hm : m < 1) (n : ℝ) (hh : 1 ≤ h r) :
    makeF m n h r = law m n ((h r)^(m-1)) := by
  rw [makeF_apply m n hh, law, power (zero_lt_one.trans_le hh) hm]
  rfl

lemma makeL_jet (hm : m < 1) (n : ℝ) (hh : 1 ≤ h r) :
    makeL m n h r * h r = jet m n ((h r)^(m-1)) := by
  have hp := zero_lt_one.trans_le hh
  rw [makeL_apply m n hh, jet, power hp hm, ell, div_mul_eq_mul_div, add_mul,
    mul_assoc _ (_ ^ _), mul_assoc _ (_ ^ _), Real.rpow_sub_one hp.ne' (m-1),
    Real.rpow_sub_one hp.ne' (n-1), div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']

def average (f : ℝ → ℝ) (x y : ℝ) :=
  ∫ t in (0:ℝ)..1, f (clip (x + t*(y-x)))

lemma average_same (f : ℝ → ℝ) (x : ℝ) : average f x x = f (clip x) := by
  simp [average]

lemma average_sub {G f : ℝ → ℝ} (hf : Continuous fun s => f (clip s))
    (hd : ∀ s, 0 < s → HasDerivAt G (f s) s)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    G y - G x = average f x y * (y-x) := by
  let a (t : ℝ) := x + t*(y-x)
  have ha (t : ℝ) : HasDerivAt a (y-x) t := by
    simpa [a] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
  have d : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (G ∘ a) (f (clip (a t))*(y-x)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have he : 1 ≤ a t := by
      dsimp [a]
      nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hy),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx)]
    rw [clip_eq he]
    exact (hd _ (zero_lt_one.trans_le he)).comp t (ha t)
  have c : Continuous (fun t => f (clip (a t))*(y-x)) :=
    (hf.comp (continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt))).mul continuous_const
  rw [average, ← intervalIntegral.integral_mul_const]
  simpa [a] using (intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)).symm

def secant (f : ℝ → ℝ) (hf : Continuous fun s => f (clip s)) (h : E) : C(E,E) :=
  (⟨fun p : E × Segment => average f (h p.2) (p.1 p.2), by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : E × Segment => fun t => f (clip (h p.2 + t*(p.1 p.2 - h p.2)))) ?_ 0 1
    exact hf.comp (show Continuous (fun p : (E × Segment) × ℝ =>
      h p.1.2 + p.2 * (p.1.1 p.1.2 - h p.1.2)) by fun_prop)⟩ : C(E × Segment, ℝ)).curry

variable {ι : Type*} {l : Filter ι}

theorem secants (m n : ℝ) {h : E} {u : ι → E} (hh : ∀ r, 1 ≤ h r)
    (hu : ∀ i r, 1 ≤ u i r) (su : Tendsto u l (𝓝 h)) :
    ∃ c k : ι → E,
      (∀ i, makeH m n (u i) - makeH m n h = c i * (u i - h)) ∧
      (∀ i, makeF m n (u i) - makeF m n h = k i * (u i - h)) ∧
      Tendsto c l (𝓝 (makeF m n h)) ∧ Tendsto k l (𝓝 (makeL m n h)) := by
  let C₁ := secant (F m n) (contF m n) h
  let C₂ := secant (ell m n) (contL m n) h
  refine ⟨C₁ ∘ u, C₂ ∘ u, ?_, ?_, ?_, ?_⟩
  · intro i
    ext r
    rw [ContinuousMap.sub_apply, makeH_apply m n (hu i r), makeH_apply m n (hh r)]
    exact average_sub (contF m n) (fun _ => derivH m n) (hh r) (hu i r)
  · intro i
    ext r
    rw [ContinuousMap.sub_apply, makeF_apply m n (hu i r), makeF_apply m n (hh r)]
    exact average_sub (contL m n) (fun _ => derivF m n) (hh r) (hu i r)
  · have e : C₁ h = makeF m n h := ContinuousMap.ext fun r => average_same _ _
    rw [← e]
    exact (C₁.continuous.tendsto h).comp su
  · have e : C₂ h = makeL m n h := ContinuousMap.ext fun r => average_same _ _
    rw [← e]
    exact (C₂.continuous.tendsto h).comp su

end ContactSecant
end

noncomputable section
open Spectral079 Spectral079.Chart MeasureTheory ContactScale ContactSecant Filter Topology
namespace Contact
variable {a : TfcTf000.Parameters} {e : Space a.N} {m n t κ : ℝ}
  {M : E →L[ℝ] ℝ} {T : E →L[ℝ] E} {h : E}

def shrink (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (hm : Averages a.N M) (t : ℝ) : Shrink a.N a.alpha (area a.N) M (t • T) where
  r i := dil (rise i)
  δ i := 1-rise i
  pos i := sub_pos.mpr (rise_lt i)
  cont f := (dil_limit f).comp rise_tend
  down f hf i x := dil_down (rise i) f hf x
  mul i := dil_mul (rise i)
  mass f := (single ha.1 hm f).comp rise_tend
  pair f g := (interaction_smul ha he hT hm t f g).comp rise_tend

lemma diag_eq (hm : m < 1) (n : ℝ) (hf : ∀ r, 1 ≤ h r) :
    makeL m n h = ContactBody.diagonal m n h hf := by
  ext r
  apply mul_right_cancel₀ (zero_lt_one.trans_le (hf r)).ne'
  rw [makeL_jet hm n (hf r),ContactBody.diagonal_jet hm n hf]
  rfl

lemma sec (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (av : Averages a.N M) (hf : ∀ r, 1 ≤ h r)
    (eq : makeF m n h = (t • T) h) :
    (shrink ha he hT av t).Secants h (makeH m n h) (makeL m n h) := by
  let s := shrink ha he hT av t
  obtain ⟨c,k,ec,ek,hc,hk⟩ := secants m n hf
    (fun i r => show 1 ≤ s.r i h r from hf _) (s.cont h)
  rw [eq] at hc
  refine ⟨c,k,hc,hk,ec,?_⟩
  rw [← eq]
  exact ek

lemma touch {x : ℝ} (hm : m < 1) (hn : 1 < n) (hx : 0 < x)
    (eq : H m n x = x * F m n x) : x = 1 := by
  have h : n-m ≠ 0 := (sub_pos.mpr (hm.trans hn)).ne'
  unfold H F at eq
  rw [← mul_div_assoc,div_left_inj₀ h, Real.rpow_sub_one hx.ne',Real.rpow_sub_one hx.ne'] at eq
  have E : (n-1)*(1-m)*(x^m - x^n) = 0 := by
    field_simp at eq
    linarith only [eq]
  have z := sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
    (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hm)).ne')
  rcases lt_trichotomy x 1 with l|l|l
  · exact False.elim ((Real.rpow_lt_rpow_of_exponent_gt hx l (hm.trans hn)).ne z.symm)
  · exact l
  · exact False.elim ((Real.rpow_lt_rpow_of_exponent_lt l (hm.trans hn)).ne z)

lemma boundary (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hT : Samples a e T)
    (av : Averages a.N M) (hm : m < 1) (hn : 1 < n) (hf : ∀ r, 1 ≤ h r)
    (anti : Antitone h) (eq : makeF m n h = (t • T) h)
    (bal : (a.N:ℝ)*M (makeH m n h) = ((a.N:ℝ)+a.alpha)/2*M (h*(t • T) h)) :
    h 1 = 1 := by
  have err := Shrink.edge _ (positive av) (symmetric_smul ha he hT av t) anti
    (sec ha he hT av hf eq)
  rw [bal,sub_self,eq_comm,mul_eq_zero] at err
  have v := sub_eq_zero.mp (err.resolve_left (area_pos ha.1).ne')
  rw [← eq,makeH_apply m n (hf 1),makeF_apply m n (hf 1)] at v
  exact touch hm hn (zero_lt_one.trans_le (hf _)) v

def Tangent (N : ℕ) (α t : ℝ) (T : E →L[ℝ] E) (h D : E) : Prop :=
  ∀ f, bounded f → (∫ x, T h (coord x) * f.val x ∂coreMeasure N 1) = 0 →
    0 ≤ ContactBody.quadratic N α t D f

theorem unit_regular (ha : a.IsAdmissible) (ha2 : a.alpha < 2) (he : ‖e‖ = 1)
    (hT : Samples a e T) (av : Averages a.N M) (h0 : 0 < m) (hm : m < 1) (hn : 1 < n)
    (hn2 : n ≤ 2) (ht : 0 < t) (hf : ∀ r, 1 ≤ h r) (anti : StrictAnti h)
    (eq : makeF m n h = (t • T) h)
    (bal : (a.N:ℝ)*M (makeH m n h) = ((a.N:ℝ)+a.alpha)/2*M (h*(t • T) h))
    (hk : κ*((a.N:ℝ)*M (makeH m n h)) = a.alpha)
    (tan : Tangent a.N a.alpha t T h (makeL m n h))
    (app : Approximation (t • T) (makeL m n h) h m) :
    h 1 = 1 ∧ Function.Bijective (derivative M (t • T) h (makeL m n h) κ) := by
  have h1 := boundary ha he hT av hm hn hf anti.antitone eq bal
  have c1 : makeH m n h 1 = 1 := by
    rw [makeH_apply m n (hf 1),h1,H,Real.one_rpow,Real.one_rpow,
      div_eq_iff (sub_pos.mpr (hm.trans hn)).ne']
    ring
  have hF (r) : t*T h r = ContactBody.law m n (h r^(m-1)) := by
    change (t • T) h r = _
    rw [← eq,makeF_law hm n (hf r)]
    rfl
  have hs := sec ha he hT av hf eq
  rw [diag_eq hm n hf] at hs tan app ⊢
  exact ⟨h1,regular ha.1 ha.alpha_pos (lt_min ha2 ha.alpha_lt_N) h0 hm hn hn2 ht
    (ContactBody.samples_of_chart ha he hT) (compact_T ha he hT) av hf anti hF tan h1 c1 hk
    _ (area_pos ha.1) hs app⟩

end Contact
end

noncomputable section
open ContactShell Topology Filter

lemma ContactShell.uniform_gap {m n : ℝ} (hm : 0 < m) (hl : m < 1) (hn : 1 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : Grid, ε ≤ max |g.v m n + 1| |g.w m n| := by
  let a (x : ℝ × ℝ) := leftMoment m n x.1 x.2
  let b (x : ℝ × ℝ) := rightMoment m n x.1 x.2
  let c (x : ℝ × ℝ) := expo m n * (a x - 1) + 1 - b x
  let p : ℝ × ℝ := (-1,0)
  have ca : Continuous a := by unfold a leftMoment; fun_prop
  have cb : Continuous b := by unfold b rightMoment; fun_prop
  have cc : Continuous c := by unfold c; fun_prop
  obtain ⟨ha,hb,hc⟩ := sharp hm hl hn
  have ua : a p = 1/m := ha
  have ub : b p = 1/n := hb
  have A : 1 < a p := by rw [ua]; exact (lt_div_iff₀ hm).mpr (by simpa)
  have B : b p < a p := by rw [ua,ub]; exact one_div_lt_one_div_of_lt hm (hl.trans hn)
  have C : c p < 0 := by unfold c; rwa [ua,ub]
  have U : ∀ᶠ x in 𝓝 p, 1 < a x ∧ b x < a x ∧ c x < 0 :=
    ((ca.tendsto p).eventually (lt_mem_nhds A)).and
      (((cb.tendsto p).eventually_lt (ca.tendsto p) B).and
        ((cc.tendsto p).eventually (gt_mem_nhds C)))
  obtain ⟨ε,he,e⟩ := Metric.mem_nhds_iff.mp U
  refine ⟨ε,he,fun g => le_of_not_gt fun h => ?_⟩
  have mem : (g.v m n,g.w m n) ∈ Metric.ball p ε := by
    simpa only [Metric.mem_ball,p,Prod.dist_eq, Real.dist_eq,sub_neg_eq_add,sub_zero] using h
  obtain ⟨v,w,d⟩ := e mem
  exact g.forbidden hm hl hn v w d

end

theorem Conjectures.Tfc.NightContact : (
by
  classical
  exact
    ∀ m n : ℝ, 0 < m → m < 1 → 1 < n →
    ∃ ε : ℝ, 0 < ε ∧ ∀ d k : ℕ, ∀ q a : Fin (k+1) → ℝ, ∀ D X u : Fin d → ℝ,
      ∀ B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ,
      let K : ℕ → ℕ → ℝ := fun i l =>
        q 0 ^ i * q 0 ^ l * ∑ j, a j * q j ^ Nat.dist i l
      let γ := (n-1)/(m-1)
      let V : ℝ → ℝ := fun x => (m*(n-1)*x+n*(1-m)*x^γ)/(n-m)
      let W : ℝ → ℝ := fun x => ((m-1)*m*(n-1)*x+(n-1)*n*(1-m)*x^γ)/(n-m)
      (∀ j, 0 ≤ q j) → 0 < q 0 → (∀ j, q j < 1) → (∀ j, j ≠ 0 → q j < q 0) →
      (∀ j, 0 ≤ a j) → 0 < a 0 →
      (∃ z, B z z < 0 ∧ ∀ y, B z y = 0 → 0 ≤ B y y) →
      (∀ x, (∀ y, B x y = 0) → x = 0) →
      (∀ x y, (∑ i, (D i * x i - ∑ l, K i.val l.val * x l) * y i) = B x y) →
      (∀ x y, B x y = B y x) → (∀ x, B u x = ∑ i, K i.val d * x i) →
      StrictMono X → (∀ i, 0 < X i) → (∀ i, X i ≤ 1) →
      ε ≤ max |(∑ i, V (X i)*u i) + 1| |∑ i, W (X i)*u i|
) := by
  intro m n hm hl hn
  obtain ⟨ε,hε,h⟩ := ContactShell.uniform_gap hm hl hn
  refine ⟨ε,hε,?_⟩
  intro d k q a D X u B K γ V W hq hp hq' hs ha h0 hi hinv hB symm hu hX P U
  exact h ⟨d,k,q,a,D,u,X,B,hq,hp,hq',hs,ha,h0,hi,hinv,hB,symm,hu,hX,P,U⟩
