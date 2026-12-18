import Mathlib

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open scoped BigOperators ComplexConjugate

noncomputable def meanR {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card A : ℝ)

noncomputable def meanC {A : Type*} [Fintype A] (f : A → ℂ) : ℂ :=
  (∑ x, f x) / (Fintype.card A : ℂ)

def difference {A : Type*} [Add A] (h : A) (f : A → ℂ) (x : A) : ℂ :=
  f x * conj (f (x + h))

noncomputable def gowersCubeMoment {K : Type*} [Add K] [Fintype K] : ℕ → (K → ℂ) → ℝ
  | 0, f => (meanC f).re
  | n + 1, f => meanR fun h => gowersCubeMoment n (difference h f)

end PrimeUniformity

end

section
namespace Jsp000881

export PrimeUniformity (meanR meanC difference)

open scoped BigOperators ComplexConjugate

theorem norm_sq_sum_factor_le {U V : Type*} [Fintype U] [Fintype V]
    (g : U → ℂ) (f : U → V → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) :
    ‖∑ u, ∑ v, g u * f u v‖ ^ 2 ≤
      (Fintype.card U : ℝ) * ∑ u, ‖∑ v, f u v‖ ^ 2 := by
  have h : ‖∑ u, ∑ v, g u * f u v‖ ≤ ∑ u, ‖∑ v, f u v‖ := by
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ u, ‖g u * (∑ v, f u v)‖ := norm_sum_le Finset.univ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => by
        rw [norm_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hg u) (norm_nonneg (∑ v, f u v))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun u => ‖∑ v, f u v‖))

theorem norm_sq_sum_eq_translated_pairs {V : Type*} [AddGroup V] [Fintype V] (f : V → ℂ) :
    ‖∑ v, f v‖ ^ 2 = ∑ v, ∑ h, (f v * conj (f (v + h))).re := by
  calc
    _ = ((∑ v, f v) * conj (∑ v, f v)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = ∑ v, ∑ w, (f v * conj (f w)).re := by
      simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      exact (Equiv.sum_comp (Equiv.addLeft v) fun w => (f v * conj (f w)).re).symm

def linearRow {K : Type*} [Field K] (a b : K) (x : K × K) : K :=
  a * x.1 + b * x.2

noncomputable def rowCoordinates {K : Type*} [Field K] (a b : K)
    (h : a ≠ 0 ∨ b ≠ 0) : (K × K) ≃ (K × K) := by
  classical
  exact if ha : a ≠ 0 then
    { toFun := fun x => (linearRow a b x, x.2)
      invFun := fun y => ((y.1 - b * y.2) / a, y.2)
      left_inv := fun x => by
        apply Prod.ext
        · dsimp [linearRow]
          field_simp [ha] <;> ring
        · rfl
      right_inv := fun y => by
        apply Prod.ext
        · dsimp [linearRow]
          field_simp [ha] <;> ring
        · rfl }
  else
    let hb := h.resolve_left ha
    { toFun := fun x => (linearRow a b x, x.1)
      invFun := fun y => (y.2, (y.1 - a * y.2) / b)
      left_inv := fun x => by
        apply Prod.ext
        · rfl
        · dsimp [linearRow]
          field_simp [hb] <;> ring
      right_inv := fun y => by
        apply Prod.ext
        · dsimp [linearRow]
          field_simp [hb] <;> ring
        · rfl }

theorem rowCoordinates_fst {K : Type*} [Field K] (a b : K) (h : a ≠ 0 ∨ b ≠ 0) (x : K × K) :
    (rowCoordinates a b h x).1 = linearRow a b x := by
  classical
  unfold rowCoordinates
  split <;> rfl

theorem rowCoordinates_kernel_translation {K : Type*} [Field K] (a b : K)
    (h : a ≠ 0 ∨ b ≠ 0) (u v w : K) :
    (rowCoordinates a b h).symm (u, v + w) =
      (rowCoordinates a b h).symm (u, v) + (rowCoordinates a b h).symm (0, w) := by
  classical
  unfold rowCoordinates
  split <;> apply Prod.ext <;> simp [div_eq_mul_inv] <;> ring

theorem directional_cauchy_schwarz {K : Type*} [Field K] [Fintype K]
    (a b c : K) (h : a ≠ 0 ∨ b ≠ 0) (g : K → ℂ) (f : K × K → ℂ)
    (hg : ∀ t, ‖g t‖ ≤ 1) :
    ‖∑ x, g (linearRow a b x + c) * f x‖ ^ 2 ≤
      (Fintype.card K : ℝ) * ∑ x, ∑ w,
        (f x * conj (f (x + (rowCoordinates a b h).symm (0, w)))).re := by
  classical
  let e := rowCoordinates a b h
  have hsum : (∑ x, g (linearRow a b x + c) * f x) =
      ∑ u, ∑ v, g (u + c) * f (e.symm (u, v)) := by
    rw [← Fintype.sum_prod_type' (fun u v => g (u + c) * f (e.symm (u, v)))]
    apply Fintype.sum_equiv e
    intro x
    change g (linearRow a b x + c) * f x = g ((e x).1 + c) * f (e.symm (e x))
    rw [e.symm_apply_apply, show (e x).1 = linearRow a b x from rowCoordinates_fst _ _ _ _]
  rw [hsum]
  refine (norm_sq_sum_factor_le (fun u => g (u + c)) (fun u v => f (e.symm (u, v)))
    (fun u => hg (u + c))).trans_eq ?_
  apply congrArg (fun t : ℝ => (Fintype.card K : ℝ) * t)
  simp_rw [norm_sq_sum_eq_translated_pairs]
  have ht (u v w : K) : e.symm (u, v + w) = e.symm (u, v) + e.symm (0, w) :=
    rowCoordinates_kernel_translation a b h u v w
  simp_rw [ht]
  let Q := fun x : K × K => ∑ w : K, (f x * conj (f (x + e.symm (0, w)))).re
  change (∑ u : K, ∑ v : K, Q (e.symm (u, v))) = ∑ x, Q x
  rw [← Fintype.sum_prod_type' (fun u v => Q (e.symm (u, v)))]
  exact Equiv.sum_comp e.symm Q

theorem meanR_pow_succ_le {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    meanR f ^ (n + 1) ≤ meanR (fun x => f x ^ (n + 1)) := by
  have hc : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset A))
    (fun x _ => hf x) n
  unfold meanR
  rw [div_pow, show (Fintype.card A : ℝ) ^ (n + 1) =
    (Fintype.card A : ℝ) ^ n * (Fintype.card A : ℝ) from pow_succ _ _, ← div_div]
  exact div_le_div_of_nonneg_right (by simpa only [Finset.card_univ] using h) hc.le

theorem directional_cauchy_schwarz_mean {K : Type*} [Field K] [Fintype K]
    (a b c : K) (h : a ≠ 0 ∨ b ≠ 0) (g : K → ℂ) (f : K × K → ℂ)
    (hg : ∀ t, ‖g t‖ ≤ 1) :
    ‖meanC (fun x => g (linearRow a b x + c) * f x)‖ ^ 2 ≤
      meanR fun w => meanR fun x =>
        (f x * conj (f (x + (rowCoordinates a b h).symm (0, w)))).re := by
  let N : ℝ := Fintype.card K
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  let q : (K × K) → K → ℝ :=
    fun x w => (f x * conj (f (x + (rowCoordinates a b h).symm (0, w)))).re
  have hraw : ‖∑ x, g (linearRow a b x + c) * f x‖ ^ 2 ≤ N * ∑ x, ∑ w, q x w :=
    directional_cauchy_schwarz a b c h g f hg
  unfold meanC
  rw [norm_div, Complex.norm_natCast, div_pow, show (Fintype.card (K × K) : ℝ) = N ^ 2 by
    simp only [Fintype.card_prod, Nat.cast_mul, pow_two, N]]
  refine (div_le_div_of_nonneg_right hraw (by positivity)).trans_eq ?_
  change N * (∑ x, ∑ w, q x w) / (N ^ 2) ^ 2 = meanR (fun w => meanR fun x => q x w)
  unfold meanR
  simp only [Fintype.card_prod, Nat.cast_mul]
  change N * (∑ x, ∑ w, q x w) / (N ^ 2) ^ 2 =
    (∑ w, (∑ x, q x w) / (N * N)) / N
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  field_simp [hN.ne'] <;> ring

theorem difference_norm_le_one {A : Type*} [Add A] (h : A) (f : A → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : A) : ‖difference h f x‖ ≤ 1 := by
  unfold difference
  rw [norm_mul, Complex.norm_conj]
  simpa only [mul_one] using
    mul_le_mul (hf x) (hf (x + h)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem difference_product {A ι : Type*} [Add A] (h : A) (F : Finset ι)
    (f : ι → A → ℂ) (x : A) :
    difference h (fun y => ∏ i ∈ F, f i y) x = ∏ i ∈ F, difference h (f i) x := by
  simp only [difference, map_prod, Finset.prod_mul_distrib]

theorem meanC_re_eq_meanR {A : Type*} [Fintype A] (f : A → ℂ) :
    (meanC f).re = meanR (fun x => (f x).re) := by
  unfold meanC meanR
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

theorem meanR_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    meanR f ≤ meanR g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem meanR_nonneg {A : Type*} [Fintype A] {f : A → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ meanR f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

private theorem mul_left_bijection {K : Type*} [Field K] (k : K) (hk : k ≠ 0) :
    Function.Bijective (fun v : K => k * v) := by
  refine ⟨fun _ _ h => mul_left_cancel₀ hk h, fun y => ⟨y / k, ?_⟩⟩
  change k * (y / k) = y
  rw [mul_comm, div_mul_cancel₀ _ hk]

theorem independent_row_on_kernel_bijective {K : Type*} [Field K]
    (a b c d : K) (h : a ≠ 0 ∨ b ≠ 0) (hdet : a * d - b * c ≠ 0) :
    Function.Bijective (fun w => linearRow c d ((rowCoordinates a b h).symm (0, w))) := by
  classical
  unfold rowCoordinates
  split
  · rename_i ha
    let k := d - c * b / a
    have hk : k ≠ 0 := by
      intro hz
      apply hdet
      calc
        _ = a * k := by dsimp [k]; field_simp [ha] <;> ring
        _ = 0 := by rw [hz, mul_zero]
    have hfun : (fun w : K => linearRow c d (((0 - b * w) / a), w)) = fun w => k * w := by
      funext w
      simp only [linearRow, k, div_eq_mul_inv]
      ring
    change Function.Bijective (fun w : K => linearRow c d (((0 - b * w) / a), w))
    rw [hfun]
    exact mul_left_bijection k hk
  · rename_i ha
    have hb := h.resolve_left ha
    let k := c - d * a / b
    have hk : k ≠ 0 := by
      intro hz
      apply hdet
      calc
        _ = -(b * k) := by dsimp [k]; field_simp [hb] <;> ring
        _ = 0 := by rw [hz, mul_zero, neg_zero]
    have hfun : (fun w : K => linearRow c d (w, (0 - a * w) / b)) = fun w => k * w := by
      funext w
      simp only [linearRow, k, div_eq_mul_inv]
      ring
    change Function.Bijective (fun w : K => linearRow c d (w, (0 - a * w) / b))
    rw [hfun]
    exact mul_left_bijection k hk

theorem difference_linearRow {K : Type*} [Field K] (a b c : K)
    (h x : K × K) (f : K → ℂ) :
    difference h (fun y => f (linearRow a b y + c)) x =
      difference (linearRow a b h) f (linearRow a b x + c) := by
  unfold difference
  have he : linearRow a b (x + h) + c = (linearRow a b x + c) + linearRow a b h := by
    simp only [linearRow, Prod.fst_add, Prod.snd_add]
    ring
  simpa only [he]

theorem directional_cauchy_schwarz_power {K : Type*} [Field K] [Fintype K]
    (a b c : K) (h : a ≠ 0 ∨ b ≠ 0) (g : K → ℂ) (f : K × K → ℂ)
    (hg : ∀ t, ‖g t‖ ≤ 1) (m : ℕ) :
    ‖meanC (fun x => g (linearRow a b x + c) * f x)‖ ^ (2 * (m + 1)) ≤
      meanR fun w => ‖meanC (difference ((rowCoordinates a b h).symm (0, w)) f)‖ ^ (m + 1) := by
  let D := fun w : K => meanC (difference ((rowCoordinates a b h).symm (0, w)) f)
  let V := meanC (fun x => g (linearRow a b x + c) * f x)
  have h₀ : ‖V‖ ^ 2 ≤ meanR (fun w => (D w).re) := by
    simp only [D, meanC_re_eq_meanR, difference]
    exact directional_cauchy_schwarz_mean a b c h g f hg
  have h₁ := h₀.trans (meanR_mono fun w => Complex.re_le_norm (D w))
  change ‖V‖ ^ (2 * (m + 1)) ≤ meanR fun w => ‖D w‖ ^ (m + 1)
  calc
    _ = (‖V‖ ^ 2) ^ (m + 1) := pow_mul _ _ _
    _ ≤ (meanR fun w => ‖D w‖) ^ (m + 1) :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ ≤ _ := meanR_pow_succ_le _ (fun w => norm_nonneg (D w)) m

end Jsp000881

end

section
namespace Jsp000881

export PrimeUniformity (gowersCubeMoment)

open scoped BigOperators ComplexConjugate

structure LinearDirection (K : Type*) [Field K] where
  a : K
  b : K
  nonzero : a ≠ 0 ∨ b ≠ 0

noncomputable def LinearDirection.kernel {K : Type*} [Field K] (d : LinearDirection K) (w : K) : K × K :=
  (rowCoordinates d.a d.b d.nonzero).symm (0, w)

structure BoundedAffineWeight (K : Type*) [Field K] where
  dir : LinearDirection K
  c : K
  weight : K → ℂ
  norm_le_one : ∀ x, ‖weight x‖ ≤ 1

def BoundedAffineWeight.eval {K : Type*} [Field K] (g : BoundedAffineWeight K) (x : K × K) : ℂ :=
  g.weight (linearRow g.dir.a g.dir.b x + g.c)

def BoundedAffineWeight.differentiate {K : Type*} [Field K] (g : BoundedAffineWeight K)
    (h : K × K) : BoundedAffineWeight K :=
  { dir := g.dir
    c := g.c
    weight := difference (linearRow g.dir.a g.dir.b h) g.weight
    norm_le_one := difference_norm_le_one _ _ g.norm_le_one }

theorem BoundedAffineWeight.differentiate_eval {K : Type*} [Field K] (g : BoundedAffineWeight K)
    (h x : K × K) : (g.differentiate h).eval x = difference h g.eval x :=
  (difference_linearRow g.dir.a g.dir.b g.c h x g.weight).symm

def affineWeightProduct {K : Type*} [Field K] (x : K × K) : List (BoundedAffineWeight K) → ℂ
  | [] => 1
  | g :: gs => g.eval x * affineWeightProduct x gs

private theorem difference_mul {A : Type*} [Add A] (h : A) (f g : A → ℂ) (x : A) :
    difference h (fun y => f y * g y) x = difference h f x * difference h g x := by
  simp only [difference, map_mul]
  ring

private theorem difference_affineWeightProduct {K : Type*} [Field K]
    (h x : K × K) (gs : List (BoundedAffineWeight K)) :
    difference h (fun y => affineWeightProduct y gs) x =
      affineWeightProduct x (gs.map fun g => g.differentiate h) := by
  induction gs with
  | nil => simp [difference, affineWeightProduct]
  | cons g gs ih =>
    simp only [affineWeightProduct, List.map_cons, difference_mul,
      BoundedAffineWeight.differentiate_eval, ih]

noncomputable def directionalMoment {K : Type*} [Field K] [Fintype K] :
    List (LinearDirection K) → (K × K → ℂ) → ℝ
  | [], f => (meanC f).re
  | d :: ds, f => meanR fun w => directionalMoment ds (difference (d.kernel w) f)

theorem iterated_directional_cauchy_schwarz {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    ∀ (gs : List (BoundedAffineWeight K)), gs.length = n + 1 → ∀ (f : K × K → ℂ),
      ‖meanC (fun x => f x * affineWeightProduct x gs)‖ ^ (2 ^ (n + 1)) ≤
        directionalMoment (gs.map BoundedAffineWeight.dir) f := by
  induction n with
  | zero =>
    intro gs hgs f
    cases gs with
    | nil => simp at hgs
    | cons g gs =>
      have hg : gs = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hgs)
      subst gs
      simp only [Nat.zero_add, pow_one, List.map_cons, List.map_nil, directionalMoment,
        affineWeightProduct, mul_one, BoundedAffineWeight.eval, LinearDirection.kernel, meanC_re_eq_meanR,
        difference]
      simpa only [mul_comm] using directional_cauchy_schwarz_mean
        g.dir.a g.dir.b g.c g.dir.nonzero g.weight f g.norm_le_one
  | succ n ih =>
    intro gs hgs f
    cases gs with
    | nil => simp at hgs
    | cons g tail =>
      have hlen : tail.length = n + 1 := by simpa [Nat.succ_eq_add_one] using Nat.succ.inj hgs
      have hpow : (0 : ℕ) < 2 ^ (n + 1) := by positivity
      let m := 2 ^ (n + 1) - 1
      have hm : m + 1 = 2 ^ (n + 1) := by dsimp [m]; omega
      let F := fun x => f x * affineWeightProduct x tail
      have he (x : K × K) : f x * affineWeightProduct x (g :: tail) = g.eval x * F x := by
        simp only [affineWeightProduct, F]
        ring
      simp_rw [he]
      have hcs := directional_cauchy_schwarz_power
        g.dir.a g.dir.b g.c g.dir.nonzero g.weight F g.norm_le_one m
      rw [hm, mul_comm 2, ← pow_succ] at hcs
      refine hcs.trans ?_
      change (meanR fun w => ‖meanC (difference (g.dir.kernel w) F)‖ ^ (2 ^ (n + 1))) ≤ _
      simp only [List.map_cons, directionalMoment]
      apply meanR_mono
      intro w
      let H := g.dir.kernel w
      have hderiv : difference H F = fun x =>
          difference H f x * affineWeightProduct x (tail.map fun t => t.differentiate H) := by
        funext x
        simp only [F, difference_mul, difference_affineWeightProduct]
      rw [hderiv]
      have h := ih (tail.map fun t => t.differentiate H) (by simpa using hlen) (difference H f)
      rw [List.map_map] at h
      have hdir : BoundedAffineWeight.dir ∘ (fun t : BoundedAffineWeight K => t.differentiate H) =
          BoundedAffineWeight.dir := rfl
      rw [hdir] at h
      exact h

private theorem meanC_comp_row {K : Type*} [Field K] [Fintype K]
    (d : LinearDirection K) (c : K) (f : K → ℂ) :
    meanC (fun x => f (linearRow d.a d.b x + c)) = meanC f := by
  classical
  let e := rowCoordinates d.a d.b d.nonzero
  have hsum : (∑ x, f (linearRow d.a d.b x + c)) = ∑ uv : K × K, f (uv.1 + c) := by
    apply Fintype.sum_equiv e
    intro x
    rw [show (e x).1 = linearRow d.a d.b x from rowCoordinates_fst _ _ _ _]
  unfold meanC
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.mul_sum]
  have he : (∑ x, f (x + c)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight c) f
  rw [he]
  have hcard : (Fintype.card K : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos.ne' : Fintype.card K ≠ 0)
  field_simp [hcard] <;> ring

theorem directionalMoment_on_row {K : Type*} [Field K] [Fintype K]
    (dirs : List (LinearDirection K)) (d : LinearDirection K) (c : K)
    (h : ∀ v ∈ dirs, v.a * d.b - v.b * d.a ≠ 0) (f : K → ℂ) :
    directionalMoment dirs (fun x => f (linearRow d.a d.b x + c)) =
      gowersCubeMoment dirs.length f := by
  induction dirs generalizing f with
  | nil =>
    simp only [directionalMoment, List.length_nil, gowersCubeMoment, meanC_comp_row]
  | cons v vs ih =>
    have hhead := h v List.mem_cons_self
    have htail : ∀ z ∈ vs, z.a * d.b - z.b * d.a ≠ 0 :=
      fun z hz => h z (List.mem_cons_of_mem v hz)
    let F := fun w => linearRow d.a d.b (v.kernel w)
    have hF : Function.Bijective F :=
      independent_row_on_kernel_bijective v.a v.b d.a d.b v.nonzero hhead
    let e := Equiv.ofBijective F hF
    calc
      _ = meanR (fun w => directionalMoment vs (fun x =>
          difference (F w) f (linearRow d.a d.b x + c))) := by
        simp only [directionalMoment]
        apply congrArg meanR
        funext w
        apply congrArg (directionalMoment vs)
        funext x
        exact difference_linearRow d.a d.b c (v.kernel w) x f
      _ = meanR (fun w => gowersCubeMoment vs.length (difference (F w) f)) := by
        apply congrArg meanR
        funext w
        exact ih htail _
      _ = meanR (fun w => gowersCubeMoment vs.length (difference w f)) := by
        unfold meanR
        exact congrArg (fun x : ℝ => x / (Fintype.card K : ℝ))
          (Equiv.sum_comp e (fun w => gowersCubeMoment vs.length (difference w f)))
      _ = _ := by simp only [List.length_cons, gowersCubeMoment]

theorem affine_system_gowers_bound {K : Type*} [Field K] [Fintype K] (n : ℕ)
    (gs : List (BoundedAffineWeight K)) (hlen : gs.length = n + 1)
    (d : LinearDirection K) (c : K)
    (h : ∀ g ∈ gs, g.dir.a * d.b - g.dir.b * d.a ≠ 0) (f : K → ℂ) :
    ‖meanC (fun x => f (linearRow d.a d.b x + c) * affineWeightProduct x gs)‖ ^ (2 ^ (n + 1)) ≤
      gowersCubeMoment (n + 1) f := by
  have hh : ∀ v ∈ gs.map BoundedAffineWeight.dir, v.a * d.b - v.b * d.a ≠ 0 := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
    exact h g hg
  have hb := iterated_directional_cauchy_schwarz n gs hlen (fun x => f (linearRow d.a d.b x + c))
  rw [directionalMoment_on_row _ d c hh f, List.length_map, hlen] at hb
  exact hb

end Jsp000881

end
