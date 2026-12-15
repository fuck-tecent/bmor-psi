import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportJets
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress

/- BandGlobal -/
namespace Chowla02

open Finset

variable {X Y I : Type*} {S : Finset X} {J : Finset I}

/-- After partitioning by height, enlarge the image of each layer to its box.
Only injectivity within each layer is needed. -/
theorem band_global_sum_le (B : I → Finset Y) (k : X → I) (g : X → Y)
    (hm : ∀ x ∈ S, k x ∈ J ∧ g x ∈ B (k x))
    (hi : ∀ i ∈ J, Set.InjOn g {x | x ∈ S ∧ k x = i})
    (w : I → Y → ℝ) (hw : ∀ i ∈ J, ∀ y ∈ B i, 0 ≤ w i y) :
    ∑ x ∈ S, w (k x) (g x) ≤ ∑ i ∈ J, ∑ y ∈ B i, w i y := by
  classical
  have hk : ∀ x ∈ S, k x ∈ J := fun x hx => (hm x hx).1
  rw [← sum_fiberwise_of_maps_to hk (fun x => w (k x) (g x))]
  refine sum_le_sum fun i hJ => ?_
  let T := S.filter fun x => k x = i
  have hinj : Set.InjOn g T := by
    intro x hx z hz
    exact hi i hJ (mem_filter.mp hx) (mem_filter.mp hz)
  have hsub : T.image g ⊆ B i := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hS, he⟩ := mem_filter.mp hx
    rw [← he]
    exact (hm x hS).2
  calc
    _ = ∑ x ∈ T, w i (g x) := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = ∑ y ∈ T.image g, w i y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ B i, w i y := sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => hw i hJ y hy

/-- Apply Cauchy–Schwarz once on the full sample before splitting by height.
The denominator stays global even when some layers are empty. -/
theorem band_global_cauchy (hS : S.Nonempty) (B : I → Finset Y) (k : X → I) (g : X → Y)
    (hm : ∀ x ∈ S, k x ∈ J ∧ g x ∈ B (k x))
    (hi : ∀ i ∈ J, Set.InjOn g {x | x ∈ S ∧ k x = i}) (f : I → Y → ℂ) :
    ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, f (k x) (g x)‖ ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ i ∈ J, ∑ y ∈ B i, ‖f i y‖ ^ 2 := by
  refine (band_mean_sq hS (fun x => f (k x) (g x))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact band_global_sum_le B k g hm hi (fun i y => ‖f i y‖ ^ 2) fun _ _ _ _ => sq_nonneg _

end Chowla02

/- MixedTranslate -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {A B : R3} [Fintype (V3 A.natDegree)] [Fintype (V3 B.natDegree)]

/-- Any prescribed twist gives either no compatible frequency or a subset
of one translate of the annihilator. No character hypothesis on ψ is needed. -/
theorem mixedJet_translate_card (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n : ℕ)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ)) (ψ : R3 → R3 → ℂ)
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = ψ x y) :
    S.card ≤ 3^((A.natDegree + 2*B.natDegree - m) + (A.natDegree + 2*B.natDegree - n)) := by
  rcases S.eq_empty_or_nonempty with he | ⟨η₀, h₀⟩
  · simp [he]
  have hi : Function.Injective (fun η => η - η₀) := fun _ _ h => sub_left_inj.mp h
  rw [← card_image_of_injective S hi]
  apply mixedJet_annihilator hA hB hab hc m n
  intro θ hθ x y hx hy
  obtain ⟨η, hη, rfl⟩ := mem_image.mp hθ
  have he := (hs η hη x y hx hy).trans (hs η₀ h₀ x y hx hy).symm
  rw [sub_eq_add_neg, AddChar.add_apply, he, ← AddChar.add_apply, add_neg_cancel]
  rfl

/-- Once one side of the box has length at most t, the count itself
absorbs the loss from d to t, even when the trivial frequency is present. -/
theorem mixed_translate_count_budget {t d m n c : ℕ} (ht : t ≤ d) (hmin : min m n ≤ t)
    (hc : c ≤ 3^((t-m)+(t-n))) :
    c * 3^d ≤ 3^((d-m)+(d-n)) * 3^t := by
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mixedJet_translate_budget (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n d : ℕ)
    (hd : A.natDegree + 2*B.natDegree ≤ d) (hmin : min m n ≤ A.natDegree + 2*B.natDegree)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ)) (ψ : R3 → R3 → ℂ)
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = ψ x y) :
    S.card * 3^d ≤ 3^((d-m)+(d-n)) * 3^(A.natDegree + 2*B.natDegree) :=
  mixed_translate_count_budget hd hmin (mixedJet_translate_card hA hB hab hc m n S ψ hs)

theorem mixedJet_translate_sum (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n d : ℕ)
    (hd : A.natDegree + 2*B.natDegree ≤ d) (hmin : min m n ≤ A.natDegree + 2*B.natDegree)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ)) (ψ : R3 → R3 → ℂ)
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = ψ x y)
    (f : AddChar (MixedJet A B × MixedJet A B) ℂ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ χ ∈ S, ‖f χ‖ ≤ C / 3^(A.natDegree + 2*B.natDegree)) :
    ‖∑ χ ∈ S, f χ‖ ≤ C * (3:ℝ)^((d-m)+(d-n)) / 3^d := by
  have h := mixedJet_translate_budget hA hB hab hc m n d hd hmin S ψ hs
  have hr : (S.card:ℝ) * 3^d ≤
      (3:ℝ)^((d-m)+(d-n)) * 3^(A.natDegree + 2*B.natDegree) := by exact_mod_cast h
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul S (fun χ => ‖f χ‖) _ hf).trans ?_)
  rw [nsmul_eq_mul, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hr hC

end Chowla02

/- DerivativeModes -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Double count a character sum. This detects losses of rank even if
the map has a large kernel. -/
theorem dual_kernel_mass {G H : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (f : G →+ H) :
    (univ.filter (fun χ : AddChar H ℂ => χ.compAddMonoidHom f = 0)).card * Fintype.card G =
      (univ.filter fun x => f x = 0).card * Fintype.card H := by
  have hs : (∑ χ : AddChar H ℂ, ∑ x : G, χ (f x)) =
      (∑ x : G, ∑ χ : AddChar H ℂ, χ (f x)) := sum_comm
  have he (χ : AddChar H ℂ) : (∑ x : G, χ (f x)) =
      if χ.compAddMonoidHom f = 0 then (Fintype.card G : ℂ) else 0 := by
    simpa only [AddChar.compAddMonoidHom_apply] using AddChar.sum_eq_ite (χ.compAddMonoidHom f)
  simp_rw [he, AddChar.sum_apply_eq_ite] at hs
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hs
  exact_mod_cast hs

variable {Q : R3}

/-- Derivative component of a packed triple. -/
noncomputable def derBox (hQ : Q.Monic) (m : ℕ) :
    V3 m × V3 m →ₗ[ZMod 3] V3 Q.natDegree :=
  let cube : R3 →ₗ[ZMod 3] R3 :=
    (frobenius R3 3).toAddMonoidHom.toZModLinearMap 3
  let g := cube.comp (degreeLT (ZMod 3) m).subtype
  (residue3 hQ).comp ((g.comp (LinearMap.fst _ _ _)) -
    (LinearMap.mulLeft (ZMod 3) (X : R3)).comp (g.comp (LinearMap.snd _ _ _)))

theorem derBox_apply (hQ : Q.Monic) {m : ℕ} (x y : V3 m) :
    derBox hQ m (x,y) = residue3 hQ (x.val^3 - X*y.val^3) := rfl

/-- A family with an explicit kernel: Q = T B³ − 1. These examples are
separable because Q' = B³. No irreducibility is needed. -/
theorem derFamily_coprime (B : R3) : IsCoprime (X*B^3-1) (derivative (X*B^3-1)) := by
  rw [map_sub, derivative_mul, derivative_X, jet_derivative_cube, derivative_one]
  exact ⟨-1, X, by ring⟩

theorem derFamily_mass (hQ : Q.Monic) (B : R3) (he : Q = X*B^3-1)
    (m : ℕ) [Fintype (V3 m)] [Fintype (V3 Q.natDegree)] :
    3^(m - B.natDegree) * 3^Q.natDegree ≤
      (univ.filter fun χ : AddChar (V3 Q.natDegree) ℂ =>
        χ.compAddMonoidHom (derBox hQ m).toAddMonoidHom = 0).card * 3^(2*m) := by
  let _ := boxFintype (m - B.natDegree)
  let L := V3 (m - B.natDegree)
  have h₁ (w : V3 (m - B.natDegree)) : w.val ∈ V3 m := by
    apply mem_degreeLT.mpr
    exact (mem_degreeLT.mp w.property).trans_le (Nat.cast_le.mpr (Nat.sub_le _ _))
  have h₂ (w : V3 (m - B.natDegree)) : B*w.val ∈ V3 m := by
    by_cases hw : w.val = 0
    · rw [hw, mul_zero]
      exact Submodule.zero_mem _
    have hd : w.val.natDegree < m - B.natDegree :=
      (natDegree_lt_iff_degree_lt hw).mpr (mem_degreeLT.mp w.property)
    by_cases hb : B = 0
    · rw [show B*w.val = 0 from mul_eq_zero_of_left hb _]
      exact Submodule.zero_mem _
    rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hb hw), natDegree_mul hb hw]
    omega
  let g : L → V3 m × V3 m := fun w => (⟨w.val,h₁ w⟩,⟨B*w.val,h₂ w⟩)
  have hi : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg (fun z : V3 m × V3 m => z.1.val) h)
  have hs : univ.image g ⊆ univ.filter (fun x => (derBox hQ m).toAddMonoidHom x = 0) := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change residue3 hQ (w.val ^ 3 - X*(B*w.val)^3) = 0
    rw [residue3_zero]
    exact ⟨-w.val^3, by rw [he]; ring⟩
  have h := (Nat.mul_le_mul_right (Fintype.card (V3 Q.natDegree)) (card_le_card hs)).trans_eq
    (dual_kernel_mass (derBox hQ m).toAddMonoidHom).symm
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_prod] at h
  unfold L at h
  simpa only [degreeLT_card_three, ← pow_add, two_mul] using h

theorem derFamily_monic {B : R3} (hb : B.Monic) :
    (X*B^3-1).Monic ∧ (X*B^3-1).natDegree = 1+3*B.natDegree := by
  have he : (X*B^3).natDegree = 1+3*B.natDegree := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero 3 hb.ne_zero), natDegree_X, natDegree_pow]
  have hg : (1:R3).natDegree < (X*B^3).natDegree := by rw [he, natDegree_one]; omega
  exact ⟨(monic_X.mul (hb.pow 3)).sub_of_left (degree_lt_degree hg),
    (natDegree_sub_eq_left_of_natDegree_lt hg).trans he⟩

/-- Set m=3k+2 and deg B=2k+1. The input and target both have
dimension 2m but at least 3^(k+1) characters lie in the dual kernel. -/
theorem derFamily_balanced {B : R3} (hb : B.Monic) (hQ : Q.Monic) (hB : Q = X*B^3-1) (k : ℕ) (hk : B.natDegree = 2*k+1)
    [Fintype (V3 (3*k+2))] [Fintype (V3 Q.natDegree)] :
    Q.natDegree = 2*(3*k+2) ∧
    3^(k+1) ≤ (univ.filter fun χ : AddChar (V3 Q.natDegree) ℂ =>
      χ.compAddMonoidHom (derBox hQ (3*k+2)).toAddMonoidHom = 0).card := by
  have hdeg := (derFamily_monic hb).2
  have he : Q.natDegree = 2*(3*k+2) := by rw [hB, hdeg]; omega
  refine ⟨he, ?_⟩
  have h := derFamily_mass hQ B hB (3*k+2)
  conv_lhs at h =>
    rw [he, show 3*k+2 - B.natDegree = k+1 by omega]
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < 3^(2*(3*k+2)))).mp h

end Chowla02

/- CrossMode -/
namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Value numerator, and arbitrary linear terms on all four entries. -/
noncomputable def jetMode (ψ : AddChar K ℂ) (z w l k α β : K) : ℂ :=
  ∑ a : K, ∑ b : K, ∑ c : K, ∑ d : K,
    if a*d-c*b ≠ 0 then ψ ((z*a+w*b)/(a*d-c*b)^2 + l*a + k*b + α*c + β*d) else 0

/-- When α is nonzero and β vanishes, the a ≠ 0 fibers vanish after
changing d to the determinant. At a = 0 exactly a torus sum remains. -/
theorem jetMode_eliminate (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k α : K) (hα : α ≠ 0) :
    jetMode ψ z w l k α 0 = Fintype.card K *
      ∑ c ∈ nz K, ∑ b ∈ nz K, ψ (w/(c^2*b) + α*c + k*b) := by
  let f (a b c d : K) : ℂ := if a*d-c*b ≠ 0 then
    ψ ((z*a+w*b)/(a*d-c*b)^2 + l*a + k*b + α*c + 0*d) else 0
  have hv : ∑ c : K, ψ (α*c) = 0 := by
    classical
    have hψ : ψ ≠ 0 := hp
    exact (Equiv.sum_comp (Equiv.mulLeft₀ α hα) ψ).trans
      ((AddChar.sum_eq_ite ψ).trans (ite_eq_right hψ))
  have hrow (a : K) (ha : a ≠ 0) (b c : K) :
      ∑ d : K, f a b c d =
        ∑ u ∈ nz K, ψ ((z*a+w*b)/u^2 + l*a + k*b) * ψ (α*c) := by
    let e := (Equiv.mulLeft₀ a ha).trans (Equiv.subRight (c*b))
    rw [nz, sum_filter]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun d _ => ?_
    change f a b c d = if a*d-c*b ≠ 0 then
      ψ ((z*a+w*b)/(a*d-c*b)^2 + l*a + k*b) * ψ (α*c) else 0
    simp only [f, zero_mul, add_zero, ← AddChar.map_add_eq_mul]
  have hzero (a : K) (ha : a ≠ 0) : (∑ b, ∑ c, ∑ d, f a b c d) = 0 := by
    apply sum_eq_zero
    intro b _
    simp_rw [hrow a ha b]
    rw [sum_comm]
    exact sum_eq_zero fun u _ => by rw [← mul_sum, hv, mul_zero]
  change (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = _
  rw [sum_eq_single (0:K) (fun a _ ha => hzero a ha) (by simp), sum_comm, nz, sum_filter, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c = 0
  · simp [f, hc]
  rw [ite_eq_left hc, sum_filter, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0
  · simp [f, hb]
  have he : w*b/(-(c*b))^2 = w/(c^2*b) := by field_simp
  have he' : w*b/(c*b)^2 = w/(c^2*b) := by rwa [neg_sq] at he
  simp [f, hb, hc, he', add_right_comm _ (k*b) (α*c)]

theorem jetMode_pure (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w α : K) (hα : α ≠ 0) :
    jetMode ψ z w 0 0 α 0 =
      if w = 0 then -(Fintype.card K : ℂ) * (Fintype.card K - 1)
        else (Fintype.card K : ℂ) := by
  have ha : ∑ c ∈ nz K, ψ (α*c) = -1 :=
    unpunct ψ hp (fun c => α*c) (Equiv.mulLeft₀ α hα).bijective (by simp)
  rw [jetMode_eliminate ψ hp z w 0 0 α hα]
  simp only [zero_mul, add_zero]
  by_cases hw : w = 0
  · rw [ite_eq_left hw, hw]
    simp only [zero_div, zero_add, sum_const, nsmul_eq_mul, ← mul_sum, ha, nz_card_complex]
    ring
  rw [ite_eq_right hw]
  have he (c : K) (hc : c ∈ nz K) :
      ∑ b ∈ nz K, ψ (w/(c^2*b) + α*c) = -1 * ψ (α*c) := by
    have hc0 : c ≠ 0 := (mem_filter.mp hc).2
    have hu := unpunct ψ hp (fun b => w/c^2/b)
      (scalInv _ (div_ne_zero hw (pow_ne_zero 2 hc0))) (by simp)
    simp only [← div_div, AddChar.map_add_eq_mul, ← sum_mul]
    rw [hu]
  rw [sum_congr rfl he, ← mul_sum, ha]
  ring

/-- With α ≠ 0 all value twists are allowed. -/
theorem jetMode_regular_axis [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k α : K) (hα : α ≠ 0) :
    ‖jetMode ψ z w l k α 0‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  let q : ℝ := Fintype.card K
  have hn : (0:ℝ) ≤ q := Nat.cast_nonneg _
  rw [jetMode_eliminate ψ hp z w l k α hα, norm_mul, Complex.norm_natCast]
  have hu : ‖∑ c ∈ nz K, ∑ b ∈ nz K, ψ (w/(c^2*b) + α*c + k*b)‖ ≤ 4 * q := by
    by_cases hw : w = 0
    · have ha : ∑ c ∈ nz K, ψ (α*c) = -1 :=
        unpunct ψ hp (fun c => α*c) (Equiv.mulLeft₀ α hα).bijective (by simp)
      simp only [hw, zero_div, zero_add, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, ha,
        norm_mul, norm_neg, norm_one, one_mul]
      refine (norm_sum_le _ _).trans ?_
      simp only [ψ.norm_apply, sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((nz K).card : ℝ) ≤ q := by unfold q; exact_mod_cast card_le_univ (nz K)
      linarith
    exact torus_uniform ψ hp w α k hw
  exact (mul_le_mul_of_nonneg_left hu hn).trans_eq (by unfold q; ring)

/-- Subtract t times the second column from the first. -/
theorem jetMode_shear (ψ : AddChar K ℂ) (z w l k α β t : K) :
    jetMode ψ z w l k α β = jetMode ψ z (w-z*t) l (k-l*t) α (β-α*t) := by
  let e : (K × K × K × K) ≃ (K × K × K × K) :=
    { toFun := fun x => (x.1 - t*x.2.1, x.2.1, x.2.2.1 - t*x.2.2.2, x.2.2.2)
      invFun := fun x => (x.1 + t*x.2.1, x.2.1, x.2.2.1 + t*x.2.2.2, x.2.2.2)
      left_inv := by rintro ⟨a,b,c,d⟩; simp
      right_inv := by rintro ⟨a,b,c,d⟩; simp }
  let f (x : K × K × K × K) :=
    let a := x.1
    let b := x.2.1
    let c := x.2.2.1
    let d := x.2.2.2
    if a*d-c*b ≠ 0 then ψ ((z*a+w*b)/(a*d-c*b)^2 + l*a+k*b+α*c+β*d) else 0
  have he : jetMode ψ z w l k α β = ∑ x, f (e x) := by
    rw [Equiv.sum_comp]
    simp only [Fintype.sum_prod_type, f, jetMode]
  rw [he]
  simp only [Fintype.sum_prod_type, f, e, Equiv.coe_fn_mk, jetMode]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [show (a-t*b)*d-(c-t*d)*b = a*d-c*b by ring]
  split
  · congr 1
    ring
  · rfl

theorem jetMode_swap (ψ : AddChar K ℂ) (z w l k α β : K) :
    jetMode ψ z w l k α β = jetMode ψ w z k l β α := by
  unfold jetMode
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  rw [show a*d-c*b = -(b*c-d*a) by ring, neg_sq]
  simp only [ne_eq, neg_eq_zero]
  split
  · congr 1
    ring
  · rfl

theorem jetMode_regular [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k α β : K) (hn : α ≠ 0 ∨ β ≠ 0) :
    ‖jetMode ψ z w l k α β‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  by_cases ha : α = 0
  · rw [jetMode_swap, ha]
    exact jetMode_regular_axis ψ hp w z k l β (hn.resolve_left (not_not.mpr ha))
  rw [jetMode_shear ψ z w l k α β (β/α), mul_div_cancel₀ _ ha, sub_self]
  exact jetMode_regular_axis ψ hp _ _ _ _ α ha

/-- Exchange b,c when w=0. A value frequency transverse to the
numerator becomes a derivative frequency under transpose. -/
theorem jetMode_transverse (ψ : AddChar K ℂ) (z l k : K) :
    jetMode ψ z 0 l k 0 0 = jetMode ψ z 0 l 0 k 0 := by
  unfold jetMode
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  simp only [zero_mul, add_zero, mul_comm c b]

theorem jetMode_value_axis [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z l k : K) (hz : z ≠ 0) :
    ‖jetMode ψ z 0 l k 0 0‖ ≤ 2 * (Fintype.card K : ℝ)^3 := by
  by_cases hk : k = 0
  · subst k
    simpa only [jetMode, valueMode, zero_mul, add_zero] using valueMode_upper ψ hp z l hz
  rw [jetMode_transverse]
  refine (jetMode_regular_axis ψ hp z 0 l 0 k hk).trans ?_
  have hq : 2 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (Fintype.card K : ℝ))]

theorem jetMode_value [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k : K) (hn : z ≠ 0 ∨ w ≠ 0) :
    ‖jetMode ψ z w l k 0 0‖ ≤ 2 * (Fintype.card K : ℝ)^3 := by
  by_cases hz : z = 0
  · rw [jetMode_swap, hz]
    exact jetMode_value_axis ψ hp w k l (hn.resolve_left (not_not.mpr hz))
  rw [jetMode_shear ψ z w l k 0 0 (w/z), mul_div_cancel₀ _ hz, sub_self, zero_mul, sub_zero]
  exact jetMode_value_axis ψ hp z _ _ hz

/-- The dichotomy for a nonzero value numerator on the full invertible
locus. The two weights correspond to one or two degrees per prime. -/
theorem jetMode_bound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k α β : K) (hn : z ≠ 0 ∨ w ≠ 0) :
    ‖jetMode ψ z w l k α β‖ ≤
      if α = 0 ∧ β = 0 then 2 * (Fintype.card K : ℝ)^3 else 4 * (Fintype.card K : ℝ)^2 := by
  split
  · rename_i h
    rw [h.1, h.2]
    exact jetMode_value ψ hp z w l k hn
  · rename_i h
    exact jetMode_regular ψ hp z w l k α β (not_and_or.mp h)

end Chowla02

/- Local source credit: Chowla02, Task02Modes.lean. The proof text is included here. -/
