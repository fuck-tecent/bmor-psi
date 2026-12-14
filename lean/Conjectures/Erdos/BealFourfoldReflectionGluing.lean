import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace BealFourfoldReflectionGluingAux

section Part1

variable {k₀ k : Type} [Field k₀] [Field k] [Algebra k₀ k]

private lemma trace_form_symm (c x y : k) :
    Algebra.trace k₀ k (c * x * y) = Algebra.trace k₀ k (c * y * x) := by
  congr 1
  ring

private lemma trace_form_add_left (c x y z : k) :
    Algebra.trace k₀ k (c * (x + y) * z) =
      Algebra.trace k₀ k (c * x * z) + Algebra.trace k₀ k (c * y * z) := by
  have h : c * (x + y) * z = c * x * z + c * y * z := by ring
  rw [h, map_add]

private lemma trace_form_add_right (c x y z : k) :
    Algebra.trace k₀ k (c * x * (y + z)) =
      Algebra.trace k₀ k (c * x * y) + Algebra.trace k₀ k (c * x * z) := by
  have h : c * x * (y + z) = c * x * y + c * x * z := by ring
  rw [h, map_add]

private lemma trace_form_sub_left (c x y z : k) :
    Algebra.trace k₀ k (c * (x - y) * z) =
      Algebra.trace k₀ k (c * x * z) - Algebra.trace k₀ k (c * y * z) := by
  have h : c * (x - y) * z = c * x * z - c * y * z := by ring
  rw [h, map_sub]

private lemma trace_form_sub_right (c x y z : k) :
    Algebra.trace k₀ k (c * x * (y - z)) =
      Algebra.trace k₀ k (c * x * y) - Algebra.trace k₀ k (c * x * z) := by
  have h : c * x * (y - z) = c * x * y - c * x * z := by ring
  rw [h, map_sub]

private lemma trace_form_smul_left (c : k) (a : k₀) (x y : k) :
    Algebra.trace k₀ k (c * (a • x) * y) = a * Algebra.trace k₀ k (c * x * y) := by
  have h : c * (a • x) * y = a • (c * x * y) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [h, LinearMap.map_smul, smul_eq_mul]

private lemma trace_form_smul_right (c : k) (a : k₀) (x y : k) :
    Algebra.trace k₀ k (c * x * (a • y)) = a * Algebra.trace k₀ k (c * x * y) := by
  have h : c * x * (a • y) = a • (c * x * y) := by
    rw [Algebra.mul_smul_comm]
  rw [h, LinearMap.map_smul, smul_eq_mul]

private lemma trace_form_zero_left (c y : k) :
    Algebra.trace k₀ k (c * 0 * y) = 0 := by
  simp

private lemma trace_form_zero_right (c x : k) :
    Algebra.trace k₀ k (c * x * 0) = 0 := by
  simp

private lemma part1 [FiniteDimensional k₀ k] (c : k) (h2 : (2 : k₀) ≠ 0) (hdim : 1 < Module.finrank k₀ k)
    (htr : ∀ x : k, x ≠ 0 → ∃ y : k, Algebra.trace k₀ k (x * y) ≠ 0) (hc : c ≠ 0) :
    let b := fun x y : k => Algebra.trace k₀ k (c * x * y)
    (∃ w, b w w ≠ 0) ∧ ∀ w, b w w ≠ 0 →
    let R := fun x : k => x - (2 * b x w / b w w) • w
    let T := fun v : k × k => (R v.1, R v.2)
    let Ω := fun v u : k × k => b v.1 u.2 - b v.2 u.1
    let A := fun (L : Matrix (Fin 2) (Fin 2) k₀) (v : k × k) =>
      (L 0 0 • v.1 + L 0 1 • v.2, L 1 0 • v.1 + L 1 1 • v.2)
    let D := fun L (v : (k × k) × (k × k)) => (A L v.1, A L v.2)
    let B := fun v u : (k × k) × (k × k) => Ω v.1 u.1 + Ω v.2 u.2
    let Ψ := fun (s : k₀ × k₀) (v : (k × k) × (k × k)) =>
      (s.1 • T v.1 + s.2 • T v.2, (-s.2) • T v.1 + s.1 • T v.2)
    (∀ x y, R (x + y) = R x + R y) ∧ (∀ (a : k₀) x, R (a • x) = a • R x) ∧
    Function.Involutive R ∧ (∀ x y, b (R x) (R y) = b x y) ∧
    (¬ ∃ α : k, ∀ x, R x = α * x) ∧
    (∀ v u, Ω (T v) (T u) = Ω v u) ∧ (∀ L v, T (A L v) = A L (T v)) ∧
    ∃ H : k₀ × k₀ → Submodule k₀ (((k × k) × (k × k)) × ((k × k) × (k × k))),
      Function.Injective H ∧ (∀ s v, v ∈ H s ↔ v.2 = Ψ s v.1) ∧
      ∀ s : k₀ × k₀, s.1 ^ 2 + s.2 ^ 2 = -1 →
      (∀ v u, B (Ψ s v) (Ψ s u) = -B v u) ∧
      (∀ L v, Ψ s (D L v) = D L (Ψ s v)) ∧
      (∀ v, v ∈ H s ↔ ∀ u ∈ H s, B v.1 u.1 + B v.2 u.2 = 0) ∧
      Module.finrank k₀ (H s) = 4 * Module.finrank k₀ k ∧
      Submodule.span k (H s).carrier = ⊤ := by
  intro b
  have hb_nondeg : ∀ x : k, x ≠ 0 → ∃ y : k, b x y ≠ 0 := by
    intro x hx
    exact htr (c * x) (mul_ne_zero hc hx)
  have hex_w : ∃ w : k, b w w ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨y, hy⟩ := hb_nondeg 1 one_ne_zero
    have hpol : b (1 + y) (1 + y) = b 1 1 + 2 * b 1 y + b y y := by
      dsimp only [b]
      rw [trace_form_add_left, trace_form_add_right, trace_form_add_right, trace_form_symm c y 1]
      ring
    rw [hall (1 + y), hall 1, hall y] at hpol
    have h2b : 2 * b 1 y = 0 := by linear_combination -hpol
    exact hy ((mul_eq_zero.mp h2b).resolve_left h2)
  refine ⟨hex_w, ?_⟩
  intro w hw R T Ω A D B Ψ
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    exact hw (trace_form_zero_left c 0)
  have hR_add : ∀ x y, R (x + y) = R x + R y := by
    intro x y
    dsimp only [R, b]
    rw [trace_form_add_left, mul_add, add_div, add_smul]
    abel
  have hR_smul : ∀ (a : k₀) x, R (a • x) = a • R x := by
    intro a x
    dsimp only [R, b]
    rw [trace_form_smul_left]
    have hcoeff : 2 * (a * Algebra.trace k₀ k (c * x * w)) / Algebra.trace k₀ k (c * w * w) =
        a * (2 * Algebra.trace k₀ k (c * x * w) / Algebra.trace k₀ k (c * w * w)) := by
      ring
    rw [hcoeff, mul_smul, smul_sub]
  have hR_zero : R 0 = 0 := by
    dsimp only [R, b]
    rw [trace_form_zero_left]
    simp
  have hR_w : R w = -w := by
    dsimp only [R]
    rw [mul_div_cancel_right₀ (2 : k₀) hw, two_smul]
    abel
  have hb_Rw : ∀ x, b (R x) w = -b x w := by
    intro x
    dsimp only [R, b]
    rw [trace_form_sub_left, trace_form_smul_left, div_mul_cancel₀ _ hw]
    ring
  have hR_invol : Function.Involutive R := by
    intro x
    have h1 : R (R x) = R x - (2 * b (R x) w / b w w) • w := rfl
    rw [h1, hb_Rw]
    dsimp only [R]
    have hneg : 2 * -b x w / b w w = -(2 * b x w / b w w) := by ring
    rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hb_R : ∀ x y, b (R x) (R y) = b x y := by
    intro x y
    dsimp only [R, b]
    rw [trace_form_sub_left, trace_form_sub_right, trace_form_sub_right,
      trace_form_smul_left, trace_form_smul_left, trace_form_smul_right,
      trace_form_smul_right, trace_form_symm c w y]
    have hw' : Algebra.trace k₀ k (c * w * w) ≠ 0 := hw
    field_simp [hw']
    ring
  have hex_u : ∃ u : k, u ≠ 0 ∧ b u w = 0 := by
    let φ : k →ₗ[k₀] k₀ :=
      { toFun := fun x => b x w
        map_add' := fun x y => trace_form_add_left c x y w
        map_smul' := fun a x => by
          dsimp only [b, RingHom.id_apply]
          rw [trace_form_smul_left, smul_eq_mul] }
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hle : Module.finrank k₀ (LinearMap.range φ) ≤ 1 := by
      calc
        Module.finrank k₀ (LinearMap.range φ) ≤ Module.finrank k₀ k₀ :=
          Submodule.finrank_le _
        _ = 1 := Module.finrank_self k₀
    have hker_pos : 0 < Module.finrank k₀ (LinearMap.ker φ) := by omega
    have hker_ne : LinearMap.ker φ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact Nat.lt_irrefl 0 hker_pos
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨u, hu_mem, hu0⟩
    exact ⟨u, hu0, hu_mem⟩
  rcases hex_u with ⟨u, hu0, hbuw⟩
  have hR_u : R u = u := by
    dsimp only [R]
    rw [hbuw]
    simp
  have hR_nonscalar : ¬ ∃ α : k, ∀ x, R x = α * x := by
    rintro ⟨α, hα⟩
    have hαw : -w = α * w := by rw [← hR_w, hα w]
    have hα_eq : α = -1 := by
      apply mul_right_cancel₀ hw0
      rw [← hαw]
      ring
    have hαu : u = -u := by
      calc
        u = R u := hR_u.symm
        _ = α * u := hα u
        _ = (-1) * u := by rw [hα_eq]
        _ = -u := by ring
    have h2u : (2 : k₀) • u = 0 := by
      rw [two_smul]
      linear_combination hαu
    rcases smul_eq_zero.mp h2u with h2z | huz
    · exact h2 h2z
    · exact hu0 huz
  have hΩ_T : ∀ v u, Ω (T v) (T u) = Ω v u := by
    intro v u'
    dsimp only [Ω, T]
    rw [hb_R, hb_R]
  have hT_A : ∀ L v, T (A L v) = A L (T v) := by
    intro L v
    dsimp only [T, A]
    exact Prod.ext (by dsimp only; rw [hR_add, hR_smul, hR_smul])
      (by dsimp only; rw [hR_add, hR_smul, hR_smul])
  have hT_add : ∀ v₁ v₂, T (v₁ + v₂) = T v₁ + T v₂ := by
    intro v₁ v₂
    ext
    · exact hR_add v₁.1 v₂.1
    · exact hR_add v₁.2 v₂.2
  have hT_smul : ∀ (a : k₀) v, T (a • v) = a • T v := by
    intro a v
    ext
    · exact hR_smul a v.1
    · exact hR_smul a v.2
  have hT_zero : T 0 = 0 := by
    ext <;> exact hR_zero
  have hT_invol : ∀ v, T (T v) = v := by
    intro v
    ext
    · exact hR_invol v.1
    · exact hR_invol v.2
  have hΨ_add : ∀ s v₁ v₂, Ψ s (v₁ + v₂) = Ψ s v₁ + Ψ s v₂ := by
    intro s v₁ v₂
    dsimp only [Ψ]
    ext
    · change s.1 • R (v₁.1.1 + v₂.1.1) + s.2 • R (v₁.2.1 + v₂.2.1) =
        (s.1 • R v₁.1.1 + s.2 • R v₁.2.1) + (s.1 • R v₂.1.1 + s.2 • R v₂.2.1)
      rw [hR_add, hR_add, smul_add, smul_add]
      abel
    · change s.1 • R (v₁.1.2 + v₂.1.2) + s.2 • R (v₁.2.2 + v₂.2.2) =
        (s.1 • R v₁.1.2 + s.2 • R v₁.2.2) + (s.1 • R v₂.1.2 + s.2 • R v₂.2.2)
      rw [hR_add, hR_add, smul_add, smul_add]
      abel
    · change (-s.2) • R (v₁.1.1 + v₂.1.1) + s.1 • R (v₁.2.1 + v₂.2.1) =
        ((-s.2) • R v₁.1.1 + s.1 • R v₁.2.1) + ((-s.2) • R v₂.1.1 + s.1 • R v₂.2.1)
      rw [hR_add, hR_add, smul_add, smul_add]
      abel
    · change (-s.2) • R (v₁.1.2 + v₂.1.2) + s.1 • R (v₁.2.2 + v₂.2.2) =
        ((-s.2) • R v₁.1.2 + s.1 • R v₁.2.2) + ((-s.2) • R v₂.1.2 + s.1 • R v₂.2.2)
      rw [hR_add, hR_add, smul_add, smul_add]
      abel
  have hΨ_smul : ∀ s (a : k₀) v, Ψ s (a • v) = a • Ψ s v := by
    intro s a v
    dsimp only [Ψ]
    rw [Prod.smul_fst, Prod.smul_snd, hT_smul, hT_smul, smul_comm s.1 a, smul_comm s.2 a,
      smul_comm (-s.2) a, smul_comm s.1 a, ← smul_add, ← smul_add]
    rfl
  have hΨ_zero : ∀ s, Ψ s 0 = 0 := by
    intro s
    simp [Ψ, hT_zero]
  let H : k₀ × k₀ → Submodule k₀ (((k × k) × (k × k)) × ((k × k) × (k × k))) := fun s =>
    { carrier := {v | v.2 = Ψ s v.1}, add_mem' := fun {v₁ v₂} hv₁ hv₂ => by
        change (v₁ + v₂).2 = Ψ s (v₁ + v₂).1
        rw [Prod.snd_add, Prod.fst_add, hΨ_add, hv₁, hv₂]
      zero_mem' := by
        change (0 : ((k × k) × (k × k)) × ((k × k) × (k × k))).2 = Ψ s 0
        rw [hΨ_zero]
        rfl
      smul_mem' := fun a {v} hv => by
        change (a • v).2 = Ψ s (a • v).1
        rw [Prod.smul_snd, Prod.smul_fst, hΨ_smul, hv] }
  have hH_mem : ∀ s v, v ∈ H s ↔ v.2 = Ψ s v.1 := fun _ _ => Iff.rfl
  have hH_inj : Function.Injective H := by
    intro s₁ s₂ heq
    let v0 : (k × k) × (k × k) := ((w, 0), (0, 0))
    have hmem : (v0, Ψ s₁ v0) ∈ H s₂ := by
      rw [← heq]
      rfl
    have hΨeq : Ψ s₁ v0 = Ψ s₂ v0 := hmem
    have h1 := congrArg (fun z : (k × k) × (k × k) => z.1.1) hΨeq
    have h2' := congrArg (fun z : (k × k) × (k × k) => z.2.1) hΨeq
    change s₁.1 • R w + s₁.2 • R 0 = s₂.1 • R w + s₂.2 • R 0 at h1
    change (-s₁.2) • R w + s₁.1 • R 0 = (-s₂.2) • R w + s₂.1 • R 0 at h2'
    simp only [hR_w, hR_zero, smul_zero, add_zero] at h1 h2'
    have hs1 : s₁.1 = s₂.1 := by
      have hsub : (s₁.1 - s₂.1) • (-w) = 0 := by
        rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp hsub with h | h
      · exact sub_eq_zero.mp h
      · exact False.elim (hw0 (neg_eq_zero.mp h))
    have hs2 : s₁.2 = s₂.2 := by
      have hsub : (s₁.2 - s₂.2) • w = 0 := by
        rw [sub_smul]
        have : s₁.2 • w = s₂.2 • w := by
          simpa [smul_neg, neg_smul] using h2'
        rw [this, sub_self]
      rcases smul_eq_zero.mp hsub with h | h
      · exact sub_eq_zero.mp h
      · exact False.elim (hw0 h)
    exact Prod.ext hs1 hs2
  refine ⟨hR_add, hR_smul, hR_invol, hb_R, hR_nonscalar, hΩ_T, hT_A, H, hH_inj, hH_mem, ?_⟩
  intro s hs
  have hΩ_add_left : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z := by
    intro x y z
    dsimp only [Ω, b]
    change Algebra.trace k₀ k (c * (x.1 + y.1) * z.2) - Algebra.trace k₀ k (c * (x.2 + y.2) * z.1) = _
    rw [trace_form_add_left, trace_form_add_left]
    ring
  have hΩ_add_right : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z := by
    intro x y z
    dsimp only [Ω, b]
    change Algebra.trace k₀ k (c * x.1 * (y.2 + z.2)) - Algebra.trace k₀ k (c * x.2 * (y.1 + z.1)) = _
    rw [trace_form_add_right, trace_form_add_right]
    ring
  have hΩ_smul_left : ∀ (a : k₀) x y, Ω (a • x) y = a * Ω x y := by
    intro a x y
    dsimp only [Ω, b]
    change Algebra.trace k₀ k (c * (a • x.1) * y.2) - Algebra.trace k₀ k (c * (a • x.2) * y.1) = _
    rw [trace_form_smul_left, trace_form_smul_left]
    ring
  have hΩ_smul_right : ∀ (a : k₀) x y, Ω x (a • y) = a * Ω x y := by
    intro a x y
    dsimp only [Ω, b]
    change Algebra.trace k₀ k (c * x.1 * (a • y.2)) - Algebra.trace k₀ k (c * x.2 * (a • y.1)) = _
    rw [trace_form_smul_right, trace_form_smul_right]
    ring
  have hB_Ψ : ∀ v u, B (Ψ s v) (Ψ s u) = -B v u := by
    intro v u'
    dsimp only [B, Ψ]
    rw [hΩ_add_left, hΩ_add_right, hΩ_add_right, hΩ_add_left, hΩ_add_right, hΩ_add_right,
      hΩ_smul_left, hΩ_smul_left, hΩ_smul_left, hΩ_smul_left,
      hΩ_smul_left, hΩ_smul_left, hΩ_smul_left, hΩ_smul_left,
      hΩ_smul_right, hΩ_smul_right, hΩ_smul_right, hΩ_smul_right,
      hΩ_smul_right, hΩ_smul_right, hΩ_smul_right, hΩ_smul_right,
      hΩ_T, hΩ_T, hΩ_T, hΩ_T]
    have hsq : s.1 ^ 2 + s.2 ^ 2 = -1 := hs
    linear_combination (Ω v.1 u'.1 + Ω v.2 u'.2) * hsq
  have hA_add : ∀ L x y, A L (x + y) = A L x + A L y := by
    intro L x y
    dsimp only [A]
    ext
    · change L 0 0 • (x.1 + y.1) + L 0 1 • (x.2 + y.2) =
        (L 0 0 • x.1 + L 0 1 • x.2) + (L 0 0 • y.1 + L 0 1 • y.2)
      rw [smul_add, smul_add]
      abel
    · change L 1 0 • (x.1 + y.1) + L 1 1 • (x.2 + y.2) =
        (L 1 0 • x.1 + L 1 1 • x.2) + (L 1 0 • y.1 + L 1 1 • y.2)
      rw [smul_add, smul_add]
      abel
  have hA_smul : ∀ L (a : k₀) x, A L (a • x) = a • A L x := by
    intro L a x
    dsimp only [A]
    ext
    · change L 0 0 • (a • x.1) + L 0 1 • (a • x.2) = a • (L 0 0 • x.1 + L 0 1 • x.2)
      rw [smul_add, smul_comm (L 0 0) a, smul_comm (L 0 1) a]
    · change L 1 0 • (a • x.1) + L 1 1 • (a • x.2) = a • (L 1 0 • x.1 + L 1 1 • x.2)
      rw [smul_add, smul_comm (L 1 0) a, smul_comm (L 1 1) a]
  have hΨ_D : ∀ L v, Ψ s (D L v) = D L (Ψ s v) := by
    intro L v
    dsimp only [Ψ, D]
    rw [hT_A, hT_A, hA_add, hA_add, hA_smul, hA_smul, hA_smul, hA_smul]
  have hΨ_surj : Function.Surjective (Ψ s) := by
    intro y
    refine ⟨(-1 : k₀) • Ψ (s.1, -s.2) y, ?_⟩
    rw [hΨ_smul]
    dsimp only [Ψ]
    rw [hT_add, hT_add, hT_smul, hT_smul, hT_smul, hT_smul, hT_invol, hT_invol]
    have hsk : algebraMap k₀ k s.1 ^ 2 + algebraMap k₀ k s.2 ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, ← map_add, hs, map_neg, map_one]
    ext
    · change (-1 : k₀) • (s.1 • (s.1 • y.1.1 + (-s.2) • y.2.1) + s.2 • ((- -s.2) • y.1.1 + s.1 • y.2.1)) = y.1.1
      simp only [Algebra.smul_def, map_neg, map_one]
      linear_combination -y.1.1 * hsk
    · change (-1 : k₀) • (s.1 • (s.1 • y.1.2 + (-s.2) • y.2.2) + s.2 • ((- -s.2) • y.1.2 + s.1 • y.2.2)) = y.1.2
      simp only [Algebra.smul_def, map_neg, map_one]
      linear_combination -y.1.2 * hsk
    · change (-1 : k₀) • ((-s.2) • (s.1 • y.1.1 + (-s.2) • y.2.1) + s.1 • ((- -s.2) • y.1.1 + s.1 • y.2.1)) = y.2.1
      simp only [Algebra.smul_def, map_neg, map_one]
      linear_combination -y.2.1 * hsk
    · change (-1 : k₀) • ((-s.2) • (s.1 • y.1.2 + (-s.2) • y.2.2) + s.1 • ((- -s.2) • y.1.2 + s.1 • y.2.2)) = y.2.2
      simp only [Algebra.smul_def, map_neg, map_one]
      linear_combination -y.2.2 * hsk
  have hB_sub_left : ∀ x y z, B (x - y) z = B x z - B y z := by
    intro x y z
    dsimp only [B, Ω, b]
    change (Algebra.trace k₀ k (c * (x.1.1 - y.1.1) * z.1.2) - Algebra.trace k₀ k (c * (x.1.2 - y.1.2) * z.1.1)) +
      (Algebra.trace k₀ k (c * (x.2.1 - y.2.1) * z.2.2) - Algebra.trace k₀ k (c * (x.2.2 - y.2.2) * z.2.1)) = _
    rw [trace_form_sub_left, trace_form_sub_left, trace_form_sub_left, trace_form_sub_left]
    ring
  have hB_nondeg : ∀ z, (∀ y, B z y = 0) → z = 0 := by
    intro z hz
    have hz11 : z.1.1 = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := hb_nondeg z.1.1 hne
      have h0 := hz ((0, t), (0, 0))
      dsimp only [B, Ω, b] at h0
      rw [trace_form_zero_right, trace_form_zero_right, trace_form_zero_right] at h0
      exact ht (by linear_combination h0)
    have hz12 : z.1.2 = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := hb_nondeg z.1.2 hne
      have h0 := hz ((t, 0), (0, 0))
      dsimp only [B, Ω, b] at h0
      rw [trace_form_zero_right, trace_form_zero_right, trace_form_zero_right] at h0
      exact ht (by linear_combination -h0)
    have hz21 : z.2.1 = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := hb_nondeg z.2.1 hne
      have h0 := hz ((0, 0), (0, t))
      dsimp only [B, Ω, b] at h0
      rw [trace_form_zero_right, trace_form_zero_right, trace_form_zero_right] at h0
      exact ht (by linear_combination h0)
    have hz22 : z.2.2 = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := hb_nondeg z.2.2 hne
      have h0 := hz ((0, 0), (t, 0))
      dsimp only [B, Ω, b] at h0
      rw [trace_form_zero_right, trace_form_zero_right, trace_form_zero_right] at h0
      exact ht (by linear_combination -h0)
    exact Prod.ext (Prod.ext hz11 hz12) (Prod.ext hz21 hz22)
  have hLag : ∀ v, v ∈ H s ↔ ∀ u ∈ H s, B v.1 u.1 + B v.2 u.2 = 0 := by
    intro v
    constructor
    · intro hv u' hu'
      rw [hH_mem] at hv hu'
      rw [hv, hu', hB_Ψ]
      ring
    · intro horth
      rw [hH_mem]
      apply sub_eq_zero.mp
      apply hB_nondeg
      intro y
      obtain ⟨x, rfl⟩ := hΨ_surj y
      have h0 := horth (x, Ψ s x) rfl
      rw [hB_sub_left, hB_Ψ]
      linear_combination h0
  have hfinrank : Module.finrank k₀ (H s) = 4 * Module.finrank k₀ k := by
    let e : ((k × k) × (k × k)) ≃ₗ[k₀] H s :=
      { toFun := fun v => ⟨(v, Ψ s v), rfl⟩
        map_add' := fun v₁ v₂ => by
          apply Subtype.ext
          exact Prod.ext rfl (hΨ_add s v₁ v₂)
        map_smul' := fun a v => by
          apply Subtype.ext
          exact Prod.ext rfl (hΨ_smul s a v)
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun p => by
          apply Subtype.ext
          exact Prod.ext rfl p.2.symm }
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_prod]
    ring
  have hspan : Submodule.span k (H s).carrier = ⊤ := by
    let S := Submodule.span k (H s).carrier
    have hmem_H : ∀ x : (k × k) × (k × k), (x, Ψ s x) ∈ S := fun x =>
      Submodule.subset_span (show (x, Ψ s x) ∈ (H s).carrier from rfl)
    have hscale : ∀ (a : k₀) (t : k), t ≠ 0 → t⁻¹ * (a • t) = a • (1 : k) := by
      intro a t ht
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_left_comm, inv_mul_cancel₀ ht, mul_one]
    have h2_inv : (2 : k₀)⁻¹ * (2 : k₀) = 1 := inv_mul_cancel₀ h2
    have h_pair : ∀ (x : k) (y : k), x ≠ 0 →
        ((((1 : k), (0 : k)), ((0 : k), (0 : k))), (((0 : k), (0 : k)), ((0 : k), (0 : k)))) ∈ S := by
      intro _ _ _
      have g1u := S.smul_mem u⁻¹ (hmem_H ((u, 0), (0, 0)))
      have g1w := S.smul_mem w⁻¹ (hmem_H ((w, 0), (0, 0)))
      have hadd := S.smul_mem (algebraMap k₀ k (2 : k₀)⁻¹) (S.add_mem g1u g1w)
      convert hadd using 1
      ext
      · change (1 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * u + w⁻¹ * w)
        rw [inv_mul_cancel₀ hu0, inv_mul_cancel₀ hw0]
        have : (1 : k) + 1 = algebraMap k₀ k (2 : k₀) := by
          rw [map_ofNat]
          ring
        rw [this, ← map_mul, h2_inv, map_one]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * (s.1 • R u + s.2 • R 0) + w⁻¹ * (s.1 • R w + s.2 • R 0))
        rw [hR_u, hR_w, hR_zero, smul_zero, add_zero, add_zero, smul_neg, mul_neg,
          hscale s.1 u hu0, hscale s.1 w hw0, add_neg_cancel, mul_zero]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * (s.1 • R 0 + s.2 • R 0) + w⁻¹ * (s.1 • R 0 + s.2 • R 0))
        rw [hR_zero]
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * ((-s.2) • R u + s.1 • R 0) + w⁻¹ * ((-s.2) • R w + s.1 • R 0))
        rw [hR_u, hR_w, hR_zero, smul_zero, add_zero, add_zero, smul_neg, mul_neg,
          hscale (-s.2) u hu0, hscale (-s.2) w hw0, add_neg_cancel, mul_zero]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * ((-s.2) • R 0 + s.1 • R 0) + w⁻¹ * ((-s.2) • R 0 + s.1 • R 0))
        rw [hR_zero]
        simp
    have he1 : ((((1 : k), 0), (0, 0)), ((0, 0), (0, 0))) ∈ S := h_pair u w hu0
    have he2 : ((((0 : k), 1), (0, 0)), ((0, 0), (0, 0))) ∈ S := by
      have g2u := S.smul_mem u⁻¹ (hmem_H ((0, u), (0, 0)))
      have g2w := S.smul_mem w⁻¹ (hmem_H ((0, w), (0, 0)))
      have hadd := S.smul_mem (algebraMap k₀ k (2 : k₀)⁻¹) (S.add_mem g2u g2w)
      convert hadd using 1
      ext
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (1 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * u + w⁻¹ * w)
        rw [inv_mul_cancel₀ hu0, inv_mul_cancel₀ hw0]
        have : (1 : k) + 1 = algebraMap k₀ k (2 : k₀) := by
          rw [map_ofNat]
          ring
        rw [this, ← map_mul, h2_inv, map_one]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * (s.1 • R 0 + s.2 • R 0) + w⁻¹ * (s.1 • R 0 + s.2 • R 0))
        rw [hR_zero]
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * (s.1 • R u + s.2 • R 0) + w⁻¹ * (s.1 • R w + s.2 • R 0))
        rw [hR_u, hR_w, hR_zero, smul_zero, add_zero, add_zero, smul_neg, mul_neg,
          hscale s.1 u hu0, hscale s.1 w hw0, add_neg_cancel, mul_zero]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * ((-s.2) • R 0 + s.1 • R 0) + w⁻¹ * ((-s.2) • R 0 + s.1 • R 0))
        rw [hR_zero]
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * ((-s.2) • R u + s.1 • R 0) + w⁻¹ * ((-s.2) • R w + s.1 • R 0))
        rw [hR_u, hR_w, hR_zero, smul_zero, add_zero, add_zero, smul_neg, mul_neg,
          hscale (-s.2) u hu0, hscale (-s.2) w hw0, add_neg_cancel, mul_zero]
    have he3 : ((((0 : k), 0), (1, 0)), ((0, 0), (0, 0))) ∈ S := by
      have g3u := S.smul_mem u⁻¹ (hmem_H ((0, 0), (u, 0)))
      have g3w := S.smul_mem w⁻¹ (hmem_H ((0, 0), (w, 0)))
      have hadd := S.smul_mem (algebraMap k₀ k (2 : k₀)⁻¹) (S.add_mem g3u g3w)
      convert hadd using 1
      ext
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (1 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * u + w⁻¹ * w)
        rw [inv_mul_cancel₀ hu0, inv_mul_cancel₀ hw0]
        have : (1 : k) + 1 = algebraMap k₀ k (2 : k₀) := by
          rw [map_ofNat]
          ring
        rw [this, ← map_mul, h2_inv, map_one]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * (s.1 • R 0 + s.2 • R u) + w⁻¹ * (s.1 • R 0 + s.2 • R w))
        rw [hR_u, hR_w, hR_zero, smul_zero, zero_add, zero_add, smul_neg, mul_neg,
          hscale s.2 u hu0, hscale s.2 w hw0, add_neg_cancel, mul_zero]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * (s.1 • R 0 + s.2 • R 0) + w⁻¹ * (s.1 • R 0 + s.2 • R 0))
        rw [hR_zero]
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * ((-s.2) • R 0 + s.1 • R u) + w⁻¹ * ((-s.2) • R 0 + s.1 • R w))
        rw [hR_u, hR_w, hR_zero, smul_zero, zero_add, zero_add, smul_neg, mul_neg,
          hscale s.1 u hu0, hscale s.1 w hw0, add_neg_cancel, mul_zero]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * ((-s.2) • R 0 + s.1 • R 0) + w⁻¹ * ((-s.2) • R 0 + s.1 • R 0))
        rw [hR_zero]
        simp
    have he4 : ((((0 : k), 0), (0, 1)), ((0, 0), (0, 0))) ∈ S := by
      have g4u := S.smul_mem u⁻¹ (hmem_H ((0, 0), (0, u)))
      have g4w := S.smul_mem w⁻¹ (hmem_H ((0, 0), (0, w)))
      have hadd := S.smul_mem (algebraMap k₀ k (2 : k₀)⁻¹) (S.add_mem g4u g4w)
      convert hadd using 1
      ext
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * 0 + w⁻¹ * 0)
        simp
      · change (1 : k) = algebraMap k₀ k (2 : k₀)⁻¹ * (u⁻¹ * u + w⁻¹ * w)
        rw [inv_mul_cancel₀ hu0, inv_mul_cancel₀ hw0]
        have : (1 : k) + 1 = algebraMap k₀ k (2 : k₀) := by
          rw [map_ofNat]
          ring
        rw [this, ← map_mul, h2_inv, map_one]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * (s.1 • R 0 + s.2 • R 0) + w⁻¹ * (s.1 • R 0 + s.2 • R 0))
        rw [hR_zero]
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * (s.1 • R 0 + s.2 • R u) + w⁻¹ * (s.1 • R 0 + s.2 • R w))
        rw [hR_u, hR_w, hR_zero, smul_zero, zero_add, zero_add, smul_neg, mul_neg,
          hscale s.2 u hu0, hscale s.2 w hw0, add_neg_cancel, mul_zero]
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * ((-s.2) • R 0 + s.1 • R 0) + w⁻¹ * ((-s.2) • R 0 + s.1 • R 0))
        rw [hR_zero]
        simp
      · change (0 : k) = algebraMap k₀ k (2 : k₀)⁻¹ *
          (u⁻¹ * ((-s.2) • R 0 + s.1 • R u) + w⁻¹ * ((-s.2) • R 0 + s.1 • R w))
        rw [hR_u, hR_w, hR_zero, smul_zero, zero_add, zero_add, smul_neg, mul_neg,
          hscale s.1 u hu0, hscale s.1 w hw0, add_neg_cancel, mul_zero]
    have hleft_mem : ∀ x : (k × k) × (k × k), (x, (0 : (k × k) × (k × k))) ∈ S := by
      intro x
      have hdecomp : (x, (0 : (k × k) × (k × k))) =
          x.1.1 • ((((1 : k), 0), (0, 0)), ((0, 0), (0, 0))) +
          x.1.2 • ((((0 : k), 1), (0, 0)), ((0, 0), (0, 0))) +
          x.2.1 • ((((0 : k), 0), (1, 0)), ((0, 0), (0, 0))) +
          x.2.2 • ((((0 : k), 0), (0, 1)), ((0, 0), (0, 0))) := by
        ext <;> simp
      rw [hdecomp]
      exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ he1) (S.smul_mem _ he2))
        (S.smul_mem _ he3)) (S.smul_mem _ he4)
    have hright_mem : ∀ y : (k × k) × (k × k), ((0 : (k × k) × (k × k)), y) ∈ S := by
      intro y
      obtain ⟨x, hx⟩ := hΨ_surj y
      have h1 := hmem_H x
      have h2' := hleft_mem x
      have hsub := S.sub_mem h1 h2'
      convert hsub using 1
      ext
      · change (0 : k) = x.1.1 - x.1.1
        ring
      · change (0 : k) = x.1.2 - x.1.2
        ring
      · change (0 : k) = x.2.1 - x.2.1
        ring
      · change (0 : k) = x.2.2 - x.2.2
        ring
      · rw [hx]; simp
      · rw [hx]; simp
      · rw [hx]; simp
      · rw [hx]; simp
    rw [eq_top_iff]
    intro v _
    have hv : v = (v.1, 0) + (0, v.2) := by
      ext <;> simp
    rw [hv]
    exact S.add_mem (hleft_mem v.1) (hright_mem v.2)
  exact ⟨hB_Ψ, hΨ_D, hLag, hfinrank, hspan⟩

end Part1

section Part2

private def O (m : ℕ) : Type := {M : Matrix (Fin m) (Fin m) ℤ // M.transpose * M = 1}

private def signType : Type := ↥({-1, 1} : Set ℤ)

private lemma signType_sq (e : signType) : e.val * e.val = 1 := by
  rcases e.property with h | h <;> rw [h] <;> norm_num

private lemma signType_ne_zero (e : signType) : e.val ≠ 0 := by
  rcases e.property with h | h <;> rw [h] <;> norm_num

private def signEquivBool : signType ≃ Bool where
  toFun e := decide (e.val = 1)
  invFun b := if b then ⟨1, Or.inr rfl⟩ else ⟨-1, Or.inl rfl⟩
  left_inv e := by
    apply Subtype.ext
    rcases e.property with h | h
    · simp [h]
    · rw [Set.mem_singleton_iff] at h
      simp [h]
  right_inv b := by
    cases b <;> decide

private def permSignToO (m : ℕ) (s : Equiv.Perm (Fin m) × (Fin m → signType)) : O m :=
  ⟨Matrix.of fun i j => if i = s.1 j then (s.2 j).val else 0, by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hterm : ∀ i : Fin m,
        (if i = s.1 j then (s.2 j).val else 0) * (if i = s.1 k then (s.2 k).val else 0) =
          if i = s.1 j then (if s.1 j = s.1 k then (s.2 j).val * (s.2 k).val else 0) else 0 := by
      intro i
      by_cases h1 : i = s.1 j
      · subst h1
        by_cases h2 : s.1 j = s.1 k <;> simp [h2]
      · simp [h1]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (s.1 j)]
    simp only [Finset.mem_univ, ↓reduceIte, s.1.injective.eq_iff]
    by_cases hjk : j = k
    · subst hjk
      simp [signType_sq]
    · simp [hjk]⟩

private lemma permSignToO_bijective (m : ℕ) : Function.Bijective (permSignToO m) := by
  constructor
  · intro s₁ s₂ heq
    have hval : (permSignToO m s₁).val = (permSignToO m s₂).val := congrArg Subtype.val heq
    have h1 : ∀ j : Fin m, s₁.1 j = s₂.1 j := by
      intro j
      have hent := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M (s₁.1 j) j) hval
      simp only [permSignToO, Matrix.of_apply, ↓reduceIte] at hent
      by_contra hne
      simp only [hne, ↓reduceIte] at hent
      exact signType_ne_zero (s₁.2 j) hent
    have hp : s₁.1 = s₂.1 := Equiv.ext h1
    have h2 : s₁.2 = s₂.2 := by
      funext j
      apply Subtype.ext
      have hent := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M (s₁.1 j) j) hval
      simp only [permSignToO, Matrix.of_apply, ↓reduceIte, h1 j] at hent
      exact hent
    exact Prod.ext hp h2
  · intro M
    have hdot : ∀ j k : Fin m, ∑ i : Fin m, M.val i j * M.val i k = if j = k then 1 else 0 := by
      intro j k
      have h := congrArg (fun N : Matrix (Fin m) (Fin m) ℤ => N j k) M.property
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hcol : ∀ j : Fin m, ∃! i₀ : Fin m, M.val i₀ j ≠ 0 := by
      intro j
      have h1 : ∑ i : Fin m, M.val i j * M.val i j = 1 := by simpa using hdot j j
      have hex : ∃ i₀ : Fin m, M.val i₀ j ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ i : Fin m, M.val i j * M.val i j = 0 :=
          Finset.sum_eq_zero (fun i _ => by simp [hall i])
        omega
      rcases hex with ⟨i₀, hi₀⟩
      refine ⟨i₀, hi₀, ?_⟩
      intro i₁ hi₁
      by_contra hne
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => M.val i j * M.val i j) (Finset.mem_univ i₀)
      have hmem1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i => M.val i j * M.val i j) hmem1
      have hnonneg : 0 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase i₁, M.val i j * M.val i j :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg (M.val i j))
      have hge0 : 1 ≤ M.val i₀ j * M.val i₀ j := by
        have hcase : M.val i₀ j ≤ -1 ∨ 1 ≤ M.val i₀ j := by omega
        rcases hcase with h | h <;> nlinarith
      have hge1 : 1 ≤ M.val i₁ j * M.val i₁ j := by
        have hcase : M.val i₁ j ≤ -1 ∨ 1 ≤ M.val i₁ j := by omega
        rcases hcase with h | h <;> nlinarith
      linarith
    let σfun : Fin m → Fin m := fun j => Classical.choose (hcol j)
    have hσ_ne : ∀ j, M.val (σfun j) j ≠ 0 := fun j => (Classical.choose_spec (hcol j)).1
    have hσ_zero : ∀ i j, i ≠ σfun j → M.val i j = 0 := by
      intro i j hne
      by_contra h
      exact hne ((Classical.choose_spec (hcol j)).2 i h)
    have hσ_sq : ∀ j, M.val (σfun j) j * M.val (σfun j) j = 1 := by
      intro j
      have h1 : ∑ i : Fin m, M.val i j * M.val i j = 1 := by simpa using hdot j j
      have hsum : ∑ i : Fin m, M.val i j * M.val i j = M.val (σfun j) j * M.val (σfun j) j := by
        rw [Finset.sum_eq_single (σfun j)]
        · intro i _ hne
          rw [hσ_zero i j hne, mul_zero]
        · intro habs
          exact False.elim (habs (Finset.mem_univ _))
      linarith
    have hσ_sign : ∀ j, M.val (σfun j) j ∈ ({-1, 1} : Set ℤ) := by
      intro j
      have hsq := hσ_sq j
      have hfac : (M.val (σfun j) j - 1) * (M.val (σfun j) j + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))
      · exact Or.inl (by linarith)
    have hσ_inj : Function.Injective σfun := by
      intro j k heq
      by_contra hne
      have h0 : ∑ i : Fin m, M.val i j * M.val i k = 0 := by simpa [hne] using hdot j k
      have hsum : ∑ i : Fin m, M.val i j * M.val i k = M.val (σfun j) j * M.val (σfun j) k := by
        rw [Finset.sum_eq_single (σfun j)]
        · intro i _ hni
          rw [hσ_zero i j hni, zero_mul]
        · intro habs
          exact False.elim (habs (Finset.mem_univ _))
      rw [hsum, heq] at h0
      exact mul_ne_zero (hσ_ne j) (hσ_ne k) (by simpa [heq] using h0)
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    let ε : Fin m → signType := fun j => ⟨M.val (σfun j) j, hσ_sign j⟩
    refine ⟨(σ, ε), ?_⟩
    apply Subtype.ext
    ext i j
    simp only [permSignToO, Matrix.of_apply]
    change (if i = σfun j then M.val (σfun j) j else 0) = M.val i j
    by_cases h : i = σfun j
    · subst h
      simp
    · simp [h, hσ_zero i j h]

private lemma part2_m (m : ℕ) :
    (∀ M : O m,
      ∃! s : Equiv.Perm (Fin m) × (Fin m → ↥({-1, 1} : Set ℤ)),
        ∀ i j, M.val i j = if i = s.1 j then (s.2 j).val else 0) ∧
    Nat.card (O m) = 2 ^ m * m.factorial := by
  have hbij := permSignToO_bijective m
  constructor
  · intro M
    obtain ⟨s, hs⟩ := hbij.2 M
    refine ⟨s, ?_, ?_⟩
    · intro i j
      rw [← hs]
      rfl
    · intro s' hs'
      apply hbij.1
      rw [hs]
      apply Subtype.ext
      ext i j
      exact (hs' i j).symm
  · let e1 : O m ≃ Equiv.Perm (Fin m) × (Fin m → signType) := (Equiv.ofBijective _ hbij).symm
    let e2 : (Fin m → signType) ≃ (Fin m → Bool) := Equiv.arrowCongr (Equiv.refl (Fin m)) signEquivBool
    let e3 : O m ≃ Equiv.Perm (Fin m) × (Fin m → Bool) := e1.trans (Equiv.prodCongr (Equiv.refl _) e2)
    rw [Nat.card_congr e3, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]

end Part2

end BealFourfoldReflectionGluingAux

theorem Conjectures.Erdos.BealFourfoldReflectionGluing : ((∀ (k₀ k : Type) [Field k₀] [Field k] [Algebra k₀ k] [FiniteDimensional k₀ k] (c : k),
  (2 : k₀) ≠ 0 → 1 < Module.finrank k₀ k →
  (∀ x : k, x ≠ 0 → ∃ y : k, Algebra.trace k₀ k (x * y) ≠ 0) → c ≠ 0 →
  let b := fun x y : k => Algebra.trace k₀ k (c * x * y)
  (∃ w, b w w ≠ 0) ∧ ∀ w, b w w ≠ 0 →
  let R := fun x : k => x - (2 * b x w / b w w) • w
  let T := fun v : k × k => (R v.1, R v.2)
  let Ω := fun v u : k × k => b v.1 u.2 - b v.2 u.1
  let A := fun (L : Matrix (Fin 2) (Fin 2) k₀) (v : k × k) =>
    (L 0 0 • v.1 + L 0 1 • v.2, L 1 0 • v.1 + L 1 1 • v.2)
  let D := fun L (v : (k × k) × (k × k)) => (A L v.1, A L v.2)
  let B := fun v u : (k × k) × (k × k) => Ω v.1 u.1 + Ω v.2 u.2
  let Ψ := fun (s : k₀ × k₀) (v : (k × k) × (k × k)) =>
    (s.1 • T v.1 + s.2 • T v.2, (-s.2) • T v.1 + s.1 • T v.2)
  (∀ x y, R (x + y) = R x + R y) ∧ (∀ (a : k₀) x, R (a • x) = a • R x) ∧
  Function.Involutive R ∧ (∀ x y, b (R x) (R y) = b x y) ∧
  (¬ ∃ α : k, ∀ x, R x = α * x) ∧
  (∀ v u, Ω (T v) (T u) = Ω v u) ∧ (∀ L v, T (A L v) = A L (T v)) ∧
  ∃ H : k₀ × k₀ → Submodule k₀ (((k × k) × (k × k)) × ((k × k) × (k × k))),
    Function.Injective H ∧ (∀ s v, v ∈ H s ↔ v.2 = Ψ s v.1) ∧
    ∀ s : k₀ × k₀, s.1 ^ 2 + s.2 ^ 2 = -1 →
    (∀ v u, B (Ψ s v) (Ψ s u) = -B v u) ∧
    (∀ L v, Ψ s (D L v) = D L (Ψ s v)) ∧
    (∀ v, v ∈ H s ↔ ∀ u ∈ H s, B v.1 u.1 + B v.2 u.2 = 0) ∧
    Module.finrank k₀ (H s) = 4 * Module.finrank k₀ k ∧
    Submodule.span k (H s).carrier = ⊤) ∧
(let O := fun m : ℕ => {M : Matrix (Fin m) (Fin m) ℤ // M.transpose * M = 1}
 (∀ m : ℕ, (∀ M : O m,
   ∃! s : Equiv.Perm (Fin m) × (Fin m → ↥({-1, 1} : Set ℤ)),
     ∀ i j, M.val i j = if i = s.1 j then (s.2 j).val else 0) ∧
   Nat.card (O m) = 2 ^ m * m.factorial) ∧
 Nat.card (O 4) = 384 ∧ Nat.card (O 2) = 8)) := by
  refine ⟨fun k₀ k _ _ _ _ c h2 hdim htr hc =>
    BealFourfoldReflectionGluingAux.part1 c h2 hdim htr hc, ?_⟩
  refine ⟨BealFourfoldReflectionGluingAux.part2_m, ?_, ?_⟩
  · have h4 := (BealFourfoldReflectionGluingAux.part2_m 4).2
    norm_num [Nat.factorial] at h4
    exact h4
  · have h2 := (BealFourfoldReflectionGluingAux.part2_m 2).2
    norm_num [Nat.factorial] at h2
    exact h2
