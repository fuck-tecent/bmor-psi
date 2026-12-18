import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.Elimination


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M20122 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open APF APF.PPM.WCP NumberField Module AbcStatement Height

theorem qMemDep {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) : Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

theorem w114444 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem w833399 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F) (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    w136331 (fun f => x f ^ m * y f ^ k) a b = m * w136331 x a b + k * w136331 y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t :=
    fun r t hr ht0Aux => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht0Aux), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne' (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (w114444 z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne' (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [w136331]
  rw [e1, e2]
  ring

theorem w985851 (sizes : w124178) {F Φ : Type} [Field F] [NumberField F] [Fintype Φ]
    (v : Φ → F) (hvAux : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have hlpAux : ∀ r : ℝ, Real.log r ≤ Real.posLog r := fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlpAux _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (w114444 v hvAux b) hfin fun w => hlpAux _

theorem w323648 : w394318 := by
  intro family cover sizes product γ Φ B _ _ _ s 𝓜 I elimPos hcomp n k hn C
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I elimPos hcomp n hn
  obtain ⟨e, he⟩ := hD' k (⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1)
  set scale : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with w869997
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 w694793 r hr => ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, w553300, w819823, hEvalGtElim⟩ :=
    cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := scale * f.1.N }) (scale * l) (scale * D + D')
  have w070144 : 𝒜.w026080 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, w686030, w595275, hR₀⟩ := w694793 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hdegAux, hEq34, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ w686030 w595275
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ smDep p _ _ 1 e ∧
        v943885.FpDual 𝓜 { f.1 with N := scale * f.1.N } (scale * l) (scale * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, w377669, w741944⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ w377669 w741944
    choose R hEvalGt w897961 using hR
    refine ⟨m, Q, A, R, h, hh, hdegAux, hEq34, fun i => ⟨qMemDep (hA i).1 ?_, fun f => ⟨qMemDep (hEvalGt i f) ?_,
      w819823 p n c f (Q i) (R i f) (w897961 i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, w857340⟩ := product γ (Fin s) Bool (TowerConstsAux Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn (w553300 I elimPos) w070144
    1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg hValuePos_4 hvAux hu hdl hW w298783 ha hb horder
  have hJA : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have hd0Aux : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := elimPos F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW w298783
  have hv0Aux : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have w176204 : ∀ (κ : v943885 Φ B s) (l₀ D₀ : ℕ), κ.mvP4 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hv0Aux _)) (pow_ne_zero _ (hv0Aux _))) (Units.ne_zero _)
  obtain ⟨hD0, hPolyGtMap, hz, hβ⟩ := hEvalGtElim F c t ϑ v u hdl hW w298783
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx hJA
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have hfunAux : (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.mvP4 𝓜 l D v u ^ scale * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [v943885.mvP4, Units.val_pow_eq_pow_val]
    ring
  have hsum := w833399 (fun f : 𝒞 => f.1.mvP4 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => w176204 _ _ _) (fun f => hv0Aux _) scale D' a' b'
  have hS : w136331 (fun f : 𝒞 => f.1.mvP4 𝓜 l D v u) a' b' =
      w136331 (fun κ : v943885 Φ B s => κ.mvP4 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ w136331 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := w985851 sizes v hv0Aux (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hvAux g
      rw [AbcStatement.ht, hd, div_le_iff₀ hd0Aux] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJA
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hd0Aux.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAevalEqPow : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ scale := by
    rw [w869997]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have hordAux : 1 * J ≤ w136331 (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hfunAux, hsum, hS]
    have w213934 : 0 ≤ (d : ℝ) * J := mul_nonneg hd0Aux.le hJA
    have h1 : (scale : ℝ) * (d * J) ≤ scale * w136331 (fun κ : v943885 Φ B s => κ.mvP4 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * w136331 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ scale * (d * J) :=
      mul_le_mul_of_nonneg_right hAevalEqPow w213934
    have hdn : 0 < d := by exact_mod_cast hd0Aux
    have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJA hd1Aux
    linarith
  exact w857340 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← oneLeExpExp i]
        exact (hvAux _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hValuePos_4.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 hPolyGtMap
    (fun f h0 => w176204 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hordAux

end Arithmetic.V.v756704
end
end

/- P.M06900 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld.w764528
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.v756704 Arithmetic.V.v621234
open Arithmetic.submoduleMatrix.Core (BinGauss w647678)
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier)

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : v943885 Φ B s)

theorem w003590 {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.tower 𝓜 (v * w) u = κ.tower 𝓜 v u * κ.tower 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [v943885.tower] <;> ring

theorem w987923 {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.mvP4 𝓜 l D (v * w) u = κ.mvP4 𝓜 l D v u * κ.mvP4 𝓜 l D w 1 := by
  simp [v943885.mvP4]
  ring

theorem mvP49 {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.mvP4 𝓜 l (D + D') v u = κ.mvP4 𝓜 l D v u * v κ.top ^ D' := by
  simp only [v943885.mvP4, pow_add]
  ring

theorem w107984 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R)
    (u : Bool → Rˣ) (i : TowerConstsAux Φ s) :
    κ.tower 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.tower 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [v943885.tower, ← map_zpow]

theorem w133941 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R)
    (u : Bool → Rˣ) :
    κ.mvP4 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.mvP4 𝓜 l D v u) := by
  simp [v943885.mvP4, ← map_inv, ← map_pow]

theorem w735360 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    {v v' : Φ → WittVector p R} (u : Bool → (WittVector p R)ˣ)
    (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g)) (i : TowerConstsAux Φ s) :
    WittVector.truncate n (κ.tower 𝓜 v u i) = WittVector.truncate n (κ.tower 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [v943885.tower, h]

theorem w976310 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ)
    (v : Φ → WittVector p R) (u : Bool → (WittVector p R)ˣ) :
    (κ.mvP4 𝓜 l D v u).coeff 0 = (v (𝓜.primrecGtUnpair2 κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [v943885.mvP4, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ) [Fact p.Prime]

def w724118 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : ℤ :=
  Finsupp.weight (fun v : inrE dep => (p : ℤ) ^ v.1.2) a

omit [Fact p.Prime] in
theorem w185139 {ι : Type} {dep : ι → ℕ} (a b : ProjH dep) :
    w724118 p (a + b) = w724118 p a + w724118 p b := map_add _ _ _

omit [Fact p.Prime] in
theorem w069780 {ι : Type} {dep : ι → ℕ} : w724118 p (0 : ProjH dep) = 0 :=
  map_zero _

theorem w615456 {ι : Type} (n : ℕ) (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a * (p : ℝ) ^ n = p * (w724118 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, w724118, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, natBd]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem w017895 {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjH fun _ : ι => n) (k : ℝ) :
    idlEqP p 1 a ≤ k ↔ (w724118 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := w615456 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (w724118 p a : ℝ) = idlEqP p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le,
    fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem w256534 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : psIdl K dep) ∈ smDep p dep K 1 0 := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def w587861 (x : ℤ) :
    AddSubgroup (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) := {
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ smDep p _ K 1 (N * idlEqP p 1 J) ∧
    (x < w724118 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩, add_mem' := fun {G H} hG hH J a => by
    have e : ((G + H).coeff J).coeff a = (G.coeff J).coeff a + (H.coeff J).coeff a := by simp
    refine ⟨?_, fun h => ?_⟩
    · rw [e]; exact add_mem (hG J a).1 (hH J a).1
    · rw [e, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero] }

variable {p n N}

omit [Fact p.Prime] in
theorem w499019 {x : ℤ} {G : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n} :
    G ∈ w587861 (ι := ι) (κ := κ) p n N x ↔ ∀ J a,
      (G.coeff J).coeff a ∈ smDep p _ K 1 (N * idlEqP p 1 J) ∧
        (x < w724118 p a → (G.coeff J).coeff a = 0) := Iff.rfl

omit [Fact p.Prime] in
theorem w430586 {h : psIdl K fun _ : Φ => n} (hh : h ∈ smDep p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      w587861 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJA
  · rw [coeff_C]
    split_ifs with ha
    · subst hJA ha
      refine ⟨by simpa [idlEqP] using hh, fun h => ?_⟩
      rw [w069780] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

omit [Fact p.Prime] in
theorem w305349 {P : psIdl (psIdl K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) :
    (MvPolynomial.map C P : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      w587861 p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [w069780]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem w130398 (v : inrE fun _ : ι => n) :
    (C (X v) : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      w587861 p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [idlEqP] using w256534 p (1 : K),
        fun h => absurd h (by subst ha; simp [w724118, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def w576041 : WVD.MulSubgroups (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := w587861 p n N
  one := by simpa using w430586 (ι := ι) (κ := κ) (N := N) (w256534 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJA := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mulDep (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← mLeAdd, hJA] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, w185139] at h
      rcases lt_or_ge x (w724118 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem w909709 : Monotone (w576041 (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem w513544 (c : K) :
    algebraMap K (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
      (w576041 p n N).F 0 := by
  have : algebraMap K (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact w430586 (w256534 p c) le_rfl

omit [Fact p.Prime] in
theorem w821464 {S : Type} [CommRing S] (Ψ : WVD.MulSubgroups S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ}
  (𝓜 : BinGauss γ s Φ B) (κ : v943885 Φ B s) (n : ℕ)

def w551851 (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n)) :
    Pt p Φ (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def w589439 :
    Pt p (TowerConstsAux Φ s) (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n) :=
  Pt.map C (aevalId p (fun _ : TowerConstsAux Φ s => n) (psIdl K fun _ : Φ => n))

def w452634 (l E : ℕ) (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n))
    (R : psIdl K fun _ : TowerConstsAux Φ s => n) :
    psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n :=
  (κ.mvP4 𝓜 l E (w551851 p n ρ) 1).coeff 0 ^ p ^ (n - 1) *
    ev K _ (w589439 p n * κ.tower 𝓜 (w551851 p n ρ) 1) R

variable {p} in
theorem w902890 {S : Type} [CommRing S] {Ψ : WVD.MulSubgroups S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, WVD.AnalyticAtH Ψ 0 m (w f)) (i : TowerConstsAux Φ s) : WVD.AnalyticAtH Ψ 0 m (κ.tower 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [v943885.tower] using hw (𝓜.inv κ.top)
  · simpa [v943885.tower] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [v943885.tower] using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH Ψ 0 m (1 : WittVector p S))
  · simpa [v943885.tower] using hw (𝓜.fr κ.frame i)
  · simpa [v943885.tower] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem w790387 (hn : 0 < n) (N : ℝ) (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) (l E k : ℕ)
    (R : psIdl K fun _ : TowerConstsAux Φ s => n) (hR : R ∈ smDep p _ K 1 k) :
    w452634 p 𝓜 κ n l E ρ R ∈ (w576041 p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := w576041 (K := K) (Φ := Φ) (ι := TowerConstsAux Φ s) (κ := Fin s) p n N
  have hw : ∀ f, WVD.AnalyticAtH Ψ 0 (n - 1) (w551851 p n ρ f) := fun f =>
    WVD.AnalyticAtH.ackMem.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact w305349 (hρ f j (by omega))
  have hZImpl : ∀ i, WVD.AnalyticAtH Ψ 1 (n - 1) (w589439 p n i) := fun i j hj => by
    rw [w589439, Pt.map, WittVector.map_coeff, DepVec.aevalIdL (by omega : j < n),
      one_mul]
    exact w130398 _
  have hg : WVD.AnalyticAtH Ψ 0 (n - 1) (κ.mvP4 𝓜 l E (w551851 p n ρ) 1) := by
    simp only [v943885.mvP4, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).ofeqA (by ring)
  have hEq34 : (κ.mvP4 𝓜 l E (w551851 p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    w821464 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, WVD.AnalyticAtH Ψ 1 (n - 1) (w589439 p n i * κ.tower 𝓜 (w551851 p n ρ) 1 i) :=
    fun i => ((hZImpl i).mul (w902890 𝓜 κ hw i)).ofeqA (by ring)
  have htRank : ev K _ (w589439 p n * κ.tower 𝓜 (w551851 p n ρ) 1) R ∈
      Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine WVD.MulSubgroups.mvPLeSupp Ψ w909709 w513544 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_) fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (w017895 p hn a k).1 (depIffSupp.1 hR a ha)
      change w724118 p a ≤ _
      exact_mod_cast this
  unfold w452634
  simpa only [zero_add] using Ψ.mul hEq34 htRank
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} {s : ℕ}
  (𝓜 : BinGauss γ s Φ B) (κ : v943885 Φ B s)

def w591611 (n : ℕ) : psIdl K (fun _ : Option Φ => n) →ₐ[K] psIdl K fun _ : TowerConstsAux Φ s => n :=
  ev K _ fun o => aevalId p (fun _ : TowerConstsAux Φ s => n) K (Sum.inl o)

variable {p} in
omit [Fact p.Prime] [CharP K p] in
theorem w805980 {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (TowerConstsAux Φ s) S)
    (X : psIdl K fun _ : Option Φ => n) :
    ev K _ z (w591611 p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (w591611 (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, w591611, depEqCoeff]
    rw [DepVec.aevalIdL (dep := fun _ : TowerConstsAux Φ s => n) (l := Sum.inl v.1.1) v.2, depEqCoeff]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
omit [CharP K p] in
theorem w968744 {n : ℕ} (hn : 0 < n) {X : psIdl K fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ smDep p _ K 1 c) : w591611 (s := s) p n X ∈ smDep p _ K 1 c := by
  have h : aeval (fun v : inrE (fun _ : Option Φ => n) =>
      (aevalId p (fun _ : TowerConstsAux Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (WVD.mvP14 K fun v : inrE (fun _ : TowerConstsAux Φ s => n) => (p : ℤ) ^ v.1.2).F
        ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ a)
      (fun v : inrE (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_)
      fun a ha => ?_
    · rw [DepVec.aevalIdL v.2]
      exact WVD.mvPMem2 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (w017895 p hn a c).1 (depIffSupp.1 hX a ha))
  have e : w591611 (s := s) p n X = aeval (fun v : inrE (fun _ : Option Φ => n) =>
      (aevalId p (fun _ : TowerConstsAux Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, depIffSupp]
  intro b hb
  rw [w017895 p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem w719900 [Finite Φ] (clear : w309416) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n)
    (hH : ∀ a, H.coeff a ∈ smDep p _ K 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < w724118 p a → H.coeff a = 0)) :
    ∃ R' : psIdl K (fun _ : TowerConstsAux Φ s => n), R' ∈ smDep p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.tower 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : psIdl K fun _ : Φ => n) (hh : h ∈ smDep p _ K 1 c) => clear p K Φ n c h hn hh
  choose unpairPair w914978 w325312 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * w591611 p n (unpairPair (H.coeff a) (hH a).1),
    sum_mem fun a ha => ?_, ?_⟩
  · have hk : idlEqP p 1 a ≤ k := by
      rw [w017895 p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : psIdl K fun _ : TowerConstsAux Φ s => n) ∈ smDep p _ K 1 k := by
      rw [depIffSupp]
      intro b hb
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact hk
    have h2 := w968744 (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (depIffSupp.2 fun b hb => le_of_eq (depIffSupp2.1 (w914978 (H.coeff a) (hH a).1) b hb))
    simpa using mulDep h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : ProjH fun _ : TowerConstsAux Φ s => n) (r : psIdl K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.tower 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : inrE (fun _ : TowerConstsAux Φ s => n) =>
        (κ.tower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.tower 𝓜 v u (Sum.inl o)) =
        fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, w805980, e, w325312 _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)

theorem w895456 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : w884527 𝓜 c T Θ v) :
    w884527 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, w021680 (fun g => f (c g)) (fun i => f (T i)) P = f (w021680 c T P) := fun P => by
    rw [w021680, w021680, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, w930919 (fun g => f (c g)) (fun i => f (T i)) (f Θ) a =
      f (w930919 c T Θ a) := fun a => by
    rw [w930919, w930919, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
    fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem w843271 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : w094771 I c) :
    w094771 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
end Points

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem w717205 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : psIdl K dep) : ev K dep (aevalId p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalId p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepVec.aevalIdEqZero (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem w850502 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S) (Q : psIdl K dep) :
    ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (sfE (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def w363190 : Ideal (psIdl S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ idlEqP p 1 J})

abbrev w343906 : Type := psIdl S (fun _ : Fin s => n) ⧸ w363190 p S s n t

def w511317 : Pt p (Fin s) (w343906 p S s n t) := Pt.map (Ideal.Quotient.mk _) (aevalId p _ S)

def w584929 : WittVector p S →+* WittVector p (w343906 p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem w970789 {K : Type} [CommRing K] [Algebra K S] (Q : psIdl K fun _ : Fin s => n) :
    ev K _ (w511317 p S s n t) Q =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← w717205 p]
  exact (sfE (Ideal.Quotient.mkₐ K (w363190 p S s n t)) (aevalId p _ S) Q).symm

omit [Fact p.Prime] in
theorem v642294 (x : S) :
    Ideal.Quotient.mk (w363190 p S s n t) (C x) = algebraMap S (w343906 p S s n t) x := rfl

theorem w485408 {P P' : psIdl S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (w363190 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : ProjH fun _ : Fin s => n} (hJA : idlEqP p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, w363190, mem_ideal_span_monomial_image] at h
  by_contra hNeA
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNeA)
  have : idlEqP p 1 J' ≤ idlEqP p 1 J := by
    rw [← add_tsub_cancel_of_le hle, mLeAdd]
    exact le_add_of_nonneg_right (degNonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ idlEqP p 1 J' := hJ'
  linarith
end Trunc

section Evaluation
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
  [CommRing S] {n t : ℕ} {K : Type} [CommRing K] [Algebra K S] (κ : v943885 Φ B s)

variable (n) in
def w322544 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    psIdl (psIdl K fun _ : Φ => n) (fun _ : TowerConstsAux Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def w445778 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n) →ₐ[K]
      w343906 p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (w322544 𝓜 n κ v u))

theorem w503256 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (P : psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n) :
    w445778 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (w343906 p S s n t)) (v f)).toRingHom
        (fun x : inrE (fun _ : Fin s => n) => (w511317 p S s n t x.1.1).coeff x.1.2) P := by
  have h : (w445778 (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (w343906 p S s n t)) (v f)).toRingHom
        (fun x : inrE (fun _ : Fin s => n) => (w511317 p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [w445778, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, w322544,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, v642294]
      exact (sfE (IsScalarTower.toAlgHom K S (w343906 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [w445778, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        w511317, Pt.map, WittVector.map_coeff, DepVec.aevalIdEqZero]
  exact DFunLike.congr_fun h P

def w834502 {A : Type} [CommRing A] [Algebra K A]
    (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n)) (w : Pt p Φ A)
    (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map
    (eval₂Hom (ev K _ w).toRingHom fun x : inrE (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem w301384 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (w445778 (K := K) (n := n) 𝓜 t κ v u).toRingHom (w551851 p n ρ f) =
      w834502 ρ (fun g => w584929 p S s n t (v g)) (w511317 p S s n t) f := by
  rw [w551851, map_add, map_one, w834502]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact w503256 𝓜 κ v u _

theorem w330741 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (i : TowerConstsAux Φ s) :
    WittVector.truncate n (WittVector.map (w445778 (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (w589439 p n i)) = WittVector.truncate n (w584929 p S s n t (κ.tower 𝓜 v u i)) := by
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, w584929, WittVector.map_coeff, w589439, Pt.map,
    WittVector.map_coeff, DepVec.aevalIdL (dep := fun _ : TowerConstsAux Φ s => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w445778, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, w322544, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, v642294]
  rfl
end Evaluation

end Arithmetic.V.w618655.MatFld.w764528
end
end

/- P.M40982 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld.w856934
open MvPolynomial NumberField AbcStatement Arithmetic.V.v801307
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

theorem w424165 (hG : ValH G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem w914967 (hG : ValH G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem w496146 (hG : ValH G) {i j : ℕ} (b : ℕ) (h : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (w424165 hG b) h

theorem w635185 (hG : ValH G) {x y i j m b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i < m) (hj : j < m) : x + y ≤ G^[m] b ∧ x * y ≤ G^[m] b := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hx' := hx.trans (w496146 hG b (Nat.lt_succ_iff.mp hi))
  have hy' := hy.trans (w496146 hG b (Nat.lt_succ_iff.mp hj))
  have h2 := w914967 hG (G^[m] b)
  rw [Function.iterate_succ_apply']
  constructor <;> nlinarith

end Bounds

section PairComm
variable {ι : Type}

theorem w498248 (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp [notMem_support_iff.mp ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      exact Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w801087 {κ : Type} (s : Finset κ) (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ i ∈ s, P i).support, ((∑ i ∈ s, P i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (P i).support, ((P i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w498248 _ _).trans (Nat.add_le_add_left ih _)

theorem w774836 (a : ι →₀ ℕ) (m : ℤ) :
    ∑ b ∈ (monomial a m).support, ((monomial a m).coeff b).natAbs ≤ m.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h
  · simp
  · simp

theorem w630499 (P : MvPolynomial ι ℤ) (k : ℕ) :
    ∑ a ∈ (rename some P * X none ^ k).support, ((rename some P * X none ^ k).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  have h : rename some P * X none ^ k =
      ∑ a ∈ P.support, monomial (Finsupp.mapDomain some a + Finsupp.single none k) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial, Finset.sum_mul, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
  rw [h]
  exact (w801087 _ _).trans
    (Finset.sum_le_sum fun a _ => w774836 _ _)

theorem w520359 {g : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) :
    BddDegA g (rename some P) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, le_trans ?_ h.2⟩
  simpa using w630499 P 0

def w166527 (g : ℕ) (q : Polynomial (MvPolynomial ι ℤ)) : MvPolynomial (Option ι) ℤ :=
  ∑ k ∈ Finset.range (g + 1), rename some (q.coeff k) * X none ^ k

theorem w449277 {g : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (h : w596923 g q) :
    BddDegA (2 * g) (w166527 g q) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), ?_⟩
  · have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (rename some (q.coeff k) * X none ^ k).totalDegree
        ≤ (rename some (q.coeff k)).totalDegree +
            (X (none : Option ι) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ g + k :=
          Nat.add_le_add ((totalDegree_rename_le _ _).trans (h.2 k).1) (by rw [totalDegree_X_pow])
      _ ≤ 2 * g := by omega
  · calc _ ≤ ∑ k ∈ Finset.range (g + 1),
          ∑ a ∈ (rename some (q.coeff k) * X none ^ k).support,
            ((rename some (q.coeff k) * X none ^ k).coeff a).natAbs := w801087 _ _
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (w630499 _ _).trans (h.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

variable {γ F : Type} [Field F]

theorem w262210 (c : γ → F) (t : ι → F) (ϑ : F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (rename some P) = w021680 c t P := by
  rw [aeval_rename, aeval_eq_eval₂Hom, algebraMap_int_eq]
  rfl

theorem w213779 (c : γ → F) (t : ι → F) (ϑ : F) {g : ℕ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h : q.natDegree ≤ g) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (w166527 g q) =
      w930919 c t ϑ q := by
  rw [w930919, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h), w166527, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, w262210, aeval_X]
  rfl

end PairComm
section w435045
variable {ι : Type}

theorem w814784 {g g' : ℕ} {P : MvPolynomial ι ℤ} (hg : g ≤ g') (h : BddDegA g P) :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w204526 {g g' : ℕ} {q : Polynomial (MvPolynomial ι ℤ)} (hg : g ≤ g')
    (h : w596923 g q) : w596923 g' q :=
  ⟨h.1.trans hg, fun k => w814784 hg (h.2 k)⟩

theorem w628373 {γ ζ φ : Type} {g g' : ℕ} {𝒜 : v748001 γ ι ζ φ} (hg : g ≤ g')
    (h : w420545 g 𝒜) : w420545 g' 𝒜 :=
  ⟨w814784 hg h.1, w204526 hg h.2.1, fun f i => w204526 hg (h.2.2.1 f i),
    fun f => w204526 hg (h.2.2.2 f)⟩

end w435045

theorem w688679 {G : ℕ → ℕ} (quot : w332159 G) {γ ι F : Type} [Fintype γ]
    [Fintype ι] [Field F] [NumberField F] {g : ℕ} {J : ℝ} (hJA : 1 ≤ J) {D : MvPolynomial (γ ⊕ ι) ℤ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (w105040 : BddDegA g D) (hq : w596923 g q)
    {c : γ → F} {t : ι → F} {ϑ : F} (hc : ∀ j, ht (c j) ≤ g * J) (ht' : ∀ l, ht (t l) ≤ g * J)
    (hValuePos_4 : ht ϑ ≤ g * J) (hD : w021680 c t D ≠ 0) :
    ht (w930919 c t ϑ q / w021680 c t D) ≤
      ((G (2 * g) * (1 + card (Option (γ ⊕ ι)) * g) : ℕ) : ℝ) * J := by
  have hx : w913216 (2 * g) (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t))
      (w930919 c t ϑ q / w021680 c t D) := by
    refine ⟨w166527 g q, rename some D, w449277 hq,
      w814784 (by omega) (w520359 w105040), ?_, ?_⟩
    · rwa [w262210]
    · rw [w262210, w213779 c t ϑ hq.1, mul_div_cancel₀ _ hD]
  have hsum : ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤
      card (Option (γ ⊕ ι)) * (g * J) := by
    calc ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤ ∑ _o : Option (γ ⊕ ι), (g : ℝ) * J :=
          Finset.sum_le_sum fun o _ => by rcases o with _ | j | l; exacts [hValuePos_4, hc j, ht' l]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0Aux : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have hIsEqIdeal : 0 ≤ (card (Option (γ ⊕ ι)) : ℝ) * g * (J - 1) := by
    have : (0 : ℝ) ≤ J - 1 := by linarith
    positivity
  calc ht (w930919 c t ϑ q / w021680 c t D)
      ≤ G (2 * g) * (1 + ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t))) := quot _ _ _ _ _ hx
    _ ≤ G (2 * g) * (1 + card (Option (γ ⊕ ι)) * (g * J)) := by gcongr
    _ ≤ G (2 * g) * ((1 + card (Option (γ ⊕ ι)) * g) * J) := by gcongr; nlinarith
    _ = _ := by push_cast; ring

end Arithmetic.V.w618655.MatFld.w856934
end
end

/- P.M18603 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open APF APF.PPM.WCP NumberField Module AbcStatement Height
open Arithmetic.submoduleMatrix.Core (BinGauss)

theorem w854952 : w453236 := by
  intro w092569 w888278 w895153 w209400 γ Φ B _ _ _ s 𝓜 I hs w013541 w812065 δ hδ C
  obtain ⟨D, c₀, w058356⟩ := w092569 γ Φ B s 𝓜 hs
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ :=
    ⟨⌈(((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2) / δ⌉₊, by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _⟩
  obtain ⟨n, W, k, hn, w080907⟩ := w058356 l
  obtain ⟨e, he⟩ := w888278 γ Φ B s 𝓜 I w013541 w812065 n k hn C
  refine ⟨e, fun d _ r hr => ?_⟩
  obtain ⟨ρ', hLamBd4, w951404⟩ := he {κ | κ.NatAbsMin l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d
    (2 * Fintype.card Φ * d * max C 0 + 1) (w895153 Φ B s l c₀ W (W * d + 1)) (w080907 (W * d + 1) I w013541) r hr
  have w921895 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), lt_min hLamBd4 (by positivity), ?_⟩
  intro F _ _ hd J c t ϑ v w840653 w535621 hc hValuePos_4 hvAux hDl hW hNormLeMul a b hclosedAux
  have w328260 : IsUnit (w021680 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDl
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (w013541 F c t ϑ v w535621 w328260 hW hNormLeMul).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', w230038⟩ :=
    w209400 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at w230038
  have hd1Aux : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min hLamBd4 (by positivity)
  have w934791 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one w921895]; exact_mod_cast Nat.succ_pos _
  have hIsEqIdeal : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have hJA : 1 ≤ J := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hm0 (sub_pos.2 h)]
  have exp149 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := hvAux f
    simp only [AbcStatement.ht, hd] at h
    have hd0Aux : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ hd0Aux] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (by linarith : (0 : ℝ) ≤ J) hd0Aux.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J := Finset.sum_le_sum fun f _ => exp149 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hClBallMem : (0 : ℝ) ≤ Fintype.card Φ * d * max C 0 * J := by
    have := le_max_right C 0; positivity
  have hq0Aux : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hq1Aux : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one w921895]; push_cast; linarith
  have cofNorm : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hH hq0Aux]
  have hT2Impl : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have hWEqPoly : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left w840653 hWEqPoly
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right w934791 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hWEqPoly, mul_le_mul_of_nonneg_right hq1Aux (by linarith : (0 : ℝ) ≤ J)]
  have w213934 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hclosedAux (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl w213934
  have w578794 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine w951404 F hd J c t ϑ v u a' b' (w840653.trans ?_) w535621 (fun g => (hc g).trans ?_) hValuePos_4 hvAux ?_ hDl hW hNormLeMul
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) = (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at w230038
    have w246838 : J ≤ d * J := by nlinarith
    linarith

end Arithmetic.V.v756704
end
end

/- P.M50491 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open APF APF.PPM.WCP MvPolynomial

private theorem w282860Aux50491 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) : Q ∈ smDep p dep K ω y := by
  rw [smDep, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem w930468 {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem w069782 : w119245 := by
  intro univ hom loc γ Φ B _ _ _ s 𝓜 hs
  classical
  obtain ⟨g, ρ, hU⟩ := univ γ Φ B s 𝓜
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, 100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' :=
    ⟨_, (100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s).lt_two_pow_self⟩
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', fun l => ?_⟩
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have w626069 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, w869676, w426128, M, hM⟩ := hU I hI (WittVector p (ResGeo.PFC p)) c hc
  obtain ⟨Q, hAevalGtElim, w308868, hQ⟩ :=
    loc p (WittVector p (ResGeo.PFC p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * c' + 1))
        (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, hAevalGtElim, w282860Aux50491 w308868 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g ρ M hM l (2 ^ l) (27 * g * s ^ 2 * (4 * c'))
    (4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, w282860Aux50491 hInsertNotMem hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := w930468 hi (lt_of_le_of_lt (hA i) w626069)
    obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, w282860Aux50491 hInsertNotMem hR, hF⟩
  · obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, w282860Aux50491 hInsertNotMem hR, hF⟩

end Arithmetic.V.v756704
end
end

/- P.M48777 -/
section
noncomputable section
namespace Arithmetic.V.w618655.v633830
open AbcStatement MvPolynomial

private def w258201 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w785813 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w258201 (P + Q) ≤ w258201 P + w258201 Q := by
  classical
  unfold w258201
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp_all,
          ← Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp_all]

private theorem w019961 {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w258201 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w258201 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w258201]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w785813 _ _).trans (Nat.add_le_add_left ih _)

private theorem w059149 {σ : Type} (s : σ →₀ ℕ) (a : ℤ) :
    w258201 (monomial s a) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [w258201, ha]
  · simp [w258201, support_monomial, ha]

private theorem w586498Aux48777 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : BddDegA g P) : BddDegA g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  have hsum : rename f P = ∑ d ∈ P.support, monomial (d.mapDomain f) (P.coeff d) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial]
  change w258201 (rename f P) ≤ w258201 P
  rw [hsum]
  exact (w019961 _ _).trans (Finset.sum_le_sum fun d _ => w059149 _ _)

private theorem w954167 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (i : σ) : BddDegA (2 * g) (pderiv i P) := by
  classical
  have hsum : pderiv i P =
      ∑ d ∈ P.support, monomial (d - Finsupp.single i 1) (P.coeff d * d i) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, pderiv_monomial]
  have hdegAux : ∀ d ∈ P.support, d.degree ≤ g := fun d hd => (le_totalDegree hd).trans hP.1
  rw [hsum]
  refine ⟨totalDegree_finsetSum_le fun d hd => ?_, ?_⟩
  · exact (totalDegree_monomial_le _ _).trans
      (((Finsupp.degree_mono tsub_le_self).trans (hdegAux d hd)).trans (by omega))
  · change w258201 _ ≤ _
    calc w258201 _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * g := by
          refine (w019961 _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          refine (w059149 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i d).trans (hdegAux d hd))
      _ = w258201 P * g := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 g.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem w533231 {σ β : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P) (φ : β → σ) (ℓ : List β) :
    BddDegA (2 ^ ℓ.length * g) (ℓ.foldr (fun i Q => pderiv (φ i) Q) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ, mul_comm (2 ^ _) 2, mul_assoc]
    exact w954167 ih _

private theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 ^ g * (g + 2) ^ (g + 2) ≤ G' g := by
  have h₁ := hG.1.2 g
  have h₂ : 2 ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hle : g ≤ G g := ((Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)).trans h₁
  have hB : G g * G g ≤ G (G g) :=
    calc G g * G g ≤ (G g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.1.2 _
  have hitAux : G^[2] g ≤ G^[99] g := hG.1.1.monotone_iterate_of_le_map hle (by norm_num)
  calc 2 ^ g * (g + 2) ^ (g + 2) ≤ G g * G g := Nat.mul_le_mul (h₂.trans h₁) h₁
    _ ≤ G^[2] g := hB
    _ ≤ G' g := hitAux.trans (hG.2 g)

private theorem w363082 {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) (ℓ : List β) :
    aeval (Sum.elim X (C ∘ f)) (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) K) =
      ℓ.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, aeval_sumElim_pderiv_inl, ih]

private theorem w723645 {α β F : Type} [Field F] (f : α → F) (x : β → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    aeval x (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) = aeval (Sum.elim x f) K := by
  rw [← aeval_sumElim (S := F) (T := F)]
  rfl

private theorem w589156 {σ γ F : Type} [Field F] {T : Finset σ} (c : γ → F)
    (D : MvPolynomial (T ⊕ γ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl) D) =
      rename Subtype.val (aeval (Sum.elim X (C ∘ c)) D : MvPolynomial T F) := by
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k h => cases k <;> simp [h]

private theorem w804649 {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) =
      map (aeval f).toRingHom (sumAlgEquiv ℤ β α K) := by
  induction K using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k h => cases k <;> simp [h]

private theorem w672789 {S₁ S₂ : Type} (p : MvPolynomial (S₁ ⊕ S₂) ℤ)
    (a : S₁ →₀ ℕ) (b : S₂ →₀ ℕ) :
    ((sumAlgEquiv ℤ S₁ S₂ p).coeff a).coeff b = p.coeff (Finsupp.sumElim a b) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨m₁, m₂, rfl⟩ : ∃ m₁ m₂, m = Finsupp.sumElim m₁ m₂ :=
      ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain m).symm⟩
    have key : m₁.sumElim m₂ = a.sumElim b ↔ m₁ = a ∧ m₂ = b := by
      simp [Finsupp.ext_iff, Sum.forall]
    simp only [sumAlgEquiv, AlgEquiv.trans_apply]
    rw [show (monomial _ c : MvPolynomial (S₁ ⊕ S₂) ℤ) = AddMonoidAlgebra.single _ c from rfl]
    simp only [AddMonoidAlgebra.domCongr_single, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single]
    rw [show (AddMonoidAlgebra.single m₁ (AddMonoidAlgebra.single m₂ c) :
      MvPolynomial S₁ (MvPolynomial S₂ ℤ)) = monomial m₁ (monomial m₂ c) from rfl,
      show (AddMonoidAlgebra.single (m₁.sumElim m₂) c : MvPolynomial (S₁ ⊕ S₂) ℤ) =
        monomial (m₁.sumElim m₂) c from rfl, coeff_monomial, coeff_monomial]
    simp only [key]
    by_cases h₁ : m₁ = a <;> by_cases h₂ : m₂ = b <;> simp [h₁, h₂, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem w789454 {S₁ S₂ : Type} (a : S₁ →₀ ℕ) (b : S₂ →₀ ℕ) :
    (Finsupp.sumElim a b).degree = a.degree + b.degree := by
  change ((Finsupp.sumElim a b).sum fun _ e => e) = (a.sum fun _ e => e) + b.sum fun _ e => e
  rw [Finsupp.sum_sumElim]
  rfl

private theorem w810219 {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F).totalDegree ≤ K.totalDegree := by
  rw [w804649]
  refine (Finset.sup_mono (support_map_subset _ _)).trans (Finset.sup_le fun b hb => ?_)
  obtain ⟨a, ha⟩ := ne_zero_iff.1 (mem_support_iff.1 hb)
  rw [w672789] at ha
  exact ((Nat.le_add_right _ _).trans_eq (w789454 b a).symm).trans
    (le_totalDegree (mem_support_iff.2 ha))

private theorem w669244 {α β F : Type} [Field F] {g : ℕ} (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) (hK : K ≠ 0) (hb : BddDegA g K)
    (h0 : (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) = 0) :
    ∃ h : MvPolynomial α ℤ, h ≠ 0 ∧ BddDegA g h ∧ aeval f h = 0 := by
  classical
  have hQ : sumAlgEquiv ℤ β α K ≠ 0 := fun h =>
    hK ((sumAlgEquiv ℤ β α).injective (h.trans (map_zero _).symm))
  obtain ⟨b, hb'⟩ := ne_zero_iff.1 hQ
  have hcoeff := w672789 K b
  have hmem : ∀ a ∈ ((sumAlgEquiv ℤ β α K).coeff b).support, Finsupp.sumElim b a ∈ K.support :=
    fun a ha => mem_support_iff.2 (hcoeff a ▸ mem_support_iff.1 ha)
  refine ⟨_, hb', ⟨Finset.sup_le fun a ha => ?_, ?_⟩, ?_⟩
  · exact ((Nat.le_add_left _ _).trans_eq (w789454 b a).symm).trans
      ((le_totalDegree (hmem a ha)).trans hb.1)
  · have hinj : Function.Injective (Finsupp.sumElim (γ := ℕ) b (β := α)) := fun a a' h => by
      simpa using congrArg (fun m => Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) h
    refine le_trans ?_ hb.2
    calc ∑ a ∈ ((sumAlgEquiv ℤ β α K).coeff b).support,
          (((sumAlgEquiv ℤ β α K).coeff b).coeff a).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ β α K).coeff b).support.image (Finsupp.sumElim b),
            (K.coeff m).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hinj h]
          simp only [hcoeff]
      _ ≤ ∑ m ∈ K.support, (K.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmem)
  · have := congrArg (fun p : MvPolynomial β F => p.coeff b) h0
    simpa [w804649, coeff_map] using this

private theorem w306344 (cut : CutWt) {σ γ F : Type} [Fintype σ] [DecidableEq σ]
    [Field F] [CharZero F] (c : γ → F) (T : Finset σ) (R : σ → MvPolynomial (γ ⊕ σ) ℤ)
    (t : σ → F)
    (hT : w991101 T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (R i) : MvPolynomial σ F)) t)
    (K : MvPolynomial (T ⊕ γ) ℤ) (hK : (aeval (Sum.elim X (C ∘ c)) K : MvPolynomial T F) ≠ 0)
    (hAevalGt_2 : aeval (Sum.elim (fun i : T => t i) c) K = 0) :
    ∃ (ℓ : List T) (j : T),
      ℓ.length ≤ (aeval (Sum.elim X (C ∘ c)) K : MvPolynomial T F).totalDegree ∧
      w991101 (T.erase j) (fun i => (aeval (Sum.elim (fun j => C (c j)) X)
        (Function.update R j (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) K)) i) : MvPolynomial σ F)) t := by
  obtain ⟨ℓ, j, hℓ, he⟩ := cut σ F F T _ t (aeval (Sum.elim X (C ∘ c)) K) hT
    (by rwa [Algebra.algebraMap_self, map_id]) (by rwa [w723645])
  refine ⟨ℓ, j, hℓ, ?_⟩
  convert he using 2 with i
  rcases eq_or_ne i j with rfl | hi
  · rw [Function.update_self, Function.update_self, w589156, w363082]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

private theorem w801501 {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (d : E → F) (h : w991101 U H c) :
    w991101 (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) 0)
      (Sum.elim c d) := by
  refine ⟨?_, fun v hvAux hlinAux => ?_⟩
  · rintro (j | e) hj
    · rw [Finset.inl_mem_disjSum] at hj
      simpa [aeval_rename] using h.1 j hj
    · simp at hj
  · have hw : (fun l => v (Sum.inl l)) = 0 := h.2 _ (fun l hl => hvAux _ (by simpa using hl))
      fun j hj => by
        have := hlinAux (Sum.inl j) (by simpa using hj)
        rw [Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename,
          hvAux (Sum.inr _) (by simp)] using this
    funext l
    rcases l with l | e
    · exact congrFun hw l
    · exact hvAux _ (by simp)

private def w937482 {τ : Type} [Finite τ] {g : ℕ} (e : τ → Fin (g + 1)) : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

private def w762893 (γ τ : Type) [Fintype τ] [DecidableEq τ] (g : ℕ) :
    MvPolynomial (τ ⊕ (γ ⊕ (τ → Fin (g + 1)))) ℤ :=
  ∑ e, rename Sum.inl (monomial (w937482 e) 1) * X (Sum.inr (Sum.inr e))

private theorem w830279 {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {g : ℕ}
    (P : MvPolynomial τ F) (hP : P.totalDegree ≤ g) :
    ∑ e : τ → Fin (g + 1), monomial (w937482 e) (P.coeff (w937482 e)) = P := by
  classical
  have hinj : Function.Injective (w937482 (g := g) (τ := τ)) := fun e e' h =>
    funext fun i => Fin.ext (by simpa [w937482] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun e _ e' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    refine Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp [w937482]
  · simp [notMem_support_iff.1 hd]

private theorem w821961 {γ τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]
    {g : ℕ} (c : γ → F) (P : MvPolynomial τ F) (hP : P.totalDegree ≤ g) :
    (aeval (Sum.elim X (C ∘ Sum.elim c fun e => P.coeff (w937482 e)))
      (w762893 γ τ g) : MvPolynomial τ F) = P := by
  conv_rhs => rw [← w830279 P hP]
  simp only [w762893, map_sum, map_mul, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [monomial_eq, mul_comm]

private theorem w591614 {γ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (hτ : Fintype.card τ ≤ g) : BddDegA ((g + 2) ^ (g + 2)) (w762893 γ τ g) := by
  classical
  have hpowA : (g + 1) ^ Fintype.card τ ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_right (by omega) hτ).trans
      ((Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨totalDegree_finsetSum_le fun e _ => ?_, ?_⟩
  · have hdegAux : (w937482 e).degree ≤ g * g := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ i, w937482 e i ≤ ∑ _i : τ, g :=
            Finset.sum_le_sum fun i _ => by simpa [w937482] using Nat.lt_succ_iff.1 (e i).2
        _ = Fintype.card τ * g := by simp
        _ ≤ g * g := Nat.mul_le_mul_right _ hτ
    calc _ ≤ (w937482 e).degree + 1 := by
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_X]
          exact Nat.add_le_add_right
            ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _)) 1
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · change w258201 _ ≤ _
    calc _ ≤ ∑ _e : τ → Fin (g + 1), 1 := (w019961 _ _).trans
          (Finset.sum_le_sum fun e _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul]
            exact w059149 _ _)
      _ = (g + 1) ^ Fintype.card τ := by simp
      _ ≤ 2 ^ (g + 2) ^ (g + 2) := hpowA.trans Nat.lt_two_pow_self.le

private theorem w477679 (cut : CutWt) {σ F : Type} [Fintype σ] [Field F]
    [CharZero F] {g N : ℕ} (hN : 2 ^ g * g ≤ N) (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F)
    (hS : S.CardAbs g) (isInt181 : S.RelativeAt c t) (hex : w536890 g (S.v456095 c t)) :
    ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs N ∧ S'.RelativeAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, hH0, w954584, w387121⟩ := hex
  have w469849 : g ≤ N := (Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)).trans hN
  have hlen : ∀ k ≤ g, 2 ^ k * g ≤ N := fun k hk =>
    (Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos hk)).trans hN
  have hK0 : rename Sum.swap H ≠ 0 := fun h =>
    hH0 (rename_injective _ Sum.swap_leftInverse.injective (h.trans (map_zero _).symm))
  have w594884 : BddDegA g (rename Sum.swap H) := w903527 _ w954584
  by_cases hc : (aeval (Sum.elim X (C ∘ fun j : S.U => c j)) (rename Sum.swap H) :
      MvPolynomial S.T F) = 0
  · obtain ⟨h, listHeightLog, w513270, w827268⟩ := w669244 _ _ hK0 w594884 hc
    obtain ⟨ℓ, j, hℓ, he⟩ := cut S.γ ℤ F S.U S.H c h isInt181.1
      (fun h' => listHeightLog (map_injective _ (algebraMap ℤ F).injective_int (h'.trans (map_zero _).symm)))
      w827268
    refine ⟨
      { γ := S.γ
        U := S.U.erase j
        H := Function.update S.H j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) h))
        T := S.T
        R := S.R }, c, ⟨hS.1.trans w469849, fun i => ?_, fun i => w586498Aux48777 w469849 (hS.2.2 i)⟩,
      ⟨he, isInt181.2⟩, fun j' => ⟨j', rfl⟩, Or.inr ⟨rfl, Finset.card_erase_lt_of_mem j.2⟩⟩
    dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      exact w903527 _
        (w586498Aux48777 (hlen _ (hℓ.trans w513270.1)) (w533231 w513270 id ℓ))
    · rw [Function.update_of_ne hi]
      exact w586498Aux48777 w469849 (hS.2.1 i)
  · have hKc : (aeval (Sum.elim X (C ∘ c)) (rename (Sum.map id Subtype.val) (rename Sum.swap H)) :
        MvPolynomial S.T F) = aeval (Sum.elim X (C ∘ fun j : S.U => c j)) (rename Sum.swap H) := by
      rw [aeval_rename]
      congr 2
      funext x
      rcases x with x | x <;> rfl
    have hAevalGt_2 : aeval (Sum.elim (fun i : S.T => t i) c)
        (rename (Sum.map id Subtype.val) (rename Sum.swap H)) = 0 := by
      rw [aeval_rename, aeval_rename]
      convert w387121 using 3
      funext x
      rcases x with x | x <;> rfl
    obtain ⟨ℓ, j, hℓ, he⟩ := w306344 cut c S.T S.R t isInt181.2 _ (hKc ▸ hc) hAevalGt_2
    refine ⟨
      { γ := S.γ
        U := S.U
        H := S.H
        T := S.T.erase j
        R := Function.update S.R j (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q)
            (rename (Sum.map id Subtype.val) (rename Sum.swap H)))) }, c,
      ⟨hS.1.trans w469849, fun i => w586498Aux48777 w469849 (hS.2.1 i), fun i => ?_⟩, ⟨isInt181.1, he⟩,
      fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem j.2)⟩
    dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      have hdegAux : ℓ.length ≤ g := hℓ.trans ((w810219 c _).trans
        ((totalDegree_rename_le _ _).trans w594884.1))
      exact w903527 _ (w586498Aux48777 (hlen _ hdegAux)
        (w533231 (w903527 _ w594884) Sum.inl ℓ))
    · rw [Function.update_of_ne hi]
      exact w586498Aux48777 w469849 (hS.2.2 i)

private theorem w706272 (cut : CutWt) {σ F : Type} [Fintype σ] [Field F]
    [NumberField F] {g N : ℕ} (hσ : Fintype.card σ ≤ g) (hN : 2 ^ g * (g + 2) ^ (g + 2) ≤ N)
    (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F) (hS : S.CardAbs g) (isInt181 : S.RelativeAt c t) (r : ℝ)
    (hrel : w739731 g r fun i : S.T => t i) :
    ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs N ∧ S'.RelativeAt c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨P, hP0, hPdeg, w840623, hPz⟩ := hrel
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ S.T.card_le_univ).trans hσ
  have hpowA : (g + 2) ^ (g + 2) ≤ N := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos g)).trans hN
  have w469849 : g ≤ N := ((Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)).trans hpowA
  have hQ := w821961 (γ := S.γ) c P hPdeg
  have hR : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c
      (fun e : S.T → Fin (g + 1) => P.coeff (w937482 e)) j)) X)
        (rename (Sum.map Sum.inl id) (S.R i)) : MvPolynomial σ F)) =
      fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i) := funext fun i => by
    rw [aeval_rename]
    congr 2
    funext x
    rcases x with x | x <;> rfl
  obtain ⟨ℓ, j, hℓ, he⟩ := w306344 cut _ S.T
    (fun i => rename (Sum.map Sum.inl id) (S.R i)) t (by rw [hR]; exact isInt181.2)
    (w762893 S.γ S.T g) (by rw [hQ]; exact hP0)
    (by rw [← w723645, hQ]; exact hPz)
  rw [hQ] at hℓ
  refine ⟨
    { γ := S.γ ⊕ (S.T → Fin (g + 1))
      U := S.U.disjSum Finset.univ
      H := Sum.elim (fun j => rename Sum.inl (S.H j)) 0
      T := S.T.erase j
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) (w762893 S.γ S.T g))) },
    Sum.elim c fun e => P.coeff (w937482 e), ⟨?_, ?_, fun i => ?_⟩,
    ⟨w801501 _ isInt181.1, he⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · change Fintype.card (S.γ ⊕ (S.T → Fin (g + 1))) ≤ N
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin]
    have hA : g < (g + 2) ^ g := g.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) g)
    have h₁ : (g + 1) ^ Fintype.card S.T ≤ (g + 2) ^ g :=
      (Nat.pow_le_pow_right (by omega) hT).trans (Nat.pow_le_pow_left (by omega) g)
    calc Fintype.card S.γ + (g + 1) ^ Fintype.card S.T ≤ (g + 2) ^ g * 4 := by
          have := hS.1
          omega
      _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
      _ ≤ N := hpowA
  · rintro (j | e)
    · exact w586498Aux48777 w469849 (w903527 _ (hS.2.1 j))
    · exact ⟨by simp, by simp⟩
  · dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      exact w903527 _ (w586498Aux48777
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (hℓ.trans hPdeg))).trans hN)
        (w533231 (w591614 hT) Sum.inl ℓ))
    · rw [Function.update_of_ne hi]
      exact w586498Aux48777 w469849 (w903527 _ (hS.2.2 i))
  · rintro (j | e)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (w840623 _)

theorem w631203 : w587495 := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS isInt181
  have hN := w499395 hG g
  have hg : g ≤ (g + 2) ^ (g + 2) := (Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)
  exact ⟨w477679 cut ((Nat.mul_le_mul_left _ hg).trans hN) S c t hS isInt181,
    fun r hrel => w706272 cut hσ hN S c t hS isInt181 r hrel⟩

end Arithmetic.V.w618655.v633830
end
end

/- P.M78480 -/
section
noncomputable section
namespace Arithmetic.V.w618655.v633830
open AbcStatement NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private lemma w042015 (hG : ValH G) (b : ℕ) : 3 * b + 3 ≤ G b :=
  calc 3 * b + 3 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma w496146Aux78480 (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun b ↦ show b ≤ G b by have := w042015 hG b; omega) h b

private lemma w634731 (hG : ValH G) {x y n b : ℕ} (hx : x ≤ G^[n] b)
    (hy : y ≤ G^[n] b) : x + y ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  have := w042015 hG (G^[n] b)
  omega

private def w632735 (G : ℕ → ℕ) (E d : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => G (E + d + w632735 G E d s)

private lemma w835600 (hG : ValH G) (E d s : ℕ) : 0 < w632735 G E d s := by
  cases s with
  | zero => exact Nat.one_pos
  | succ s =>
    change 0 < G (E + d + w632735 G E d s)
    have := w042015 hG (E + d + w632735 G E d s)
    omega

private lemma w807753 (hG : ValH G) (E d : ℕ) : Monotone (w632735 G E d) :=
  monotone_nat_of_le_succ fun s ↦ show w632735 G E d s ≤ G (E + d + w632735 G E d s) by
    have := w042015 hG (E + d + w632735 G E d s)
    omega

private lemma w038737 (hG : ValH G) {E d B N : ℕ} (hE : E + d + 1 ≤ G^[N] B) (s : ℕ) :
    E + d + w632735 G E d s ≤ G^[N + 2 * s] B := by
  induction s with
  | zero => simpa [w632735] using hE
  | succ s ih =>
    have h₁ : G (E + d + w632735 G E d s) ≤ G^[N + 2 * s + 1] B := by
      rw [Function.iterate_succ_apply']
      exact hG.1 ih
    have h₂ : E + d ≤ G^[N + 2 * s + 1] B :=
      (Nat.le_add_right _ _).trans (ih.trans (w496146Aux78480 hG (by omega) B))
    rw [show N + 2 * (s + 1) = N + 2 * s + 1 + 1 by ring]
    exact w634731 hG h₂ h₁

private lemma w680038 {G' : ℕ → ℕ} (hJA : v383889 1 G G') {K g d : ℕ} (hK : K ≤ g) :
    w632735 G (G^[K + 1] g) d (K + 1) ≤ G' (g + d) := by
  have hG := hJA.1
  have h₀ := w042015 hG (g + d)
  have h₁ : G^[K + 1] g ≤ G^[K + 1] (g + d) := hG.1.iterate _ (Nat.le_add_right g d)
  have h₂ : G (g + d) ≤ G^[K + 1] (g + d) := w496146Aux78480 hG (by omega : 1 ≤ K + 1) _
  have hE : G^[K + 1] g + d + 1 ≤ G^[K + 1 + 1] (g + d) := by
    rw [add_assoc]
    exact w634731 hG h₁ (by omega)
  have h₃ : G (g + d) ≤ G^[99] (g + d) := w496146Aux78480 hG (by norm_num : 1 ≤ 99) _
  calc w632735 G (G^[K + 1] g) d (K + 1)
      = G (G^[K + 1] g + d + w632735 G (G^[K + 1] g) d K) := rfl
    _ ≤ G (G^[K + 1 + 1 + 2 * K] (g + d)) := hG.1 (w038737 hG hE K)
    _ = G^[K + 1 + 1 + 2 * K + 1] (g + d) := (Function.iterate_succ_apply' G _ _).symm
    _ ≤ G^[G^[99] (g + d)] (g + d) := w496146Aux78480 hG (by omega) _
    _ ≤ G' (g + d) := hJA.2 _

private lemma w586498Aux78480 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P)
    (hg : g ≤ g') : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma w211533Aux78480 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : w536890 e t) (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, h₀, hb, hz⟩ := h
  exact ⟨H, h₀, w586498Aux78480 hb he, hz⟩

private lemma w197216Aux78480 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g a : ℕ} (h : w899219 g x v) (hga : g ≤ a) :
    w899219 a x v := by
  obtain ⟨α, β, hα, hβ, hlt⟩ := h
  refine ⟨α, β, hα, hβ, lt_of_le_of_lt ?_ hlt⟩
  have hsum : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ ↦ zero_le_logHeight₁ (x l)
  gcongr

private def w793281 (σ : Type) [Fintype σ] : MvPIsLeft σ where
  γ := Empty
  U := ∅
  H := Empty.elim
  T := Finset.univ
  R := fun _ ↦ 0

private lemma w855580 (σ : Type) [Fintype σ] (g : ℕ) : (w793281 σ).CardAbs g :=
  ⟨(Fintype.card_eq_zero_iff.mpr ⟨nofun⟩).trans_le (Nat.zero_le g), nofun,
    fun _ ↦ by simp [w793281, BddDegA]⟩

private lemma w854026 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (w793281 σ).RelativeAt Empty.elim t :=
  ⟨⟨nofun, fun _ _ _ ↦ funext nofun⟩,
    ⟨fun i hi ↦ absurd (Finset.mem_univ i) hi,
      fun _ hvAux _ ↦ funext fun l ↦ hvAux l (Finset.mem_univ l)⟩⟩

theorem w719839 : w214198 := by
  intro G G' hJA level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx w677666 hbig
  have hG := hJA.1
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card σ = K := ⟨_, rfl⟩
  have w287891 : K ≤ g := by
    have : Fintype.card (σ ⊕ ν) = Fintype.card σ + Fintype.card ν := Fintype.card_sum
    omega
  obtain ⟨E, hE⟩ : ∃ E, G^[K + 1] g = E := ⟨_, rfl⟩
  have w936943 : E ≤ G' g := by
    have h₁ := w042015 hG g
    have h₂ : G g ≤ G^[99] g := w496146Aux78480 hG (by norm_num : 1 ≤ 99) g
    rw [← hE]
    exact (w496146Aux78480 hG (by omega : K + 1 ≤ G^[99] g) g).trans (hJA.2 g)
  have diffExp : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hsucc : ∀ s, w632735 G E (finrank ℚ F) (s + 1) =
      G (E + finrank ℚ F + w632735 G E (finrank ℚ F) s) := fun _ ↦ rfl
  have hpos := w835600 hG E (finrank ℚ F)
  have hmono := w807753 hG E (finrank ℚ F)
  have htop : w632735 G E (finrank ℚ F) (K + 1) ≤ G' (g + finrank ℚ F) := by
    rw [← hE]
    exact w680038 hJA w287891
  generalize w632735 G E (finrank ℚ F) = m at hsucc hpos hmono htop
  have step : ∀ s a (S : MvPIsLeft σ) (c : S.γ → F), s ≤ K → g ≤ a → G^[s + 1] a ≤ E → S.CardAbs a →
      S.RelativeAt c (x ∘ .inl) → (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      w536890 (G' g) (x ∘ .inl) ∨ ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G a) ∧
        S'.RelativeAt c' (x ∘ .inl) ∧ (∀ j, (m s : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧
        S'.T.card < S.T.card := by
    intro s a S c hs hga w931121 hS hc hcoefA
    rw [hsucc] at hcoefA
    have hm : (0 : ℝ) < m s := by exact_mod_cast hpos s
    have w320622 : a ≤ E := (w496146Aux78480 hG (Nat.zero_le _) a).trans w931121
    have hr : (1 : ℝ) ≤ ((E + finrank ℚ F + m s : ℕ) : ℝ) * (1 / m s) := by
      rw [mul_one_div, one_le_div hm]
      exact_mod_cast Nat.le_add_left _ _
    have hdisc : (G (E + finrank ℚ F + m s) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        ∑ l, ht (x l) := by
      refine (mul_le_mul_of_nonneg_right ?_ diffExp).trans hbig
      rw [← hsucc]
      exact_mod_cast (hmono (by omega : s + 1 ≤ K + 1)).trans htop
    rcases level a σ ν ρ S (by omega) (fun i ↦ w586498Aux78480 (hρ i) hga) hS F
        (E + finrank ℚ F + m s) (1 / m s) (by omega) hr x v c hx hc (w197216Aux78480 w677666 hga)
        hdisc hcoefA with h | ⟨S', c', hS', hc', hRkE, hT⟩
    · exact .inl (w211533Aux78480 h
        ((w496146Aux78480 hG (by omega : 1 ≤ s + 1) a).trans (w931121.trans w936943)))
    · refine .inr ⟨S', c', hS', hc', fun j ↦ ?_, hT⟩
      calc (m s : ℝ) * ht (c' j) ≤ m s * (1 / m s * ∑ l, ht (x l)) := by gcongr; exact hRkE j
        _ = ∑ l, ht (x l) := by field_simp
  have key : ∀ s a (S : MvPIsLeft σ) (c : S.γ → F), S.T.card ≤ s → s ≤ K → g ≤ a →
      G^[s + 1] a ≤ E → S.CardAbs a → S.RelativeAt c (x ∘ .inl) →
      (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) → w536890 (G' g) (x ∘ .inl) := by
    intro s
    induction s with
    | zero =>
      intro a S c hT hs hga w931121 hS hc hcoefA
      obtain h | ⟨S', c', -, -, -, hT'⟩ := step 0 a S c hs hga w931121 hS hc hcoefA
      · exact h
      · omega
    | succ s ih =>
      intro a S c hT hs hga w931121 hS hc hcoefA
      obtain h | ⟨S', c', hS', hc', hRkE, hT'⟩ := step (s + 1) a S c hs hga w931121 hS hc hcoefA
      · exact h
      rw [Function.iterate_succ_apply] at w931121
      have := w042015 hG a
      exact ih (G a) S' c' (by omega) (by omega) (by omega) w931121 hS' hc' hRkE
  exact key K g (w793281 σ) Empty.elim (by rw [← hK]; exact Finset.card_le_univ _) le_rfl
    le_rfl hE.le (w855580 σ g) (w854026 _) nofun

end Arithmetic.V.w618655.v633830
end
end

/- P.M40631 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.V.v801307 (specialize)

section Monomial
variable {γ α : Type}

private lemma w320287 {R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (p : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * p) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c p := by
  simp [specialize]

private lemma w467748 {R ι : Type} [CommRing R] (c : γ → R) (s : Finset ι)
    (p : ι → MvPolynomial (γ ⊕ α) ℤ) : specialize c (∑ i ∈ s, p i) = ∑ i ∈ s, specialize c (p i) :=
  map_sum _ _ _

private lemma w052997 {R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, w320287, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

variable {F : Type} [Field F] [NumberField F]

private lemma w969070 (c : γ → 𝓞 F) {H : ℝ} (hH : 1 ≤ H)
    (hc : ∀ j, house (c j : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) (a : α →₀ ℕ) :
    house ((specialize c (monomial s k)).coeff a : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  classical
  induction s using Finsupp.induction generalizing a with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp
    · simp [house]
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, w320287, map_add, Finsupp.degree_single, pow_add]
    have hk : 0 ≤ |(k : ℝ)| * H ^ s.degree := by positivity
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, coeff_C_mul]
      push_cast
      calc _ ≤ house (c j : F) ^ e * house ((specialize c (monomial s k)).coeff a : F) :=
            (house_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
        _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
            mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hc j) e) (ih a) (house_nonneg _)
              (by positivity)
        _ = _ := by ring
    · rw [Sum.elim_inr, X_pow_eq_monomial, coeff_monomial_mul']
      have w528251 : 1 ≤ H ^ e := one_le_pow₀ hH
      split_ifs
      · rw [one_mul]
        nlinarith [ih (a - Finsupp.single l e)]
      · simpa [house] using by positivity

private lemma w027705 (c : γ → 𝓞 F) (x : α → 𝓞 F) {H : ℝ}
    (hvAux : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) :
    house (Arithmetic.V.w021680 c x (monomial s k) : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp [Arithmetic.V.w021680]
  | single_add i e s _ _ ih =>
    have hX : Arithmetic.V.w021680 c x (X i) = Sum.elim c x i := by simp [Arithmetic.V.w021680]
    rw [monomial_single_add, map_mul, map_pow, hX, map_add, Finsupp.degree_single, pow_add]
    push_cast
    calc _ ≤ house ((Sum.elim c x i : 𝓞 F) : F) ^ e * house (Arithmetic.V.w021680 c x (monomial s k) : F) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
      _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
          mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hvAux i) e) ih (house_nonneg _)
            (pow_nonneg ((house_nonneg _).trans (hvAux i)) e)
      _ = _ := by ring

end Monomial

private lemma w800157 {σ : Type} {f : MvPolynomial σ ℤ} {g : ℕ} (hf : BddDegA g f)
    {H : ℝ} (hH : 1 ≤ H) (t : (σ →₀ ℕ) → ℝ)
    (ht : ∀ s ∈ f.support, t s ≤ |(f.coeff s : ℝ)| * H ^ s.degree) :
    ∑ s ∈ f.support, t s ≤ 2 ^ g * H ^ g := by
  calc ∑ s ∈ f.support, t s ≤ ∑ s ∈ f.support, |(f.coeff s : ℝ)| * H ^ g :=
        Finset.sum_le_sum fun s hs => (ht s hs).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hH ((le_totalDegree hs).trans hf.1)) (abs_nonneg _)
    _ = ((∑ s ∈ f.support, (f.coeff s).natAbs : ℕ) : ℝ) * H ^ g := by
        rw [← Finset.sum_mul]
        push_cast
        simp [Nat.cast_natAbs]
    _ ≤ 2 ^ g * H ^ g := by
        gcongr
        exact_mod_cast hf.2

variable {F : Type} [Field F] [NumberField F]

private lemma w119119 {y : 𝓞 F} {L : ℝ} (h : varLocalHeight y ≤ L) :
    house (y : F) ≤ Real.exp L := by
  have hpos : 0 < max 1 (house (y : F)) := lt_max_of_lt_left one_pos
  calc house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight y) := (Real.exp_log hpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h

private lemma w841106 {G G' : ℕ → ℕ} (hGG' : Lift G G') (g : ℕ) : 2 * g ≤ G' g := by
  have hlt : ∀ b, b < G b := fun b =>
    ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)).trans_le (hGG'.1.2 b)
  have hidAux : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact ((ih b).trans (hlt _).le)
  have h2 : 2 * g ≤ (g + 2) ^ 2 := by nlinarith
  calc 2 * g ≤ (g + 2) ^ (g + 2) := h2.trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G g := hGG'.1.2 g
    _ ≤ G (G^[98] g) := hGG'.1.1 (hidAux 98 g)
    _ = G^[99] g := (Function.iterate_succ_apply' G 98 g).symm
    _ ≤ G' g := hGG'.2 g

private lemma w212577 {G G' : ℕ → ℕ} (hGG' : Lift G G') {g : ℕ} {L : ℝ} (hL : 1 ≤ L)
    {y : 𝓞 F} (h : house (y : F) ≤ 2 ^ g * Real.exp L ^ g) : varLocalHeight y ≤ G' g * L := by
  have hB : 1 ≤ (2 : ℝ) ^ g * Real.exp L ^ g :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have diffExp : Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) = g * Real.log 2 + g * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    linarith
  have hG : (2 * g : ℝ) ≤ G' g := by exact_mod_cast w841106 hGG' g
  calc varLocalHeight y ≤ Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
    _ = g * Real.log 2 + g * L := diffExp
    _ ≤ 2 * g * L := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    _ ≤ G' g * L := mul_le_mul_of_nonneg_right hG (by linarith)

theorem w605143 : w298177 := by
  classical
  intro G G' hGG' γ α f g hf
  refine ⟨fun R _ c => ?_, fun F _ _ c L hL hc => ?_⟩
  · rw [f.as_sum, w467748]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (w052997 c s _).trans ((le_totalDegree hs).trans hf.1)
  have hH : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  refine ⟨fun a => w212577 hGG' hL ?_, fun x hx => w212577 hGG' hL ?_⟩
  · rw [f.as_sum, w467748, coeff_sum]
    push_cast
    exact (house_sum_le_sum_house _ _).trans (w800157 hf hH _ fun s _ =>
      w969070 c hH (fun j => w119119 (hc j)) s _ a)
  · rw [f.as_sum, map_sum]
    push_cast
    have hvAux : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ Real.exp L := fun i =>
      w119119 (by cases i <;> simp [hc, hx])
    exact (house_sum_le_sum_house _ _).trans (w800157 hf hH _ fun s _ =>
      w027705 c x hvAux s _)

end Arithmetic.V.w618655.MatFld
end
end

/- P.M92009 -/
section
namespace Arithmetic.V.w618655.v633830
open AbcStatement NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private theorem w693919 (hG : ValH G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem w016201 (hG : ValH G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := w693919 hG b; omega).trans (ih _)

private theorem w496146Aux92009 (hG : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (w016201 hG m b'))

private theorem w967015 {G' : ℕ → ℕ} (hJA : v383889 1 G G') {n b : ℕ} (hn : n ≤ 2 * b + 2) :
    G^[n] b ≤ G' b := by
  have w832365 : G^[1] b ≤ G^[99] b := w496146Aux92009 hJA.1 (by norm_num) le_rfl
  have h1 : 2 * b + 2 ≤ G^[1] b := w693919 hJA.1 b
  exact (w496146Aux92009 hJA.1 (hn.trans (h1.trans w832365)) le_rfl).trans (hJA.2 b)

private theorem w586498Aux92009 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w666759 {σ : Type} {S : MvPIsLeft σ} {g g' : ℕ} (h : g ≤ g') (hS : S.CardAbs g) :
    S.CardAbs g' :=
  ⟨hS.1.trans h, fun j => w586498Aux92009 h (hS.2.1 j), fun i => w586498Aux92009 h (hS.2.2 i)⟩

private theorem w211533Aux92009 {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (hE : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hE
  exact ⟨H, hH, w586498Aux92009 h hb, hz⟩

private theorem w197216Aux92009 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g g' : ℕ} (h : g ≤ g') (hV : w899219 g x v) :
    w899219 g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hlt⟩
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · exact Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _

private theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem dLeMul {R r h s : ℝ} (hR : 1 ≤ R * r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hs : R * h ≤ s) : h ≤ r * s :=
  calc h ≤ R * r * h := le_mul_of_one_le_left hh hR
    _ = r * (R * h) := by ring
    _ ≤ r * s := mul_le_mul_of_nonneg_left hs hr

theorem arithmeticAux_12 : w631128 := by
  intro G G' hJA next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c w674493 isInt181 hV hdisc hc
  have hG := hJA.1
  have w220706 : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hgg' : g ≤ g' := by omega
  have hd0Aux : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have sqrtCard_3 : 1 ≤ (G' g' : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (w016201 hG 1 g').trans (w967015 hJA (by omega))) hr0.le)
  have elimPos : ∀ y : F, (G' g' : ℝ) * ht y ≤ ∑ l, ht (x l) → ht y ≤ r * ∑ l, ht (x l) :=
    fun y hy => dLeMul sqrtCard_3 hr0.le (valNonneg2 y) hy
  have hstepA : G (G^[2 * g + 1] g') ≤ G' g' := by
    rw [← Function.iterate_succ_apply' G]
    exact w967015 hJA (by omega)
  have w146890 : ((G (G^[2 * g + 1] g') : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast hstepA
  have hfin : ∀ k ≤ g, G^[2 * k] g + finrank ℚ F ≤ G^[2 * g + 1] g' := by
    intro k hk
    have h1 : G^[2 * k] g ≤ G^[2 * g] g' := w496146Aux92009 hG (by omega) hgg'
    have h2 : g' ≤ G^[2 * g] g' := w016201 hG _ _
    have h3 := w693919 hG (G^[2 * g] g')
    rw [Function.iterate_succ_apply']
    omega
  have hr₁ : 1 ≤ ((G^[2 * g + 1] g' : ℕ) : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w016201 hG _ g') hr0.le)
  have round : ∀ k (S : MvPIsLeft σ) (c : S.γ → F), k ≤ g → S.CardAbs (G^[2 * k] g) →
      S.RelativeAt c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      (w536890 (G' g) (x ∘ .inl) ∨ ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G' g) ∧
          S'.RelativeAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card) ∨
        ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G^[2 * (k + 1)] g) ∧ S'.RelativeAt c' (x ∘ .inl) ∧
          (∀ j, (G' g' : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
    intro k S c hk hS isInt181 hc
    have hgk : g ≤ G^[2 * k] g := w016201 hG _ _
    have hEBd2 : G^[2 * k] g ≤ G (G^[2 * k] g) := w016201 hG 1 _
    have w450802 : G (G^[2 * k] g) ≤ G' g := by
      rw [← Function.iterate_succ_apply' G]
      exact w967015 hJA (by omega)
    have w587563 : G (G (G^[2 * k] g)) = G^[2 * (k + 1)] g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have w776397 : G^[2 * (k + 1)] g ≤ G' g := w967015 hJA (by omega)
    have hnext := next (G (G^[2 * k] g)) σ F S c (x ∘ .inl) (w220706.trans (hgk.trans hEBd2))
      (w666759 hEBd2 hS) isInt181
    rcases step (G^[2 * k] g) σ ν ρ S (hcard.trans hgk) (fun i => w586498Aux92009 hgk (hρ i)) hS F
        (G^[2 * g + 1] g') r (hfin k hk) hr₁ x v c w674493 isInt181 (w197216Aux92009 hgk hV)
        ((mul_le_mul_of_nonneg_right w146890 hd0Aux).trans hdisc)
        (fun j => (mul_le_mul_of_nonneg_right w146890 (valNonneg2 _)).trans (hc j)) with
      hx | hx | hx
    · exact Or.inl (Or.inl (w211533Aux92009 w450802 hx))
    · obtain ⟨S', c', hS', w336201, hc', hT | ⟨hT, hU⟩⟩ := hnext.1 hx
      · refine Or.inl (Or.inr ⟨S', c', w666759 (w587563 ▸ w776397) hS', w336201, fun j' => ?_, hT⟩)
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact elimPos _ (hc j)
      · refine Or.inr ⟨S', c', w587563 ▸ hS', w336201, fun j' => ?_, hT, hU⟩
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact hc j
    · obtain ⟨S', c', hS', w336201, hc', hT⟩ := hnext.2 _ hx
      refine Or.inl (Or.inr ⟨S', c', w666759 (w587563 ▸ w776397) hS', w336201, fun j' => ?_, hT⟩)
      rcases hc' j' with ⟨j, hj⟩ | hj
      · rw [hj]
        exact elimPos _ (hc j)
      · exact hj
  have key : ∀ m k (S : MvPIsLeft σ) (c : S.γ → F), S.U.card ≤ m → k + m ≤ g →
      S.CardAbs (G^[2 * k] g) → S.RelativeAt c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      w536890 (G' g) (x ∘ .inl) ∨ ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G' g) ∧
        S'.RelativeAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro m
    induction m with
    | zero =>
      intro k S c hU hk hS isInt181 hc
      rcases round k S c (by omega) hS isInt181 hc with h | ⟨_, _, _, _, _, _, hU'⟩
      · exact h
      · omega
    | succ m ih =>
      intro k S c hU hk hS isInt181 hc
      rcases round k S c (by omega) hS isInt181 hc with h | ⟨S', c', hS', w336201, hc', hT, hU'⟩
      · exact h
      · rw [← hT]
        exact ih (k + 1) S' c' (by omega) (by omega) hS' w336201 hc'
  have hU : S.U.card ≤ g := (Finset.card_le_univ _).trans hS.1
  exact key _ 0 S c le_rfl (by omega) (by simpa using hS) isInt181 hc

end Arithmetic.V.w618655.v633830
end

/- P.M76432 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.v542217
open Arithmetic.V.v801307
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem w453411 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w819350 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (w453411 hG) m _

private theorem w914967 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w877084 {G : ℕ → ℕ} (hG : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [w914967 hG (G^[i] b)]

private theorem w475500 {G : ℕ → ℕ} (hG : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [w914967 hG (G^[i] b), Nat.mul_le_mul hx hy]

private theorem w114545 {G : ℕ → ℕ} (hG : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P)
    (hg : g ≤ g') : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w421693Aux76432 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [logDiscr] using Real.log_nonneg h

private theorem w779849Aux76432 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

private theorem w166390 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    smDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ smDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem unfoldSubmodLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : Pt p κ (psIdl K fun _ : ι => n)) (h : k ≤ k') :
    sm15 p K n k r ≤ sm15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w166390 h))

private theorem w942385 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : w363468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    w363468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, w606593, hH⟩ := h
  refine ⟨𝒳, h1.trans (w166390 hk), h2, fun Q hQ => ?_, H, hH0, w606593,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmodLe _ hk) _) (w166390 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, w166390 hk hB,
    SetLike.le_def.1 (mul_le_mul' (unfoldSubmodLe _ hk) (w166390 hk)) hB'⟩

private theorem w661677 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : w980936 den num k ρ J c z τ M) (hk : k ≤ k') (hJA : 0 ≤ J) :
    w980936 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  w330723 := h.w330723
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJA)⟩

theorem w930052 : w093826 := by
  intro G G' hGG' w378697 bound filter2 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum
    hr
  classical
  have hG := hGG'.1
  obtain ⟨t, ht, hkill⟩ := w378697 n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', w348608, hk'⟩ := hkill k κ a
  set g₁ : ℕ := g + a + a + (E + k') with hg₁
  have w618864 : g ≤ g₁ := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g₁ := by
    have : max k k' ≤ k + k' := max_le (by omega) (by omega)
    omega
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hr) (Nat.cast_nonneg g)
  have hr₁ : 1 ≤ (g₁ : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w618864) hr0.le)
  obtain ⟨ρ, hρ, hmainA⟩ := filter2 γ α β σ den num e u n (max k k') d a a κ E g₁ r hn hsize
    (w586498 hden w618864) (fun l => w586498 (hnum l) w618864) hr₁
  have kAux : 0 < ρ := pos_of_mul_pos_right (one_pos.trans_le hρ) (Nat.cast_nonneg _)
  have hbound : G g₁ ≤ G' g := by
    have hgi : ∀ i, g ≤ G^[i] g := fun i => w819350 hG (Nat.zero_le i) g
    have up : ∀ {x} i, x ≤ g → x ≤ G^[i] g := fun i hx => hx.trans (hgi i)
    have lift : ∀ {x i} j, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun _ hx hij =>
      hx.trans (w819350 hG hij g)
    have ht2Aux : t ≤ G^[2] g :=
      ht.trans (w114545 hG (w877084 hG (up 0 (by omega)) (hgi 0)))
    have w601993 : a ≤ G^[6] g :=
      w475500 hG (up 5 (by omega)) (w877084 hG (w475500 hG
        (w475500 hG (up 2 (by omega)) (up 2 (by omega))) (lift 3 ht2Aux (by norm_num)))
        (up 4 (by omega)))
    have hs : n + g + k + κ + a ≤ G^[7] g :=
      (show n + g + k + κ + a ≤ (g + g) + a by omega).trans
        (w877084 hG (lift 6 (w877084 hG (hgi 0) (hgi 0)) (by norm_num)) w601993)
    have w650350 : g₁ ≤ G^[9] g :=
      w877084 hG (w877084 hG (lift 7 (w877084 hG (hgi 6) w601993) le_rfl)
        (lift 7 w601993 (by norm_num))) (w348608.trans (w114545 hG hs))
    exact (w114545 hG w650350).trans ((w819350 hG (by norm_num) g).trans
      (hGG'.2 g))
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) kAux.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm hfam => ?_⟩
  have hJA : 0 < J :=
    pos_of_mul_pos_right ((one_pos.trans_le (w421693Aux76432 F)).trans_le hP.discr) kAux.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l =>
    ⟨(mul_nonneg_iff_of_pos_right hJA).1 ((w779849Aux76432 _).trans (hP.size l).1), (hP.size l).2⟩
  refine hmainA F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (w661677 hP (le_max_left _ _) hJA.le) (by positivity) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      have hk0Aux : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hPDvdM s hProdEqDerivation
    exact w942385 (hk' p (ResGeo.PFC p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) ((bound γ α den g hden).1 _ _)
      (fun l => (bound γ α (num l) g (hnum l)).1 _ _) hProdEqDerivation hτ
      (hfam p (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM s)) (le_max_right _ _)

end Arithmetic.V.w618655.MatFld
end
end

/- P.M70423 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem w421693Aux70423 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [logDiscr]
  linarith

private theorem w779849Aux70423 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

private theorem normLeFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x := by
  set h := max 1 (house (x : F))
  have h1 : 1 ≤ h := le_max_left _ _
  have hw : ∀ w : InfinitePlace F, w (x : F) ≤ h := fun w => by
    rw [← w.norm_embedding_eq]
    exact (norm_embedding_le_house _ _).trans (le_max_right _ _)
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F := by
    have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [e, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _)
      fun w _ => pow_le_pow_left₀ (by positivity) (hw w) _
  have hmax : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F :=
    max_le (one_le_pow₀ h1) hN
  calc intHt (Algebra.norm ℤ x) ≤ Real.log (h ^ finrank ℚ F) :=
        Real.log_le_log (by positivity) hmax
    _ = finrank ℚ F * varLocalHeight x := by rw [Real.log_pow]; rfl

private theorem addLePow5 {G : ℕ → ℕ} (hG : ValH G) {b d k : ℕ} (hb : 2 ≤ b) (hd : d ≤ b)
    (hk : k ≤ b) : 5 * k * (d + 1) * b ≤ G b := by
  have h4 : (b + 2) ^ 4 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 5 * k * (d + 1) * b ≤ (b + 2) ^ 4 := by
    have h1 : 5 * k * (d + 1) * b ≤ 5 * b * (b + 1) * b := by gcongr
    have e1 : 5 * b * (b + 1) * b = 5 * b ^ 3 + 5 * b ^ 2 := by ring
    have e2 : (b + 2) ^ 4 = b ^ 4 + 8 * b ^ 3 + 24 * b ^ 2 + 32 * b + 16 := by ring
    omega
  exact hp.trans (h4.trans (hG.2 b))

private theorem w497114 {G : ℕ → ℕ} (hG : ValH G) {b K : ℕ} (hK : K ≤ G b) :
    G K + 1 ≤ G^[99] b := by
  have hlt : ∀ x, x < G x := fun x => (Nat.lt_succ_self x).trans_le
    ((Nat.le_add_right _ 1).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 x)))
  have hidAux : id ≤ G := fun x => (hlt x).le
  calc G K + 1 ≤ G (G K) := hlt _
    _ ≤ G^[3] b := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      exact hG.1 (hG.1 hK)
    _ ≤ G^[96] (G^[3] b) := Function.id_le_iterate_of_id_le hidAux 96 _
    _ = G^[99] b := (Function.iterate_add_apply G 96 3 b).symm

theorem w439930 : w791717 := by
  intro G G' hL hcalc d ι κ _ _ n s k hn hk
  set b := d + card ι + card κ + n + s + k with w749989
  set c := 5 * k * (d + 1) with w215133
  have hc : 0 < c := by positivity
  have hkbAux : k ≤ b := by omega
  have hK : c * b ≤ G b := addLePow5 hL.1 (by omega) (by omega) hkbAux
  have hcb : ∀ x, x ≤ b → x ≤ c * b := fun x hx => hx.trans (Nat.le_mul_of_pos_left b hc)
  have hKBound : k ≤ c * b := hcb k hkbAux
  have hC := hcalc d ι κ n s (c * b) (hcb _ (by omega)) (hcb _ (by omega)) (hcb _ (by omega)) hn
    (hcb _ (by omega)) (hcb _ (by omega))
  set Q : ℝ := (G (c * b) : ℝ)
  have hAevalGtElim : 0 ≤ Q := Nat.cast_nonneg _
  have hQ : 0 < Q + 1 := by positivity
  refine ⟨1 / (Q + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    have h : ((G (c * b) : ℕ) : ℝ) + 1 ≤ G' b := by
      exact_mod_cast (w497114 hL.1 hK).trans (hL.2 b)
    exact h
  intro F _ _ hd J z r u g τ γ M hOneLeLogDiscr hz hr hg hM hMJ
  have scale : ∀ x : ℝ, x ≤ 1 / (Q + 1) * J → (Q + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  have hD1 := w421693Aux70423 F
  have w227209 := scale _ hOneLeLogDiscr
  have hJ1 : Q + 1 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [w215133]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hJJ : J ≤ c * J := by nlinarith
  have hbkAux : (k : ℝ) ≤ b := by exact_mod_cast hkbAux
  have hMulDistinct_2 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  obtain ⟨p, hp, σ, hPDvdM, hkp, hnorm, hG⟩ :=
    hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by linarith)
    (by
      have : Q * logDiscr F ≤ (Q + 1) * logDiscr F := by nlinarith
      have e : logDiscr F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans hKBound, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 := w779849Aux70423 ((r i).coeff a)
      have h2 : Q * varLocalHeight ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans hJJ)
    (fun j hj => by
      obtain ⟨hg1, hValueNonneg_24, hγ⟩ := hg j hj
      have hn1 : intHt (Algebra.norm ℤ (z (u j))) ≤ d * varLocalHeight (z (u j)) := by
        have := normLeFinrank (z (u j))
        rwa [hd] at this
      have hz1Aux : varLocalHeight (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans hKBound, ?_, div_nonneg hValueNonneg_24 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left hz1Aux hd0Aux]
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (intHt (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hMulDistinct_2]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hbkAux hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hMulDistinct_2]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJJ hJ0Aux.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hPDvdM, lt_of_le_of_lt hKBound hkp, hnorm, fun Q hQ' =>
    hG Q (Arithmetic.submoduleMatrix.Core.w744572 p _ n hKBound hcpos _ _ γ _ s hQ')⟩

end Arithmetic.V.w618655.MatFld
end
end

/- P.M23340 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.w930355
open MvPolynomial IntermediateField

namespace w251779

section Poly
variable {σ : Type}

theorem w158961 (m : σ →₀ ℕ) (o : σ) : m o ≤ m.sum fun _ e => e := by
  classical
  by_cases h : m o = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem w174770 (m : σ →₀ ℕ) (o : σ) :
    ((m + Finsupp.single o 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem w440463 {o : σ} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv o p).support) :
    p.coeff (m + Finsupp.single o 1) ≠ 0 := by
  intro h0
  apply mem_support_iff.1 hm
  rw [coeff_pderiv, h0, zero_mul]

theorem w540292 (o : σ) (p : MvPolynomial σ ℤ) : pderiv o p = 0 ↔ ∀ m ∈ p.support, m o = 0 := by
  classical
  constructor
  · intro h m hm
    by_contra hmo
    have hle : Finsupp.single o 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmo)
    have hc : (pderiv o p).coeff (m - Finsupp.single o 1) = (0 : MvPolynomial σ ℤ).coeff (m - Finsupp.single o 1) := by
      rw [h]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
    have hpos : (((m - Finsupp.single o 1 : σ →₀ ℕ) o : ℕ) : ℤ) + 1 ≠ 0 := by positivity
    exact (mem_support_iff.1 hm) ((mul_eq_zero.1 (hc.trans (by simp))).resolve_right hpos)
  · intro h
    ext m
    have hz : p.coeff (m + Finsupp.single o 1) = 0 := by
      by_contra hc
      have h' := h _ (mem_support_iff.2 hc)
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h'
      omega
    rw [coeff_pderiv, hz, zero_mul]
    simp

theorem w555441 (o : σ) (p : MvPolynomial σ ℤ) (h : pderiv o p ≠ 0) :
    (pderiv o p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv o p).support
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
  have hle := le_totalDegree (mem_support_iff.2 (w440463 hm))
  rw [w174770] at hle
  rw [totalDegree, hmax]
  exact hle

theorem w585398 (o : σ) (p : MvPolynomial σ ℤ) : (pderiv o p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv o p = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have := w555441 o p h
    omega

theorem w312832 (o : σ) (p : MvPolynomial σ ℤ) : w526300 (pderiv o p) ≤ p.totalDegree * w526300 p := by
  classical
  unfold w526300
  calc ∑ m ∈ (pderiv o p).support, ((pderiv o p).coeff m).natAbs
      ≤ ∑ m ∈ (pderiv o p).support, p.totalDegree * (p.coeff (m + Finsupp.single o 1)).natAbs := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle := le_totalDegree (mem_support_iff.2 (w440463 hm))
        rw [w174770] at hle
        have hmo := w158961 m o
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        have habs : (((m o : ℕ) : ℤ) + 1).natAbs = m o + 1 := by
          have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ ((m o : ℕ) : ℤ) + 1 by positivity)
          omega
        rw [habs]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = p.totalDegree * ∑ m ∈ (pderiv o p).support, (p.coeff (m + Finsupp.single o 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ p.totalDegree * ∑ m ∈ p.support, (p.coeff m).natAbs := by
        refine Nat.mul_le_mul_left _ ?_
        have hmapAux := Finset.sum_map (pderiv o p).support (addRightEmbedding (Finsupp.single o 1))
          (fun m => (p.coeff m).natAbs)
        simp only [addRightEmbedding_apply] at hmapAux
        rw [← hmapAux]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro m' hm'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
        exact mem_support_iff.2 (w440463 hm)

theorem w047786 {X : ℕ} (hX : 2 ≤ X) (c : ℕ) : c + 1 ≤ X ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    nlinarith

def w907958 (l : List σ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := l.foldr (fun o q => pderiv o q) p

theorem w031575 (l : List σ) (p : MvPolynomial σ ℤ) (h : w907958 l p ≠ 0) :
    (w907958 l p).totalDegree + l.length ≤ p.totalDegree ∧
      w526300 (w907958 l p) ≤ p.totalDegree ^ l.length * w526300 p := by
  induction l with
  | nil => simp [w907958]
  | cons o l ih =>
    have h' : pderiv o (w907958 l p) ≠ 0 := h
    have hq : w907958 l p ≠ 0 := by
      intro h0
      apply h'
      rw [h0, map_zero]
    obtain ⟨h1, h2⟩ := ih hq
    have h3 := w555441 o _ h'
    have h4 := w312832 o (w907958 l p)
    refine ⟨?_, ?_⟩
    · show (pderiv o (w907958 l p)).totalDegree + (l.length + 1) ≤ _
      omega
    · show w526300 (pderiv o (w907958 l p)) ≤ p.totalDegree ^ (l.length + 1) * w526300 p
      calc w526300 (pderiv o (w907958 l p)) ≤ (w907958 l p).totalDegree * w526300 (w907958 l p) := h4
        _ ≤ p.totalDegree * (p.totalDegree ^ l.length * w526300 p) := Nat.mul_le_mul (by omega) h2
        _ = p.totalDegree ^ (l.length + 1) * w526300 p := by ring

theorem w711844 {X c : ℕ} (hX : 2 ≤ X) {p : MvPolynomial σ ℤ} (hp : MatDer X c p) (l : List σ)
    (h : w907958 l p ≠ 0) : MatDer X (c * c + c) (w907958 l p) := by
  obtain ⟨h1, h2⟩ := w031575 l p h
  obtain ⟨hd, hn⟩ := hp
  have hlen : l.length ≤ c := by omega
  refine ⟨by nlinarith, ?_⟩
  have w562137 := w047786 hX c
  calc w526300 (w907958 l p) ≤ p.totalDegree ^ l.length * w526300 p := h2
    _ ≤ (c + 1) ^ c * X ^ c := by
        refine Nat.mul_le_mul ?_ hn
        calc p.totalDegree ^ l.length ≤ (c + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
          _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos c) hlen
    _ ≤ (X ^ c) ^ c * X ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w562137 c)
    _ = X ^ (c * c + c) := by rw [← pow_mul, ← pow_add]

theorem w316383 (o : σ) (p : MvPolynomial σ ℤ) (hp : ∀ m ∈ p.support, m o = 0)
    (l : List σ) : ∀ m ∈ (w907958 l p).support, m o = 0 := by
  induction l with
  | nil => exact hp
  | cons o' l ih =>
    intro m hm
    have hm' : m ∈ (pderiv o' (w907958 l p)).support := hm
    have h := ih _ (mem_support_iff.2 (w440463 hm'))
    rw [Finsupp.add_apply] at h
    omega

theorem w843727 {R : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hu : aeval u p = 0) : ∃ l : List σ, w907958 l p ≠ 0 ∧ aeval u (w907958 l p) = 0 ∧
      ∀ o, aeval u (pderiv o (w907958 l p)) = 0 → pderiv o (w907958 l p) = 0 := by
  classical
  have hex : ∃ n, ∃ l : List σ, w907958 l p ≠ 0 ∧ aeval u (w907958 l p) = 0 ∧
      (w907958 l p).totalDegree = n := ⟨_, [], hp, hu, rfl⟩
  obtain ⟨l, hAlgNeZero, hlu, hln⟩ := Nat.find_spec hex
  refine ⟨l, hAlgNeZero, hlu, fun o ho => ?_⟩
  by_contra hNeA
  have hlt := w555441 o _ hNeA
  exact Nat.find_min hex (m := (pderiv o (w907958 l p)).totalDegree) (by omega) ⟨o :: l, hNeA, ho, rfl⟩

end Poly

section Jacobian

theorem w033993 (w784561 : v389074) {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    {s : ℕ} (D : Fin s → Derivation ℤ K K) (u : ι → K) (e : Fin s → ι) (he : Function.Injective e)
    (Q : MvPolynomial ι ℤ) (hQ : Q ≠ 0) (w659561 : aeval u Q = 0)
    (hout : ∀ o, o ∉ Set.range e → pderiv o Q = 0) :
    (Matrix.of fun a i => D i (u (e a))).det = 0 := by
  classical
  obtain ⟨l, hAlgNeZero, hlu, hminAux⟩ := w843727 u Q hQ w659561
  have w559697 : ∀ o, o ∉ Set.range e → pderiv o (w907958 l Q) = 0 := fun o ho =>
    (w540292 o _).2 (w316383 o Q ((w540292 o Q).1 (hout o ho)) l)
  have hallAux : ∃ a, aeval u (pderiv (e a) (w907958 l Q)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hz : ∀ o, pderiv o (w907958 l Q) = 0 := by
      intro o
      by_cases ho : o ∈ Set.range e
      · obtain ⟨a, rfl⟩ := ho
        exact hminAux _ (hno a)
      · exact w559697 o ho
    have hsupp : ∀ m ∈ (w907958 l Q).support, m = 0 := fun m hm =>
      Finsupp.ext fun o => (w540292 o _).1 (hz o) m hm
    have hR : w907958 l Q = C ((w907958 l Q).coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [hsupp m hm]
      simp
    have hc0 : (w907958 l Q).coeff 0 ≠ 0 := fun h0 => hAlgNeZero (by rw [hR, h0, map_zero])
    apply hc0
    have h := hlu
    rw [hR, aeval_C, eq_intCast] at h
    exact_mod_cast h
  obtain ⟨a₀, ha₀⟩ := hallAux
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun a => aeval u (pderiv (e a) (w907958 l Q)), fun h => ha₀ (congrFun h a₀), ?_⟩
  funext i
  have hcrAux := w784561 K ι (D i) u (w907958 l Q)
  rw [hlu, map_zero] at hcrAux
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  calc ∑ a, aeval u (pderiv (e a) (w907958 l Q)) * D i (u (e a))
      = ∑ o ∈ Finset.univ.image e, aeval u (pderiv o (w907958 l Q)) * D i (u o) :=
        by rw [Finset.sum_image fun a _ b _ h => he h]
    _ = ∑ o, aeval u (pderiv o (w907958 l Q)) * D i (u o) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
        have hno : o ∉ Set.range e := fun ⟨a, ha⟩ => ho (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        rw [w559697 o hno, map_zero, zero_mul]
    _ = 0 := hcrAux.symm

theorem w588648 (w784561 : v389074) {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℤ K K) (v : Option (Fin s) → K) (j : Fin s)
    (h1 : (Matrix.of fun a i => D i (v (some a))).det ≠ 0)
    (h2 : (Matrix.of fun a i => D i (Function.update (fun i => v (some i)) j (v none) a)).det ≠ 0)
    {X c : ℕ} (hX : 2 ≤ X) (P₀ : MvPolynomial (Option (Fin s)) ℤ) (hP₀ : P₀ ≠ 0) (hs : MatDer X c P₀)
    (hvAux : aeval v P₀ = 0) :
    ∃ P, MatDer X (c * c + c) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0 := by
  classical
  obtain ⟨l, hAlgNeZero, hlv, hminAux⟩ := w843727 v P₀ hP₀ hvAux
  refine ⟨_, w711844 hX hs l hAlgNeZero, hlv, fun h => h1 ?_, fun h => h2 ?_⟩
  · refine w033993 w784561 D v some (Option.some_injective _) _ hAlgNeZero hlv fun o ho => ?_
    cases o with
    | none => exact hminAux none h
    | some k => exact absurd ⟨k, rfl⟩ ho
  · let e : Fin s → Option (Fin s) := fun k => if k = j then none else some k
    have he : Function.Injective e := by
      intro k k' hk
      simp only [e] at hk
      split_ifs at hk with h₁ h₂ <;> simp_all
    have hdetAux := w033993 w784561 D v e he _ hAlgNeZero hlv fun o ho => by
      cases o with
      | none => exact absurd ⟨j, by simp [e]⟩ ho
      | some k =>
        by_cases hk : k = j
        · subst hk
          exact hminAux _ h
        · exact absurd ⟨k, by simp [e, hk]⟩ ho
    convert hdetAux using 3
    ext a i
    simp only [Matrix.of_apply, Function.update_apply, e]
    split_ifs <;> rfl

end Jacobian

end w251779

end Arithmetic.submoduleMatrix.w930355
end
end
