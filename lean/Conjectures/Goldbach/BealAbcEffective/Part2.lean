import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealAbcEffective.Part0
import Conjectures.Goldbach.BealAbcEffective.Part1

-- Adapted for version 4.36 from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Apache License 2.0. Modules combined and local abbreviations expanded.

-- OAI.NumberTheory.ABC.Effective.Line.DegreeBound
section


section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Count ABC.Vanishing

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Loss {s : ℕ} [NeZero s] {R ι : Type} [CommRing R]
    (p : ℕ) [Fact p.Prime] (ε D L : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  ∀ i, WithLoss p ε D L (pull (c i) f)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Restore : Prop :=
  ∀ {R ι : Type} [Field R] {p s : ℕ} [NeZero s] [Fact p.Prime] [CharP R p] [PerfectRing R p]
    {ε T : ℝ} (_ : 12 * (s : ℝ) ≤ ε * T)
    {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (_ : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c i * d = 1)
    {n : ℕ} {f : WP (Fin 2) s R}
    (_ : Deg (wt p) ((p : ℝ) ^ n * (T * (p : ℝ) ^ (s-1))) f)
    (_ : Loss p ε ((p : ℝ) ^ n * (T * (p : ℝ) ^ (s-1)))
      ((p : ℝ) ^ n * (2 * (p : ℝ) ^ (s-1))) c f)
    {x : Fin 2 → W p s R} (_ : waeval x f ≠ 0),
    ∃ g, TargetGood ε (T * (p : ℝ) ^ (s-1)) c g ∧ waeval x g ≠ 0

end OAI.NumberTheory.ABC.Effective.Line
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.DirectionalLoss
section


section
namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Count ABC.Vanishing MvPolynomial

variable {p s : ℕ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem xWt_nonneg (j : Fin 2 × Fin s) : 0 ≤ xWt p j :=
  ite_nonneg (wt_nonneg _ _) le_rfl

variable [NeZero s]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem xBase_nonneg (j : Fin 2 × Fin s) : 0 ≤ xBase j :=
  ite_nonneg zero_le_one le_rfl

namespace Loss
variable [Fact p.Prime] {R ι : Type} [CommRing R] {ε D D' L L' : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)} {f g : WP (Fin 2) s R}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mono (hf : Loss p ε D L c f) (h : L ≤ L') : Loss p ε D L' c f := by
  intro i
  refine ⟨(hf i).1.mono (by gcongr), fun e he hep => ?_⟩
  exact ((hf i).2 e he hep).mono (by gcongr)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem zero : Loss p ε D L c 0 := by simp [Loss, WithLoss]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem add (hf : Loss p ε D L c f) (hg : Loss p ε D L c g) : Loss p ε D L c (f + g) := by
  intro i
  rw [map_add]
  refine ⟨(hf i).1.add (hg i).1, fun e he hep => ?_⟩
  rw [map_add]
  exact ((hf i).2 e he hep).add ((hg i).2 e he hep)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mul (hf : Loss p ε D L c f) (hg : Loss p ε D' L' c g) :
    Loss p ε (D + D') (L + L') c (f * g) := by
  intro i
  rw [map_mul]
  constructor
  · rw [mul_add, add_sub_add_comm]
    exact (hf i).1.mul (hg i).1
  · intro e he hep
    rw [map_mul, mul_add, mul_add, add_sub_add_comm]
    exact ((hf i).2 e he hep).mul ((hg i).2 e he hep)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem any : Loss p ε 0 0 c f := by
  intro i
  constructor
  · rw [mul_zero, sub_self]
    exact Low.any xWt_nonneg
  · intro e _ _
    rw [mul_zero, mul_zero, sub_self]
    exact Low.any xBase_nonneg

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mul_left (hf : Loss p ε D L c f) (g : WP (Fin 2) s R) :
    Loss p ε D L c (g * f) := by simpa only [zero_add] using mul (any (f := g)) hf

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mul_right (hf : Loss p ε D L c f) (g : WP (Fin 2) s R) :
    Loss p ε D L c (f * g) :=
  mul_comm g f ▸ hf.mul_left g

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem list_prod_of_le {l : List (WP (Fin 2) s R)} {n : ℕ}
    (h : ∀ f ∈ l, Loss p ε D L c f) (hn : n ≤ l.length) :
    Loss p ε (n * D) (n * L) c l.prod := by
  induction n generalizing l with
  | zero => simpa only [Nat.cast_zero, zero_mul] using
      (any (ε := ε) (c := c) (f := l.prod))
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons f l =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, Nat.cast_succ, add_comm _ 1, add_mul, one_mul, add_mul, one_mul]
      exact mul h.1 (ih h.2 (Nat.le_of_succ_le_succ hn))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem raise (hf : Loss p ε D L c f) (hε : 0 ≤ ε) {r : ℝ} (hr : 0 ≤ r) :
    Loss p ε (D + 2 * r) (L + r) c f := by
  intro i
  refine ⟨(hf i).1.mono (by linarith only [mul_nonneg hε hr]), fun e he hep => ?_⟩
  have hs : 1 ≤ (s : ℝ) := Nat.one_le_cast.mpr (NeZero.pos s)
  have h : e * r ≤ (e : ℝ) * s * r :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hs) hr
  exact ((hf i).2 e he hep).mono (by
    linarith only [hr, h, show 0 ≤ ε * e * r by positivity])

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem invDeriv [CharP R p] (hf : Loss p ε D L c f)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c i * d = 1)
    (m : Fin 2 × Fin s →₀ ℕ) :
    Loss p ε D (L + Finsupp.weight (wt p) m) c (invDeriv p m f) := by
  have eq : extract 1 (wx (p := p)) m f = invDeriv p m f := by
    simp only [extract, map_one, one_mul]; rfl
  rw [← eq]
  exact fun i => loss_pull_extract (hc i) (hf i) (wt_nonneg p) 1 (fun _ => WLow.wx) m

end Loss
end OAI.NumberTheory.ABC.Effective.Line
end
end

-- OAI.RingTheory.LogValuation.Trivial
section


section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A k Γ : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Trivial

open WithZero

variable [IsDomain A]

variable (A Γ) in

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def trivialValuation : LogValuation A Γ := by
  classical
  exact ofValuation 1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance : (trivialValuation A Γ).Faithful where
  eq_bot_iff' := by
    classical
    exact Valuation.one_apply_eq_zero_iff (Γ₀ := Γᵐ⁰)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem trivialValuation_apply_of_ne_zero {x : A} (hx : x ≠ 0) : trivialValuation A Γ x = 0 := by
  classical
  exact (Valuation.one_apply_eq_one_iff (Γ₀ := Γᵐ⁰)).mpr hx

@[simp] theorem trivialValuation_value (x : A) : (trivialValuation A Γ).value x = 0 := by
  by_cases hx : x = 0
  · rw [hx, value_zero]
  exact value_eq _ (trivialValuation_apply_of_ne_zero hx)

@[simp] theorem trivialValuation_nonpos (x : A) : trivialValuation A Γ x ≤ 0 := by
  simpa using (trivialValuation A Γ).le_value x

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [Algebra k A] : (trivialValuation A Γ).Trivial k where
  eq_zero' _ hc := trivialValuation_apply_of_ne_zero ((map_ne_zero _).mpr hc)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem eq_trivialValuation_iff (v : LogValuation A Γ) :
    v = trivialValuation A Γ ↔ ∀ x, x ≠ 0 → v x = 0 := by
  refine ⟨by rintro rfl _ hx; exact trivialValuation_apply_of_ne_zero hx, fun h => ?_⟩
  apply LogValuation.ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  rw [h x hx, trivialValuation_apply_of_ne_zero hx]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem eq_trivialValuation_iff_value (v : LogValuation A Γ) [v.Faithful] :
    v = trivialValuation A Γ ↔ ∀ x, v.value x = 0 := by
  constructor
  · intro h
    simp [h]
  exact fun h => v.eq_trivialValuation_iff.mpr fun _ hx => by rw [v.eq_value hx, h, WithBot.coe_zero]

end Trivial

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem trivial_iff_comap_eq_trivialValuation [Algebra k A] (v : LogValuation A Γ) :
    v.Trivial k ↔ v.comap (algebraMap k A) = trivialValuation k Γ := by
  rw [eq_trivialValuation_iff]
  exact ⟨fun _ _ hc => v.trivial hc, fun h => ⟨h⟩⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem eq_trivialValuation_iff_nonpos (v : LogValuation k Γ) :
    v = trivialValuation k Γ ↔ ∀ x, v x ≤ 0 := by
  refine ⟨by rintro rfl; exact trivialValuation_nonpos, fun h => v.eq_trivialValuation_iff.mpr fun x hx => ?_⟩
  refine (h _).antisymm ?_
  simpa [← v.map_mul, hx] using add_le_add (h (x⁻¹)) (le_refl (v x))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem trivial_iff_nonpos [Algebra k A] (v : LogValuation A Γ) :
    v.Trivial k ↔ ∀ c, v (algebraMap k A c) ≤ 0 :=
  v.trivial_iff_comap_eq_trivialValuation.trans (eq_trivialValuation_iff_nonpos _)

end

end OAI.RingTheory.LogValuation
end
end

-- OAI.NumberTheory.ABC.Effective.Line.DegreeRestoration
section


namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Zero ABC.Witt ABC.Count ABC.Vanishing OAI.RingTheory

section
variable {K ι : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {ε d L : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (Witt.W p s K)}
variable {f g : WP (Fin 2) s K}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma Loss.of_frobenius (h : Loss p ε (p * d) (p * L) c (f ^ p)) :
    Loss p ε d L c f := by
  intro i
  have hi := h i
  rw [map_pow] at hi
  constructor
  · apply Low.of_frobenius (p := p)
    rw [mul_sub, mul_left_comm (p : ℝ)]
    exact hi.1
  · intro e he hep
    apply Low.of_frobenius (p := p)
    rw [mul_sub, mul_left_comm (p : ℝ), mul_left_comm (p : ℝ) _ L, ← map_pow]
    exact hi.2 e he hep

variable (hc : ∀ i, ∃ a : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * a = 1)
include hc

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma Loss.iter_tangent (h : Loss p ε d L c f) (i : Fin 2) (j : Fin s) (n : ℕ) :
    Loss p ε d (L + n * (p : ℝ) ^ j.val) c ((D p i j)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Function.iterate_succ_apply', D_apply]
    simpa only [Finsupp.weight_single, one_smul, wt] using
      ih.invDeriv hc (Finsupp.single (i, j) 1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma Loss.reach {m : ℕ} (r : Root.Reach p m f g) (h : Loss p ε d L c f) :
    Loss p ε d (L + m) c g := by
  induction r generalizing L with
  | refl => exact h.mono (le_add_of_nonneg_right (by positivity))
  | trans _ _ u v =>
    rw [Nat.cast_add, ← add_assoc]
    exact v (u h)
  | op f i j n a _ =>
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (h.mul_right _).iter_tangent hc i j n

variable [PerfectRing K p] {x : Fin 2 → Witt.W p s K}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma step
    (hd : Deg (wt p) (p * d) f)
    (hf : Loss p ε (p * d) (p * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε d (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  obtain ⟨g, r, hv⟩ := Root.greedy p
    ((LogValuation.trivialValuation K ℤ).comap (waeval x).toRingHom) (t := 0) le_rfl (by simp)
    s le_rfl f (by intro i j hj; omega)
  refine ⟨g, (r.degree hd).of_frobenius, ?_, ?_⟩
  · apply Loss.of_frobenius
    refine (hf.reach hc r).mono ?_
    rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hs : (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos s)]
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]
  · simp only [LogValuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      smul_zero, add_zero] at hv
    intro h
    rw [map_pow, h, zero_pow (Fact.out (p := p.Prime)).ne_zero, LogValuation.map_zero,
      LogValuation.trivialValuation_apply_of_ne_zero hx] at hv
    exact (WithBot.bot_lt_coe (0 : ℤ)).not_ge hv

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma descend (n : ℕ)
    (hd : Deg (wt p) ((p : ℝ) ^ n * d) f)
    (hf : Loss p ε ((p : ℝ) ^ n * d) ((p : ℝ) ^ n * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε d (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at hd hf
    rw [one_mul] at hf
    exact ⟨f, hd, hf, hx⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hd hf
    rw [mul_assoc _ _ L] at hf
    obtain ⟨_, hd', hf', hx'⟩ := step hc hd hf hx
    exact ih hd' hf' hx'

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem restore : Restore := by
  intro K ι _ p s _ _ _ _ ε T h c hc n f hd hf x hx
  obtain ⟨g, hd', hg, hx'⟩ := descend hc n hd
    (hf.mono (le_add_of_nonneg_right (by positivity))) hx
  refine ⟨g, ⟨hd', fun i => end_loss (hg i) (by positivity) ?_⟩, hx'⟩
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]

end OAI.NumberTheory.ABC.Effective.Line
end

-- OAI.NumberTheory.ABC.Effective.Line.Division
section


noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Division

open ABC.Witt MvPolynomial
variable {K σ : Type*} [Field K]

inductive Expands (L Y : MvPolynomial σ K) (V : Submodule K (MvPolynomial σ K)) :
    MvPolynomial σ K → Prop
  | zero : Expands L Y V 0
  | node {f g h} (hf : f ∈ V) (hg : Expands L Y V g) (hh : Expands L Y V h) :
      Expands L Y V (f + L * g + Y * h)

variable {L Y f g : MvPolynomial σ K} {V : Submodule K (MvPolynomial σ K)}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.single (hf : f ∈ V) : Expands L Y V f := by
  simpa using node (L := L) (Y := Y) hf zero zero

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.mul_L (hf : Expands L Y V f) : Expands L Y V (L * f) := by
  simpa using node V.zero_mem hf zero

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.mul_Y (hf : Expands L Y V f) : Expands L Y V (Y * f) := by
  simpa using node V.zero_mem zero hf

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.add (hf : Expands L Y V f) (hg : Expands L Y V g) :
    Expands L Y V (f + g) := by
  induction hf generalizing g with
  | zero => simpa
  | node hv h₁ h₂ ih₁ ih₂ =>
    cases hg with
    | zero => simpa using node hv h₁ h₂
    | node hv' h₁' h₂' =>
      convert node (V.add_mem hv hv') (ih₁ h₁') (ih₂ h₂') using 1
      ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.smul (hf : Expands L Y V f) (a : K) :
    Expands L Y V (a • f) := by
  induction hf with
  | zero => simpa using (zero (L := L) (Y := Y) (V := V))
  | node hv _ _ ih₁ ih₂ =>
    rw [smul_add, smul_add, ← mul_smul_comm, ← mul_smul_comm]
    exact node (V.smul_mem a hv) ih₁ ih₂

section
variable {w : σ → ℝ} {B : ℝ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.low (hf : Expands L Y V f)
    (hv : ∀ f ∈ V, Homog w B f)
    (hw : ∀ i, 0 ≤ w i) : Low w B f := by
  induction hf with
  | zero => exact Low.zero
  | node h _ _ ih₁ ih₂ =>
    exact ((hv _ h).low.add (ih₁.mul_left hw)).add (ih₂.mul_left hw)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.divide (hf : Expands L Y V f)
    (hv : ∀ f ∈ V, Homog w B f) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ g, L * g ∈ V → Y * g ∈ V)
    (s : σ → MvPolynomial σ K) (hs : ∀ i, Homog w (w i) (s i))
    (hY : aeval s Y ≠ 0) (hYpos : High w 0 (aeval s Y))
    (hL : aeval s L = 0)
    (hker : ∀ g, aeval s g = 0 → L ∣ g)
    (h : aeval s f = 0) :
    ∃ g, L * g = Y * f ∧ Expands L Y V g := by
  induction hf with
  | zero => exact ⟨0, by simp, zero⟩
  | @node v e k hv' he hk _ ih =>
    rw [map_add, map_add, map_mul, map_mul, hL, zero_mul, add_zero] at h
    have hv0 : aeval s v = 0 := by
      have hvdeg := (hv _ hv').deg.aeval (fun i => (hs i).deg)
      have hkhigh := hYpos.mul_low ((hk.low hv hw).aeval (fun i => (hs i).low))
      apply High.eq_zero _ hvdeg
      rw [eq_neg_of_add_eq_zero_left h]
      simpa using hkhigh.neg
    rw [hv0, zero_add] at h
    obtain ⟨v', hv'eq⟩ := hker v hv0
    obtain ⟨k', hk'eq, hk'⟩ := ih ((mul_eq_zero.mp h).resolve_left hY)
    refine ⟨Y * v' + Y * e + Y * k', ?_, ?_⟩
    · rw [hv'eq, mul_add, mul_left_comm L Y k', hk'eq]
      ring
    · rw [hv'eq] at hv'
      exact ((single (hd _ hv')).add he.mul_Y).add hk'.mul_Y

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma descent {x : σ} (P : MvPolynomial σ K → Prop)
    (r : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hdeg : Y.degreeOf x < L.degreeOf x)
    (hY : Y ≠ 0) (hy : r Y = Y) (hl : r L = L)
    (hdiv : ∀ f, P f → r f = f → ∃ g, L * g = Y * f ∧ P g)
    {f : MvPolynomial σ K} (hf : P f) (h : r f = f) : f = 0 := by
  induction e : f.degreeOf x using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_contra hf0
    obtain ⟨g, hg, hgP⟩ := hdiv _ hf h
    have hne : L * g ≠ 0 := hg.symm ▸ mul_ne_zero hY hf0
    obtain ⟨hL, hg0⟩ := mul_ne_zero_iff.mp hne
    have hlt : g.degreeOf x < n := by
      apply_fun degreeOf x at hg
      rw [degreeOf_mul_eq hL hg0, degreeOf_mul_eq hY hf0, e] at hg
      omega
    have hr := congrArg r hg
    rw [map_mul, map_mul, hy, hl, h, ← hg] at hr
    exact hg0 (ih _ hlt hgP (mul_left_cancel₀ hL hr) rfl)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma degree_L {x y : σ} (h : x ≠ y) (a : K) :
    (X y : MvPolynomial σ K).degreeOf x < (X x - C a * X y).degreeOf x := by
  classical
  have hmem : Finsupp.single x 1 ∈ (X x - C a * X y).support := by
    have hne : Finsupp.single x 1 ≠ Finsupp.single y (1 : ℕ) := by
      intro he
      simpa [h.symm] using DFunLike.congr_fun he x
    simp [mem_support_iff, coeff_C_mul, coeff_X, Ne.symm hne]
  rw [degreeOf_X_of_ne h]
  apply Nat.succ_le_iff.mp
  simpa using monomial_le_degreeOf x hmem

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma scale {w : σ → ℕ} {B : ℕ} (hf : Homog (fun i => (w i : ℝ)) (B : ℝ) f)
    (t : σ → K) (c : MvPolynomial σ K) :
    aeval (fun i => C (t i) * c ^ w i) f = C (aeval t f) * c ^ B := by
  rw [as_sum f, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have he : Finsupp.weight w m = B := Nat.cast_injective (R := ℝ) <| by
    rw [← ABC.Witt.weight_natCast]; exact hf m hm
  rw [aeval_monomial, aeval_monomial, map_mul, mul_assoc, algebraMap_eq]
  simp only [mul_pow, ← pow_mul, Finsupp.prod, Finset.prod_mul_distrib,
    map_prod, map_pow, mul_comm (w _), Finset.prod_pow_eq_pow_sum]
  rw [← he, Finsupp.weight_apply]
  rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.image_zero (hf : Expands L Y V f)
    {A : Type*} [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A)
    (hv : ∀ f ∈ V, φ f = 0) : φ f = 0 := by
  induction hf with
  | zero => rw [map_zero]
  | node h _ _ ih₁ ih₂ => rw [map_add, map_add, map_mul, map_mul, hv _ h, ih₁, ih₂]; simp

variable {i : Fin 2 → σ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Expands.rename_mul {a : K}
    (hf : Expands (X (i 0) - C a * X (i 1)) (X (i 1)) V f)
    (q : MvPolynomial (Fin 2) K) :
    Expands (X (i 0) - C a * X (i 1)) (X (i 1)) V (rename i q * f) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [rename_C, C_mul' (p := f)]; exact hf.smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mul_X _ j ih =>
    rw [mul_comm _ (X j), map_mul, rename_X, mul_assoc]
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
    ·
      convert ih.mul_L.add (ih.mul_Y.smul a) using 1
      rw [← C_mul']
      ring
    · exact ih.mul_Y

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma dvd_diff (s : σ → MvPolynomial σ K) (h : ∀ i, L ∣ X i - s i)
    (g : MvPolynomial σ K) : L ∣ g - aeval s g := by
  induction g using MvPolynomial.induction_on with
  | C => rw [aeval_C, algebraMap_eq, sub_self]; exact dvd_zero _
  | add _ _ ih jh => rw [map_add, add_sub_add_comm]; exact dvd_add ih jh
  | mul_X g j ih =>
    rw [map_mul, aeval_X]
    convert dvd_add (dvd_mul_of_dvd_left ih (X j)) (dvd_mul_of_dvd_right (h j) (aeval s g)) using 1
    ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem specialization
    (hi : i 0 ≠ i 1) (w : σ → ℕ) (hw : ∀ j, w (i j) = 1) (t : σ → K)
    (hy : t (i 1) ≠ 0)
    {B : ℕ} (hv : ∀ f ∈ V, Homog (fun j => (w j : ℝ)) (B : ℝ) f)
    (hd : ∀ g, (X (i 0) - C (t (i 0) / t (i 1)) * X (i 1)) * g ∈ V → X (i 1) * g ∈ V)
    (hne : f ≠ 0) (hf : f ∈ (rename i).range)
    (hspan : f ∈ Submodule.span (rename (R := K) i).range (V : Set _)) :
    ∃ g ∈ V, aeval t g ≠ 0 := by
  classical
  by_contra! hall
  let a := t (i 0) / t (i 1)
  let l : MvPolynomial σ K := X (i 0) - C a * X (i 1)
  let s (j) := if j = i 0 then C a * X (i 1) else X j
  let c : MvPolynomial σ K := X (i 1) * C ((t (i 1))⁻¹)
  let u (j) := C (t j) * c ^ w j
  let r := aeval (R := K) (fun j => if j = i 0 then X j else u j)

  have ux : u (i 0) = C a * X (i 1) := by
    unfold u; rw [hw, pow_one]; unfold a c; rw [div_eq_mul_inv, map_mul]; ring
  have uy : u (i 1) = X (i 1) := by
    unfold u; rw [hw, pow_one]; unfold c
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hy, map_one, mul_one]
  have sx : s (i 0) = C a * X (i 1) := ite_eq_left rfl
  have sy : s (i 1) = X (i 1) := ite_eq_right hi.symm
  have rx : r (X (i 0)) = X (i 0) := by unfold r; rw [aeval_X, ite_eq_left rfl]
  have ry : r (X (i 1)) = X (i 1) := by unfold r; rw [aeval_X, ite_eq_right hi.symm, uy]
  have rl : r l = l := by
    have : r (C a) = C a := r.commutes a
    unfold l; rw [map_sub, rx, map_mul, this, ry]
  have sl : aeval s l = 0 := by
    unfold l; rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, algebraMap_eq, sx, sy, sub_self]
  have comp : (aeval s).comp r = aeval u := by
    ext1 j
    unfold r; rw [AlgHom.comp_apply, aeval_X, aeval_X]
    split
    · subst j; rw [aeval_X, sx, ux]
    · unfold u c; simp only [map_mul, aeval_C, algebraMap_eq, map_pow, aeval_X, sy]

  apply hne
  refine descent (Expands l (X (i 1)) V) r (degree_L hi a) (X_ne_zero _) ry rl ?_ ?_ ?_
  · intro g hg he
    have hs : aeval s g = 0 := by
      rw [← he, ← AlgHom.comp_apply, comp]
      exact hg.image_zero _ fun q hq => by rw [scale (hv q hq), hall q hq, map_zero, zero_mul]
    refine hg.divide hv (fun j => by positivity) hd s ?_ ?_ ?_ sl ?_ hs
    · intro j
      unfold s
      split
      · subst j
        exact (Homog.X (by simp only [hw])).C_mul a
      · exact Homog.X rfl
    · rw [aeval_X, sy]; exact X_ne_zero _
    · rw [aeval_X, sy]
      exact High.X (by simp [hw])
    · intro q hq
      rw [← sub_zero q, ← hq]
      apply dvd_diff
      intro j; unfold s
      split
      · subst j; exact dvd_refl _
      · simp
  · refine Submodule.span_induction (p := fun q _ => Expands l (X (i 1)) V q)
      (fun _ h => Expands.single h) Expands.zero
      (fun _ _ _ _ hf hg => hf.add hg) ?_ hspan
    rintro ⟨_, q, rfl⟩ _ _ h
    exact h.rename_mul q
  · have hr : r.comp (rename i) = rename i := by
      ext1 j
      rw [AlgHom.comp_apply, rename_X]
      exact Fin.cases rx (Fin.cases ry (fun k => Fin.elim0 k)) j
    obtain ⟨q, hq⟩ := hf
    change rename i q = f at hq
    rw [← hq, ← AlgHom.comp_apply, hr]

end OAI.NumberTheory.ABC.Effective.Line.Division
end
end

-- OAI.NumberTheory.ABC.Effective.Line.Denominator
section


noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Specialize

open ABC.Witt MvPolynomial ABC.Count ABC.Vanishing
variable {K : Type} [Field K]

section
variable {σ : Type} {w : σ → ℝ} {B d : ℝ}
variable {g h l : MvPolynomial σ K}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma low_factor (hl : Homog w d l) (hne : l ≠ 0) (hh : High w d (h - l))
    (hg : Low w B (h * g)) :
    Low w (B - d) g := by
  intro i hi
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (Finsupp.weight w) ⟨i, hi⟩
  let m := Finsupp.weight w j
  let f := keep (fun k => Finsupp.weight w k = m) g
  have hf : Homog w m f := onSupp_keep _ g
  have hfne : f ≠ 0 := support_nonempty.mp ⟨j, mem_support_keep.mpr ⟨hj, rfl⟩⟩

  have hlf : Low w m g := hmin
  have high : High w m (g - f) := by
    intro k hk
    exact lt_of_le_of_ne (hlf.sub hf.low k hk) (Ne.symm (onSupp_sub_keep _ g k hk))
  apply le_trans _ (hlf i hi)
  rw [sub_le_iff_le_add']
  by_contra! hbound
  have hlhigh : High w (d + m) (l * f) := by
    rw [show l * f = h * g - (h - l) * g - l * (g - f) by ring]
    exact ((hg.high hbound).sub (hh.mul_low hlf)).sub (hl.low.mul_high high)
  exact mul_ne_zero hne hfne (hlhigh.eq_zero (hl.mul hf).deg)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma homog_factor (hl : Homog w d l) (hne : l ≠ 0)
    (hg : Homog w B (l * g)) : Homog w (B - d) g := by
  have low := low_factor hl hne (by simp) hg.low
  have neg := low_factor (hl.scaled (-1)) hne (by simp) (hg.scaled (-1)).low
  refine Homog.of ?_ low
  intro k hk
  have le := neg k hk
  simp only [ABC.Witt.weight_smul] at le
  linarith

end

variable {p s : ℕ} [Fact p.Prime] [NeZero s]


omit [Fact p.Prime] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma homo_step {B : ℝ} {a : K} {g : WP (Fin 2) s K}
    (hg : Homog (wt p) B ((((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K))) * g)) :
    Homog (wt p) B (((X (1,0) : WP (Fin 2) s K)) * g) := by
  have hx : Homog (wt p) 1 ((X (0,0) : WP (Fin 2) s K)) := Homog.X (by simp [wt])
  have hy : Homog (wt p) 1 ((X (1,0) : WP (Fin 2) s K)) := Homog.X (by simp [wt])
  have hne : ((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K)) ≠ 0 := by
    intro eq
    apply_fun aeval (fun i => if i.1 = 0 then (1 : K) else 0) at eq
    simp at eq
  simpa using hy.mul (homog_factor (hx.sub (hy.C_mul a)) hne hg)

variable {a : K} {c : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma denominator (e : ℕ) :
    powX p e (pull c (((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K)))) =
      C (W.base (c 0 0) - a * W.base (c 1 0)) * ((X (0,0) : WP (Fin 2) s K)) ^ e +
      C (W.base (c 0 1) - a * W.base (c 1 1)) * ((X (1,0) : WP (Fin 2) s K)) := by
  rw [powX, waeval_pull, map_sub, map_mul, waeval_C, waeval_X, waeval_X]
  dsimp only
  rw [← W.base_apply, ← W.base_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
    W.base_map, base_wx, algebraMap_eq, map_sub]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma loss_step_aux {e : ℕ} (he : 0 < e)
    (ha : W.base (c 0 1) - a * W.base (c 1 1) ≠ 0)
    {w : Fin 2 × Fin s → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : 0 < w (0, 0)) (hy : w (1, 0) = 0)
    {g : WP (Fin 2) s K} {B : ℝ}
    (hg : Low w B (powX p e (pull c ((((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K))) * g)))) :
    Low w B (powX p e (pull c (((X (1,0) : WP (Fin 2) s K)) * g))) := by
  rw [map_mul, map_mul, denominator] at hg
  have hl : Homog w 0 (C (W.base (c 0 1) - a * W.base (c 1 1)) * ((X (1,0) : WP (Fin 2) s K))) :=
    (Homog.X hy).C_mul _
  rw [map_mul, map_mul]
  refine Low.mul_left ?_ hw
  rw [← sub_zero B]
  refine low_factor hl (mul_ne_zero (C_ne_zero.mpr ha) (X_ne_zero _)) ?_ hg
  rw [add_sub_cancel_right]
  have hxpow : High w 0 (((X (0,0) : WP (Fin 2) s K)) ^ e) := by simpa using (High.X (R := K) hx).pow he
  exact hxpow.C_mul _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma loss_step {ι : Type}
    {c : ι → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
    (ha : ∀ i, W.base (c i 0 1) - a * W.base (c i 1 1) ≠ 0)
    {g : WP (Fin 2) s K} {ε D L : ℝ}
    (hg : Loss p ε D L c ((((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K))) * g)) :
    Loss p ε D L c (((X (1,0) : WP (Fin 2) s K)) * g) := by
  intro i
  constructor
  · rw [← powX_one (p := p) (pull (c i) _)]
    refine loss_step_aux Nat.one_pos (ha i) xWt_nonneg
      (by simp [xWt, wt]) (by simp [xWt]) ?_
    rw [powX_one]
    exact (hg i).1
  · intro e he hep
    exact loss_step_aux he (ha i) xBase_nonneg (by simp [xBase]) (by simp [xBase])
      ((hg i).2 _ he hep)

end OAI.NumberTheory.ABC.Effective.Line.Specialize
end
end

-- OAI.NumberTheory.ABC.Effective.Line.Specialization
section


noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Specialize

open ABC.Witt ABC.Vanishing ABC.Count MvPolynomial Filter

variable {K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
  {c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε : ℝ} {T : ℕ}



variable (c ε) in

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def forms (B D L : ℕ) : Submodule K (WP (Fin 2) s K) where
  carrier := {f | Homog (wt p) B f ∧ Loss p ε D L c f}
  zero_mem' := ⟨Homog.zero, Loss.zero⟩; add_mem' h g := ⟨h.1.add g.1, Loss.add h.2 g.2⟩
  smul_mem' a _ h := ⟨h.1.smul a, by rw [← C_mul']; exact Loss.mul_left h.2 _⟩

variable {B D L : ℕ} {f : WP (Fin 2) s K}

omit [Fact p.Prime] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Y_base : ((X (1, 0) : (WP (Fin 2) s K))) ∈ (Span.base (Fin 2) s K) :=
  ⟨X 1, rename_X _ _⟩

omit [Fact p.Prime] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma Y_deg (r : ℕ) : Homog (wt p) r (((X (1, 0) : (WP (Fin 2) s K)))^r) := by
  have h : Homog (wt p) 1 ((X (1, 0) : (WP (Fin 2) s K))) := Homog.X (by simp [wt])
  simpa only [mul_one] using h.pow r

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma product {l : List (WP (Fin 2) s K)} {n : ℕ} (hn : n ≤ l.length)
    (h : ∀ g ∈ l, g ∈ forms c ε B D L) :
    l.prod ∈ forms c ε (l.length * B) (n * D) (n * L) := by
  constructor
  · clear hn n
    induction l with
    | nil =>
      rw [List.prod_nil, List.length_nil, zero_mul, Nat.cast_zero]
      exact Homog.one rfl
    | cons g l ih =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, List.length_cons, add_comm _ 1, add_mul, one_mul, Nat.cast_add]
      exact h.1.1.mul (ih h.2)
  · rw [Nat.cast_mul, Nat.cast_mul]
    exact Loss.list_prod_of_le (fun g hg => (h g hg).2) hn

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma pad {d : ℕ} (h : f ∈ forms c ε d D L) (hd : d ≤ B) :
    ((X (1, 0) : (WP (Fin 2) s K))) ^ B * f ∈ Submodule.span (Span.base (Fin 2) s K) (forms c ε B D L : Set (WP (Fin 2) s K)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr]
  have hm : ((X (1, 0) : (WP (Fin 2) s K))) ^ r * f ∈ forms c ε (d + r) D L := by
    refine ⟨?_, Loss.mul_left h.2 _⟩
    rw [Nat.cast_add, add_comm]
    exact (Y_deg r).mul h.1
  rw [pow_add, mul_assoc]
  exact Submodule.smul_mem _
    (⟨((X (1, 0) : (WP (Fin 2) s K))) ^ d, pow_mem Y_base d⟩ : (Span.base (Fin 2) s K)) (Submodule.subset_span hm)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def slot (p : ℕ) (i : Fin 2 × Fin s) := p ^ i.2.val

omit [NeZero s] [Fact p.Prime] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma slot_cast : (fun i : Fin 2 × Fin s => (slot p i : ℝ)) = wt p :=
  funext fun _ => Nat.cast_pow _ _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma generator [CharP K p]
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * ((p ^ (s - 1) : ℕ))) ((T+2) * ((p ^ (s - 1) : ℕ))) ((p ^ (s - 1) : ℕ)))
    (m : Fin 2 × Fin s →₀ ℕ) (hm : Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1))
    (j : Fin 2 × Fin s) :
    ∃ n : ℕ, ((X (1, 0) : (WP (Fin 2) s K))) ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈
      forms c ε ((T+1) * ((p ^ (s - 1) : ℕ))) ((T+2) * ((p ^ (s - 1) : ℕ))) (2*((p ^ (s - 1) : ℕ))) := by
  refine ⟨Finsupp.weight (slot p) m, ?_, ?_⟩
  · have hpow : Homog (wt p) ((p ^ (s - 1) : ℕ)) ((X j : (WP (Fin 2) s K)) ^ (p ^ (s-1-j.2.val))) := by
      have hx : Homog (wt p) ((p : ℝ) ^ j.2.val) (X j : (WP (Fin 2) s K)) := Homog.X rfl
      have hh := hx.pow (p ^ (s-1-j.2.val))
      rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel (by omega)] at hh
      simpa only [Nat.cast_pow] using hh
    convert ((Y_deg _).mul hpow).mul (hf.1.invDeriv m) using 1
    rw [← ABC.Witt.weight_natCast, slot_cast]
    push_cast
    ring
  · exact Loss.mul_left ((hf.2.invDeriv hc m).mono (by push_cast; linarith only [hm])) _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma exists_base [CharP K p] [PerfectRing K p]
    (hs : Span.Identity (Fin 2) s T p)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * ((p ^ (s - 1) : ℕ))) ((T+2) * ((p ^ (s - 1) : ℕ))) ((p ^ (s - 1) : ℕ))) (hne : f ≠ 0) :
    ∃ (n : ℕ) (g : (WP (Fin 2) s K)), let b := p^n * ((T+2) * ((p ^ (s - 1) : ℕ)))
      g ≠ 0 ∧ g ∈ (Span.base (Fin 2) s K) ∧
      g ∈ Submodule.span (Span.base (Fin 2) s K) (forms c ε b b (p^n * (2*((p ^ (s - 1) : ℕ)))) : Set (WP (Fin 2) s K)) := by
  obtain ⟨n, g, hg, hgbase, hgspan⟩ :=
    hs 1 _ hne (by simpa only [Nat.cast_mul, Nat.cast_pow] using hf.1.deg)
      (generator hc hf) (T+1)
  let b := p^n * ((T+2) * ((p ^ (s - 1) : ℕ)))
  refine ⟨n, ((X (1, 0) : (WP (Fin 2) s K)))^b * g, mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hg,
    mul_mem (pow_mem Y_base _) hgbase, ?_⟩
  refine Submodule.span_induction (p := fun h _ =>
    ((X (1, 0) : (WP (Fin 2) s K)))^b * h ∈ Submodule.span (Span.base (Fin 2) s K) (forms c ε b b (p^n * (2*((p ^ (s - 1) : ℕ)))) : Set (WP (Fin 2) s K)))
    ?_ ?_ ?_ ?_ hgspan
  · rintro _ ⟨l, hl, hlo, hhi, rfl⟩
    exact pad (product hlo hl) (by
      unfold b
      rw [← mul_assoc, mul_comm _ (T+1), ← mul_assoc, mul_comm _ (T+2)]
      exact Nat.mul_le_mul_right _ hhi)
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a _ _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hx

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma nonvanishing_of_base
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0)
    (hne : f ≠ 0) (hf : f ∈ (Span.base (Fin 2) s K))
    (hspan : f ∈ Submodule.span (Span.base (Fin 2) s K) (forms c ε B D L : Set (WP (Fin 2) s K))) :
    ∃ g ∈ forms c ε B D L, waeval z g ≠ 0 := by
  refine Division.specialization (i := fun i => (i, 0)) (B := B)
    (by simp) (slot p) (by simp [slot]) _ hz ?_ ?_ hne hf hspan
  · rw [slot_cast]
    exact fun _ h => h.1
  · exact fun _ h => ⟨homo_step h.1, loss_step ha h.2⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma conclude [CharP K p] [PerfectRing K p]
    (count : AuxBound) (span : Span.Identity (Fin 2) s T p) (restore : Restore)
    (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hlog : 40 ≤ ε * Real.log s) (hs : 2 ≤ s) (hT : s^6 ≤ T)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0) :
    ∃ g, TargetGood ε (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) c g ∧ waeval z g ≠ 0 := by
  have hcast : ((T * ((p ^ (s - 1) : ℕ)) : ℕ) : ℝ) = T * (p : ℝ) ^ (s-1) := by simp
  obtain ⟨q, hq, hhomog, hstrong⟩ :=
    count hcast (le_trans (by norm_num) hlog) hs hT hε hε' c
  have hforms : q ∈ forms c ε (T * ((p ^ (s - 1) : ℕ))) ((T+2)*((p ^ (s - 1) : ℕ))) ((p ^ (s - 1) : ℕ)) := by
    refine ⟨hhomog, ?_⟩
    have loss : Loss p ε (T * ((p ^ (s - 1) : ℕ)) : ℕ) 0 c q := fun i => start_loss (hstrong i)
    rw [add_mul, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
    simpa only [zero_add] using loss.raise hε.le (Nat.cast_nonneg ((p ^ (s - 1) : ℕ)))
  obtain ⟨n, h, hne, hb, hspan⟩ := exists_base span hc hforms hq
  obtain ⟨g, ⟨hg, hl⟩, heval⟩ := nonvanishing_of_base z hz ha hne hb hspan
  have hnum : 12 * (s : ℝ) ≤ ε * (T+2 : ℕ) := calc
    _ ≤ (ε * (s : ℝ)) * s := mul_le_mul_of_nonneg_right
      ((by norm_num : (12 : ℝ) ≤ 40).trans (hlog.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) hε.le))) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← sq]
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
        (hT.trans (Nat.le_add_right T 2))
  apply restore (n := n) hnum hc _ _ heval
  · simpa only [Nat.cast_mul, Nat.cast_pow] using hg.deg
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem reduction (count : AuxBound)
    (span : ∀ s T : ℕ, ∀ [NeZero s],
      ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p)
    (restore : Restore) :
    Nonvanishing := by
  intro ε s T _ hε hε' hlog hs hT
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  filter_upwards [span s T] with p hp
  intro _ K _ _ _ c hc x y hy ha
  exact conclude count hp restore hε hε' hlog hs (by omega) hc ![x,y] hy ha

end OAI.NumberTheory.ABC.Effective.Line.Specialize
end
end

-- OAI.NumberTheory.ABC.Effective.Line.Nonvanishing
section


namespace OAI.NumberTheory.ABC.Effective.Line

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem nonvanishing : Nonvanishing := by
  refine Specialize.reduction ABC.Count.auxBound ?_ restore
  intro s T _
  exact (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
    (fun _ h => Span.identity h)

end OAI.NumberTheory.ABC.Effective.Line
end
