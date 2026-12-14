import Conjectures.Erdos.P943.Part004

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P943.

-- From the 4.36.0 mathematical port, Part075Target.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Vanishing.Statement
section

/-!
# Simultaneous vanishing in Witt coordinates: stability and targets

§§3.2 and 3.4 of “Witt jets, the abc conjecture, and uniform heights on marked curves”.

* `StabilityLemma` is the loss estimate for divisibility under translation.
* `TargetLemma` is the form of `wit:target` needed in §4. Together with
  `StabilityLemma`, it gives simultaneous vanishing on power jets and
  nonvanishing at almost any desired target.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter

/-- Translation of a power, expressed via a weight on substituted variables.

For example take independent Witt variables `G`, `Z`, `Δ`, `Y` and weight charging only
* 1 for the base of `G`,
* `e*s*p^j` for slot `j` of `Δ`.

Then `Low w b` on the result says that through Δ-weight `d`, divisibility in the base of G has
order ≥ `b - e*s*d`. We use `e*s` instead of `e+s-1`, which suffices. -/
def StabilityLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {R σ : Type} [CommRing R] [CharP R p]
    {w : σ → ℝ}, (∀ i, 0 ≤ w i) →
    ∀ {e : ℕ}, 0 < e → e < p →
    ∀ {b : ℝ} {f : WP (Fin 2) s R}, Low xBase b (powX p e f) →
    ∀ {G Z Δ Y : W p s (MvPolynomial σ R)}, Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e * Z + Δ, Y] f)

section
variable {s : ℕ} [NeZero s] {R ι : Type*} [CommRing R]

/-- Directional properties of the target polynomial, stated *after* pullback to that
direction's coordinate system. Compared to `Strong`, the allowances have loosened
to pay for differentiation (and we keep only exponents `e<p`).

Given the second condition, stability gives the order
`((e-1)/2 - 2*ε*e)*D` through Δ-weight `ε*D/(2*s)`. -/
def DirGood (p : ℕ) [Fact p.Prime] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε) * D) f ∧ ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((((e : ℝ) - 1)/2 - (3/2) * ε * e) * D) (powX p e f)

/-- Overall degree and directional properties of target polynomial. -/
def TargetGood {p : ℕ} [Fact p.Prime] (ε D : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i, DirGood p ε D (pull (c i) f)
end

/-- Bound for number of bad bases of ratios. -/
def zBad (s T₀ : ℕ) : ℕ := (8*T₀)^(2^s)

/-- Auxiliary polynomial at a prescribed point. Specializing to the prime field incurs no
field extension. We group bad points by ratio of base slots; apart from at most `zBad s T₀`
ratios, the target polynomial can be produced at any scale divisible by `T₀`. -/
def TargetLemma : Prop :=
  ∀ {s T₀ : ℕ} [NeZero s] {ε : ℝ} {ι : Type} [Fintype ι],
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T₀ →
    0 < ε → ε ≤ 1/100 → 2 * (s : ℝ) ≤ ε * T₀ →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : ι → Matrix (Fin 2) (Fin 2) (W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s K), c i * d = 1) →
        ∃ S : Finset K, S.card ≤ zBad s T₀ ∧
          ∀ x y : W p s K, y.slot 0 ≠ 0 → x.slot 0 / y.slot 0 ∉ S →
          ∀ T : ℕ, T₀ ∣ T →
            ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0

end OAI.NumberTheory.ABC.Vanishing

end
end
end

-- OAI.NumberTheory.ABC.Vanishing.Shear
section

/-!
# A coefficient identity for monomial substitution

Multiplying each indeterminate by a power of one fixed indeterminate
is injective on monomials. We'll use this in the proof of the stability
lemma for divisibility-after-power-substitution.
-/

section

namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial

noncomputable section

namespace Shear

variable {σ R : Type*} [CommSemiring R] (b : σ) (r : σ → ℕ)

/-- How the substitution changes a monomial. -/
def move (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m + Finsupp.single b (Finsupp.weight r m)

lemma move_injective : Function.Injective (move b r) := by
  intro m n h
  unfold move at h
  have h' := congrArg (Finsupp.weight r) h
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul,
    ← mul_one_add, ← mul_one_add] at h'
  have hm := mul_right_cancel₀ (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) h'
  rw [hm] at h
  exact add_right_cancel h

/-- Shear multiplies each variable `X i` by `X b ^ r i`. -/
def send : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b ^ r i * X i

@[simp] lemma send_X (i : σ) : send b r (X i : MvPolynomial σ R) = X b ^ r i * X i :=
  aeval_X _ _

lemma send_monomial (m : σ →₀ ℕ) (x : R) :
    send b r (monomial m x) = monomial (move b r m) x := by
  rw [send, aeval_monomial]
  simp_rw [mul_pow, ← pow_mul']
  rw [Finsupp.prod_mul, mul_comm _ (m.prod (fun i k => X i ^ k)),
    ← mul_assoc, algebraMap_eq, ← monomial_eq]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rfl

lemma coeff_move_send (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (send b r f).coeff (move b r m) = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [send_monomial, coeff_monomial, (move_injective b r).eq_iff]
  | add _ _ hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]


end Shear
end
end OAI.NumberTheory.ABC.Vanishing

end
end

-- OAI.NumberTheory.ABC.Vanishing.Stability
section

/-!
# Divisibility under translation

Here we prove `wit:stability` from §3.2 of “Witt jets, the abc conjecture, and
uniform heights on marked curves”. The result is `Stability.translation`,
over any coefficient ring of characteristic p, with a convenient
specialization `stability` (see `Statement`).

Assume `f(G^e,Y)` has order ≥ b in the base slot G₀.

* Then so does `f(G^e Z,Y)` with a new Witt variable Z. Rather than argue
  by density, substitute Z ← [Z₀]^e · (1,Z₁,Z₂,...). This is injective on
  monomials (cf. `Shear`), preserves G₀-order and makes Z into an e-th power
  by nilpotent lifting.
* Now in `f(G^e Z + Δ,Y)`, give slot j of Δ weight k p^j for k ≥ e+s−1.
  The substitution Δ ← [G₀]^k Δ is again injective on monomials, adding
  the Δ cost to G₀-order. Since G^e divides [G₀]^k at Witt length s, the
  resulting perturbation can be absorbed in the factor Z (using the previous
  step first, to avoid truncating and extracting roots here).
* Specialize the result at any Witt vectors of polynomials respecting
  these weight lower bounds.
-/

namespace OAI.NumberTheory.ABC.Vanishing

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

noncomputable section

namespace Stability

/-! ## Preliminaries -/

variable {p s e k : ℕ} {R : Type*} [Fact p.Prime] [NeZero s] [CommRing R]

section
variable [CharP R p]

/-- Extracting a root at base 1, by nilpotent lifting. -/
lemma root (he : ¬ p ∣ e) (x : W p s R) (hx : W.base x = 1) :
    ∃ u, u ^ e = x := by
  let P := Polynomial.X ^ e - Polynomial.C x
  have hi : IsNilpotent (Polynomial.aeval (1 : W p s R) P) :=
    ⟨s, W.pow_s_eq_zero (by simp [P, hx])⟩
  have hd : IsUnit (Polynomial.aeval (1 : W p s R) (Polynomial.derivative P)) := by
    rw [W.isUnit_iff]
    simpa [P, Polynomial.derivative_X_pow] using
      (CharP.isUnit_natCast_iff (R := R) Fact.out).mpr he
  obtain ⟨r, ⟨_, hr⟩, _⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hi hd
  exact ⟨r, by simpa [P, sub_eq_zero] using hr⟩

lemma dvd_teich_power (G : W p s R) (hk : s + e ≤ k + 1) :
    G ^ e ∣ W.teich (W.base G) ^ k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)

end

variable {σ : Type*}

lemma low_of_shear {r : σ → ℕ} {w v : σ → ℝ} {b : σ} {P : MvPolynomial σ R} {d : ℝ}
    (hw : ∀ i, w i = v i + r i * v b) (h : Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove : Shear.move b r m ∈ (Shear.send b r P).support := by
    exact mem_support_iff.mpr ((Shear.coeff_move_send b r P m).trans_ne (mem_support_iff.mp hm))
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move, map_add, Finsupp.weight_single, nsmul_eq_mul,
    show w = v + (v b) • fun i => (r i : ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add, Witt.weight_smul, Witt.weight_natCast, mul_comm]

omit [NeZero s] in
lemma map_wx_same (b : σ × Fin s) {r : σ × Fin s → ℕ}
    (i : σ) (h : ∀ j, r (i, j) = 0) :
    W.map (Shear.send (R := R) b r) (wx (p := p) i) = wx i :=
  W.ext fun j => by rw [W.slot_map, slot_wx, Shear.send_X, h, pow_zero, one_mul]

omit [NeZero s] in
lemma algHom_binary {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g : A →ₐ[R] B) (x y : W p s A) (f : WP (Fin 2) s R) :
    g (waeval ![x, y] f) = waeval ![W.map g x, W.map g y] f := by
  rw [algHom_waeval]
  exact waeval_congr (fun i => by fin_cases i <;> rfl) f

variable {w : σ → ℝ} {b : ℝ} {f : WP (Fin 2) s R}

lemma on_power (hw : ∀ i, 0 ≤ w i) (hf : Low xBase b (powX p e f))
    (G Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e, Y] f) := by
  have h : Low w b (waeval ![G, Y] (powX p e f)) := by
    refine Low.aeval hf ?_
    intro i
    unfold xBase
    split
    · subst i
      exact hG
    · exact Low.any hw
  rwa [waeval_powX] at h

/-! ## The four formal variables, and their weight -/

inductive Var | g | z | δ | y
open Var

def cost (p k : ℕ) : Var × Fin s → ℝ
  | (g, j) => if j.val = 0 then 1 else 0
  | (δ, j) => k * (p:ℝ)^j.val
  | _ => 0

omit [NeZero s] in
lemma cost_nonneg (p k : ℕ) (i : Var × Fin s) : 0 ≤ cost p k i := by
  unfold cost
  split <;> positivity

def pack {A : Type*} (G Z Δ Y : A) : Var → A
  | g => G
  | z => Z
  | δ => Δ
  | y => Y

lemma specialize (hw : ∀ i, 0 ≤ w i)
    {P : WP Var s R} (hP : Low (cost p k) b P)
    (G Z Δ Y : W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval (pack G Z Δ Y) P) := by
  refine Low.aeval hP ?_
  rintro ⟨i, j⟩
  cases i with
  | g =>
    change Low w (if j.val = 0 then 1 else 0) (G.slot j)
    split
    · rw [show j = 0 from Fin.ext (by assumption)]
      exact hG
    · exact Low.any hw
  | δ => exact hΔ j
  | _ => exact Low.any hw

lemma low_g : Low (cost p k) 1 (W.base (wx (p := p) (s := s) (R := R) g)) := by
  rw [base_wx]
  exact Low.X (by simp [cost])

/-! ## First shear: adding Z as a factor -/

/-- Multiply by powers of Z₀, sending Z to an e-th power. -/
def rZ (p e : ℕ) : Var × Fin s → ℕ
  | (z, j) => if j.val = 0 then e - 1 else e*p^j.val
  | _ => 0

variable [CharP R p]

lemma z_root (he : ¬ p ∣ e) :
    ∃ v : W p s (WP Var s R),
      W.map (Shear.send (z, 0) (rZ p e)) (wx z) = v ^ e := by
  let U : W p s (WP Var s R) := W.mk fun j => if j.val = 0 then 1 else X (z, j)
  obtain ⟨u, hu⟩ := root he U (by simp [W.base_apply, U])
  refine ⟨W.teich (X (z, 0)) * u, ?_⟩
  rw [mul_pow, ← map_pow, hu]
  refine W.ext fun j => ?_
  rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
  by_cases hj : j.val = 0
  · have he' : 0 < e := Nat.pos_of_ne_zero fun hz => he (hz ▸ dvd_zero p)
    rw [show j = 0 from Fin.ext hj]
    simp [rZ, U, ← pow_succ, Nat.sub_add_cancel he']
  · simp [rZ, U, hj]

lemma formal_factor (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p 0) b (waeval (p := p) ![wx (R := R) g ^ e * wx z, wx y] f) := by
  -- Z₀ has weight zero, so this shear does not change orders.
  apply low_of_shear (r := rZ p e) (b := (z, 0)) (v := cost p 0)
  · intro i
    rw [show cost p 0 (z, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv⟩ := z_root (s := s) (R := R) he
  rw [algHom_binary, map_mul, map_pow, hv, ← mul_pow, map_wx_same _ g (fun _ => rfl)]
  apply on_power (cost_nonneg _ _) hf
  rw [map_mul]
  exact low_g.mul_right (cost_nonneg _ _)

lemma on_product (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    (hw : ∀ i, 0 ≤ w i) (G Z Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e * Z, Y] f) := by
  have h := specialize hw (formal_factor he hf) G Z 0 Y hG
    (fun j => by rw [W.slot_zero]; exact Low.zero)
  rwa [algHom_binary, map_mul, map_pow, map_waeval_wx, map_waeval_wx, map_waeval_wx] at h

/-! ## Second shear: adding the perturbation -/

def rΔ (p k : ℕ) : Var × Fin s → ℕ
  | (δ, j) => k*p^j.val
  | _ => 0

lemma shear_dvd (hk : s + e ≤ k + 1) :
    wx (p := p) (s := s) (R := R) g ^ e ∣
      W.map (Shear.send (g, 0) (rΔ p k)) (wx δ) := by
  have h : W.map (Shear.send (g, 0) (rΔ p k)) (wx (p := p) (s := s) (R := R) δ) =
      W.teich (W.base (wx (p := p) (s := s) (R := R) g)) ^ k * wx δ := by
    rw [← map_pow]
    refine W.ext fun j => ?_
    rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
    rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_teich_power _ hk) _

lemma formal_translation (hk : s + e ≤ k + 1)
    (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p k) b (waeval (p := p) ![wx (R := R) g ^ e * wx z + wx δ, wx y] f) := by
  apply low_of_shear (r := rΔ p k) (b := (g, 0)) (v := cost p 0)
  · rintro ⟨i, j⟩
    cases i <;> simp [cost, rΔ]
  obtain ⟨v, hv⟩ := shear_dvd (p := p) (R := R) hk
  rw [algHom_binary, map_add, map_mul, map_pow, map_wx_same _ g (fun _ => rfl), hv,
    ← mul_add]
  exact on_product he hf (cost_nonneg _ _) _ _ _ low_g

/-- Power divisibility under translation (`wit:stability`). Here `k = e+s−1` suffices. -/
theorem translation (hw : ∀ i, 0 ≤ w i)
    (hk : s + e ≤ k + 1) (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    {G Z Δ Y : W p s (MvPolynomial σ R)} (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval ![G ^ e * Z + Δ, Y] f) := by
  have h := specialize hw (formal_translation hk he hf) G Z Δ Y hG hΔ
  rwa [algHom_binary, map_add, map_mul, map_pow, map_waeval_wx, map_waeval_wx,
    map_waeval_wx, map_waeval_wx] at h

end Stability

/-- Power divisibility under translation (convenient parameters for §4). -/
theorem stability : StabilityLemma := by
  intro p s _ _ R σ _ _ w hw e he hep b f hf G Z Δ Y hG hΔ
  have hk : s + e ≤ e*s + 1 := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    simp only [Nat.succ_eq_add_one, add_mul, mul_add, mul_one, one_mul]
    omega
  exact Stability.translation hw hk (Nat.not_dvd_of_pos_of_lt he hep) hf hG
    (by rwa [Nat.cast_mul])

end

end OAI.NumberTheory.ABC.Vanishing

end

-- OAI.NumberTheory.ABC.Vanishing.Extract
section

/-!
# A coefficient-extraction transform

We use the same transform twice in the proof of `TargetLemma`: once to take
a coefficient after scaling by a formal variable, and once for invariant
differentiation with a scale factor. We develop basic formulas here,
including compatibility with linear change (`pull_extract`),
dehomogenization (`exists_slice`) and evaluation (`waeval_scaledDiff`).

The first use avoids enlarging the field to get a nonzero restriction.
A nonzero f remains nonzero under the substitution (Unitriangular,U): specialize
to U = Y, T = X/Y over the fraction field. So for some monomial n the
slice `[U^n] f(UX,UY)` is nonzero on the chart (T,1).
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] {σ ι τ R : Type*} [CommRing R]
variable (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R))
variable (m : σ →₀ ℕ) (f : WP ι s R)

/-- Extract coefficient m in f(uX + δ). -/
def extract : WP ι s R :=
  coeffL m (waeval (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (wx i) +
    W.map (rename Sum.inl) (δ i)) f)

lemma waeval_extract (x : ι → W p s R) :
    waeval x (extract u δ m f) =
      (waeval (fun i => u * W.map C (x i) + δ i) f).coeff m := by
  let g := aeval (R := R) (Sum.elim (X (σ := σ)) (fun i : ι × Fin s => C ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL_coeff, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) : W.map g (W.map (rename Sum.inl) y) = y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    exact aeval_X_left_apply _
  refine congrArg (fun q => AddMonoidAlgebra.coeff q m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show W.map g (W.map (rename Sum.inr) (wx i)) = W.map C (x i) from
    W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]

lemma waeval_extract_poly (x : ι → W p s (MvPolynomial τ R)) :
    waeval x (extract u δ m f) =
      coeffL m (waeval
        (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (x i) +
          W.map (rename Sum.inl) (δ i)) f) := by
  let g := aeval (R := R) (Sum.elim (X ∘ Sum.inl)
    (fun i : ι × Fin s => rename (Sum.inr (α := σ)) ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) :
      W.map g (W.map (rename Sum.inl) y) = W.map (rename Sum.inl) y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    conv_rhs => rw [W.slot_map, rename_eq_aeval]
    rfl
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show
    W.map g (W.map (rename Sum.inr) (wx i)) = W.map (rename Sum.inr) (x i) from
      W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]

lemma pull_extract (c : Matrix (Fin 2) (Fin 2) (W p s R))
    {δ η : Fin 2 → W p s (MvPolynomial σ R)}
    (h : (c.map (W.map C)).mulVec η = δ) (f : WP (Fin 2) s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]

/-! ## Scaling and dehomogenization -/

variable (p)

/-- Restriction to the chart `(T,1)`. -/
def affine : WP (Fin 2) s R →ₐ[R] WP Unit s R :=
  waeval (p := p) ![wx (), 1]

/-- Extract a coefficient after scaling by a formal Witt variable. -/
def slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) : WP (Fin 2) s R :=
  extract (wx (p := p) ()) 0 n f

lemma pull_slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R)
    (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    pull c (slice p n f) = slice p n (pull c f) :=
  pull_extract _ _ _ (Matrix.mulVec_zero _) f

private abbrev Split (s : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial ((Unit × Fin s) ⊕ (Unit × Fin s)) R

/-- Some slice survives restriction to (T,1).
This substitutes for choosing a favorable scaling over an infinite field. -/
lemma exists_slice [NeZero s] [IsDomain R] [CharP R p]
    {f : WP (Fin 2) s R} (hf : f ≠ 0) :
    ∃ n, affine p (slice p n f) ≠ 0 := by
  let U : W p s (Split s R) := W.map (rename Sum.inl) (wx ())
  let T : W p s (Split s R) := W.map (rename Sum.inr) (wx ())
  let P := waeval ![U * T, U] f
  have hP : P ≠ 0 := by
    let L := FractionRing (WP (Fin 2) s R)
    let g := IsScalarTower.toAlgHom R (WP (Fin 2) s R) L
    have inj : Function.Injective g := IsFractionRing.injective _ _
    let y := W.map g (wx (p := p) 1)
    have hy : IsUnit y := by
      rw [W.isUnit_iff, W.base_map, base_wx]
      exact (inj.ne (X_ne_zero _)).trans_eq (map_zero g) |>.isUnit
    obtain ⟨t, ht⟩ := hy.dvd (a := W.map g (wx 0))
    let φ : Split s R →ₐ[R] L := aeval (Sum.elim (fun i => y.slot i.2) (fun i => t.slot i.2))
    have hu : W.map φ U = y := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have ht' : W.map φ T = t := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have he : φ P = g f := by
      unfold P
      rw [algHom_waeval, algHom_eq_waeval p g]
      refine waeval_congr (Fin.forall_fin_two.mpr ⟨?_, hu⟩) f
      rw [Matrix.cons_val_zero, map_mul, hu, ht', ht]
    intro h
    apply inj.ne hf
    rw [← he, h, map_zero, map_zero]
  by_contra! h
  apply hP
  refine ext_coeffL fun n => ?_
  rw [map_zero, ← h n, affine, slice, waeval_extract_poly]
  refine congrArg (coeffL n) (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp [U, T]
  · simp [U]

/-! ## Scaling and differentiation -/

variable {p}

/-- Invariant derivative in the first variable, then scale both variables by `v`. -/
def scaledDiff (v : W p s R) (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    WP (Fin 2) s R :=
  extract (W.map C v) ![wx (), 0] n f

lemma waeval_scaledDiff (v x y : W p s R) (hy : v * y = 1)
    (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    waeval ![x, y] (scaledDiff v n f) =
      (shift (fun _ => v*x) (affine p f)).coeff n := by
  rw [scaledDiff, waeval_extract, affine, algHom_waeval]
  refine congrArg (fun q => AddMonoidAlgebra.coeff q n)
    (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp
  · simp [← map_mul, hy]

end OAI.NumberTheory.ABC.Vanishing

end
end
end

-- OAI.NumberTheory.ABC.Vanishing.Bounds
section

/-!
# Bounds after extraction

Scaling, differentiating and the more general `extract` respect the degree bound,
with controlled losses in the two directional vanishing conditions. Stability
does the essential work on the power condition. We budget the losses with
`WithLoss`: zero loss at the start from the conditions in `Count.Strong`, and
at the end `DirGood` if the loss fits.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R]
variable {d : ℝ} {f : WP (Fin 2) s R}

/-! ## Degree -/

private lemma degree_left {τ : Type} (w : τ → ℝ) (x : W p s (MvPolynomial σ R)) :
    WDeg (Sum.elim 0 w) 0 (W.map (rename Sum.inl) x) := by
  intro j
  rw [zero_mul, W.slot_map]
  have h : Deg 0 0 (x.slot j) := fun m _ => (Witt.weight_zero m).le
  exact h.rename fun _ => le_rfl

lemma deg_extract {ι : Type} {f : WP ι s R} (hf : Deg (wt p) d f)
    (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R)) (m : σ →₀ ℕ) :
    Deg (wt p) d (extract u δ m f) := by
  rw [extract, ← sub_zero d, ← Witt.weight_zero m]
  refine (hf.waeval_wt (fun i => ?_)).coeffL m
  refine WDeg.add ?_ ((degree_left _ _).mono zero_le_one)
  rw [← zero_add (1 : ℝ)]
  refine (degree_left _ _).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Deg.X le_rfl

lemma deg_affine (hf : Deg (wt p) d f) : Deg (wt p) d (affine p f) :=
  hf.waeval_wt (Fin.forall_fin_two.mpr ⟨WDeg.wx, WDeg.one.mono zero_le_one⟩)

/-! ## One extraction step -/

variable {w : σ → ℝ}

omit [Fact p.Prime] in
lemma low_waeval (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} (hx : WLow w 1 (x 0)) :
    Low w d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  by_cases h : i = 0
  · subst i
    simpa [xWt, wt] using hx j
  · rw [xWt, ite_eq_right h]
    exact Low.any hw

private lemma low_left {τ : Type} {x : W p s (MvPolynomial σ R)}
    {v : τ → ℝ} (hx : WLow w d x) :
    WLow (Sum.elim w v) d (W.map (rename Sum.inl) x) := by
  intro j
  rw [W.slot_map]
  exact (hx j).rename fun _ => le_rfl

section

variable {u : W p s (MvPolynomial σ R)} {δ : Fin 2 → W p s (MvPolynomial σ R)}
variable {m : σ →₀ ℕ}

lemma low_extract (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    (hδ : WLow w 1 (δ 0)) :
    Low (xWt p) (d - Finsupp.weight w m) (extract u δ m f) := by
  have h : ∀ i, 0 ≤ Sum.elim w (xWt (s := s) p) i := by
    rintro (i | i)
    · exact hw i
    · change 0 ≤ xWt p i
      unfold xWt
      split
      · exact wt_nonneg _ _
      · exact le_rfl
  refine (low_waeval hf h ?_).coeffL m
  refine WLow.add ?_ (low_left hδ)
  rw [← zero_add (1 : ℝ)]
  refine (WLow.any h).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Low.X (by simp [xWt, wt])

variable [NeZero s] [CharP R p]

private lemma low_product_waeval {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} {g z Δ : W p s (MvPolynomial σ R)}
    (hx : x 0 = g^e * z + Δ) (hg : Low w 1 (W.base g)) (hΔ : WLow w (e*s) Δ) :
    Low w d (waeval x f) := by
  rw [show x = ![g^e * z + Δ, x 1] from funext (Fin.forall_fin_two.mpr ⟨hx, rfl⟩)]
  exact stability hw he hep hf hg hΔ

/-- Loss of power divisibility from extraction.
We charge `e*s` times the weight on coefficient variables, plus the G-base
weight. Then `δ 0` is small enough to apply stability *before* extraction.
Taking the desired coefficient costs `e*s` times its weight. -/
lemma low_powX_extract {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i) (hδ : WLow w 1 (δ 0)) :
    Low xBase (d - e*s * Finsupp.weight w m) (powX p e (extract u δ m f)) := by
  have hes : 0 ≤ (e:ℝ)*s := by positivity
  have h : ∀ i, 0 ≤ Sum.elim (((e:ℝ)*s) • w) (xBase (s := s)) i := by
    rintro (i | i)
    · exact mul_nonneg hes (hw i)
    · change 0 ≤ xBase i
      unfold xBase
      split <;> positivity
  rw [powX, waeval_extract_poly, ← Witt.weight_smul]
  refine (low_product_waeval he hep hf h (g := W.map (rename Sum.inr) (wx 0))
    (z := W.map (rename Sum.inl) u) (Δ := W.map (rename Sum.inl) (δ 0)) ?_ ?_ ?_).coeffL m
  · rw [Matrix.cons_val_zero, map_pow, mul_comm]
  · rw [W.base_map, base_wx, rename_X]
    exact Low.X (by simp [xBase])
  · exact low_left (by simpa using hδ.scaled hes)

end

/-! ## Tracking the losses -/

variable [NeZero s] {ε D L : ℝ}

variable (p) in
/-- Directional orders allowing a loss of `L` weight. -/
def WithLoss (ε D L : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D - L) f ∧
    ∀ e : ℕ, 0 < e → e < p →
      Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D - e*s*L) (powX p e f)

lemma start_loss (hf : Strong p ε D f) : WithLoss p ε D 0 f :=
  ⟨by rw [sub_zero]; exact hf.1, fun e he _ => by rw [mul_zero, sub_zero]; exact hf.2 e he⟩

lemma end_loss (hf : WithLoss p ε D L f)
    (hL : 0 ≤ L) (h : 2 * (s:ℝ) * L ≤ ε * D) :
    DirGood p ε D f := by
  refine ⟨hf.1.mono ?_, fun e he hep => (hf.2 e he hep).mono ?_⟩
  · have hs : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    linarith only [h, hL, mul_le_mul_of_nonneg_right hs hL]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) e)]

variable [CharP R p]

lemma loss_extract (hf : WithLoss p ε D L f) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : WLow w 1 (δ 0)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (extract u δ m f) := by
  constructor
  · rw [← sub_sub]
    exact low_extract hf.1 hw hδ
  intro e he hep
  rw [mul_add, ← sub_sub]
  exact low_powX_extract he hep (hf.2 e he hep) hw hδ

lemma loss_slice (hf : WithLoss p ε D L f) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D L (slice p n f) := by
  rw [← add_zero L, ← Witt.weight_zero n]
  exact loss_extract hf (fun _ => le_rfl) _ WLow.zero n

/-- Same loss after a linear change. Use right inverse to transform the
translation; this respects its lower bound. -/
lemma loss_pull_extract {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D L (pull c f)) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : ∀ i, WLow w 1 (δ i)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (pull c (extract u δ m f)) := by
  obtain ⟨d, hd⟩ := hc
  let η := (d.map (W.map C)).mulVec δ
  have hη : (c.map (W.map C)).mulVec η = δ := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hd,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rw [pull_extract _ _ _ hη]
  refine loss_extract hf hw u ?_ m
  unfold η Matrix.mulVec dotProduct
  refine WLow.sum fun i _ => ?_
  change WLow w 1 (W.map C (d 0 i) * δ i)
  rw [← zero_add (1 : ℝ)]
  exact WLow.map_C.mul (hδ i)

lemma loss_pull_scaledDiff {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D 0 (pull c f))
    (v : W p s R) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D (Finsupp.weight (wt p) n) (pull c (scaledDiff v n f)) := by
  rw [scaledDiff, ← zero_add (Finsupp.weight ..)]
  refine loss_pull_extract hc hf (wt_nonneg p) _ ?_ n
  exact Fin.forall_fin_two.mpr ⟨WLow.wx, WLow.zero⟩

end OAI.NumberTheory.ABC.Vanishing

end
end
end

-- OAI.NumberTheory.ABC.Vanishing.Target
section

/-!
# Simultaneous vanishing with a target

The target proposition, §3.4 (`wit:target`) in “Witt jets, the abc conjecture,
and uniform heights on marked curves”. `target_of_aux_bad` deduces
our version (`TargetLemma`) from the counting result (`Count.AuxBound`)
and the one-variable zero estimate (`Zero.BadBound`).

As in the paper:

* Get a nonzero polynomial f₀ with strong directional vanishing, by counting.
* Use the zero estimate, scaling and differentiation to get target nonvanishing.
  The differentiation costs some of both directional orders (`Bounds`).
* Take powers to accommodate larger T.

Differences:

* We only pursue the directional-power property for 1 ≤ e < p as needed.
  It is encoded as an order without perturbation in `DirGood`;
  `StabilityLemma` gives the order on jets too.
* We use index threshold P instead of τ D₀; the loss is affordable by
  2s ≤ ε T₀. We spell out sufficient numeric assumptions (see `Statement`).
* We work over the given perfect field (e.g., Fp). After a formal scaling
  and coefficient extraction (`exists_slice`) we can restrict to the
  univariate chart (t, 1) to apply the zero estimate.
  We get boundedly many bad bases of ratios instead of starting with a
  finite list and discarding points.
-/

section
namespace OAI.NumberTheory.ABC.Vanishing

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial

section Powers

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {R ι : Type*} [CommRing R]
variable {ε D : ℝ} {f : WP (Fin 2) s R}

lemma DirGood.pow (hf : DirGood p ε D f) (n : ℕ) : DirGood p ε (n*D) (f ^ n) := by
  constructor
  · rw [mul_left_comm]; exact hf.1.pow n
  intro e he hep
  rw [mul_left_comm, map_pow]
  exact (hf.2 e he hep).pow n

lemma TargetGood.pow {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (hf : TargetGood ε D c f) (n : ℕ) :
    TargetGood ε (n*D) c (f ^ n) :=
  ⟨hf.1.pow n, fun i => by rw [map_pow]; exact (hf.2 i).pow n⟩

end Powers

theorem target_of_aux_bad (aux : AuxBound) (bad : Zero.BadBound) :
    TargetLemma := by
  intro s T₀ _ ε ι _ hs hs' hT₀ hε hε' hbudget
  filter_upwards [bad s T₀] with p hp
  intro _ K _ _ _ c hc
  let P := (p:ℝ)^(s-1)
  let D : ℝ := T₀ * P
  obtain ⟨f₀, hne, hd, hstrong⟩ :=
    aux (show D = _ from rfl) hs hs' hT₀ hε hε' c

  -- Choose f surviving restriction to the chart, and get exceptional bases.
  obtain ⟨n, hn⟩ := exists_slice p hne
  let f := slice p n f₀
  have hd' : Deg (wt p) D f := deg_extract hd.deg _ _ _
  have hf i : WithLoss p ε D 0 (pull (c i) f) := by
    rw [pull_slice]
    exact loss_slice (start_loss (hstrong i)) n
  obtain ⟨S, hcard, hS⟩ := hp (affine p f) hn (deg_affine hd')
  refine ⟨S, hcard, ?_⟩

  -- At other targets, find a low-weight derivative after scaling into the chart.
  intro x y hy hxy
  obtain ⟨v, hv⟩ := ((W.isUnit_iff y).mpr hy.isUnit).exists_left_inv
  let z : Unit → W p s K := fun _ => v*x
  have hr : x.slot 0 / y.slot 0 = (z ()).slot 0 := by
    rw [div_eq_iff hy, ← W.base_apply, ← W.base_apply, ← W.base_apply, ← map_mul]
    dsimp only [z]
    rw [mul_right_comm, hv, one_mul]
  have hnot : ¬ Low (wt p) P (shift z (affine p f)) := by
    intro h
    apply hxy
    rw [hr]
    exact hS z h
  simp only [Low, OnSupp, mem_support_iff, not_forall, not_le] at hnot
  obtain ⟨m, hm, hw⟩ := hnot

  let f₁ := scaledDiff v m f
  have htarget : waeval ![x,y] f₁ ≠ 0 := by
    rw [waeval_scaledDiff _ _ _ hv]
    exact hm
  have hgood : TargetGood ε D c f₁ := by
    refine ⟨deg_extract hd' _ _ _, fun i =>
      end_loss (loss_pull_scaledDiff (hc i) (hf i) v m) (Witt.weight_nonneg (wt_nonneg p) m) ?_⟩
    unfold D
    rw [← mul_assoc ε]
    exact mul_le_mul hbudget hw.le (Witt.weight_nonneg (wt_nonneg p) m) (by positivity)

  rintro T ⟨k, rfl⟩
  refine ⟨f₁ ^ k, ?_, ?_⟩
  · rw [mul_comm T₀, Nat.cast_mul, mul_assoc]
    exact hgood.pow k
  · rw [map_pow]
    exact pow_ne_zero k htarget

end OAI.NumberTheory.ABC.Vanishing

end
end
end

-- From the 4.36.0 mathematical port, Part090Split.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Basic
section

section

namespace OAI.NumberTheory.ABC

/-- The product of the distinct prime divisors. Only positive arguments
are used in the classical abc conjecture. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Theorem A for ordinary positive integers, with one constant per
positive real exponent increment. -/
def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)

end OAI.NumberTheory.ABC

end
end

-- OAI.NumberTheory.ABC.Rational.Form
section

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ : Type} {E : ℕ}

/-- Exponent indexed by `x`, ranging from 1 through E. -/
def powIdx (x : Fin E) : ℕ := x.val + 1

lemma powIdx_pos (x : Fin E) : 0 < powIdx x := Nat.succ_pos _
lemma powIdx_le (x : Fin E) : powIdx x ≤ E := x.isLt

/-- Factorized expressions for three entries. -/
structure Form (σ : Type) (E : ℕ) where
  /-- Factors, indexed by entry and exponent respectively. -/
  g : Fin 3 → Fin E → MvPolynomial σ ℤ
  /-- Outgoing degree budgets, bounding total degree for each factor. -/
  n : Fin 3 → Fin E → ℕ
  /-- Global degree budget, bounding the sum over factors for each entry. -/
  K : ℕ
  deg : ∀ ℓ x, (g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x, powIdx x * n ℓ x ≤ K

/-- Multiplicity budget from Witt vanishing. -/
def quota (ε : ℝ) (T : ℕ) (x : Fin E) : ℕ :=
  ⌊T * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x)⌋₊

/-- Reduced multiplicity after reserving copies for separating Taylor coordinates. -/
def quota' (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota ε T x - 2 * J

namespace Form

variable (F : Form σ E) (ε : ℝ) (T J : ℕ)

/-- Polynomial for entry `ℓ`. -/
def a (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ powIdx x

/-- Degree budget per entry. -/
def k (ℓ : Fin 3) : ℕ :=
  ∑ x, powIdx x * F.n ℓ x

lemma k_le (ℓ : Fin 3) : F.k ℓ ≤ F.K := F.bound ℓ

/-- Substitution budget; reduced for the first entry. -/
def mu (ε : ℝ) (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K : ℝ) - F.k 0) * (1/2 - ε)
  else F.K

/-- Product furnishing divisibility savings for one probe block. -/
def h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ quota' ε T J x

/-- Degree budget for `h`; accounts full budget of each factor even if oversized. -/
def degH (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ∑ x, quota' ε T J x * F.n ℓ x

/-- Degree budget for multiples of `h` (degree in the complementary factor).
Allows slack for normalization at a target. -/
def L (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ⌈F.mu ε ℓ * T - F.degH ε T J ℓ⌉₊ + T

lemma T_le_L (ℓ : Fin 3) : T ≤ F.L ε T J ℓ := Nat.le_add_left _ _

/-- Probe row index, with a block for each entry. -/
abbrev Row (ε : ℝ) (T J : ℕ) : Type := Σ ℓ : Fin 3, Mon σ (F.L ε T J ℓ)

/-- Integral probe at a label point, supported in the row block `ℓ`.
Columns are Taylor coefficients through order J. -/
def S (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
    else 0

lemma S_apply (z : σ → ℤ) (ℓ : Fin 3) (r : F.Row ε T J) (j : Mon σ J) :
    F.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl

end Form

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Base
section

/-!
# The inputs at the rational end of the proof

This file fixes symbols for classical abc triples and for a minimal set of
parameters used in the finite list argument (§4). -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

/-- A primitive abc triple, with the smaller summand first. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  apos : 0 < a
  ab : a ≤ b
  add : a + b = c
  cop : a.Coprime b

namespace Triple
variable (t : Triple)

/-- Enumerate the entries from 0. -/
def val : Fin 3 → ℕ := ![t.a, t.b, t.c]

/-- Logarithmic height -/
def H : ℝ := Real.log t.c

/-- Log of the radical of the triple -/
def R : ℝ := Real.log (radical (t.a * t.b * t.c))

theorem bpos : 0 < t.b := t.apos.trans_le t.ab
theorem bc : t.b < t.c := by rw [← t.add]; exact Nat.lt_add_of_pos_left t.apos
theorem cpos : 0 < t.c := t.bpos.trans t.bc
theorem one_lt_c : 1 < t.c := lt_of_le_of_lt t.bpos t.bc
theorem H_pos : 0 < t.H := Real.log_pos (by exact_mod_cast t.one_lt_c)
end Triple

/-- Shared §4 scales. `eps` denotes ε in the auxiliary estimates, i.e.
η / 100 where η is the assumed defect in the radical.
`s` is the Witt length and `k` controls the number of digits. -/
structure Param where
  eps : ℝ
  s : ℕ
  k : ℕ
  epos : 0 < eps
  ele : eps ≤ 1 / 100
  sbig : 40 ≤ eps * Real.log s
  klim : (s : ℝ) ^ 10 ≤ k

namespace Param
variable (P : Param)

/-- Fractional agreement radius -/
def rho : ℝ := 1 / (P.s : ℝ) ^ 3

/-- Cutoff used in grouping prime powers -/
def E : ℕ := ⌈3 / P.eps⌉₊

/-- An exceptional triple above the initial height threshold -/
def Bad (t : Triple) : Prop :=
  (P.k : ℝ) ^ 3 ≤ t.H ∧ t.R ≤ (1 - 100 * P.eps) * t.H

end Param

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.BaseBounds
section

/-!
# Bounds for base parameters -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param
variable (P : Param)

theorem s_pos : 0 < (P.s : ℝ) := by
  have h := P.sbig.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) P.epos.le)
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) P.epos.le

private theorem large : 10 ^ 10 ≤ P.eps * P.s := by
  -- Split a constant off the logarithm.
  have h := Real.log_le_self (show 0 ≤ (P.s : ℝ) / 10 ^ 10 by positivity)
  rw [Real.log_div P.s_pos.ne' (by positivity), Real.log_pow] at h
  have hc : Real.log (P.s : ℝ) ≤ 100 + P.s / 10 ^ 10 := by
    linarith only [h, Real.log_le_self (show (0 : ℝ) ≤ 10 by norm_num)]
  linarith only [P.sbig, P.ele, mul_le_mul_of_nonneg_left hc P.epos.le]

theorem s_mul : 10 ^ 6 ≤ P.eps * P.s :=
  (by norm_num : (10 : ℝ) ^ 6 ≤ 10 ^ 10).trans P.large

theorem s_lower : 10 ^ 10 ≤ (P.s : ℝ) :=
  P.large.trans (mul_le_of_le_one_left P.s_pos.le (by linarith only [P.ele]))

theorem one_le_s : 1 ≤ (P.s : ℝ) := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans P.s_lower

theorem k_lower : (P.s : ℝ) ≤ P.k := by
  apply le_trans _ P.klim
  simpa using pow_le_pow_right₀ P.one_le_s (by decide : 1 ≤ (10 : ℕ))

theorem one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.k_lower

theorem E_le : P.E ≤ P.s :=
  Nat.ceil_le.mpr <| (div_le_iff₀' P.epos).mpr ((by norm_num : (3 : ℝ) ≤ 10 ^ 6).trans P.s_mul)

theorem rho_pos : 0 < P.rho := one_div_pos.mpr (pow_pos P.s_pos _)

theorem rho_small : P.s * P.rho ≤ P.eps / 1000 := by
  unfold rho
  rw [mul_one_div, div_le_div_iff₀ (pow_pos P.s_pos _) (by norm_num)]
  calc
    _ ≤ (P.s : ℝ) ^ 2 * (10 ^ 6) := by
      gcongr
      · nlinarith [P.one_le_s]
      · norm_num
    _ ≤ (P.s : ℝ) ^ 2 * (P.eps * P.s) := mul_le_mul_of_nonneg_left P.s_mul (by positivity)
    _ = _ := by ring

theorem rho_le : P.rho ≤ P.eps / 1000 :=
  (le_mul_of_one_le_left P.rho_pos.le P.one_le_s).trans P.rho_small

end Param

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.ListBound
section

/-!
# Length and spacing for a list of exceptional triples

`Forbidden` is our finite-list conclusion, corresponding to Proposition
`rational:finite`. It uses one master scale for the obstruction
constants (`Scale`) and the inputs set up in `Base`.
The initial threshold, list length and spacing ratio are all explicit
given `P : Param`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param

variable (P : Param)

/-- Further lower bound on the digit parameter needed by the obstruction.
We take the digit parameter to be a power of two, to simplify the
choice of channel count. -/
def InScale : Prop :=
  Real.exp ((P.s : ℝ) ^ 225) ≤ P.k ∧ ∃ l : ℕ, P.k = 2 ^ l

/-- Use the Witt length itself as obstruction scale, with `k ^ 6` channels. -/
def scale : Scale where
  S := P.s
  hS := P.s_lower
  n := P.k ^ 6
  hn := one_le_pow₀ (by exact_mod_cast P.one_le_k)

/-- Exclusion bound from §3 (`zBad s (s ^ 6)`). -/
def exclusions : ℕ :=
  (8 * P.s ^ 6) ^ (2 ^ P.s)

/-- Required starting list length. -/
def length : ℕ :=
  (P.k + 1) ^ (3 * P.E) * (P.scale.N + P.exclusions)

/-- Spacing condition in the finite-list argument. -/
def Spaced {n : ℕ} (t : Fin n → Triple) : Prop :=
  ∀ i j, i < j → P.scale.separation * (t i).H ≤ (t j).H

end Param

/-- Finite-list assertion.
There cannot be this many well-spaced exceptional triples above the initial
threshold with the given defect. -/
def Forbidden : Prop :=
  ∀ P : Param, P.InScale →
    ∀ t : Fin P.length → Triple,
      (∀ i, P.Bad (t i)) → ¬ P.Spaced t

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.ListAux
section

/-!
# Choosing the finite-list parameters -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param

theorem Spaced.strictMono {P : Param} {n : ℕ} {t : Fin n → Triple}
    (h : P.Spaced t) : StrictMono (fun i => (t i).H) := by
  intro i j hij
  apply lt_of_lt_of_le _ (h i j hij)
  exact lt_mul_of_one_lt_left (t i).H_pos P.scale.separation_gt_one

/-- Choose parameters given prescribed radical defect `η`.
First choose Witt length `s` to meet the vanishing estimates of §3.
Then choose the digit parameter `k` to meet both §4 probes and §2
obstruction requirements. No list data are needed. -/
theorem choose {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ P : Param, P.InScale ∧ 100 * P.eps = η ∧
      P.s = ⌈Real.exp (10 ^ 9 / η)⌉₊ ∧
      (P.k : ℝ) ≤ 2 * Real.exp ((P.s : ℝ) ^ 225) := by
  let s := ⌈Real.exp (10 ^ 9 / η)⌉₊
  have hs : Real.exp (10 ^ 9 / η) ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : 1 ≤ (s : ℝ) := (Real.one_le_exp (by positivity)).trans hs

  have hlog : 10 ^ 9 / η ≤ Real.log s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hs

  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near
    (Real.one_le_exp (by positivity : 0 ≤ (s : ℝ) ^ 225)) (by norm_num : (1 : ℝ) < 2)
  let k := 2 ^ (l + 1)
  have hk : Real.exp ((s : ℝ) ^ 225) ≤ (k : ℝ) := by
    simpa only [k, Nat.cast_pow, Nat.cast_ofNat] using hhi.le
  let P : Param :=
    { eps := η / 100, s := s, k := k
      epos := by positivity
      ele := by gcongr
      sbig := calc
        _ ≤ 10 ^ 7 := by norm_num
        _ = η / 100 * (10 ^ 9 / η) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      klim := calc
        _ ≤ (s : ℝ) ^ 225 := pow_le_pow_right₀ hs' (by decide)
        _ ≤ Real.exp _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        _ ≤ _ := hk }
  refine ⟨P, ⟨hk, l + 1, rfl⟩, ?_, rfl, ?_⟩
  · change 100 * (η / 100) = η
    ring
  · calc
      _ = 2 * 2 ^ l := by
        change (((2 ^ (l + 1)) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by norm_num)

end Param

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Selection
section

/-!
# Choosing simultaneous targets

For a sufficiently large prime (depending on the list), distinct
primitive triples in the list have distinct base ratios.
The vanishing lemma thus keeps a sublist of targetable labels. There are
only finitely many possible sublists, so we get one that works for arbitrarily
large primes.

Statements here package the initial sublisting by digit-count pattern
and simultaneous targets. The selection of labels is
made *before* taking the probe degree parameter `T`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Filter OAI.NumberTheory.ABC.Witt Vanishing

/-- Keep a long sublist with a common pattern. -/
theorem const_sublist {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (f : Fin m → α) (h : Fintype.card α * n ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∃ a, ∀ i, f (e i) = a := by
  classical
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card α * n ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  exact ⟨Finset.orderEmbOfCardLe _ ha, a,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ ha i)).2⟩

/-- Remove indices mapping into an excluded set. -/
private theorem exclude {α : Type*} {m n : ℕ}
    {f : Fin m → α} (hf : Function.Injective f)
    (s : Finset α) (h : n + s.card ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∀ i, f (e i) ∉ s := by
  classical
  let bad (i) := f i ∈ s
  have hl : (Finset.univ.filter bad).card ≤ s.card :=
    Finset.card_le_card_of_injOn f (fun _ hi => (Finset.mem_filter.mp hi).2) hf.injOn
  have hu : n ≤ (Finset.univ.filter (fun i => ¬ bad i)).card := by
    have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) bad
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  exact ⟨Finset.orderEmbOfCardLe _ hu,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hu i)).2⟩

private theorem height_eq {x y : Triple} (h : x.a * y.b = y.a * x.b) : x.H = y.H := by
  have ha : x.a = y.a := by
    apply Nat.dvd_antisymm
    · apply x.cop.dvd_of_dvd_mul_right
      rw [← h]
      exact dvd_mul_right ..
    · apply y.cop.dvd_of_dvd_mul_right
      rw [h]
      exact dvd_mul_right ..
  rw [ha] at h
  have hb := Nat.eq_of_mul_eq_mul_left y.apos h
  unfold Triple.H
  rw [← x.add, ← y.add, ha, hb]

/-- Distinct ratios modulo sufficiently large primes. -/
private theorem ratios_distinct {ι : Type*} [Finite ι] {t : ι → Triple}
    (ht : Function.Injective (fun i => (t i).H)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, ((t i).b : ZMod p) ≠ 0) ∧
      Function.Injective (fun i => ((t i).a : ZMod p) / (t i).b) := by
  have h₁ : ∀ᶠ p : ℕ in atTop, ∀ i, (t i).b < p :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  have h₂ : ∀ᶠ p : ℕ in atTop, ∀ i j, (t i).a * (t j).b < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [h₁, h₂] with p hp hb
  intro inst
  have hnon : ∀ i, ((t i).b : ZMod p) ≠ 0 := by
    intro i hi
    exact (Nat.not_le_of_gt (hp i)) (Nat.le_of_dvd (t i).bpos ((ZMod.natCast_eq_zero_iff ..).mp hi))
  refine ⟨hnon, ?_⟩
  intro i j hij
  apply ht
  apply height_eq
  apply Nat.ModEq.eq_of_lt_of_lt _ (hb i j) (hb j i)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul]
  exact (div_eq_div_iff (hnon i) (hnon j)).mp hij

namespace Param

variable (P : Param) [NeZero P.s]

/-- Target-ready at a prime and for the chosen directions. -/
def Ready {p : ℕ} [Fact p.Prime]
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (t : Triple) : Prop :=
  ∀ T : ℕ, P.s ^ 6 ∣ T →
    ∃ f, TargetGood P.eps (T * (p : ℝ) ^ (P.s - 1)) c f ∧
      waeval ![(t.a : W p P.s (ZMod p)), (t.b : W p P.s (ZMod p))] f ≠ 0

/-- Choose labels which are simultaneously target-ready for all sufficiently
divisible `T` at arbitrarily large primes. -/
theorem selectTargets
    (htarget : TargetLemma)
    {n : ℕ} {t : Fin (n + P.exclusions) → Triple} (ht : P.Spaced t)
    (c : ∀ p [Fact (Nat.Prime p)], Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (hinv : ∀ p [Fact (Nat.Prime p)] i, ∃ d : Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)),
      c p i * d = 1) :
    ∃ e : Fin n ↪o Fin (n + P.exclusions),
      ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ i, P.Ready (c p) (t (e i)) := by
  have hε : 2 * (P.s : ℝ) ≤ P.eps * ((P.s ^ 6 : ℕ) : ℝ) := calc
    _ ≤ (P.eps * P.s) * P.s :=
      mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
        P.s_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_two, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_s (by decide)) P.epos.le
  have hs : 2 ≤ P.s := by
    exact_mod_cast (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 10) P.s_lower)
  have haux := htarget (ι := Fin 3)
    (by apply le_trans _ P.sbig; norm_num) hs le_rfl P.epos (P.ele.trans (by norm_num)) hε
  have hprime : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  -- Pigeonhole: enough to select a (possibly different) embedding at
  -- each sufficiently large prime.
  apply frequently_exists.mp
  refine (hprime.and_eventually (haux.and (ratios_distinct ht.strictMono.injective))).mono ?_
  rintro p ⟨hp, hgood, hratios⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, h⟩ := hgood (c p) (hinv p)
  obtain ⟨e, he⟩ := exclude hratios.2 s (Nat.add_le_add_left hs n)
  refine ⟨e, inferInstance, fun i => h _ _ ?_ ?_⟩
  · rw [← W.base_apply, map_natCast]; exact hratios.1 _
  · rw [← W.base_apply, ← W.base_apply, map_natCast, map_natCast]; exact he i

end Param

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Saving
section

/-!
# Arithmetic input on a triple of integer probes

`Saving s` exhibits divisibility savings: each of the three matrices has
a common positive integer divisor; the three divisors can be chosen
pairwise coprime, and their product exceeds (or matches) the archimedean
cost of the first matrix by a factor of at least `exp s`.

We use this *elementary* input in §4 (Integral probes and the balance
of norms). The transfer to the places of a number field happens later,
in the proof of `IntegerObstruction`.
-/

section

namespace OAI.NumberTheory.ABC.Rational

variable {Row Col : Type*}

def Saving (s : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d : Fin 3 → ℕ, (∀ i, 0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c, (d i : ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c : ℝ)| ≤ Real.exp ((∑ i, Real.log (d i : ℝ)) - s))

/-- Also requiring a crude size bound for each matrix, and row support
disjointness for the first vs each of the other probes. -/
def GoodProbe (saving height : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c : ℝ)| ≤ Real.exp (3 * height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c', M 0 r c * M i r c' = 0)

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.Probe
section

/-!
# Statement for the arithmetic of the probes (§§4.2–3)

This interface packages the arithmetic estimates for a *single* bad
triple, with only a finite range of choices for its form. To use it on
a list, take a sublist with constant code (digit counts).

The certificate condition for the obstruction isn't included here:
it will be proved separately for the explicit Taylor-coefficient
matrices `Form.S`, assuming evaluations give the triple as specified
below, plus a suitable target.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

namespace Param
variable (P : Param)

/-- Records digit counts minus one for each factor. -/
abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)

/-- Variables: base and digits for each factor.
We pad to fixed length independently of the code. -/
abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))

/-- Ordinary Taylor order for probe columns. -/
def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊

/-- Row/column dimension and aspect bounds, for any code. -/
structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row : Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))

/-- The form and point recover a triple and yield a saving. -/
structure Encodes (F : Form P.Axis P.E) (z : P.Axis → ℤ) (t : Triple) : Prop where
  small : ∀ x, |(z x : ℝ)| ≤ Real.exp (2 * t.H / P.k)
  eval_entry : ∀ ℓ, eval z (F.a ℓ) = t.val ℓ
  good : ∀ T : ℕ, P.k ^ 2 ≤ T →
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      (F.S P.eps T (P.J T) z)

end Param

/-- Arithmetic probes for bad triples. -/
def ProbeLemma : Prop :=
  ∀ P : Param, Fintype.card P.Axis ≤ P.k ^ 2 ∧
    ∃ F : P.Code → Form P.Axis P.E,
      (∀ c (T : ℕ), P.k ^ 2 ≤ T → P.Fits (F c) T) ∧
      ∀ t, P.Bad t → ∃ c z, P.Encodes (F c) z t

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.IntegerObstruction
section

/-!
# Integer obstruction

The §2 finite obstruction in a form adapted to §4. Here the three
altertives satisfy elementary divisibility and size hypotheses,
instead of any reference to normalized places.
-/

section

namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt

/-- §2 finite obstruction for integer probes. -/
def IntegerObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ), ¬ ∃ growth : ℕ,
    ∃ᶠ T : ℕ in atTop,
      ∃ (Row Col : Type) (_ : Fintype Row) (_ : Fintype Col)
        (_ : DecidableEq Col) (_ : Nonempty Row) (_ : Nonempty Col)
        (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T ^ growth ∧
        Fintype.card Col ≤ T ^ growth ∧
        Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col) ∧
        (∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) ∧
        ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x : W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar * (T * (p : ℝ) ^ (seed.s - 1)))
            (σ.rho * (T * (p : ℝ) ^ (seed.s - 1)))

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.ResidualCondition
section

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt

/-- Evaluate an integer polynomial at `U = Z₀^P`, with
`Z₀` the tuple of base slots of the Witt variables. -/
def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))

/-- There is a common polynomial nonvanishing at the target, and,
for each direction `ℓ`, a polynomial representative
`Φ_ℓ = (∏ e, g_{ℓe}(U)^b_e) * R`
of its jets, with controlled degrees on the residual `R`.

Here `z` is the list of integer digit points, indexing the jets.
`p^(s-1)` is called `P` and `T * P` is `D`.
-/
def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Directions
section

/-!
# The three coordinate systems (§4.5)

In direction `ℓ = 0, 1, 2`, the first coordinate of a pair `(x,y)` is
`x`, `y`, or `x+y`, respectively, and the second coordinate is `y`, `x`, or `y`.
Here `fromDir ℓ` recovers `(x,y)` from those coordinates. This is the matrix
used in the direction hypotheses for the auxiliary polynomial of §3, so
that pulling the polynomial back along it gives a polynomial vanishing
appropriately in the first variable.
-/

section

namespace OAI.NumberTheory.ABC.Rational

variable {R : Type*} [Ring R]

/-- Inverse coordinate change: takes the chosen coordinates and returns
the standard coordinates. -/
def fromDir : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem fromDir_rightInverse (ℓ : Fin 3) : ∃ d, fromDir (R := R) ℓ * d = 1 := by
  refine ⟨![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir, Matrix.one_fin_two]

/-- Index of the complementary coordinate in direction `ℓ`. -/
def complementCoord : Fin 3 → Fin 3 := ![1, 0, 1]

/-- Given three ring elements that don't necessarily satisfy the addition
relation, this is the correction that must be added to the `ℓ`th element
to get the correct first coordinate of the pair in direction `ℓ`. -/
def discrepancy (a : Fin 3 → R) (ℓ : Fin 3) : R :=
  if ℓ = 2 then (a 0 + a 1) - a 2 else 0

variable {S T : Type*} [Ring S] [Ring T]

theorem fromDir_corrected (ℓ : Fin 3) (f : R →+* T) (g : S →+* T) (a : Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ) + g (discrepancy a ℓ), g (a (complementCoord ℓ))] =
      ![g (a 0), g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fromDir, complementCoord, discrepancy]

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.ResidualLemma
section

/-!
# Three polynomial representatives of one jet

The transfer step (§4.5) from an auxiliary polynomial as in §3
to `HasResidual`. We don't need positivity or smallness of ε here,
only that the jet length lost in translation is sufficiently small
relative to the allowance for reducing the multiplicity budget:
`s * ρ ≤ ε / 2`.
-/

section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt Vanishing

/-- Given an auxiliary polynomial nonzero at the pair of values
at the target, produce the residuals `HasResidual`.
The three polynomials need only satisfy the addition relation at
the label points. The matrices `fromDir` are the three coordinate
changes used to pose the vanishing conditions on the auxiliary
polynomial in §3. -/
def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.Splitting
section

/-!
# From residuals to polynomial certificates

Interface for the arguments ending Section 4. Assume for each of the
three entries the existence of a representative for a common Witt
jet with prescribed factors, and residual degree/energy bounds. We
separate the ordinary Taylor coordinates, obtaining agreement on
product jets. Coefficient pairing then gives a polynomial certificate
for the integral probes upon reduction, as required in the finite
obstruction.

The bound on the degree of the certificate is relaxed here
to a factor `s^2` instead of `s+4`. The variable count can be as
large as `T`. Everything is over the prime field.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt

def SplitLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s : ℝ)^2 * D) (ρ * D)

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Assembly
section

/-!
# The finite-list reduction

Proves `Forbidden` from the following interfaces:
* `TargetLemma`, vanishing and the exclusion bound from §3;
* `ProbeLemma`, digit arguments and integral saving;
* `ResidualLemma`, the common Witt jet and three polynomial representatives;
* `SplitLemma`, including coefficient pairing with the probes;
* `IntegerObstruction`, which will come from §2's finite obstruction.

Thus all the algebraic constructions and the obstruction can be proved
separately from this file.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Vanishing OAI.NumberTheory.ABC.Witt Filter OAI.NumberTheory.Transcendence.PolyAction

namespace Param

variable {P : Param}

/-- From encodings and a ready prime to a certificate at one target. -/
private theorem certificate (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] {p : ℕ} [Fact p.Prime] (hp : P.E < p)
    {ι : Type} {t : ι → Triple} {z : ι → P.Axis → ℤ} {F : Form P.Axis P.E}
    (he : ∀ i, P.Encodes F (z i) (t i))
    {i₀ : ι} (hready : P.Ready (p := p) fromDir (t i₀))
    {T : ℕ} (hT : Fintype.card P.Axis ≤ T) (hm : P.s ^ 6 ∣ T) :
    HasCert
      (fun i j => (z i j : W p P.s (ZMod p)))
      (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
      0 i₀
      (P.scale.Cstar * (T * (p : ℝ) ^ (P.s - 1)))
      (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  obtain ⟨f, hf, hhit⟩ := hready T hm
  have hres : HasResidual p P.s F P.eps P.rho T z i₀ := by
    refine hr ?_ F hp ?_ hf ?_
    · exact P.rho_small.trans (by linarith [P.epos])
    · intro i
      simp only [(he i).eval_entry, ← Nat.cast_add]
      exact congrArg Nat.cast (t i).add
    · simp only [(he i₀).eval_entry, Int.cast_natCast]
      exact hhit
  refine hs hres ?_ P.rho_pos.le (P.rho_le.trans ?_) hT
  · exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  · linarith [P.ele]

/-- Seed for the obstruction from data on the selected list. -/
private def asSeed (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {F : Form P.Axis P.E}
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ} (he : ∀ i, P.Encodes F (z i) (t i)) :
    Seed P.scale where
  s := P.s
  s_lo := by exact_mod_cast ((by norm_num : (10 ^ 6 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  s_hi := le_rfl
  Axis := P.Axis
  Q := P.k ^ 3
  two_le_Q := by
    have hk : (2 : ℝ) ≤ P.k :=
      (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
    have hk' : 2 ≤ P.k := by exact_mod_cast hk
    exact (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hk' _)
  power_two := by
    obtain ⟨l, hk⟩ := hP.2
    exact ⟨l * 3, by rw [hk, pow_mul]⟩
  card_le_Q := ha.trans (pow_le_pow_right₀ (by exact_mod_cast P.one_le_k) (by decide))
  n_mult := dvd_of_eq (pow_mul P.k 3 2).symm
  k := P.k
  k_lo := hP.1
  z := z
  H i := (t i).H
  H_ge_sq i := (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ 3)).trans (hb i).1
  H_ge_log i := calc
    _ ≤ (P.k : ℝ) * P.k ^ 2 := mul_le_mul_of_nonneg_left
      ((Real.log_le_self (by positivity)).trans (by exact_mod_cast ha)) (by positivity)
    _ = _ ^ 3 := (pow_succ' (P.k : ℝ) 2).symm
    _ ≤ _ := (hb i).1
  H_sep := hspace
  small i := (he i).small

private theorem selected_impossible
    (ho : IntegerObstruction) (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ}
    {F : Form P.Axis P.E}
    (hfit : ∀ T : ℕ, P.k ^ 2 ≤ T → P.Fits F T) (he : ∀ i, P.Encodes F (z i) (t i))
    (hfreq : ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      ∀ i, P.Ready (p := p) fromDir (t i)) :
    False := by
  have hmult : ∃ᶠ T : ℕ in atTop, P.s ^ 6 ∣ T :=
    frequently_atTop.mpr fun n =>
      ⟨P.s ^ 6 * n, Nat.le_mul_of_pos_left n (pow_pos (NeZero.pos _) _), dvd_mul_right ..⟩

  -- Use the obstruction with this seed, the probes `F.S`, and the
  -- certificates built from the simultaneous targets.
  apply ho P.scale (asSeed hP ha hb hspace he)
  refine ⟨P.k ^ 5, (hmult.and_eventually (eventually_ge_atTop (P.k ^ 2))).mono ?_⟩
  rintro T ⟨hm, hT⟩
  have hfit' := hfit T hT
  refine ⟨F.Row P.eps T (P.J T), Mon P.Axis (P.J T),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => F.S P.eps T (P.J T) (z i), hfit'.row, hfit'.col, ?_,
    fun i => (he i).good T hT, ?_⟩
  · have : (P.k : ℝ) ^ 5 ≤ P.scale.n := by
      change (P.k : ℝ) ^ 5 ≤ ((P.k ^ 6 : ℕ) : ℝ)
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ P.one_le_k (by decide)
    exact hfit'.aspect.trans (add_le_add_left this _)
  · refine (hfreq.and_eventually (eventually_gt_atTop P.E)).mono ?_
    rintro p ⟨⟨hp, hready⟩, hpE⟩
    exact ⟨hp, fun i => certificate hr hs hpE he (hready i) (ha.trans hT) hm⟩

end Param

/-- Finite reduction (§4): from the obstruction, vanishing, and probe
interfaces to the bounds on exceptional lists. -/
theorem assemble (ho : IntegerObstruction) (htarget : TargetLemma)
    (hp : ProbeLemma) (hr : ResidualLemma) (hs : SplitLemma) :
    Forbidden := by
  intro P hP t hb hspace
  let : NeZero P.s := ⟨by exact_mod_cast P.s_pos.ne'⟩

  -- Encode each triple by a code of digit lengths and a tuple of small
  -- integers (base and digits).
  obtain ⟨ha, F, hfit, he⟩ := hp P
  choose code z henc using fun i => he (t i) (hb i)

  -- First take a sublist where `code` is constant as required to work
  -- with a single form. Then select simultaneous targets.
  have hlen : Fintype.card P.Code * (P.scale.N + P.exclusions) ≤ P.length := by
    unfold Param.Code Param.length
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm P.E 3, le_refl]
  obtain ⟨e, c, hcode⟩ := const_sublist code hlen
  obtain ⟨g, hfreq⟩ := P.selectTargets htarget
    (t := fun i => t (e i))
    (fun _ _ hij => hspace _ _ (e.strictMono hij))
    (fun _ _ => fromDir) (fun _ _ => fromDir_rightInverse)

  refine Param.selected_impossible ho hr hs hP ha
    (fun i => hb (e (g i)))
    (fun _ _ hij => hspace _ _ (e.strictMono (g.strictMono hij)))
    (z := fun i => z (e (g i)))
    (hfit c) (fun i => ?_) hfreq
  rw [← hcode (g i)]
  exact henc _

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesBounds
section

/-!
# Size bounds for forms

For each block, each row uses a product of factors and a monomial.
Its total degree budget is at most `(mu + 2) T`. This controls
archimedean size after translation to the label, provided the
original factors had reasonably small coefficient sums.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {E : ℕ} {ε : ℝ} {T J : ℕ}

lemma quota'_le (hε : 0 ≤ ε) (x : Fin E) :
    quota' ε T J x ≤ powIdx x * T := by
  refine (Nat.sub_le ..).trans (Nat.floor_le_of_le ?_)
  rw [Nat.cast_mul, mul_comm _ (T : ℝ)]
  gcongr
  have : 0 ≤ 2 * ε * powIdx x := by positivity
  linarith

variable {σ : Type} (F : Form σ E)

lemma k_le_mu (hε : 0 ≤ ε) (ℓ) : F.k ℓ ≤ F.mu ε ℓ := by
  have hk : (F.k ℓ : ℝ) ≤ F.K := Nat.cast_le.mpr (F.k_le ℓ)
  unfold Form.mu
  split
  · subst ℓ
    have := mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ 1 / 2 + ε by positivity)
    linarith
  · exact hk

lemma mu_le (hε : ε ≤ 1 / 2) (ℓ) : F.mu ε ℓ ≤ F.K := by
  unfold Form.mu
  split
  · exact sub_le_self _ (mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (F.k_le 0))) (sub_nonneg.mpr hε))
  · rfl

lemma budget (hε : 0 ≤ ε) (hT : 0 < T) (ℓ) :
    (F.degH ε T J ℓ : ℝ) + F.L ε T J ℓ ≤
      (F.mu ε ℓ + 2) * T := by
  have hd : F.degH ε T J ℓ ≤ F.k ℓ * T := by
    unfold Form.degH Form.k
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [mul_right_comm (powIdx x)]
    exact Nat.mul_le_mul_right _ (quota'_le hε x)
  have hd' : (F.degH ε T J ℓ : ℝ) ≤ F.mu ε ℓ * T := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (k_le_mu F hε _) (by positivity)
  unfold Form.L
  rw [Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr hd'),
    (Nat.one_le_cast (α := ℝ)).mpr hT]

lemma degree_h (ℓ) :
    (F.h ε T J ℓ).totalDegree ≤ F.degH ε T J ℓ := by
  refine (totalDegree_finsetProd ..).trans ?_
  exact Finset.sum_le_sum (fun x _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (F.deg ℓ x)))

lemma norm_h (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) :
    ‖F.h ε T J ℓ‖ ≤ exp (F.degH ε T J ℓ) := by
  unfold Form.degH
  rw [Nat.cast_sum, exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (by intros; positivity) ?_)
  intro x _
  rw [Nat.cast_mul, exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (hg x) _)

private lemma norm_translate {w d : ℝ} {z : σ → ℤ} (hw : 0 ≤ w)
    (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (P : MvPolynomial σ ℤ) (hn : ‖P‖ ≤ exp d) (hd : P.totalDegree ≤ d) :
    ‖translate z P‖ ≤ exp ((w + 3) * d) := by
  -- Translation costs exp(w + 2) per degree in coefficient 1-norm.
  have hX (i : σ) : ‖C (z i) + X i‖ ≤ exp (w + 2) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_C, Int.norm_eq_abs, norm_X, exp_add]
    linarith only [hz i, one_le_exp hw,
      mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos w).le]
  refine (norm_bind₁_le_pow (one_le_exp (by positivity)) hX P).trans ?_
  rw [← exp_nat_mul, show (w + 3) * d = d + d * (w + 2) by ring, exp_add]
  gcongr

/-- The raw archimedean bound per block. -/
lemma abs_S_le (hε : 0 ≤ ε) (hT : 0 < T)
    {w : ℝ} {z : σ → ℤ} (hw : 0 ≤ w) (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) (r c) :
    |(F.S ε T J z ℓ r c : ℝ)| ≤
      exp (((w + 3) * (F.mu ε ℓ + 2)) * T) := by
  rcases r with ⟨ℓ', m⟩
  rw [← Int.norm_eq_abs, Form.S_apply]
  split
  case isFalse => rw [norm_zero]; exact (exp_pos _).le
  case isTrue h =>
    change ℓ' = ℓ at h
    subst ℓ'
    rw [mul_assoc (w + 3)]
    have hb := budget (J := J) F hε hT ℓ
    refine (norm_coeff_le ..).trans (norm_translate hw hz _ ?_ ?_)
    · refine (norm_mul_le ..).trans ?_
      rw [norm_monomial, norm_one, mul_one]
      exact (norm_h F ℓ hg).trans (exp_le_exp.mpr
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hb))
    · refine le_trans ?_ hb
      rw [← Nat.cast_add, Nat.cast_le]
      exact (totalDegree_mul ..).trans (add_le_add (degree_h F ℓ)
        ((totalDegree_monomial_le ..).trans m.le))

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.Split
section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt MvPolynomial Split

variable {σ : Type} {p s : ℕ} [Fact p.Prime] [NeZero s]

private theorem encoded_prod [Fintype σ] {K τ : Type} [Field K] [CharP K p] [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {J : ℕ} {d M E wd : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hd : d < P p s * (J + 1))
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd) :
    let b' (e : τ) := b e - 2 * J
    let H : ℕ := ∑ e, b' e * n e
    Encoded p d J (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine encoded_residual hd hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk

private theorem evalU_eq (q : MvPolynomial σ ℤ) :
    evalU p s q =
      aeval (basePow p s) (map (Int.castRingHom (ZMod p)) q) := by
  rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    show (algebraMap _ _).comp _ = Int.castRingHom _ from Subsingleton.elim ..]
  rfl

variable {ι : Type} {E T : ℕ} {F : Form σ E} {ε ρ : ℝ}
  {z : ι → σ → ℤ} {iStar : ι}

/-- The low degree factors after separation. -/
private theorem factors [Fintype σ]
    (res : HasResidual p s F ε ρ T z iStar)
    (hρ : ρ ≤ 1) (hf : Fintype.card σ ≤ T) :
    let J := ⌊ρ * T⌋₊
    let D := T * P p s
    let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
    ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
      ∀ ℓ, ∃ B : Mixed σ s (ZMod p),
        WittDeg p ((s + 2) * D) B ∧
        B.totalDegree + J ≤ F.L ε T J ℓ ∧
        ∀ i, Rect (zw i) (ρ * D) J
          (ordShift (center (zw i))
            (ordinary (map (Int.castRingHom _) (F.h ε T J ℓ)) * B))
          (C Φ) := by
  intro J D zw
  have hp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * (2 * J) ≤
      (s + 2) * D := by
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D; ring
  obtain ⟨Φ, hΦ, hall⟩ := res
  refine ⟨Φ, hΦ, fun ℓ => ?_⟩
  obtain ⟨R, hM, hE, hz⟩ := hall ℓ
  simp only [evalU_eq] at hz
  have hg (e : Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B, hW, ht, hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B, hW, Nat.add_le_add ht hJ, fun i => ?_⟩
  conv => enter [4, 2, 1, 2]; simp only [Form.h, map_prod, map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hz i).symm

private theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) ((translate u (h * monomial I 1)).coeff m)) =
      (ordShift x (ordinary h') * ordShift x (monomial I 1)).coeff m := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]

private theorem degree_slack {n D ρ : ℝ} (hn : 3 ≤ n) (hρ : ρ ≤ 1) (hD : 0 ≤ D) :
    (n + 2) * D + ρ * D ≤ n^2 * D := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hD

/-- From the residual condition to polynomial certificates for
the reductions of the integer probes. -/
theorem splitLemma : SplitLemma := by
  intro p s hp hne σ ι hσ hdec E F ε ρ T z iStar res hs _ hρ hf J D
  obtain ⟨Φ, hΦ, hall⟩ := factors res hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ * D)
  let x (i : ι) := center fun j => (z i j : W p s (ZMod p))
  let H (ℓ : Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply, Form.S_apply]
    by_cases h : t = ℓ
    · rw [ite_eq_left h, ite_eq_left h]
      exact pair_cast (z i) (F.h ε T J ℓ) I.val m.val
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i ℓ
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · exact degree_slack (by exact_mod_cast hs) hρ
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)

end OAI.NumberTheory.ABC.Rational

end
end

-- From the 4.36.0 mathematical port, Part099ProbesMain.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Rational.ProbesGrouping
section

/-!
# Grouping factors by exponent

For an integer entry we need a factorization whose exponents are
between 1 and E, with the sum of logs of the bases paid for roughly
by log rad(entry). We first prove the multiplicative lemma in a form
that can equally be applied e.g. to ideals.

See §4.2 of the manuscript.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open Finset

variable {E : ℕ}

/-- Split a multiplicity into groups. Think of m x as the
number of copies to be put in group x (for exponent x + 1). -/
private lemma split_mult (hE : 0 < E) (k : ℕ) :
    ∃ m : Fin E → ℕ, ∑ x, m x * powIdx x = k ∧
      (∑ x, m x) * E ≤ E + k := by
  cases k with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k =>
    -- q full groups, one group of size 1 + k % E
    let q := k / E
    let L : Fin E := ⟨E - 1, Nat.sub_lt hE Nat.one_pos⟩
    let r : Fin E := ⟨k % E, k.mod_lt hE⟩
    have hL : powIdx L = E := Nat.sub_add_cancel hE
    refine ⟨fun x => (if x = L then q else 0) + (if x = r then 1 else 0), ?_, ?_⟩
    · simp [add_mul, ite_mul, sum_add_distrib, hL]
      change q * E + (k % E + 1) = k + 1
      rw [mul_comm q, ← add_assoc, Nat.div_add_mod]
    · simp [sum_add_distrib, add_mul]
      have : q * E ≤ k := k.div_mul_le_self E
      omega

/-- Repackage a product of possibly large powers into bounded powers.
The product of the resulting bases, raised to E, divides the original
product times the E-th power of the product of the original bases.
In particular, grouping prime powers this way gives the estimate on
cost in terms of the radical. -/
lemma group_powers {M ι : Type*} [CommMonoid M]
    (hE : 0 < E) (s : Finset ι) (p : ι → M) (k : ι → ℕ) :
    ∃ g : Fin E → M,
      ∏ x, g x ^ powIdx x = ∏ i ∈ s, p i ^ k i ∧
      (∏ x, g x) ^ E ∣ (∏ i ∈ s, p i) ^ E * ∏ i ∈ s, p i ^ k i := by
  choose m hm bm using fun i => split_mult hE (k i)
  refine ⟨fun x => ∏ i ∈ s, p i ^ m i x, ?_, ?_⟩
  · simp_rw [← prod_pow, ← pow_mul]
    rw [prod_comm]
    simp_rw [prod_pow_eq_pow_sum, hm]
  · rw [prod_comm, ← prod_pow s, ← prod_pow s, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
    rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
    exact pow_dvd_pow _ (bm i)

open Real (log)

lemma radical_pos (n : ℕ) : 0 < radical n :=
  prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)

lemma log_radical_mul {m n : ℕ} (h : m.Coprime n) :
    log (radical (m * n)) = log (radical m) + log (radical n) := by
  unfold radical
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr (radical_pos m).ne')
    (Nat.cast_ne_zero.mpr (radical_pos n).ne')

/-- Bounded-exponent factorization with controlled cost. -/
structure Factors (E n : ℕ) where
  g : Fin E → ℕ
  pos : ∀ x, 0 < g x
  prod_pow : ∏ x, g x ^ powIdx x = n
  overhead : ∑ x, log (g x) ≤ log (radical n) + log n / E

lemma exists_factors (hE : 0 < E) {n : ℕ} (hn : 0 < n) :
    Nonempty (Factors E n) := by
  obtain ⟨g, hg, hd⟩ := group_powers hE n.primeFactors id n.factorization
  dsimp only [id_eq] at hg hd
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hg hd
  have hp (x) : 0 < g x := by
    have h := prod_ne_zero_iff.mp (hg.symm ▸ hn.ne' :
      ∏ x, g x ^ powIdx x ≠ 0) x (mem_univ x)
    exact Nat.pos_of_ne_zero ((pow_ne_zero_iff (powIdx_pos x).ne').mp h)
  refine ⟨⟨g, hp, hg, ?_⟩⟩
  have hrad := radical_pos n
  have hd' := Nat.le_of_dvd (by positivity : 0 < radical n ^ E * n) hd
  have hp' : 0 < (∏ x, g x) ^ E := pow_pos (prod_pos (fun x _ => hp x)) _
  have hl := Real.log_le_log (Nat.cast_pos.mpr hp') (Nat.cast_le.mpr hd')
  push_cast at hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (hp x).ne')] at hl
  rw [← sub_le_iff_le_add', le_div_iff₀' (Nat.cast_pos.mpr hE), mul_sub]
  exact sub_le_iff_le_add'.mpr hl

namespace Factors

variable {n : ℕ} (G : Factors E n)

lemma log_nonneg (x : Fin E) : 0 ≤ log (G.g x) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (G.pos x))

lemma log_prod (v : Fin E → ℕ) :
    log ((∏ x, G.g x ^ v x : ℕ) : ℝ) = ∑ x, v x * log (G.g x) := by
  push_cast
  have h x : (G.g x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos x).ne'
  rw [Real.log_prod (fun x _ => pow_ne_zero _ (h x))]
  simp_rw [Real.log_pow]

lemma sum_log : ∑ x, powIdx x * log (G.g x) = log n := by
  rw [← log_prod, G.prod_pow]

lemma log_le (x : Fin E) : log (G.g x) ≤ log n := by
  rw [← G.sum_log]
  exact (le_mul_of_one_le_left (G.log_nonneg x)
      (Nat.one_le_cast.mpr (powIdx_pos x))).trans
    (single_le_sum (f := fun y => powIdx y * log (G.g y))
      (fun y _ => mul_nonneg (by positivity) (G.log_nonneg y)) (mem_univ x))

end Factors

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesDigits
section

/-!
# Digit polynomials

A nonnegative integer below exp(n h) can be recovered by an integer
polynomial of degree budget n on inputs of size at most exp(h) + 1,
using distinct coordinates for the base and digits respectively,
with base ⌈exp h⌉ and n digits. The same polynomial works for all h
and all such integers, and its coefficient 1-norm is at most n.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

namespace Digits

open MvPolynomial Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*} {n : ℕ}

/-- Read a number from base and digit coordinates, units digit first. -/
def poly (b : σ) (d : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ j, X (d j) * X b ^ j.val

lemma degree (b : σ) (d : Fin n → σ) :
    (poly b d).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans
    ((add_le_add le_rfl (totalDegree_pow ..)).trans ?_)
  rw [totalDegree_X, totalDegree_X, mul_one, add_comm]
  exact j.isLt

lemma norm_le (b : σ) (d : Fin n → σ) :
    ‖poly b d‖ ≤ n := by
  refine (norm_sum_le_of_le _ (n := fun _ => 1) ?_).trans (by simp)
  intro j _
  exact (norm_mul_le ..).trans (by
    rw [norm_X, one_mul]
    exact (norm_pow_le ..).trans (by simp))

def base (h : ℝ) : ℕ := ⌈exp h⌉₊

lemma base_le (h : ℝ) : (base h : ℝ) ≤ exp h + 1 :=
  (Nat.ceil_lt_add_one (exp_pos h).le).le

/-- Set the digits to recover a prescribed natural number below the limit,
given that the point has the specified base and digit coordinates. -/
lemma write (b : σ) (d : Fin n → σ) {h : ℝ} {m : ℕ}
    (hm : m < exp (n * h)) :
    ∃ c : Fin n → Fin (base h), ∀ z : σ → ℤ,
      z b = base h → (∀ j, z (d j) = (c j).val) → eval z (poly b d) = m := by
  have hm' : m < base h ^ n := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine hm.trans_le ?_
    rw [exp_nat_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (exp_pos h).le (Nat.le_ceil _) _
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨m, hm'⟩ : Fin (base h ^ n))
  have hc' := congr_arg Fin.val hc
  rw [finFunctionFinEquiv_apply] at hc'
  refine ⟨c, fun z hb hd => ?_⟩
  simp only [poly, map_sum, map_mul, map_pow, eval_X, hb, hd]
  exact_mod_cast hc'

end Digits

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesCodes
section

/-!
# Polynomial forms determined by the codes

The code specifies the number of digits for each factor. This alone
determines our polynomials. For the coarse degree bound we don't even
need that the code actually comes from some triple.

Here we also collect a few numerical facts about the parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

variable (P : Param)

lemma ten_le_k : 10 ≤ (P.k : ℝ) :=
  (by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)

lemma k_pos : 0 < (P.k : ℝ) := zero_lt_one.trans_le P.one_le_k

lemma eps_le_half : P.eps ≤ 1 / 2 := P.ele.trans (by norm_num)

lemma s_cube_le : (P.s : ℝ) ^ 3 ≤ P.k :=
  (pow_le_pow_right₀ P.one_le_s (by decide : 3 ≤ (10 : ℕ))).trans P.klim

lemma headroom : 100 * (P.s : ℝ) ^ 2 ≤ P.eps * P.k := by
  have hp := P.epos
  linear_combination (P.s : ℝ) ^ 2 * ((by norm_num : (100 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
    + P.eps * s_cube_le P

lemma hundred_le_eps_mul_k : 100 ≤ P.eps * P.k :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ P.one_le_s)).trans (headroom P)

lemma k_le_T {T : ℕ} (h : P.k ^ 2 ≤ T) : P.k ≤ T :=
  (Nat.le_self_pow (by decide) P.k).trans h

lemma T_pos {T : ℕ} (h : P.k ^ 2 ≤ T) : 0 < T :=
  (Nat.cast_pos.mp (k_pos P)).trans_le (k_le_T P h)

lemma rough_product : 3 * (P.s ^ 2 * (P.k + 1)) + 3 ≤ P.k ^ 2 := by
  have h : 100 * (P.s : ℝ) ^ 2 ≤ P.k :=
    (headroom P).trans (mul_le_of_le_one_left (by positivity) ((eps_le_half P).trans (by norm_num)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ 3 * ((P.k / 100 : ℝ) * (2 * P.k)) + 3 := by
      gcongr
      · exact (le_div_iff₀' (by norm_num)).mpr h
      · linarith only [P.one_le_k]
    _ ≤ _ := by nlinarith only [ten_le_k P, sq_nonneg ((P.k : ℝ) - 10)]

lemma sum_powIdx : ∑ x : Fin P.E, powIdx x ≤ P.s ^ 2 := by
  calc
    _ ≤ ∑ _x : Fin P.E, P.s :=
      Finset.sum_le_sum (fun x _ => (powIdx_le x).trans P.E_le)
    _ = P.E * P.s := by simp
    _ ≤ P.s ^ 2 := by rw [sq]; gcongr; exact P.E_le

lemma axis_le : Fintype.card P.Axis ≤ P.k ^ 2 := by
  simp only [Param.Axis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  refine le_trans ?_ (rough_product P)
  gcongr
  · exact P.E_le.trans (Nat.le_self_pow (by decide) _)
  · norm_num

variable {P} (c : P.Code)

/-- Number of digits assigned to a factor. -/
def len (ℓ : Fin 3) (x : Fin P.E) : ℕ :=
  (c ℓ x).val + 1

lemma len_le (ℓ) (x) : len c ℓ x ≤ P.k + 1 := (c ℓ x).isLt

/-- Coordinate for each of its digits (`none` is used for the base). -/
def coord (ℓ) (x) (j : Fin (len c ℓ x)) : P.Axis :=
  some (ℓ, x, Fin.castLE (len_le c ℓ x) j)

/-- The form for this code. -/
def digitForm : Form P.Axis P.E where
  g ℓ x := Digits.poly none (coord c ℓ x)
  n := len c
  K := Finset.univ.sup' Finset.univ_nonempty (fun ℓ => ∑ x, powIdx x * len c ℓ x)
  deg _ _ := Digits.degree _ _
  bound ℓ := Finset.le_sup' (fun i => ∑ x, powIdx x * len c i x) (Finset.mem_univ ℓ)

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma norm_g (ℓ) (x) :
    ‖(digitForm c).g ℓ x‖ ≤ Real.exp ((digitForm c).n ℓ x) :=
  (Digits.norm_le _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma K_eq : ∃ ℓ, (digitForm c).K = (digitForm c).k ℓ := by
  obtain ⟨ℓ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ((digitForm c).k)
  exact ⟨ℓ, h⟩

lemma K_rough : (digitForm c).K + 3 ≤ P.k ^ 2 := by
  obtain ⟨ℓ, he⟩ := K_eq c
  rw [he]
  refine le_trans (Nat.add_le_add_right ?_ 3) (rough_product P)
  calc
    _ ≤ ∑ x : Fin P.E, powIdx x * (P.k + 1) :=
      Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (len_le c ℓ x))
    _ ≤ P.s ^ 2 * (P.k + 1) := by rw [← Finset.sum_mul]; gcongr; exact sum_powIdx P
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesRecord
section

/-!
# Encoding an abc triple

Factor the three entries; choose digit counts from the logs of the
resulting factors (at most one overhead digit past the real-valued
target for each); then recover the entries by evaluating at base and
digit coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial Real

variable (P : Param) (t : Triple)

lemma E_pos : 0 < P.E :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) P.epos)

lemma entry_pos (ℓ) : 0 < t.val ℓ := by
  fin_cases ℓ
  · exact t.apos
  · exact t.bpos
  · exact t.cpos

lemma entry_le (ℓ) : log (t.val ℓ) ≤ t.H := by
  apply log_le_log (Nat.cast_pos.mpr (entry_pos t ℓ)) (Nat.cast_le.mpr _)
  fin_cases ℓ
  · exact t.ab.trans t.bc.le
  · exact t.bc.le
  · exact le_rfl

/-- Height budget per digit, before small additive losses. -/
def step : ℝ := t.H / P.k

lemma step_pos : 0 < step P t := div_pos t.H_pos (k_pos P)
lemma k_step : P.k * step P t = t.H := mul_div_cancel₀ _ (k_pos P).ne'

/-- Data of factors and a code-point pair encoding them cost-efficiently. -/
structure Record where
  c : P.Code
  z : P.Axis → ℤ
  factor : ∀ ℓ, Factors P.E (t.val ℓ)
  eval_g : ∀ ℓ x, eval z ((digitForm c).g ℓ x) = (factor ℓ).g x
  z_bound : ∀ i, |(z i : ℝ)| ≤ exp (step P t) + 1
  cost : ∀ ℓ x,
    (digitForm c).n ℓ x * step P t ≤ log ((factor ℓ).g x) + step P t

private lemma choose_count {g : ℕ} (gp : 0 < g) (gle : log g ≤ t.H) :
    ∃ i : Fin (P.k + 1),
      (↑(i.val + 1) : ℝ) * step P t ≤ log g + step P t ∧
      g < exp ((↑(i.val + 1) : ℝ) * step P t) := by
  have hs := step_pos P t
  have hlog : 0 ≤ log g := log_nonneg (Nat.one_le_cast.mpr gp)
  let q := log g / step P t
  have hq : q ≤ P.k := (div_le_iff₀ hs).mpr ((k_step P t).symm ▸ gle)
  refine ⟨⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hq)⟩, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hlog hs.le))) le_rfl
  · rw [← log_lt_iff_lt_exp (Nat.cast_pos.mpr gp), ← div_lt_iff₀ hs, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one q

lemma exists_record : Nonempty (Record P t) := by
  let G (ℓ) := Classical.choice (exists_factors (E_pos P) (entry_pos t ℓ))
  choose c low high using fun ℓ x =>
    choose_count P t ((G ℓ).pos x) (((G ℓ).log_le x).trans (entry_le t ℓ))
  change P.Code at c
  choose d hd using fun ℓ x => Digits.write none (coord c ℓ x) (high ℓ x)
  let b := Digits.base (step P t)
  -- Base and digits, padded with zeros
  let z : P.Axis → ℤ
    | none => b
    | some (ℓ, x, j) =>
      if h : j.val < len c ℓ x then (d ℓ x ⟨j.val, h⟩).val else 0
  refine ⟨⟨c, z, G, ?_, ?_, low⟩⟩
  · intro ℓ x
    apply hd ℓ x z rfl
    intro j
    simp [coord, z]
  · rintro (_ | ⟨ℓ, x, j⟩)
    · simpa [z, b] using Digits.base_le (step P t)
    · dsimp [z]
      split
      next h =>
        push_cast
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_le.mpr (d ℓ x ⟨j.val, h⟩).isLt.le).trans (Digits.base_le _)
      next =>
        simp only [Int.cast_zero, abs_zero]
        positivity

lemma step_big (bad : P.Bad t) : P.k ≤ step P t := by
  apply (le_div_iff₀ (k_pos P)).mpr
  rw [← sq]
  exact (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ (3 : ℕ))).trans bad.1

lemma eps_step (bad : P.Bad t) : 100 ≤ P.eps * step P t :=
  (hundred_le_eps_mul_k P).trans (mul_le_mul_of_nonneg_left (step_big P t bad) P.epos.le)

lemma step_le : step P t ≤ t.H := by
  conv_rhs => rw [← k_step P t]
  exact le_mul_of_one_le_left (step_pos P t).le P.one_le_k

namespace Record
variable {P t} (r : Record P t)

lemma small (bad : P.Bad t) (i) :
    |(r.z i : ℝ)| ≤ exp (2 * t.H / P.k) := by
  have hs : 1 ≤ step P t := P.one_le_k.trans (step_big P t bad)
  have he : 2 ≤ exp (step P t) := by linarith only [hs, add_one_le_exp (step P t)]
  refine (r.z_bound i).trans ?_
  rw [mul_div_assoc, ← step, two_mul, exp_add]
  nlinarith only [he]

lemma eval_entry (ℓ) : eval r.z ((digitForm r.c).a ℓ) = t.val ℓ := by
  conv_rhs => rw [← (r.factor ℓ).prod_pow]
  simp only [Form.a, map_prod, map_pow, r.eval_g, Nat.cast_prod, Nat.cast_pow]

end Record

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesArch
section

/-!
# Archimedean estimate

The coarse archimedean estimate holds for every block.
For the first block the degree budget gives a sharper cost;
we use this when actually extracting a saving.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

namespace Record
open Real

variable {P : Param} {t : Triple} (r : Record P t)

/-- Total digit cost, including up to one overhead digit per factor. -/
private lemma cost_entry (ℓ) :
    ((digitForm r.c).k ℓ : ℝ) * step P t ≤ log (t.val ℓ) + P.eps * t.H := by
  calc
    _ ≤ ∑ x, powIdx x * (log ((r.factor ℓ).g x) + step P t) := by
      rw [Form.k, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (r.cost ℓ x) (by positivity)
    _ ≤ _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, (r.factor ℓ).sum_log, ← Finset.sum_mul]
      conv_rhs => rw [← k_step P t, ← mul_assoc]
      have hs : (∑ x : Fin P.E, (powIdx x : ℝ)) ≤ (P.s : ℝ) ^ 2 := by
        exact_mod_cast sum_powIdx P
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((hs.trans (le_mul_of_one_le_left (by positivity) (by norm_num))).trans (headroom P))
        (step_pos P t).le)

private lemma cost_global :
    ((digitForm r.c).K : ℝ) * step P t ≤ t.H + P.eps * t.H := by
  obtain ⟨ℓ, he⟩ := K_eq r.c
  rw [he]
  exact (r.cost_entry ℓ).trans (add_le_add (entry_le t ℓ) le_rfl)

private lemma cost_all (ℓ) :
    (digitForm r.c).mu P.eps ℓ * step P t ≤ t.H + P.eps * t.H :=
  (mul_le_mul_of_nonneg_right (mu_le _ (eps_le_half P) ℓ) (step_pos P t).le).trans r.cost_global

private lemma cost_first :
    (digitForm r.c).mu P.eps 0 * step P t ≤
      (t.H + log t.a) / 2 + 2 * P.eps * t.H := by
  -- Allocate 1 / 2 − ε to the first entry and use the global bound for the rest.
  have ha := r.cost_entry 0
  change _ ≤ log t.a + _ at ha
  have hp := P.epos
  have hp' : 0 ≤ 1 / 2 - P.eps := sub_nonneg.mpr (eps_le_half P)
  rw [Form.mu, ite_eq_left rfl]
  linear_combination
    (1 / 2 + P.eps) * r.cost_global + (1 / 2 - P.eps) * ha +
    P.eps * Real.log_nonneg (Nat.one_le_cast.mpr t.apos)

/-- Paying also for coefficient masses, translation, and an extra
two degrees per unit T. -/
private lemma pay_errors (bad : P.Bad t) (ℓ) :
    (step P t + 3) * ((digitForm r.c).mu P.eps ℓ + 2) ≤
      (digitForm r.c).mu P.eps ℓ * step P t + 3 * P.eps * t.H := by
  have hp := P.epos
  have h₁ : 2 * step P t ≤ P.eps * t.H := by
    conv_rhs => rw [← k_step P t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_eps_mul_k P))
      (step_pos P t).le
  have h₂ : 6 ≤ P.eps * t.H :=
    ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)).trans
      (mul_le_mul_of_nonneg_left (step_le P t) hp.le)
  have h₃ : 3 * (digitForm r.c).mu P.eps ℓ ≤ P.eps * t.H := by
    have hm := (Nat.cast_nonneg _).trans (k_le_mu (digitForm r.c) hp.le ℓ)
    have hH := t.H_pos
    linear_combination
      P.eps / 2 * r.cost_all ℓ +
      (digitForm r.c).mu P.eps ℓ / 2 * ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)) +
      P.eps * t.H / 2 * ((eps_le_half P).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  linear_combination h₁ + h₂ + h₃

lemma arch_all (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (ℓ i j) :
    |((digitForm r.c).S P.eps T J r.z ℓ i j : ℝ)| ≤ exp (3 * (T * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c ℓ) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad ℓ).trans ?_) (by positivity)
  have hH := t.H_pos
  linear_combination r.cost_all ℓ + 4 * t.H * eps_le_half P

lemma arch_first (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (i j) :
    |((digitForm r.c).S P.eps T J r.z 0 i j : ℝ)| ≤
      exp (T * ((t.H + log t.a) / 2 + 5 * P.eps * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c 0) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad 0).trans ?_) (by positivity)
  linear_combination r.cost_first

end Record

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesDivisor
section

/-!
# Integer divisors by block

In each probe block the entries are Taylor coefficients up to order J
of products with given powers of each factor. Taking coefficients costs
at most J copies of each factor for divisibility, leaving an explicit
common integer divisor. We estimate this divisor in terms of the multiplicity
budgets and the radical, as in §4.3.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open MvPolynomial Real

variable {E : ℕ}

/-- Undifferentiated copies left for one exponent. -/
def remain (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota' ε T J x - J

variable {ε : ℝ} {T J : ℕ}

lemma remain_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T) (x : Fin E) :
    T * (((1 / 2) - 3 * ε) * powIdx x - (1 / 2)) ≤ remain ε T J x := by
  have hu : (quota ε T x : ℝ) ≤ (remain ε T J x : ℝ) + 3 * J := by
    exact_mod_cast (by unfold remain quota'; omega :
      quota ε T x ≤ remain ε T J x + 3 * J)
  unfold quota at hu
  linear_combination hu + hJ + ε * T * ((Nat.one_le_cast (α := ℝ)).mpr (powIdx_pos x))
    + (Nat.lt_floor_add_one ((T : ℝ) * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x))).le

namespace Factors
variable {n : ℕ} (G : Factors E n)

/-- Common divisor for the probe block built on these factors. -/
def divisor (ε : ℝ) (T J : ℕ) : ℕ :=
  ∏ x, G.g x ^ remain ε T J x

lemma divisor_pos : 0 < G.divisor ε T J :=
  Finset.prod_pos (fun x _ => pow_pos (G.pos x) _)

/-- In particular, a coprime pair of entries has coprime divisors. -/
lemma divisor_dvd_pow (hε : 0 ≤ ε) :
    G.divisor ε T J ∣ n ^ T := by
  conv_rhs => rw [← G.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro x _
  rw [← pow_mul]
  exact pow_dvd_pow _ ((Nat.sub_le ..).trans (quota'_le hε x))

lemma divisor_dvd_probe {σ : Type} (F : Form σ E)
    (z : σ → ℤ) (ℓ) (hg : ∀ x, eval z (F.g ℓ x) = G.g x) (r c) :
    (G.divisor ε T J : ℤ) ∣ F.S ε T J z ℓ r c := by
  rw [Form.S_apply]
  split
  case isFalse => exact dvd_zero _
  unfold Form.h divisor remain
  rw [coeff_translate, Nat.cast_prod]
  simp_rw [Nat.cast_pow, ← hg, ← map_pow, ← map_prod]
  exact map_dvd _ (Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)

/-- Log size recovered by divisibility in one block. The loss is small
per unit of the entry's log size (including for entry 1, with no loss). -/
lemma log_divisor_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (hn : 0 < n) (hE : 1 / (E : ℝ) ≤ 2 * ε) :
    T * ((log n - log (radical n)) / 2 - 4 * ε * log n)
      ≤ log (G.divisor ε T J) := by
  have hover : ∑ x, log (G.g x) ≤ log (radical n) + log n * (2 * ε) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n : ℝ))]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE (Real.log_nonneg (Nat.one_le_cast.mpr hn))))
  calc
    _ ≤ T * ((1 / 2 - 3 * ε) * log n - 1 / 2 * ∑ x, log (G.g x)) := by
      linear_combination (T : ℝ) / 2 * hover
    _ = ∑ x, (T * ((1 / 2 - 3 * ε) * powIdx x - 1 / 2)) * log (G.g x) := by
      rw [← G.sum_log, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [divisor, G.log_prod]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (remain_lb hε hJ x) (G.log_nonneg x))

end Factors

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesDimensions
section

/-!
# Probe dimensions

Monomials of bounded total degree on the axes index the rows in
one block, and similarly the columns. This gives a polynomial growth
bound in T, and (using a ratio of binomial coefficients) an aspect
bound independent of T. Blocks have a uniform bound on degree / T
over all the codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)

private lemma ascFactorial_bound {a b k : ℕ} (hk : 0 < k)
    (h : a ≤ k * b) (n : ℕ) :
    a.ascFactorial n ≤ k ^ n * b.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ', Nat.ascFactorial_succ, mul_mul_mul_comm k]
    refine Nat.mul_le_mul ?_ ih
    rw [mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hk)

/-- Compare dimensions by a ratio of (degree + 1), via termwise
comparison in the binomial coefficient formulas. -/
lemma compare_card (σ : Type*) [Fintype σ] {a b k : ℕ}
    (hk : 0 < k) (h : a + 1 ≤ k * (b + 1)) :
    card (Mon σ a) ≤ k ^ card σ * card (Mon σ b) := by
  refine Nat.le_of_mul_le_mul_left ?_ (card σ).factorial_pos
  rw [Mon.card, Mon.card,
    ← Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact ascFactorial_bound hk h _

variable (P : Param)

private lemma J_lo (T : ℕ) : T ≤ P.k * (P.J T + 1) := by
  have h := (Nat.lt_floor_add_one (P.rho * T)).le
  change 1 / (P.s : ℝ) ^ 3 * T ≤ (P.J T : ℝ) + 1 at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (pow_pos P.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right (s_cube_le P) (by positivity))

private lemma J_hi (T : ℕ) : P.J T ≤ T := by
  refine Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) ?_)
  linarith only [P.rho_le, P.ele]

private lemma k_bound : 10 ≤ P.k := by exact_mod_cast ten_le_k P

private lemma axis_margin : 1 + 3 * card P.Axis + 2 * card P.Axis ≤ P.k ^ 3 := by
  rw [pow_succ]
  have := k_bound P
  have sq : 1 ≤ P.k ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [sq, axis_le P, Nat.mul_le_mul_left (P.k ^ 2) (k_bound P)]

variable {P} (c : P.Code) {T : ℕ}

private lemma L_hi (hT : P.k ^ 2 ≤ T) (ℓ) :
    (digitForm c).L P.eps T (P.J T) ℓ + 1 ≤ P.k ^ 2 * T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := budget (J := P.J T) (digitForm c) P.epos.le (T_pos P hT) ℓ
  calc
    _ ≤ ((digitForm c).mu P.eps ℓ + 3) * T := by
      linarith only [hb, (Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
        Nat.cast_nonneg (α := ℝ) ((digitForm c).degH P.eps T (P.J T) ℓ)]
    _ ≤ _ := by
      gcongr
      exact (add_le_add_left (mu_le (digitForm c) (eps_le_half P) ℓ) _).trans
        (by exact_mod_cast K_rough c)

private lemma ratio (hT : P.k ^ 2 ≤ T) :
    card ((digitForm c).Row P.eps T (P.J T)) ≤
      P.k ^ (1 + 3 * card P.Axis) * card (Mon P.Axis (P.J T)) := by
  rw [Fintype.card_sigma]
  have hk := k_bound P
  calc
    _ ≤ ∑ _ : Fin 3,
          (P.k ^ 3) ^ (card P.Axis) * card (Mon P.Axis (P.J T)) := by
      refine Finset.sum_le_sum (fun ℓ _ => compare_card _ (by positivity) ?_)
      rw [pow_succ, mul_assoc]
      exact (L_hi c hT ℓ).trans (Nat.mul_le_mul_left _ (J_lo P T))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_add, pow_one, pow_mul, mul_assoc P.k]
      gcongr
      omega

open Real

lemma fits (hT : P.k ^ 2 ≤ T) : P.Fits (digitForm c) T := by
  have hk := k_bound P
  have hk' := k_pos P
  have hkt := k_le_T P hT
  have hd := axis_margin P
  have he : P.k ^ 3 ≤ P.k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col : card (Mon P.Axis (P.J T)) ≤ T ^ (2 * card P.Axis) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    gcongr
    have : 2 ≤ T := by omega
    nlinarith only [this, J_hi P T]
  have rat := ratio c hT
  constructor
  · apply rat.trans
    calc
      _ ≤ T ^ (1 + 3 * card P.Axis) * T ^ (2 * card P.Axis) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkt _) col
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (hd.trans he)
  · exact col.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne'), log_pow]
    gcongr
    calc
      _ ≤ (1 + 3 * card P.Axis : ℕ) * (P.k : ℝ) := by
        gcongr; exact log_le_self hk'.le
      _ ≤ _ := by
        norm_cast
        rw [pow_succ]
        gcongr
        exact (le_trans (by omega) hd).trans (Nat.pow_le_pow_right (by omega) (by decide))

end OAI.NumberTheory.ABC.Rational.Probes

end
end
end

-- OAI.NumberTheory.ABC.Rational.ProbesMain
section

/-!
# Saving and proof of the probe lemma

Putting together §§4.2–3: the three blocks gain at disjoint prime
sets. Their log divisibility gains outweigh even the cost at infinity
of the first block, with the first entry cancelling out — regardless
of how close it might be to one.

Guide to implementation of the probe lemma:

* `Grouping`: bounded-exponent factorization
* `Digits`: writing naturals in a base, and recovering by a polynomial
* `Bounds`: generic archimedean bounds via coefficient 1-norm
* `Divisor`: generic divisibility bounds
* `Codes`: the forms from digit counts
* `Dimensions`: growth in T, and aspect bound independent of T
* `Record`: encoding by a point
* `Arch`: specialized archimedean bounds, including first-block improvement
* Here: cancellation estimate and assembly

As compared with the paper, we pad the digit lists to use axes
of a fixed shape. Also our number of actual digits used per factor
can be slightly larger than the paper's (divide log size by H/k
rather than log base before flooring; still within budget).
Constants are conservative; we use the same formulas for divisibility
powers, with our parameters.
See the code and comments in `Base` for parameter conventions.
Full column rank isn't part of the probe lemma (certification by the
polynomial matrix later gives the necessary rank).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Real Probes

variable (t : Triple)

private lemma entries_pairwise :
    Pairwise (fun i j => (t.val i).Coprime (t.val j)) := by
  have hac : t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
  have hbc : t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact t.cop
  · exact hac
  · exact t.cop.symm
  · exact (h rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (h rfl).elim

private lemma sum_log_rad : ∑ ℓ, log (radical (t.val ℓ)) = t.R := by
  have habc : (t.a * t.b).Coprime t.c :=
    (entries_pairwise t (by decide : (0 : Fin 3) ≠ 2)).mul_left
      (entries_pairwise t (by decide : (1 : Fin 3) ≠ 2))
  rw [Fin.sum_univ_three, Triple.R, log_radical_mul habc, log_radical_mul t.cop]
  rfl

variable {t} {P : Param}

private lemma second_large (bad : P.Bad t) : t.H ≤ log t.b + P.eps * t.H := by
  calc
    _ ≤ log (t.b * 2) := by
      have hab : t.c ≤ t.b * 2 := by rw [← t.add, mul_two]; gcongr; exact t.ab
      exact log_le_log (Nat.cast_pos.mpr t.cpos) (by exact_mod_cast hab)
    _ = log t.b + log 2 := log_mul (Nat.cast_ne_zero.mpr t.bpos.ne') (by norm_num)
    _ ≤ _ := by
      have h : 100 ≤ P.eps * t.H :=
        (eps_step P t bad).trans (mul_le_mul_of_nonneg_left (step_le P t) P.epos.le)
      exact add_le_add le_rfl
        ((log_le_self (by norm_num : (0 : ℝ) ≤ 2)).trans ((by norm_num : (2 : ℝ) ≤ 100).trans h))

/-- The log of the first entry cancels. -/
private lemma gain (bad : P.Bad t) :
    (t.H + log t.a) / 2 + 5 * P.eps * t.H + 1 / P.s * t.H ≤
      ((∑ ℓ, log (t.val ℓ)) - t.R) / 2 - 12 * P.eps * t.H := by
  rw [Fin.sum_univ_three]
  change _ ≤ ((log t.a + log t.b + t.H) - t.R) / 2 - 12 * P.eps * t.H
  have hs : 1 / P.s ≤ P.eps := (div_le_iff₀ P.s_pos).mpr
    ((by norm_num : (1 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
  have hH := t.H_pos
  have hp := P.epos
  linear_combination second_large bad / 2 + bad.2 / 2 + t.H * hs +
    (63 / 2) * (mul_nonneg hp.le hH.le)

variable (r : Record P t) {T : ℕ}

private lemma per_entry (hT : P.k ^ 2 ≤ T) (ℓ) :
    T * ((log (t.val ℓ) - log (radical (t.val ℓ))) / 2 - 4 * P.eps * t.H) ≤
      log ((r.factor ℓ).divisor P.eps T (P.J T)) := by
  have hp := P.epos
  have hJ : 3 * (P.J T : ℝ) + 1 ≤ P.eps * T := by
    have j : (P.J T : ℝ) ≤ P.rho * T := Nat.floor_le (mul_nonneg P.rho_pos.le (by positivity))
    have jt : 100 ≤ P.eps * T :=
      (hundred_le_eps_mul_k P).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (k_le_T P hT)) hp.le)
    linarith only [j, jt, mul_le_mul_of_nonneg_right P.rho_le (Nat.cast_nonneg T)]
  have hE : 1 / (P.E : ℝ) ≤ 2 * P.eps := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos P))]
    have h : 3 ≤ P.eps * P.E := (div_le_iff₀' hp).mp (Nat.le_ceil _)
    linarith only [h]
  apply le_trans _ ((r.factor ℓ).log_divisor_lb hp.le hJ (entry_pos t ℓ) hE)
  gcongr
  exact entry_le t ℓ

lemma Probes.Record.good (bad : P.Bad t) (hT : P.k ^ 2 ≤ T) :
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      ((digitForm r.c).S P.eps T (P.J T) r.z) := by
  refine ⟨r.arch_all bad (T_pos P hT), ?_, ?_⟩
  · -- Saving
    refine ⟨fun ℓ => (r.factor ℓ).divisor P.eps T (P.J T),
      fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow P.epos.le)
        ((r.factor j).divisor_dvd_pow P.epos.le) ((entries_pairwise t h).pow _ _)
    · exact fun ℓ => (r.factor ℓ).divisor_dvd_probe (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (r.arch_first bad (T_pos P hT) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le]
      apply le_trans _ (Finset.sum_le_sum (fun ℓ _ => per_entry r hT ℓ))
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, sum_log_rad, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (T : ℝ) * gain bad
  · -- Disjoint row blocks
    intro ℓ h i j k
    rw [Form.S_apply, Form.S_apply]
    split
    · next hi => rw [ite_eq_right (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]

/-- Probe lemma (§§4.2–3). -/
theorem probeLemma : ProbeLemma := by
  intro P
  refine ⟨axis_le P, digitForm, fun c _ h => fits c h, ?_⟩
  intro t bad
  obtain ⟨r⟩ := exists_record P t
  exact ⟨r.c, r.z, r.small bad, r.eval_entry, fun _ h => r.good bad h⟩

end OAI.NumberTheory.ABC.Rational

end
end
end

