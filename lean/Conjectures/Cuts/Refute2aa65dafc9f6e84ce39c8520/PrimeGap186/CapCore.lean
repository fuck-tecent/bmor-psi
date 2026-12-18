import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CharacterAverages
import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.Preliminaries
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.IntegralCore
import Conjectures.TriangleLogSaving.F01b.PrimeGap186Packing.PackedNat
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.PackedProductCore
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.AngularCore
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.BinomialMomentCore
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.NewtonCore

section
/-!
# One-coordinate masses of the frozen cap cells

The cap restriction and pushforward to the Dickman density are supplied by the
community adaptation of OpenAI's PrimeGaps186. This file identifies the
actual physical cell with the corresponding half-open interval, including
the exact initial segment of constant masses, and exposes directed rational enclosures.
-/

open MeasureTheory PrimeGap186
open scoped ENNReal NNReal

namespace Physical186

theorem capMass_density (M j : ℕ) (hM : 0 < M) (hTop : M ≤ 68225) :
    capMass M j =
      ∫ t in Set.Ico ((j : ℝ) * (trialMesh : ℝ))
        (((j : ℝ) + 1) * (trialMesh : ℝ)),
        dickmanRho (t / ((M : ℝ) * (trialMesh : ℝ))) := by
  let c : ℝ := (M : ℝ) * (trialMesh : ℝ)
  let A := Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j : ℝ) + 1) * (trialMesh : ℝ))
  let f := fun X : Config => (X.mass : ℝ)
  have hc : 0 < c := mul_pos (Nat.cast_pos.mpr hM) mesh_pos
  have hT : c ≤ (trialLargestCap : ℝ) := by
    rw [trialLargestCap, Rat.cast_mul, Rat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTop) mesh_pos.le
  have hA : MeasurableSet A := measurableSet_Ico
  have hA0 : A ⊆ Set.Ici (0 : ℝ) := fun t ht =>
    (mul_nonneg (Nat.cast_nonneg _) mesh_pos.le).trans ht.1
  have hmeas : Measurable f := by
    have h : Measurable (fun X : Config => (X : Measure ℝ) Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
    simpa only [f, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h.ennreal_toReal
  have hres : trialPhysicalMeasure.restrict {X | below M X} =
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) • fragmentLaw c :=
    (fragmentLaw_full_configuration_cap_restriction _ c hc hT).2
  have hcell : capCell M j = f ⁻¹' A ∩ {X | below M X} := by
    ext X
    exact and_congr (cellIndex_iff X j) Iff.rfl
  have heq : trialPhysicalMeasure (capCell M j) =
      ∫⁻ t in A, ENNReal.ofReal (dickmanRho (t / c)) := by
    rw [hcell, ← Measure.restrict_apply (hmeas hA),
      ← Measure.map_apply hmeas hA, hres, Measure.map_smul _ hmeas.aemeasurable]
    change (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) •
      Measure.map (fun X : FiniteMeasure ℝ => (X.mass : ℝ)) (fragmentLaw c)) A = _
    rw [normalized_fragmentLaw_mass_eq_dickman c hc, withDensity_apply _ hA,
      Measure.restrict_restrict hA, Set.inter_eq_self_of_subset_left hA0]
  have hm : Measurable (fun t => dickmanRho (t/c)) :=
    dickmanRho_analytic.2.2.2.1.comp (measurable_id.div_const _)
  have hn : ∀ t : ℝ, 0 ≤ dickmanRho (t/c) :=
    fun t => (dickmanRho_analytic.2.2.2.2.2.1 (t/c)).1
  change (trialPhysicalMeasure (capCell M j)).toReal =
    ∫ t in A, dickmanRho (t/c)
  rw [heq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable]

theorem capMass_le_mesh (M j : ℕ) (hM : 0 < M) (hTop : M ≤ 68225) :
    capMass M j ≤ (trialMesh : ℝ) := by
  rw [capMass_density M j hM hTop]
  exact (dickmanRho_physical_cell M j hM _ mesh_pos).2.1

theorem capMass_initial (M j : ℕ) (hM : 0 < M) (hTop : M ≤ 68225) (hj : j < M) :
    capMass M j = (trialMesh : ℝ) := by
  rw [capMass_density M j hM hTop]
  exact (dickmanRho_physical_cell M j hM _ mesh_pos).2.2.1 hj

theorem capMass_grid (p : ℤ) (M J j : ℕ) (hM : 0 < M) (hTop : M ≤ 68225)
    (hMj : M ≤ j) (hj : j < J) :
    let G := dickmanDirectedGrid p M J
    let c : ℚ := (M : ℚ) * trialMesh
    let lo := trialMesh/2 * ((G.getD j (1,1)).1 + (G.getD (j+1) (1,1)).1)
      - trialMesh^3/(12*c^2)
    let hi := trialMesh/2 * ((G.getD j (1,1)).2 + (G.getD (j+1) (1,1)).2)
    max 0 (((lo.toDyadic p).toRat : ℚ) : ℝ) ≤ capMass M j ∧
      capMass M j ≤ ((-(((-hi).toDyadic p).toRat) : ℚ) : ℝ) := by
  have h := (dickmanDirectedGrid_physical_cell p M J j hM hj trialMesh
    (Rat.cast_pos.mp mesh_pos)).2.2.2 hMj
  rw [capMass_density M j hM hTop]
  simpa only [Rat.cast_mul, Rat.cast_natCast] using h

end Physical186
end

section
/-!
# Natural-number directed quadrature for Dickman values

The common integer scale is arbitrary. Each step needs the previous
endpoint and two consecutive endpoints from the preceding delay interval.
The cell output encloses the cell mass divided by its mesh width.
-/
open PrimeGap186 MeasureTheory

namespace Physical186.DickmanNat

abbrev Pair := ℕ × ℕ

def Covers (S : ℕ) (x : ℝ) (v : Pair) : Prop :=
  (v.1 : ℝ) ≤ S * x ∧ (S : ℝ) * x ≤ v.2 ∧ v.2 ≤ S

def up (n d : ℕ) := (n+d-1)/d

def step (M S j : ℕ) (prev left right : Pair) : Pair :=
  (prev.1 - (up left.2 (2*j) + up right.2 (2*(j+1))),
   min S (prev.2 + up S (2*M^3) - (left.1 / (2*j) + right.1 / (2*(j+1)))))

def cell (M S : ℕ) (left right : Pair) : Pair :=
  ((left.1 + right.1)/2 - up S (12*M^2),
   min S (up (left.2 + right.2) 2))

noncomputable def endpoint (M j : ℕ) := dickmanRho ((j : ℝ)/(M : ℝ))

theorem le_up (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ (up n d : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have hu : n ≤ up n d * d := by
    rw [up, Nat.mul_comm]
    have h₁ := Nat.div_add_mod (n+d-1) d
    have h₂ := Nat.mod_lt (n+d-1) hd
    omega
  exact_mod_cast hu

theorem clip_le (a b : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : (a : ℝ) - b ≤ x) : ((a-b : ℕ) : ℝ) ≤ x := by
  rcases le_total b a with hb|hb
  · rwa [Nat.cast_sub hb]
  · simpa only [Nat.sub_eq_zero_of_le hb, Nat.cast_zero] using hx

theorem le_clip (a b : ℕ) {x : ℝ} (h : x ≤ (a : ℝ) - b) :
    x ≤ ((a-b : ℕ) : ℝ) := by
  rcases le_total b a with hb|hb
  · rwa [Nat.cast_sub hb]
  · exact h.trans ((sub_nonpos.mpr (Nat.cast_le.mpr hb)).trans (Nat.cast_nonneg _))

theorem Covers.low_div {S : ℕ} {x : ℝ} {u : Pair} (hu : Covers S x u)
    (d : ℕ) (_hd : 0 < d) : ((u.1 / d : ℕ) : ℝ) ≤ S * (x/d) := by
  rw [← mul_div_assoc]
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right hu.1 (Nat.cast_nonneg d))

theorem Covers.high_div {S : ℕ} {x : ℝ} {u : Pair} (hu : Covers S x u)
    (d : ℕ) (hd : 0 < d) : S * (x/d) ≤ (up u.2 d : ℝ) := by
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right hu.2.1 (Nat.cast_nonneg d)).trans (le_up _ _ hd)

theorem initial (M S j : ℕ) (hM : 0 < M) (hj : j ≤ M) :
    Covers S (endpoint M j) (S,S) := by
  have hd : endpoint M j = 1 := dickmanRho_analytic.2.1 _
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_le.mpr hj)⟩
  simp [hd, Covers]

theorem step_covers {M S j : ℕ} (hM : 0 < M) (hj : M ≤ j)
    {prev left right : Pair}
    (hp : Covers S (endpoint M j) prev)
    (hl : Covers S (endpoint M (j-M)) left)
    (hr : Covers S (endpoint M (j+1-M)) right) :
    Covers S (endpoint M (j+1)) (step M S j prev left right) := by
  have hjp := hM.trans_le hj
  have h₁ := hl.low_div (2*j) (by positivity)
  have h₂ := hr.low_div (2*(j+1)) (by positivity)
  have h₃ := hl.high_div (2*j) (by positivity)
  have h₄ := hr.high_div (2*(j+1)) (by positivity)
  have h₅ := le_up S (2*M^3) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow]
    at h₁ h₂ h₃ h₄ h₅
  obtain ⟨ha,hb⟩ := dickmanRho_grid_step M j hM hj
  have ha' := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg S)
  have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg S)
  rw [mul_add, ← mul_div_assoc, mul_one] at hb'
  have hv := dickmanRho_analytic.2.2.2.2.2.1 (((j+1 : ℕ) : ℝ)/M)
  unfold Covers step
  dsimp only
  refine ⟨clip_le _ _ (mul_nonneg (Nat.cast_nonneg S) hv.1) ?_, ?_, min_le_left _ _⟩
  · rw [Nat.cast_add]
    have hprev := hp.1
    unfold endpoint at *
    linarith only [ha', hprev, h₃, h₄]
  · rw [Nat.cast_min, le_min_iff]
    refine ⟨mul_le_of_le_one_right (Nat.cast_nonneg S) hv.2, le_clip _ _ ?_⟩
    rw [Nat.cast_add,Nat.cast_add]
    have hprev := hp.2.1
    unfold endpoint at *
    linarith only [hb', hprev, h₁, h₂, h₅]

theorem cell_covers {M S : ℕ} {x a b : ℝ} (hM : 0 < M)
    {left right : Pair} (hl : Covers S a left) (hr : Covers S b right)
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hlo : (a+b)/2 - 1/(12 * (M : ℝ)^2) ≤ x) (hhi : x ≤ (a+b)/2) :
    Covers S x (cell M S left right) := by
  have h₁ : (((left.1+right.1)/2 : ℕ) : ℝ) ≤ ((left.1+right.1 : ℕ) : ℝ) / (2 : ℕ) :=
    Nat.cast_div_le
  have h₂ := le_up S (12*M^2) (by positivity)
  have h₃ := le_up (left.2+right.2) 2 (by decide)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] at h₁ h₂ h₃
  unfold Covers cell
  dsimp only
  refine ⟨clip_le _ _ (mul_nonneg (Nat.cast_nonneg S) hx) ?_, ?_, min_le_left _ _⟩
  · have h := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg S)
    rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one] at h
    linarith only [h, hl.1, hr.1, h₁, h₂]
  · rw [Nat.cast_min, le_min_iff]
    refine ⟨mul_le_of_le_one_right (Nat.cast_nonneg S) hx', ?_⟩
    linarith only [h₃, hl.2.1, hr.2.1, mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg S)]

end Physical186.DickmanNat
end

section
/-! The natural-number interval for each mass divided by the mesh width. -/

open PrimeGap186 MeasureTheory

namespace Physical186.DickmanNat

noncomputable def ratio (M j : ℕ) := capMass M j / (trialMesh : ℝ)

theorem ratio_initial (M S j : ℕ) (hM : 0 < M) (ht : M ≤ 68225) (hj : j < M) :
    Covers S (ratio M j) (S,S) := by
  rw [ratio, capMass_initial M j hM ht hj, div_self mesh_pos.ne']
  simp [Covers]

theorem ratio_covers {M S j : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (hj : M ≤ j)
    {left right : Pair} (hl : Covers S (endpoint M j) left)
    (hr : Covers S (endpoint M (j+1)) right) :
    Covers S (ratio M j) (cell M S left right) := by
  have h := dickmanRho_physical_cell M j hM _ mesh_pos
  dsimp only at h
  rw [← capMass_density M j hM ht] at h
  obtain ⟨hd, hu⟩ := h.2.2.2 hj
  rw [mul_div_mul_right _ _ mesh_pos.ne', mul_div_mul_right _ _ mesh_pos.ne'] at hd hu
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  apply cell_covers hM hl hr (div_nonneg h.1 mesh_pos.le)
    ((div_le_one mesh_pos).mpr h.2.1)
  · rw [le_div_iff₀ mesh_pos]
    refine le_trans ?_ ((le_max_right _ _).trans hd)
    unfold endpoint
    push_cast
    have hh := mesh_pos
    apply le_of_eq
    field_simp
  · rw [div_le_iff₀ mesh_pos]
    refine hu.trans (le_of_eq ?_)
    unfold endpoint
    push_cast
    ring

theorem Covers.capMass_bounds {M S j : ℕ} {v : Pair}
    (h : Covers S (ratio M j) v) (hS : 0 < S) :
    (v.1 : ℝ) * (trialMesh : ℝ) / S ≤ capMass M j ∧
    capMass M j ≤ (v.2 : ℝ) * (trialMesh : ℝ) / S := by
  have hs : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  obtain ⟨ha,hb,_⟩ := h
  rw [ratio, ← mul_div_assoc, le_div_iff₀ mesh_pos] at ha
  rw [ratio, ← mul_div_assoc, div_le_iff₀ mesh_pos] at hb
  rw [div_le_iff₀ hs, le_div_iff₀ hs, mul_comm (capMass M j)]
  exact ⟨ha,hb⟩

end Physical186.DickmanNat
end

section
/-! Pairwise bit packing for adjacent Dickman endpoints and cell masses. -/
namespace Physical186.DickmanNat

def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => pack w n f + (f n <<< (w*n))

def packP (w n : ℕ) (f : ℕ → Pair) : Pair :=
  (pack w n (fun i => (f i).1), pack w n (fun i => (f i).2))

def join (r : ℕ) (x y : Pair) : Pair :=
  (x.1 + (y.1 <<< r), x.2 + (y.2 <<< r))

def lower (r : ℕ) (x : Pair) : Pair :=
  (x.1 &&& ((1 <<< r)-1), x.2 &&& ((1 <<< r)-1))

def upper (r : ℕ) (x : Pair) : Pair :=
  (x.1 >>> r, x.2 >>> r)

def get (w : ℕ) (x : Pair) (i : ℕ) : Pair :=
  lower w (upper (w*i) x)

def rep (w n : ℕ) := ((1 <<< (w*n))-1) / ((1 <<< w)-1)

def constant (w n : ℕ) (v : Pair) : Pair :=
  let u := rep w n
  (u*v.1,u*v.2)

def Fits (r : ℕ) (x : Pair) : Prop :=
  x.1 < 2 ^ r ∧ x.2 < 2 ^ r

theorem Covers.fits {S w : ℕ} {x : ℝ} {v : Pair} (h : Covers S x v) (hw : S < 2 ^ w) :
    Fits w v := by
  have h₁ : v.1 ≤ v.2 := Nat.cast_le.mp (h.1.trans h.2.1)
  exact ⟨h₁.trans_lt (h.2.2.trans_lt hw), h.2.2.trans_lt hw⟩

theorem pack_fits {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i, i < n → f i < 2^w) :
    pack w n f < 2^(w*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hh := ih fun i hi => h i (by omega)
    have hf : f n + 1 ≤ 2^w := h n (by omega)
    rw [pack, Nat.shiftLeft_eq, mul_add, mul_one, pow_add]
    have hv := Nat.mul_le_mul_left (2^(w*n)) hf
    nlinarith only [hv,hh]

theorem packP_fits {w n : ℕ} {f : ℕ → Pair} (h : ∀ i, i < n → Fits w (f i)) :
    Fits (w*n) (packP w n f) :=
  ⟨pack_fits (fun i hi => (h i hi).1),pack_fits (fun i hi => (h i hi).2)⟩

theorem pack_add (w m n : ℕ) (f : ℕ → ℕ) :
    pack w (m+n) f = pack w m f + (pack w n (fun i => f (m+i)) <<< (w*m)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [← Nat.add_assoc, pack, ih, pack]
    simp only [Nat.shiftLeft_eq, mul_add w m n, pow_add]
    ring

theorem packP_add (w m n : ℕ) (f : ℕ → Pair) :
    packP w (m+n) f =
      join (w*m) (packP w m f) (packP w n (fun i => f (m+i))) :=
  Prod.ext (pack_add w m n (fun i => (f i).1)) (pack_add w m n (fun i => (f i).2))

theorem lower_join {r : ℕ} {x : Pair} (hx : Fits r x) (y : Pair) :
    lower r (join r x y) = x := by
  simp only [lower,join,Nat.shiftLeft_eq, one_mul,Nat.and_two_pow_sub_one_eq_mod,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx.2]

theorem upper_join {r : ℕ} {x : Pair} (hx : Fits r x) (y : Pair) :
    upper r (join r x y) = y := by
  simp only [upper,join,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hx.1,
    Nat.div_eq_of_lt hx.2, zero_add]

@[simp] theorem packP_one (w : ℕ) (f : ℕ → Pair) :
    packP w 1 f = f 0 := by simp [packP,pack]

theorem lower_packP {w m n : ℕ} {f : ℕ → Pair} (h : ∀ i, i < m → Fits w (f i)) :
    lower (w*m) (packP w (m+n) f) = packP w m f := by
  rw [packP_add, lower_join (packP_fits h)]

theorem upper_packP {w m n : ℕ} {f : ℕ → Pair} (h : ∀ i, i < m → Fits w (f i)) :
    upper (w*m) (packP w (m+n) f) = packP w n (fun i => f (m+i)) := by
  rw [packP_add, upper_join (packP_fits h)]

theorem get_packP {w n i : ℕ} {f : ℕ → Pair} (h : ∀ j, j < n → Fits w (f j)) (hi : i < n) :
    get w (packP w n f) i = f i := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
  subst n
  rw [get, Nat.add_assoc, upper_packP (fun j hj => h j (by omega))]
  have hv := lower_packP (n := k) (w := w) (m := 1) (f := fun j => f (i+j))
    (fun j hj => h _ (by omega))
  simpa using hv

theorem rep_eq_pack {w : ℕ} (hw : 0 < w) (n a : ℕ) :
    rep w n * a = pack w n (fun _ => a) := by
  have hp : 1 < 2^w := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw.ne'
  have hm (j : ℕ) : 1 ≤ 2^(w*j) := Nat.one_le_pow _ _ (by decide)
  have hid : 2^(w*n) - 1 = pack w n (fun _ => 1) * (2^w - 1) := by
    induction n with
    | zero => simp [pack]
    | succ i ih =>
      rw [pack, Nat.shiftLeft_eq, one_mul, add_mul, ← ih, mul_add w i 1,
        mul_one, pow_add, Nat.mul_sub, mul_one]
      have := hm i
      have := Nat.le_mul_of_pos_right (2^(w*i)) (show 0 < 2^w by omega)
      omega
  rw [rep, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, hid, Nat.mul_div_cancel]
  · clear hid
    induction n with
    | zero => simp [pack]
    | succ i ih =>
      rw [pack, pack, add_mul, ih]
      simp [Nat.shiftLeft_eq, mul_comm]
  · omega

theorem constant_eq_packP {w : ℕ} (hw : 0 < w) (n : ℕ) (v : Pair) :
    constant w n v = packP w n (fun _ => v) :=
  Prod.ext (rep_eq_pack hw _ _) (rep_eq_pack hw _ _)

end Physical186.DickmanNat
end

section
/-! Point and normalized cell intervals indexed by the physical cell number. -/

namespace Physical186.DickmanNat

def point (M S : ℕ) : ℕ → Pair
  | 0 => (S,S)
  | j+1 => if h : 0 < M ∧ M ≤ j then
      step M S j (point M S j) (point M S (j-M)) (point M S (j+1-M))
    else (S,S)
termination_by j => j

def mass (M S j : ℕ) : Pair :=
  if j < M then (S,S) else cell M S (point M S j) (point M S (j+1))

theorem point_initial {M S j : ℕ} (hj : j ≤ M) : point M S j = (S,S) := by
  cases j with
  | zero => rw [point]
  | succ j =>
    rw [point, dite_eq_right]
    omega

theorem point_next {M S j : ℕ} (hM : 0 < M) (hj : M ≤ j) :
    point M S (j+1) =
      step M S j (point M S j) (point M S (j-M)) (point M S (j+1-M)) := by
  rw [point, dite_eq_left ⟨hM,hj⟩]

theorem point_covers {M : ℕ} (hM : 0 < M) (S j : ℕ) :
    Covers S (endpoint M j) (point M S j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j ≤ M
    · rw [point_initial hj]
      exact initial _ _ _ hM hj
    cases j with
    | zero => omega
    | succ j =>
      rw [point_next hM (by omega)]
      exact step_covers hM (by omega) (ih j (by omega))
        (ih _ (by omega)) (ih _ (by omega))

theorem mass_covers {M : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (S j : ℕ) :
    Covers S (ratio M j) (mass M S j) := by
  rw [mass]
  split
  · exact ratio_initial _ _ _ hM ht (by assumption)
  · exact ratio_covers hM ht (by omega) (point_covers hM _ _) (point_covers hM _ _)

theorem point_fits {M S w : ℕ} (hM : 0 < M) (hw : S < 2^w) (j : ℕ) :
    Fits w (point M S j) := (point_covers hM S j).fits hw

theorem mass_fits {M S w : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (hw : S < 2^w) (j : ℕ) :
    Fits w (mass M S j) := (mass_covers hM ht S j).fits hw

theorem pack_congr {w n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i, i < n → f i = g i) : pack w n f = pack w n g := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, h _ (by omega), ih (fun i hi => h _ (by omega))]

theorem packP_congr {w n : ℕ} {f g : ℕ → Pair}
    (h : ∀ i, i < n → f i = g i) : packP w n f = packP w n g :=
  Prod.ext (pack_congr (fun i hi => congrArg Prod.fst (h i hi)))
    (pack_congr (fun i hi => congrArg Prod.snd (h i hi)))

def segment (w n j : ℕ) (f : ℕ → Pair) := packP w n (fun i => f (j+i))

theorem segment_add (w n k j : ℕ) (f : ℕ → Pair) :
    segment w (n+k) j f = join (w*n) (segment w n j f) (segment w k (j+n) f) := by
  simp only [segment, packP_add w n k, Nat.add_assoc]

@[simp] theorem segment_one (w j : ℕ) (f : ℕ → Pair) : segment w 1 j f = f j := by
  simp [segment]

theorem segment_lower {w n k j : ℕ} {f : ℕ → Pair} (h : ∀ i, Fits w (f i)) :
    lower (w*n) (segment w (n+k) j f) = segment w n j f := by
  rw [segment_add]
  exact lower_join (packP_fits (f := fun i => f (j+i)) (fun _ _ => h _)) _

theorem segment_upper {w n k j : ℕ} {f : ℕ → Pair} (h : ∀ i, Fits w (f i)) :
    upper (w*n) (segment w (n+k) j f) = segment w k (j+n) f := by
  rw [segment_add]
  exact upper_join (packP_fits (f := fun i => f (j+i)) (fun _ _ => h _)) _

end Physical186.DickmanNat
end

section
/-! A divide-and-conquer scan over one delay interval, with exactly one
shared old endpoint between the left and right halves. -/
namespace Physical186.DickmanNat

structure Run where
  last : Pair
  values : Pair
  masses : Pair

def one (M S w j : ℕ) (prev old : Pair) : Run :=
  let left := lower w old
  let right := upper w old
  let y := step M S j prev left right
  ⟨y, prev, cell M S prev y⟩

def run (M S w : ℕ) : ℕ → ℕ → ℕ → Pair → Pair → Run
  | 0, _, j, prev, old => one M S w j prev old
  | d+1, n, j, prev, old =>
    if n ≤ 1 then one M S w j prev old else
      let m := n/2
      let x := run M S w d m j prev (lower (w*(m+1)) old)
      let y := run M S w d (n-m) (j+m) x.last (upper (w*m) old)
      ⟨y.last, join (w*m) x.values y.values, join (w*m) x.masses y.masses⟩

def spec (M S w n j : ℕ) : Run :=
  ⟨point M S (j+n), segment w n j (point M S), segment w n j (mass M S)⟩

theorem one_eq_spec {M S w j : ℕ} (hM : 0 < M) (hw : S < 2^w) (hj : M ≤ j) :
    one M S w j (point M S j) (segment w 2 (j-M) (point M S)) = spec M S w 1 j := by
  have h : segment w 2 (j-M) (point M S) =
      join w (point M S (j-M)) (point M S (j+1-M)) := by
    rw [segment_add w 1 1, segment_one, segment_one, mul_one, show j-M+1=j+1-M by omega]
  rw [h]
  simp only [one, lower_join (point_fits hM hw _), upper_join (point_fits hM hw _),
    spec, segment_one, mass, ite_eq_right (not_lt.mpr hj), point_next hM hj]

theorem run_eq_spec {M S w n j d : ℕ} (hM : 0 < M) (hw : S < 2^w) (hj : M ≤ j)
    (hn : 0 < n) (hsize : n ≤ 2^d) :
    run M S w d n j (point M S j) (segment w (n+1) (j-M) (point M S)) =
      spec M S w n j := by
  induction d generalizing n j with
  | zero =>
    have : n = 1 := by rw [pow_zero] at hsize; omega
    subst n
    exact one_eq_spec hM hw hj
  | succ d ih =>
    rw [run]
    split
    · have : n = 1 := by omega
      subst n
      exact one_eq_spec hM hw hj
    · let m := n/2
      rw [pow_succ] at hsize
      have hlow : lower (w*(m+1)) (segment w (n+1) (j-M) (point M S)) =
          segment w (m+1) (j-M) (point M S) := by
        rw [show n+1=m+1+(n-m) by omega, segment_lower (point_fits hM hw)]
      have hupper : upper (w*m) (segment w (n+1) (j-M) (point M S)) =
          segment w (n-m+1) (j+m-M) (point M S) := by
        rw [show n+1=m+(n-m+1) by omega, segment_upper (point_fits hM hw),
          show j-M+m=j+m-M by omega]
      have hleft := ih (j := j) (n := m) hj (by omega) (by omega)
      have hright := ih (j := j+m) (n := n-m) (by omega) (by omega) (by omega)
      dsimp only
      rw [hlow, hupper, hleft]
      simp only [spec] at hright ⊢
      rw [hright, ← segment_add, ← segment_add, Nat.add_assoc j m (n-m),
        show m+(n-m)=n by omega]

end Physical186.DickmanNat
end

section
/-!
# Directed packed Dickman grid

For every positive cap at most 68225, any integer scale fitting in one
lane, and any length, a packed pair of arrays encloses the actual physical
cell masses divided by the mesh. Only the final delay interval can be short.
-/
namespace Physical186.DickmanNat

def appendRun (M S w k n : ℕ) (prev : Run) : Run :=
  let j := (k+1)*M
  let old := lower (w*(n+1)) (join (w*M) prev.values prev.last)
  let y := run M S w 17 n j prev.last old
  ⟨y.last, y.values, join (w*j) prev.masses y.masses⟩

def full (M S w : ℕ) : ℕ → Run
  | 0 => ⟨(S,S), constant w M (S,S), constant w M (S,S)⟩
  | k+1 => appendRun M S w k M (full M S w k)

def grid (M S w J : ℕ) : Pair :=
  match J/M with
  | 0 => constant w J (S,S)
  | k+1 =>
    let prev := full M S w k
    if J % M = 0 then prev.masses else (appendRun M S w k (J % M) prev).masses

def assembled (M S w k n : ℕ) : Run :=
  ⟨point M S (k*M+n), segment w n (k*M) (point M S), segment w (k*M+n) 0 (mass M S)⟩

theorem appendRun_eq {M S w k n : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hn : 0 < n) (hnM : n ≤ M) :
    appendRun M S w k n (assembled M S w k M) = assembled M S w (k+1) n := by
  have hfit := point_fits hM hw
  have old : lower (w*(n+1)) (join (w*M) (segment w M (k*M) (point M S))
      (point M S (k*M+M))) = segment w (n+1) (k*M) (point M S) := by
    have he := segment_add w M 1 (k*M) (point M S)
    rw [segment_one] at he
    rw [← he, show M+1=n+1+(M-n) by omega]
    exact segment_lower hfit
  have hr := run_eq_spec (d := 17) (j := (k+1)*M) hM hw
    (by rw [Nat.succ_mul]; omega) hn (by omega)
  rw [Nat.succ_mul, Nat.add_sub_cancel] at hr
  simp only [appendRun, assembled, Nat.succ_mul, old, hr, spec]
  rw [segment_add w (k*M+M) n 0 (mass M S), zero_add]

theorem full_eq {M S w : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (k : ℕ) :
    full M S w k = assembled M S w k M := by
  induction k with
  | zero =>
    have hv : constant w M (S,S) = segment w M 0 (point M S) := by
      rw [constant_eq_packP hw0]
      exact packP_congr (fun i hi => (point_initial (by omega)).symm)
    have hu : constant w M (S,S) = segment w M 0 (mass M S) := by
      rw [constant_eq_packP hw0]
      apply packP_congr
      intro i hi
      rw [zero_add, mass, ite_eq_left hi]
    simp only [full, assembled, zero_mul, zero_add, point_initial le_rfl, ← hv, ← hu]
  | succ k ih =>
    rw [full, ih, appendRun_eq hM ht hw hM le_rfl]

theorem grid_eq {M S w : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (J : ℕ) :
    grid M S w J = packP w J (mass M S) := by
  have hq := Nat.mod_add_div J M
  have hr := Nat.mod_lt J hM
  rw [grid]
  cases hk : J / M with
  | zero =>
    rw [hk, mul_zero] at hq
    rw [constant_eq_packP hw0]
    apply packP_congr
    intro i hi
    rw [mass, ite_eq_left (by omega)]
  | succ k =>
    rw [hk, Nat.mul_comm, Nat.succ_mul] at hq
    dsimp only
    rw [full_eq hM ht hw hw0]
    split
    · simp only [assembled,segment,zero_add]
      rw [show k*M+M=J by omega]
    · rw [appendRun_eq hM ht hw (by omega) hr.le]
      simp only [assembled, segment, zero_add, Nat.succ_mul]
      rw [show k*M+M+J % M=J by omega]

theorem grid_covers {M S w J j : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (hj : j < J) :
    Covers S (ratio M j) (get w (grid M S w J) j) := by
  rw [grid_eq hM ht hw hw0, get_packP (fun i _ => mass_fits hM ht hw i) hj]
  exact mass_covers hM ht S j

theorem grid_bounds {M S w J j : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (hj : j < J) (hS : 0 < S) :
    let v := get w (grid M S w J) j
    (v.1 : ℝ) * (PrimeGap186.trialMesh : ℝ) / S ≤ capMass M j ∧
    capMass M j ≤ (v.2 : ℝ) * (PrimeGap186.trialMesh : ℝ) / S :=
  (grid_covers hM ht hw hw0 hj).capMass_bounds hS

end Physical186.DickmanNat
end

section
/-!
# The cap affects at most two coordinates in every trial mask

The fixed radial support is shorter than three times the smallest cap.
We give an exact quadratic identity for the product of normalized masses.
-/

open Finset PrimeGap186

namespace Physical186.DickmanNat

variable {ι : Type*} [Fintype ι]

def active (M : ℕ) (x : ι → ℕ) : Finset ι :=
  univ.filter fun i => M ≤ x i

@[simp] theorem mem_active {M : ℕ} {x : ι → ℕ} {i : ι} :
    i ∈ active M x ↔ M ≤ x i := by simp [active]

theorem active_card_mul_le (M : ℕ) (x : ι → ℕ) :
    (active M x).card * M ≤ ∑ i, x i := by
  calc
    _ = ∑ _i ∈ active M x, M := by simp
    _ ≤ ∑ i ∈ active M x, x i := sum_le_sum (fun _ h => mem_active.mp h)
    _ ≤ ∑ i, x i := sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)

theorem active_card_le_two {M : ℕ} {x : ι → ℕ} (h : ∑ i, x i < 3*M) :
    (active M x).card ≤ 2 := by
  have hlt := (active_card_mul_le M x).trans_lt h
  by_contra! hgt
  exact hlt.not_ge (Nat.mul_le_mul_right _ hgt)

theorem active_trial {M : ℕ} {x : ι → ℕ}
    (hb : 35265 ≤ M) (h : ∑ i, x i ≤ 98263) :
    (active M x).card ≤ 2 :=
  active_card_le_two (by omega)

theorem ratio_eq_one {M j : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (hj : j < M) :
    ratio M j = 1 := by
  rw [ratio, capMass_initial M j hM ht hj, div_self mesh_pos.ne']

theorem prod_ratio_active {M : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (x : ι → ℕ) :
    ∏ i, ratio M (x i) = ∏ i ∈ active M x, ratio M (x i) := by
  symm
  apply prod_subset (subset_univ _)
  intro i _ hi
  exact ratio_eq_one hM ht (lt_of_not_ge fun h => hi (mem_active.mpr h))

theorem prod_capMass {M : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (x : ι → ℕ) :
    ∏ i, capMass M (x i) =
      (trialMesh : ℝ) ^ Fintype.card ι * ∏ i ∈ active M x, ratio M (x i) := by
  rw [← prod_ratio_active hM ht]
  simp only [ratio, prod_div_distrib, prod_const, card_univ]
  exact (mul_div_cancel₀ _ (pow_ne_zero _ mesh_pos.ne')).symm

omit [Fintype ι] in
private theorem prod_quadratic (s : Finset ι) (f : ι → ℝ) (hs : s.card ≤ 2) :
    ∏ i ∈ s, f i =
      1 - (∑ i ∈ s, (1-f i)) +
        ((∑ i ∈ s, (1-f i))^2 - ∑ i ∈ s, (1-f i)^2)/2 := by
  classical
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h|h|h
  · simp [card_eq_zero.mp h]
  · obtain ⟨i,h⟩ := card_eq_one.mp h
    rw [h, prod_singleton, sum_singleton, sum_singleton]
    ring
  · obtain ⟨i,j,hij,h⟩ := card_eq_two.mp h
    simp only [h, prod_pair hij, sum_pair hij]
    ring

theorem prod_defect_quadratic {M : ℕ} {x : ι → ℕ} (f : ι → ℝ)
    (hf : ∀ i, x i < M → f i = 1) (h : ∑ i, x i < 3*M) :
    ∏ i, f i =
      1 - (∑ i, (1-f i)) + ((∑ i, (1-f i))^2 - ∑ i, (1-f i)^2)/2 := by
  have he (i : ι) (hi : i ∉ active M x) := hf i (lt_of_not_ge fun h => hi (mem_active.mpr h))
  have hp : ∏ i ∈ active M x, f i = ∏ i, f i :=
    prod_subset (subset_univ _) fun i _ hi => he i hi
  have hs : ∑ i ∈ active M x, (1-f i) = ∑ i, (1-f i) :=
    sum_subset (subset_univ _) fun i _ hi => by rw [he i hi, sub_self]
  have hq : ∑ i ∈ active M x, (1-f i)^2 = ∑ i, (1-f i)^2 :=
    sum_subset (subset_univ _) fun i _ hi => by rw [he i hi, sub_self]; norm_num
  rw [← hp, ← hs, ← hq]
  exact prod_quadratic _ _ (active_card_le_two h)

theorem prod_ratio_quadratic {M : ℕ} {x : ι → ℕ}
    (hb : 35265 ≤ M) (ht : M ≤ 68225) (h : ∑ i, x i ≤ 98263) :
    ∏ i, ratio M (x i) =
      1 - (∑ i, (1-ratio M (x i))) +
        ((∑ i, (1-ratio M (x i)))^2 - ∑ i, (1-ratio M (x i))^2)/2 :=
  prod_defect_quadratic (M := M) (x := x) _ (fun _ hj => ratio_eq_one (by omega) ht hj)
    (by omega)

end Physical186.DickmanNat
end

section
/-!
# Interface for the packed nonnegative convolution kernel

A b-bit fractional scale requires b+1 bits even before multiplication, since
the first M cells store the exact integer 2^b. The lane size may also be
increased to match later operations, without repacking the result.
-/

namespace Physical186.DickmanNat

theorem pack_eq_packedNat (w J : ℕ) (f : ℕ → ℕ) :
    pack w J f = PackedNat.pack (2^w) J f := by
  induction J with
  | zero => simp [pack,PackedNat.pack]
  | succ n ih =>
    rw [pack, ih, PackedNat.pack, PackedNat.pack, Finset.sum_range_succ, Nat.shiftLeft_eq,
      pow_mul]

theorem grid_packed {M S w : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (J : ℕ) :
    grid M S w J =
      (PackedNat.pack (2^w) J (fun j => (mass M S j).1),
       PackedNat.pack (2^w) J (fun j => (mass M S j).2)) := by
  rw [grid_eq hM ht hw hw0, packP, pack_eq_packedNat, pack_eq_packedNat]

theorem grid_fits {M S w : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (J : ℕ) :
    Fits (w*J) (grid M S w J) := by
  rw [grid_eq hM ht hw hw0]
  exact packP_fits (fun i _ => mass_fits hM ht hw i)

theorem grid_digit {M S w J j : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (hj : j < J) :
    let v := grid M S w J
    (PackedNat.get w v.1 j, PackedNat.get w v.2 j) = mass M S j := by
  change get w (grid M S w J) j = _
  rw [grid_eq hM ht hw hw0, get_packP (fun i _ => mass_fits hM ht hw i) hj]

theorem grid_dyadic {M J j b w : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : b < w) (hj : j < J) :
    let v := grid M (2^b) w J
    (PackedNat.get w v.1 j : ℝ) / 2^b ≤ ratio M j ∧
    ratio M j ≤ (PackedNat.get w v.2 j : ℝ) / 2^b ∧
    PackedNat.get w v.2 j ≤ 2^b := by
  have hw' : (2:ℕ)^b < 2^w := Nat.pow_lt_pow_right (by decide) hw
  have hv := grid_covers (S := 2^b) hM ht hw' (by omega) hj
  have hh : 0 < (2:ℝ)^b := by positivity
  obtain ⟨hl,hu,hs⟩ := hv
  push_cast at hl hu
  exact ⟨(div_le_iff₀ hh).mpr (by rw [mul_comm]; exact hl),
    (le_div_iff₀ hh).mpr (by rw [mul_comm]; exact hu), hs⟩

end Physical186.DickmanNat
end

section
/-! Check all relative widths by one guarded packed subtraction.

Digit i contains g+(D+C)*lo_i-D*hi_i with g=2^p. All digits are in [0,2g)
so the top bit tests D*hi_i ≤ (D+C)*lo_i. The mask may select a initial segment.
-/

namespace Physical186.DickmanNat

open Finset

def comparePrefix (p J L D C : ℕ) (v : Pair) : Bool :=
  let g := (1:ℕ) <<< p
  let guard := rep (p+1) J * g
  let mask := rep (p+1) L * g
  ((guard + v.1 * (D+C) - v.2 * D) &&& mask) == mask

private theorem pack_subtraction {p J D C : ℕ} {a b : ℕ → ℕ}
    (h : ∀ i, i < J → b i * D ≤ 2^p) :
    PackedNat.pack (2^(p+1)) J (fun _ => 2^p) +
      PackedNat.pack (2^(p+1)) J a * (D+C) - PackedNat.pack (2^(p+1)) J b * D =
      PackedNat.pack (2^(p+1)) J (fun i => 2^p + a i * (D+C) - b i * D) := by
  have he :
      PackedNat.pack (2^(p+1)) J (fun _ => 2^p) +
        PackedNat.pack (2^(p+1)) J a * (D+C) =
      PackedNat.pack (2^(p+1)) J (fun i => 2^p + a i * (D+C) - b i * D) +
        PackedNat.pack (2^(p+1)) J b * D := by
    simp only [PackedNat.pack, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have ht : 2^p + a i * (D+C) - b i * D + b i * D = 2^p + a i * (D+C) :=
      Nat.sub_add_cancel ((h i (mem_range.mp hi)).trans (Nat.le_add_right _ _))
    calc
      _ = (2^p + a i * (D+C)) * (2^(p+1))^i := by ring
      _ = _ := by
        conv_lhs => rw [← ht]
        ring
  rw [he, Nat.add_sub_cancel]

theorem comparePrefix_sound {p J L D C : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ i, i < J → a i * (D+C) < 2^p)
    (hb : ∀ i, i < J → b i * D ≤ 2^p)
    (hh : comparePrefix p J L D C
      (PackedNat.pack (2^(p+1)) J a, PackedNat.pack (2^(p+1)) J b) = true)
    {j : ℕ} (hj : j < J) (hl : j < L) :
    b j * D ≤ a j * (D+C) := by
  simp only [comparePrefix, beq_iff_eq, Nat.shiftLeft_eq, one_mul,
    rep_eq_pack (Nat.succ_pos p), pack_eq_packedNat, pack_subtraction hb] at hh
  have hh' := congrArg (fun z => PackedNat.get (p+1) z j) hh
  have hr : (2:ℕ)^(p+1) = 2^p*2 := pow_succ _ _
  have hg : (2:ℕ)^p < 2^(p+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hfit (i : ℕ) (hi : i < J) : 2^p + a i * (D+C) - b i * D < 2^(p+1) := by
    have := ha i hi
    omega
  rw [PackedNat.get_land, PackedNat.get_pack hj _ hfit,
    PackedNat.get_pack hl _ (fun _ _ => hg)] at hh'
  have he : 2^p ≤ 2^p + a j * (D+C) - b j * D :=
    (le_of_eq hh'.symm).trans Nat.and_le_left
  have := Nat.two_pow_pos p
  omega

def gridCheck (M S p J L D C : ℕ) : Bool :=
  comparePrefix p J L D C (grid M S (p+1) J)

theorem gridCheck_sound {M S p J L D C : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hD : 0 < D) (hscale : S * (D+C) < 2^p)
    (hc : gridCheck M S p J L D C = true)
    {j : ℕ} (hj : j < J) (hl : j < L) :
    (mass M S j).2 * D ≤ (mass M S j).1 * (D+C) := by
  have hw : S < 2^(p+1) :=
    (Nat.le_mul_of_pos_right S (by omega : 0 < D+C)).trans_lt
      (hscale.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [gridCheck, grid_packed hM ht hw (Nat.succ_pos p)] at hc
  refine comparePrefix_sound ?_ ?_ hc hj hl
  · intro i _
    have ⟨h₀,h₁,h₂⟩ := mass_covers hM ht S i
    exact (Nat.mul_le_mul_right _ ((Nat.cast_le.mp (h₀.trans h₁)).trans h₂)).trans_lt hscale
  · intro i _
    exact (Nat.mul_le_mul (mass_covers hM ht S i).2.2 (Nat.le_add_right _ _)).trans hscale.le

end Physical186.DickmanNat
end

section
/-! A single lower endpoint and a uniform relative correction suffice for
positive products. The second entry estimate only needs j < J - M. -/

open Finset PrimeGap186

namespace Physical186.DickmanNat

noncomputable def down (M b j : ℕ) : ℝ := ((mass M (2^b) j).1 : ℝ) / 2^b
noncomputable def factor (C : ℕ) : ℝ := (10^12 + (C : ℝ)) / 10^12

def Width (M b L C : ℕ) : Prop :=
  ∀ j, j < L → ratio M j ≤ factor C * down M b j

def ProductWidth (M b J C : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → ℕ), ∑ i, x i < J →
    (∏ i, down M b (x i)) ≤ ∏ i, ratio M (x i) ∧
      (∏ i, ratio M (x i)) ≤ factor C * ∏ i, down M b (x i)

theorem factor_ge_one (C : ℕ) : 1 ≤ factor C := by
  unfold factor
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^12),one_mul]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem down_nonneg (M b j : ℕ) : 0 ≤ down M b j := by
  unfold down
  positivity

theorem down_initial (M b j : ℕ) (hj : j < M) : down M b j = 1 := by
  rw [down,mass,ite_eq_left hj]
  simp

theorem down_le {M : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (b j : ℕ) :
    down M b j ≤ ratio M j := by
  have h := (mass_covers hM ht (2^b) j).1
  push_cast at h
  rw [down,div_le_iff₀ (by positivity : (0:ℝ)<2^b),mul_comm]
  exact h

theorem width_of_check {M b p J L C : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hscale : 2^b * (10^12+C) < 2^p)
    (hc : gridCheck M (2^b) p J L (10^12) C = true) (hL : L ≤ J) :
    Width M b L C := by
  intro j hj
  have hk := gridCheck_sound hM ht (by decide) hscale hc (hj.trans_le hL) hj
  have hk' : ((mass M (2^b) j).2 : ℝ) * 10^12 ≤
      ((mass M (2^b) j).1 : ℝ) * (10^12+C) := by exact_mod_cast hk
  have h := (mass_covers hM ht (2^b) j).2.1
  push_cast at h
  calc
    _ ≤ ((mass M (2^b) j).2 : ℝ) / 2^b := by
      rw [le_div_iff₀ (by positivity : (0:ℝ)<2^b),mul_comm]
      exact h
    _ ≤ _ := by
      rw [factor,down,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<2^b)]
      rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<10^12),mul_comm (10^12+(C:ℝ))]
      exact hk'

theorem width_initial {M b L : ℕ} (hM : 0 < M) (ht : M ≤ 68225) (h : L ≤ M) :
    Width M b L 0 := by
  intro j hj
  rw [ratio_eq_one hM ht (hj.trans_le h),down_initial _ _ _ (hj.trans_le h),mul_one]
  exact factor_ge_one _

theorem productWidth {M b J C K : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hJ : J ≤ 3*M) (h : Width M b J C) (h₂ : Width M b (J-M) K)
    (hK : factor K ^ 2 ≤ factor C) : ProductWidth M b J C := by
  classical
  intro ι _ x hx
  refine ⟨prod_le_prod₀ (fun i _ => down_nonneg _ _ _)
    (fun i _ => down_le hM ht _ _), ?_⟩
  have hd : ∏ i ∈ active M x, down M b (x i) = ∏ i, down M b (x i) :=
    prod_subset (subset_univ _) fun _ _ hi => down_initial _ _ _
      (lt_of_not_ge fun h => hi (mem_active.mpr h))
  rw [prod_ratio_active hM ht,← hd]
  have hs : ∑ i ∈ active M x, x i < J :=
    (sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)).trans_lt hx
  have hc := active_card_le_two (hx.trans_le hJ)
  rcases (show (active M x).card = 0 ∨ (active M x).card = 1 ∨
      (active M x).card = 2 by omega) with he|he|he
  · rw [card_eq_zero.mp he,prod_empty,prod_empty,mul_one]
    exact factor_ge_one _
  · obtain ⟨i,hi⟩ := card_eq_one.mp he
    rw [hi,sum_singleton] at hs
    rw [hi,prod_singleton,prod_singleton]
    exact h _ hs
  · obtain ⟨i,j,hij,he⟩ := card_eq_two.mp he
    have hi : M ≤ x i := mem_active.mp (by rw [he]; simp)
    have hj : M ≤ x j := mem_active.mp (by rw [he]; simp)
    rw [he,sum_pair hij] at hs
    rw [he,prod_pair hij,prod_pair hij]
    calc
      _ ≤ (factor K * down M b (x i)) * (factor K * down M b (x j)) := by
        have h₀ := (down_nonneg M b (x j)).trans (down_le hM ht b _)
        exact mul_le_mul (h₂ _ (by omega)) (h₂ _ (by omega)) h₀
          ((down_nonneg M b (x i)).trans ((down_le hM ht b _).trans (h₂ _ (by omega))))
      _ = factor K ^ 2 * (down M b (x i) * down M b (x j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (mul_nonneg (down_nonneg _ _ _) (down_nonneg _ _ _))

end Physical186.DickmanNat
end

section
/-! Integer certificate for the IEnd cap. -/

namespace Physical186.DickmanNat

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem checkIEnd :
    (gridCheck 46580 (2^96) 136 98264 98264 (10^12) 1151 &&
      gridCheck 46580 (2^96) 136 98264 51684 (10^12) 72) = true := by
  decide +kernel

end Physical186.DickmanNat
end

section
/-! Integer certificate for the IMid cap. -/

namespace Physical186.DickmanNat

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem checkIMid :
    gridCheck 49152 (2^96) 136 95599 95599 (10^12) 688 = true := by
  decide +kernel

end Physical186.DickmanNat
end

section
/-! Integer certificate for the Top cap. -/

namespace Physical186.DickmanNat

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem checkTop :
    (gridCheck 68225 (2^96) 136 98264 98264 (10^12) 103 &&
      gridCheck 68225 (2^96) 136 98264 89197 (10^12) 70) = true := by
  decide +kernel

end Physical186.DickmanNat
end

section
/-! The three outer rows share one relative budget of 1151 parts in 10^12.
We retain the sharper budgets for individual rows and the full face cap. -/

namespace Physical186.DickmanNat

theorem topWidth : ProductWidth 68225 96 98264 103 := by
  refine productWidth (K := 0) (by decide) (by decide) (by decide) ?_
    (width_initial (by decide) (by decide) (by decide)) (by norm_num [factor])
  exact width_of_check (by decide) (by decide) (by decide)
    (Bool.and_eq_true_iff.mp checkTop).1 le_rfl

theorem topOuterWidth : ProductWidth 68225 96 89197 70 := by
  refine productWidth (K := 0) (by decide) (by decide) (by decide) ?_
    (width_initial (by decide) (by decide) (by decide)) (by norm_num [factor])
  exact width_of_check (by decide) (by decide) (by decide)
    (Bool.and_eq_true_iff.mp checkTop).2 (by decide)

theorem midOuterWidth : ProductWidth 49152 96 95599 688 := by
  refine productWidth (K := 0) (by decide) (by decide) (by decide) ?_
    (width_initial (by decide) (by decide) (by decide)) (by norm_num [factor])
  exact width_of_check (by decide) (by decide) (by decide) checkIMid le_rfl

theorem endOuterWidth : ProductWidth 46580 96 98264 1151 := by
  refine productWidth (K := 72) (by decide) (by decide) (by decide) ?_ ?_ (by norm_num [factor])
  · exact width_of_check (by decide) (by decide) (by decide)
      (Bool.and_eq_true_iff.mp checkIEnd).1 le_rfl
  · exact width_of_check (by decide) (by decide) (by decide)
      (Bool.and_eq_true_iff.mp checkIEnd).2 (by decide)

end Physical186.DickmanNat
end

section
/-! Executable positive expansions for the existing mixed moment. -/

open PrimeGap186 Finset Polynomial
namespace Physical186.AngularLists

variable {R : Type*} [CommSemiring R]

theorem cast_angular (σ : Multiset ℕ) {d : ℕ} (x : Fin d → R) :
    C (angularMonomial σ x) =
      ((sorted σ).map (fun e => ∑ i, (C (x i))^e)).prod := by
  unfold angularMonomial
  have hx : (σ.map fun e => ∑ i, x i ^ e) =
      (((sorted σ).map fun e => ∑ i, x i ^ e) : Multiset R) := by
    rw [← Multiset.map_coe,sorted_coe]
  rw [hx,Multiset.prod_coe,map_list_prod,List.map_map]
  simp only [Function.comp_def,map_sum,map_pow]

theorem mixed_evaluate (n d : ℕ) (K t : Fin n → R) (σ : Multiset ℕ) :
    mixedMoment n d K t σ =
      evaluate d (fun j => C (K j) * X^j.val) (fun j => C (t j)) (sorted σ) := by
  unfold mixedMoment evaluate
  apply sum_congr rfl
  intro j _
  simp only [terms,cast_angular,prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum,
    map_mul,total,natGrid]
  ac_rfl

theorem contracted_patterns (n d : ℕ) (K t : Fin n → R) {σ : Multiset ℕ} (hd : σ.card ≤ d) :
    contracted d (series n K t) σ =
      ∑ b ∈ blocks σ, C (multiplicity d σ b : R) * component d (series n K t) b := by
  have hs : seq (fun j => C (K j) * X^j.val) (fun j => C (t j)) = series n K t := by
    funext e
    unfold seq series
    apply sum_congr rfl
    intro j _
    rw [map_mul,map_pow]
    dsimp only
    exact mul_right_comm _ _ _
  rw [← mixedMoment_contracted,mixed_evaluate,evaluate_patterns _ _ hd,hs]
  simp only [map_natCast]

end Physical186.AngularLists
end

section
/-! An additive loss bound parametrized by the exact masses of the factors. -/

open Finset

namespace Physical186.ConvolutionError

variable {n : ℕ}

theorem exact_loss {A B a b c : Fin n → ℝ} {η : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hA : ∀ i, a i ≤ A i) (hB : ∀ i, b i ≤ B i)
    (hc : ∀ i, 0 ≤ conv a b i - c i ∧ conv a b i - c i ≤ η) :
    (∀ i, c i ≤ conv A B i) ∧
      mass (conv A B - c) ≤ mass (A-a)*mass B + mass A*mass (B-b) + n*η := by
  have hda (i) : 0 ≤ (A-a) i := sub_nonneg.mpr (hA i)
  have hdb (i) : 0 ≤ (B-b) i := sub_nonneg.mpr (hB i)
  have hB₀ (i) := (hb i).trans (hB i)
  have hA₀ (i) := (ha i).trans (hA i)
  have he (k : Fin n) : conv A B k - conv a b k =
      conv (A-a) B k + conv a (B-b) k := by
    simp only [conv,Pi.sub_apply,← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split <;> ring
  have hf (k : Fin n) : (conv A B - c) k =
      conv (A-a) B k + conv a (B-b) k + (conv a b k - c k) := by
    rw [← he,Pi.sub_apply]
    ring
  constructor
  · intro i
    rw [← sub_nonneg, show conv A B i - c i = (conv A B - c) i by rfl, hf]
    exact add_nonneg (add_nonneg (conv_nonneg hda hB₀ i) (conv_nonneg ha hdb i)) (hc i).1
  · have hma : mass a ≤ mass A := sum_le_sum fun i _ => hA i
    have he' : mass (conv A B - c) =
        mass (conv (A-a) B) + mass (conv a (B-b)) +
          ∑ i, (conv a b i - c i) := by
      simp only [mass,hf,sum_add_distrib]
    rw [he']
    refine add_le_add (add_le_add (mass_conv_le hda hB₀)
      ((mass_conv_le ha hdb).trans (mul_le_mul_of_nonneg_right hma (mass_nonneg hdb)))) ?_
    calc
      _ ≤ ∑ _i : Fin n, η := sum_le_sum (fun i _ => (hc i).2)
      _ = _ := by simp [nsmul_eq_mul]

end Physical186.ConvolutionError
end

section
/-!
# A uniform invariant for every positive product in the I contraction

A product of m coordinates with total exponent e has mass at most (21/20)^e.
A loss of two units per input coefficient and one per multiplication gives
(3m−1)n(21/20)^e units in ℓ¹ for every binary parenthesization.
-/

open Finset Polynomial

namespace Physical186.DickmanNat
open PackedNat ConvolutionError

noncomputable def capFactor (e : ℕ) : ℝ := (21/20:ℝ)^e

theorem capFactor_add (e f : ℕ) : capFactor (e+f) = capFactor e * capFactor f :=
  pow_add _ _ _

theorem capFactor_ge (e : ℕ) : 1 ≤ capFactor e :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 21/20)

theorem capFactor_nonneg (e : ℕ) : 0 ≤ capFactor e := zero_le_one.trans (capFactor_ge _)

theorem capFactor_le {e : ℕ} (he : e ≤ 12) : capFactor e ≤ 2 := by
  unfold capFactor
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 21/20) he).trans (by norm_num)

structure Product (n m e : ℕ) (P : ℝ[X]) (x : ℕ) : Prop where
  below : ∀ i, scaled 448 208 n x i ≤ truncate n P i
  bound : ConvolutionError.mass (truncate n P) ≤ capFactor e
  loss : ConvolutionError.mass (truncate n P - scaled 448 208 n x) ≤
    (3*(m:ℝ)-1) * n * capFactor e / 2^208

variable {n m k e f x y : ℕ} {P Q : ℝ[X]}

theorem Product.nonneg (h : Product n m e P x) (i : Fin n) : 0 ≤ truncate n P i :=
  (scaled_nonneg _ _ _ _ i).trans (h.below i)

theorem Product.compressedMass (h : Product n m e P x) (he : e ≤ 12) :
    ∑ i ∈ range n, PackedNat.get 448 x i ≤ 2 * 2^208 := by
  have hh : ConvolutionError.mass (scaled 448 208 n x) ≤ ConvolutionError.mass (truncate n P) :=
    sum_le_sum fun i _ => h.below i
  have hu := hh.trans (h.bound.trans (capFactor_le he))
  rw [scaled_mass,div_le_iff₀ (by positivity : (0:ℝ)<2^208)] at hu
  exact_mod_cast hu

theorem Product.mul (hp : Product n m e P x) (hq : Product n k f Q y) (he : e+f ≤ 12) :
    Product n (m+k) (e+f) (P*Q) (roundedMul 448 208 n x y) := by
  have hm : (∑ i ∈ range n, PackedNat.get 448 x i) * (∑ i ∈ range n, PackedNat.get 448 y i) < 2^448 :=
    (Nat.mul_le_mul (hp.compressedMass (by omega)) (hq.compressedMass (by omega))).trans_lt
      (by decide)
  obtain ⟨hl,hd⟩ := exact_loss (scaled_nonneg _ _ _ _) (scaled_nonneg _ _ _ _)
    hp.below hq.below (scaled_roundedMul (by decide) (by decide : 208 ≤ 448) hm)
  have hp₀ := mass_nonneg hp.nonneg
  have hq₀ := mass_nonneg hq.nonneg
  have hdx := mass_nonneg (a := truncate n P - scaled 448 208 n x)
    (fun i => sub_nonneg.mpr (hp.below i))
  have hdy := mass_nonneg (a := truncate n Q - scaled 448 208 n y)
    (fun i => sub_nonneg.mpr (hq.below i))
  constructor
  · rw [truncate_mul]
    exact hl
  · rw [truncate_mul,capFactor_add]
    exact (mass_conv_le hp.nonneg hq.nonneg).trans
      (mul_le_mul hp.bound hq.bound hq₀ (hp₀.trans hp.bound))
  · rw [truncate_mul,Nat.cast_add]
    apply hd.trans
    have h₁ := mul_le_mul hp.loss hq.bound hq₀ (hdx.trans hp.loss)
    have h₂ := mul_le_mul hp.bound hq.loss hdy (hp₀.trans hp.bound)
    have h₃ : (n:ℝ) * (1/2^208) ≤ n * (capFactor (e+f)/2^208) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (capFactor_ge _) (by positivity)) (Nat.cast_nonneg _)
    apply (add_le_add (add_le_add h₁ h₂) h₃).trans
    rw [capFactor_add]
    exact le_of_eq (by ring)

end Physical186.DickmanNat
end

section
/-! Recover the digits of a nonnegative weighted sum of packed fields. -/

open Finset

namespace Physical186.PackedNat

variable {ι : Type*}

def combine (w n : ℕ) (s : Finset ι) (coef x : ι → ℕ) : ℕ :=
  ∑ u ∈ s, coef u * lowField w n (x u)

theorem combine_pack (w n : ℕ) (s : Finset ι) (coef x : ι → ℕ) :
    combine w n s coef x =
      pack (2^w) n (fun j => ∑ u ∈ s, coef u * get w (x u) j) := by
  simp only [combine, lowField_pack, pack, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem combined_fits {w n C D : ℕ} {s : Finset ι} {coef x : ι → ℕ}
    (hC : (∑ u ∈ s, coef u) ≤ C) (hD : ∀ u ∈ s, (∑ j ∈ range n, get w (x u) j) ≤ D) :
    (∑ j ∈ range n, ∑ u ∈ s, coef u * get w (x u) j) ≤ C*D := by
  rw [sum_comm]
  calc
    _ ≤ (∑ u ∈ s, coef u) * D := by
      rw [sum_mul]
      apply sum_le_sum
      intro u hu
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (hD u hu)
    _ ≤ _ := Nat.mul_le_mul_right _ hC

theorem get_combine {w n C D : ℕ} {s : Finset ι} {coef x : ι → ℕ}
    (hC : (∑ u ∈ s, coef u) ≤ C) (hD : ∀ u ∈ s, (∑ j ∈ range n, get w (x u) j) ≤ D)
    (hW : C*D < 2^w) {i : ℕ} (hi : i < n) :
    get w (combine w n s coef x) i = ∑ u ∈ s, coef u * get w (x u) i := by
  rw [combine_pack]
  refine get_pack hi _ fun j hj => ?_
  exact (single_le_sum (f := fun j => ∑ u ∈ s, coef u * get w (x u) j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)).trans_lt
      ((combined_fits hC hD).trans_lt hW)

end Physical186.PackedNat
end

section
/-! Any nonnegative combination of the products for one merged signature
has total multiplicity at most 40^6. -/

open Finset Polynomial

namespace Physical186.DickmanNat
open PackedNat ConvolutionError

structure AngularRow (n : ℕ) (P : ℝ[X]) (x : ℕ) : Prop where
  small : ∑ i ∈ range n, PackedNat.get 448 x i ≤ 40^6 * (2 * 2^208)
  bound : (∑ i ∈ range n, |P.coeff i - (PackedNat.get 448 x i:ℝ) / 2^208|) ≤ 10^17 / 2^208

private theorem row_loss {n e x : ℕ} {P : ℝ[X]} (hn : n ≤ 98264)
    (he : e ≤ 12) (h : Product n 40 e P x) :
    (∑ i ∈ range n, |P.coeff i - (PackedNat.get 448 x i:ℝ) / 2^208|) ≤ 22000000 / 2^208 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ConvolutionError.mass (truncate n P - scaled 448 208 n x) := by
      apply sum_congr rfl
      intro i _
      exact abs_of_nonneg (sub_nonneg.mpr (h.below i))
    _ ≤ _ := by
      have hn' : (n:ℝ) ≤ 98264 := by exact_mod_cast hn
      have he' : capFactor e ≤ (21/20:ℝ)^12 :=
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 21/20) he
      apply h.loss.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hne := mul_le_mul hn' he' (capFactor_nonneg _) (by norm_num)
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left hne (by norm_num)).trans
      norm_num

theorem angularRow_combine {ι : Type*} {s : Finset ι} {n e : ℕ}
    {P : ℝ[X]} {F : ι → ℝ[X]} {coef x : ι → ℕ}
    (hn : n ≤ 98264) (he : e ≤ 12) (hC : (∑ u ∈ s, coef u) ≤ 40^6)
    (hP : ∀ i, P.coeff i = ∑ u ∈ s, (coef u:ℝ) * (F u).coeff i)
    (h : ∀ u ∈ s, Product n 40 e (F u) (x u)) :
    AngularRow n P (combine 448 n s coef x) := by
  have hm := fun u hu => (h u hu).compressedMass he
  have hw : 40^6*(2*2^208) < (2:ℕ)^448 := by decide
  have hget := fun {i : ℕ} (hi : i < n) => get_combine hC hm hw hi
  constructor
  · apply le_trans _ (combined_fits hC hm)
    exact le_of_eq (sum_congr rfl fun i hi => hget (mem_range.mp hi))
  · calc
      _ ≤ ∑ i ∈ range n, ∑ u ∈ s, (coef u:ℝ) *
          |(F u).coeff i - (PackedNat.get 448 (x u) i:ℝ) / 2^208| := by
        apply sum_le_sum
        intro i hi
        rw [hget (mem_range.mp hi),hP,Nat.cast_sum,sum_div,← sum_sub_distrib]
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro u _
        rw [Nat.cast_mul,mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ((∑ u ∈ s, coef u : ℕ):ℝ) * (22000000/2^208) := by
        rw [sum_comm,Nat.cast_sum,sum_mul]
        apply sum_le_sum
        intro u hu
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (row_loss hn he (h u hu)) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hC' : ((∑ u ∈ s,coef u:ℕ):ℝ) ≤ 40^6 := by exact_mod_cast hC
        exact (mul_le_mul_of_nonneg_right hC' (by positivity)).trans (by norm_num)

end Physical186.DickmanNat
end

section
/-! Positive packed products of block factors, with shared binary powers. -/

open Finset Polynomial

namespace Physical186.AngularLists
open PackedNat DickmanNat

def binaryPower (n x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | k+1, m =>
    if m ≤ 1 then x else
    let part := binaryPower n x k (m/2)
    let square := roundedMul 448 208 n part part
    if m % 2 = 0 then square else roundedMul 448 208 n square x

def product (n : ℕ) (X : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1 <<< 208
  | e::l => if l = [] then X e else roundedMul 448 208 n (product n X l) (X e)

def output (n : ℕ) (X : ℕ → ℕ) (b : List ℕ) : ℕ :=
  let a := binaryPower n (X 0) 6 (40-b.length)
  if b = [] then a else roundedMul 448 208 n a (product n X b.reverse)

variable {n x k m : ℕ} {P : ℝ[X]}

theorem binaryPower_ok (hp : Product n 1 0 P x) (hm : 0 < m) (hk : m ≤ 2^k) :
    Product n m 0 (P^m) (binaryPower n x k m) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero] at hk
    rw [show m=1 by omega,binaryPower,pow_one]
    exact hp
  | succ k ih =>
    rw [binaryPower]
    split
    · rw [show m=1 by omega,pow_one]
      exact hp
    rw [pow_succ] at hk
    have h := ih (m := m/2) (by omega) (by omega)
    have hsq := h.mul h (by decide)
    rw [← pow_add] at hsq
    dsimp only
    split
    · rwa [show m/2+m/2=m by omega] at hsq
    · have hh := hsq.mul hp (by decide)
      rw [← pow_succ, show m/2+m/2+1=m by omega] at hh
      exact hh

theorem product_cons (n : ℕ) (X : ℕ → ℕ) (e : ℕ) (l : List ℕ) :
    product n X (e::l) = if l = [] then X e else roundedMul 448 208 n (product n X l) (X e) :=
  rfl

theorem product_ok {X : ℕ → ℕ} {F : ℕ → ℝ[X]}
    (hx : ∀ e, e ≤ 12 → Product n 1 e (F e) (X e))
    {b : List ℕ} (hb : b ≠ []) (he : b.sum ≤ 12) :
    Product n b.length b.sum (b.map F).prod (product n X b) := by
  induction b with
  | nil => contradiction
  | cons a b ih =>
    rw [List.sum_cons] at he
    rw [List.length_cons,List.sum_cons,List.map_cons,List.prod_cons]
    rw [product_cons]
    split
    · subst b
      simp only [List.length_nil,List.sum_nil,List.map_nil,List.prod_nil,add_zero,mul_one]
      exact hx a (by omega)
    · have h := ih (by assumption) (by omega)
      have hv := h.mul (hx a (by omega)) (by omega)
      rw [add_comm a,mul_comm (F a)]
      exact hv

theorem output_ok {X : ℕ → ℕ} {F : ℕ → ℝ[X]}
    (hx : ∀ e, e ≤ 12 → Product n 1 e (F e) (X e))
    {b : List ℕ} (hb : b.length ≤ 6) (he : b.sum ≤ 12) :
    Product n 40 b.sum (component 40 F b) (output n X b) := by
  have hp := binaryPower_ok (hx 0 (by decide))
    (m := 40-b.length) (k := 6) (by omega) (by norm_num; omega)
  by_cases h : b = []
  · subst b
    simpa only [List.length_nil,List.sum_nil,Nat.sub_zero,output,ite_true,component,
      List.map_nil,List.prod_nil,mul_one] using hp
  · have hv := product_ok hx (b := b.reverse) (by simpa) (by simpa using he)
    rw [List.length_reverse,List.sum_reverse,List.map_reverse,List.prod_reverse] at hv
    have hh := hp.mul hv (by omega)
    rw [Nat.sub_add_cancel (by omega : b.length ≤ 40),zero_add] at hh
    rw [output,ite_eq_right h,component]
    exact hh

end Physical186.AngularLists
end

section
/-! A single nonnegative mass array gives both sides of the physical I bound. -/

open PrimeGap186 Finset
open scoped Classical

namespace Physical186.DickmanNat
noncomputable section

/-- Lower endpoint, with the squared profile and the mesh-free normalization. -/
def kernel (c j : ℕ) : ℝ := down c 96 j * g j ^ 2 / (trialProfileNormalizer : ℝ)

def singleI : ℝ :=
  ∑ j : Grid N 40, if total (natGrid j) < N then
    (∏ i, kernel (outerCap (total (natGrid j))) (j i)) * body (natGrid j)^2 else 0

private theorem outerWidth {x : Fin 40 → ℕ} (h : total x < N) :
    let M := outerCap (total x)
    (∏ i, down M 96 (x i)) ≤ ∏ i, ratio M (x i) ∧
    (∏ i, ratio M (x i)) ≤ factor 1151 * ∏ i, down M 96 (x i) := by
  have weaken (M C J : ℕ) (hc : ProductWidth M 96 J C) (hf : factor C ≤ factor 1151)
      (hx : total x < J) :
      (∏ i, down M 96 (x i)) ≤ ∏ i, ratio M (x i) ∧
      (∏ i, ratio M (x i)) ≤ factor 1151 * ∏ i, down M 96 (x i) := by
    obtain ⟨h₀,h₁⟩ := hc x hx
    exact ⟨h₀,h₁.trans (mul_le_mul_of_nonneg_right hf
      (Finset.prod_nonneg (fun _ _ => down_nonneg _ _ _)))⟩
  rw [outerCap_eq]
  split
  · exact weaken _ _ _ topOuterWidth (by norm_num [factor]) (by omega)
  split
  · exact weaken _ _ _ midOuterWidth (by norm_num [factor]) (by omega)
  · exact endOuterWidth x h

private theorem trueI :
    trialIH = ∑ j : Grid N 40, if total (natGrid j) < N then
      (∏ i, ratio (outerCap (total (natGrid j))) (j i)) *
        ((profile (natGrid j) * body (natGrid j))^2 / (trialProfileNormalizer : ℝ)^40)
      else 0 := by
  rw [trialIH_eq_cells,cellSum,sum_div]
  apply sum_congr rfl
  intro j _
  split
  · simp only [ratio,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
      trialPhysicalNormalizer,mul_pow,div_mul_div_comm]
  · exact zero_div _

private theorem singleI_sum :
    singleI = ∑ j : Grid N 40, if total (natGrid j) < N then
      (∏ i, down (outerCap (total (natGrid j))) 96 (j i)) *
        ((profile (natGrid j) * body (natGrid j))^2 / (trialProfileNormalizer : ℝ)^40)
      else 0 := by
  apply sum_congr rfl
  intro j _
  split
  · simp only [kernel,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
      prod_mul_distrib,prod_pow,profile,natGrid,mul_pow]
    ring
  · rfl

theorem singleI_sandwich :
    singleI ≤ trialIH ∧ trialIH ≤ factor 1151 * singleI := by
  rw [trueI,singleI_sum,mul_sum]
  have hw (x : Fin 40 → ℕ) :
      0 ≤ (profile x * body x)^2 / (trialProfileNormalizer : ℝ)^40 :=
    div_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide : Even 40) _)
  constructor
  · apply sum_le_sum
    intro j _
    split
    · exact mul_le_mul_of_nonneg_right (outerWidth (x := natGrid j) (by assumption)).1 (hw _)
    · exact le_rfl
  · apply sum_le_sum
    intro j _
    split
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (outerWidth (x := natGrid j) (by assumption)).2 (hw _)
    · rw [mul_zero]

theorem trialIH_of_singleI
    (hl : (23685317816:ℝ) / 10^24 ≤ singleI)
    (hu : singleI ≤ (23685317862:ℝ) / 10^24) :
    (23685317816:ℝ) / 10^24 ≤ trialIH ∧ trialIH ≤ (23685317890:ℝ) / 10^24 := by
  obtain ⟨h₀,h₁⟩ := singleI_sandwich
  refine ⟨hl.trans h₀,h₁.trans ((mul_le_mul_of_nonneg_left hu ?_).trans ?_)⟩
  · exact le_trans zero_le_one (factor_ge_one _)
  · norm_num [factor]

end
end Physical186.DickmanNat
end

section
/-! General radial and angular moment identities for a normalized one-ended
kernel. The signs enter only in the final radial weights. -/

open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186.DickmanNat
noncomputable section

def mixedWeight (n d : ℕ) (K : Fin n → ℝ) (r : ℕ) (A : Table) : ℝ :=
  ∑ u : Basis × Basis, A u.1 u.2 *
    (mixedMoment n d K (fun i => t i) (merge u)).coeff r

theorem mixedCoeff (n d : ℕ) (K : Fin n → ℝ) (r : ℕ) (σ : Multiset ℕ) :
    (mixedMoment n d K (fun i => t i) σ).coeff r =
      ∑ j : Grid n d, if total (natGrid j) = r then
        (∏ i, K (j i)) * ang (natGrid j) σ else 0 := by
  simp only [mixedMoment,finsetSum_coeff,coeff_C_mul_X_pow,
    ang,natGrid,eq_comm (a := r)]

theorem mixedWeight_eq (n d : ℕ) (K : Fin n → ℝ) (r : ℕ) (A : Table) :
    mixedWeight n d K r A =
      ∑ j : Grid n d, if total (natGrid j) = r then
        (∏ i, K (j i)) * pairForm A (natGrid j) else 0 := by
  simp only [mixedWeight,mixedCoeff,pairForm_prod,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  split
  · apply sum_congr rfl
    intro u _
    ac_rfl
  · simp

theorem mixedRadial_eq (n d : ℕ) (K : ℕ → Fin n → ℝ) (A : ℕ → Table) :
    (∑ r ∈ range n, mixedWeight n d (K r) r (A r)) =
      ∑ j : Grid n d, if total (natGrid j) < n then
        (∏ i, K (total (natGrid j)) (j i)) *
          pairForm (A (total (natGrid j))) (natGrid j) else 0 := by
  simp only [mixedWeight_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq]
  exact if_congr mem_range rfl rfl

theorem singleI_mixed :
    singleI = ∑ r ∈ range N,
      mixedWeight N 40 (fun i => kernel (outerCap r) i) r (outerTable r) := by
  rw [mixedRadial_eq,singleI]
  have h (x : Fin 40 → ℕ) : body x ^ 2 = pairForm (outerTable (total x)) x := by
    rw [outerTable,← dot_sq]
    rfl
  simp only [h]

end
end Physical186.DickmanNat
end

section
/-! The normalized positive input and a signed sum over the frozen radial
polynomials are sufficient to bound the actual trial mass at both ends. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186.DickmanNat
noncomputable section

def inputSeries (c : ℕ) : ℕ → ℝ[X] :=
  series N (fun i => kernel c i) (fun i => t i)

def singleRadial (σ : Multiset ℕ) (r : ℕ) : ℝ :=
  (trialSquareRadialPolynomial σ).eval₂ (Rat.castHom ℝ)
    (((r : ℝ) + 20) * (trialMesh : ℝ) - 9/10)

def singleContraction : ℝ :=
  ∑ r ∈ range N, ∑ σ ∈ trialMergedSignatures,
    singleRadial σ r * (contracted 40 (inputSeries (outerCap r)) σ).coeff r

theorem singleI_eq_contraction : singleI = singleContraction := by
  rw [singleI_mixed, singleContraction]
  refine sum_congr rfl ?_
  intro r _
  simp only [mixedWeight,mixedMoment_contracted,singleRadial,← outer_merged]
  exact sum_merged (outerTable r)
    (fun σ => (contracted 40 (inputSeries (outerCap r)) σ).coeff r)

theorem trialIH_of_singleContraction
    (hl : (23685317816:ℝ) / 10^24 ≤ singleContraction)
    (hu : singleContraction ≤ (23685317862:ℝ) / 10^24) :
    (23685317816:ℝ) / 10^24 ≤ trialIH ∧ trialIH ≤ (23685317890:ℝ) / 10^24 := by
  rw [← singleI_eq_contraction] at hl hu
  exact trialIH_of_singleI hl hu

end
end Physical186.DickmanNat
end

section
/-! Exact scaled integer samples of all 53 degree-twelve radial weights.
One common denominator works for every starting index and every signature. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial

namespace Physical186.DickmanNat

def meshDen : ℕ := 1290234593280

def radiusNum (r : ℕ) : ℤ := ((r:ℤ)+20)*13714985-1161211133952

def baseDen : ℕ := 10^10 * meshDen^6

def baseNum (s : Fin 11) (r : ℕ) : ℤ :=
  ∑ d : Fin 7, trialCoefficientInteger s d * radiusNum r ^ d.val *
    (meshDen:ℤ) ^ (6-d.val)

def radialNum (σ : Multiset ℕ) (r : ℕ) : ℤ :=
  ∑ s : Fin 11, ∑ u : Fin 11, if trialAngularSignature s + trialAngularSignature u = σ
    then baseNum s r * baseNum u r else 0

theorem radiusNum_correct (r : ℕ) :
    ((r:ℝ) + 20) * (trialMesh:ℝ) - 9/10 = (radiusNum r:ℝ) / meshDen := by
  norm_num [trialMesh,radiusNum,meshDen]
  ring

theorem baseNum_correct (s : Fin 11) (r : ℕ) :
    p s r = (baseNum s r:ℝ)/baseDen := by
  simp only [p,trialRadialPolynomial_eval,radiusNum_correct,baseNum,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,sum_div,baseDen,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  apply sum_congr rfl
  intro d _
  have hd : d.val ≤ 6 := Nat.le_of_lt_succ d.isLt
  have hm : (meshDen:ℝ) ≠ 0 := by norm_num [meshDen]
  rw [div_pow]
  have hh : (meshDen:ℝ)^(6-d.val) * (meshDen:ℝ)^d.val = (meshDen:ℝ)^6 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  field_simp
  rw [← hh]
  ring

theorem radialNum_correct (σ : Multiset ℕ) (r : ℕ) :
    singleRadial σ r = (radialNum σ r:ℝ)/(baseDen:ℝ)^2 := by
  rw [singleRadial,← outer_merged,mergedWeight,Fintype.sum_prod_type]
  simp only [outerTable,squareForm,merge,baseNum_correct,radialNum,
    Int.cast_sum,Int.cast_ite,Int.cast_mul,Int.cast_zero,sum_div]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro u _
  split
  · rw [div_mul_div_comm,sq]
  · rw [zero_div]

noncomputable def radialPoly (σ : Multiset ℕ) (off : ℕ) : ℝ[X] :=
  ((trialSquareRadialPolynomial σ).map (Rat.castHom ℝ)).comp
    ((X + C ((off:ℝ)+20)) * C (trialMesh:ℝ) - C (9/10))

theorem radialPoly_degree (σ : Multiset ℕ) (off : ℕ) :
    (radialPoly σ off).natDegree ≤ 12 := by
  have hdeg : (((X : ℝ[X]) + C ((off:ℝ)+20)) * C (trialMesh:ℝ) - C (9/10)).natDegree ≤ 1 := by
    refine natDegree_sub_le _ _ |>.trans (max_le ?_ (by simp))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, Nat.add_zero]
    exact (natDegree_add_le _ _).trans (by simp)
  rw [radialPoly,natDegree_comp]
  exact (Nat.mul_le_mul (natDegree_map_le.trans (trialSquareRadialPolynomial_natDegree_le σ))
    hdeg).trans (by decide)

theorem radialPoly_eval (σ : Multiset ℕ) (off j : ℕ) :
    (radialPoly σ off).eval (j:ℝ) = singleRadial σ (off+j) := by
  rw [radialPoly,eval_comp,eval_map,singleRadial]
  simp only [eval_sub,eval_mul,eval_add,eval_X,eval_C,Nat.cast_add]
  rw [show (j:ℝ)+((off:ℝ)+20)=(off:ℝ)+j+20 by ring]

def radialDot (w off x : ℕ) (σ : Multiset ℕ) : ℤ :=
  PackedNat.newtonSum w 12 x (fun j => radialNum σ (off+j))

theorem radialDot_correct {w n : ℕ} {a : ℕ → ℕ} (hw : 0 < w)
    (h : (∑ i ∈ range n, a i) * n^12 < 2^w - 1)
    (off : ℕ) (σ : Multiset ℕ) :
    (∑ i ∈ range n, singleRadial σ (off+i) * (a i:ℝ)) =
      (radialDot w off (PackedNat.pack (2^w) n a) σ : ℝ) / (baseDen:ℝ)^2 := by
  simp only [← radialPoly_eval,radialDot]
  exact PackedNat.newtonSum_correct hw h (radialPoly_degree σ off)
    (fun j _ => (radialPoly_eval σ off j).trans (radialNum_correct σ _))

end Physical186.DickmanNat
end

section
/-!
# Uniform control of all signed radial contractions

Each of the three angular computations may lose 10^17 units in ℓ¹ per
signature at 208 bits. After all radial contractions the resulting error
is less than 10^(-26) in the normalized integral.
-/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186.DickmanNat

def coeffMass (s : Fin 11) : ℕ :=
  ∑ d : Fin 7, (trialCoefficientInteger s d).natAbs

theorem coeffMass_le : (∑ s : Fin 11, coeffMass s) ≤ 2*10^19 := by
  decide +kernel

noncomputable def boundBase (s : Fin 11) : ℝ := (coeffMass s:ℝ) / 10^10
noncomputable def cost (σ : Multiset ℕ) := mergedWeight (squareForm boundBase) σ

theorem radius_abs {r : ℕ} (hr : r < N) :
    |((r:ℝ) + 20) * (trialMesh:ℝ) - 9/10| ≤ 1 := by
  have h : (r:ℝ) < 98264 := by exact_mod_cast hr
  have := Nat.cast_nonneg (α := ℝ) r
  norm_num [trialMesh,abs_le]
  constructor <;> linarith

theorem boundBase_nonneg (s : Fin 11) : 0 ≤ boundBase s := by
  unfold boundBase
  positivity

theorem base_abs (s : Fin 11) {r : ℕ} (hr : r < N) : |p s r| ≤ boundBase s := by
  rw [p,trialRadialPolynomial_eval,boundBase,coeffMass,Nat.cast_sum,sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro d _
  rw [abs_mul,abs_div,abs_pow]
  have h := pow_le_one₀ (abs_nonneg _) (radius_abs hr) (n := d.val)
  refine (mul_le_of_le_one_right (by positivity) h).trans ?_
  norm_num

theorem cost_nonneg (σ : Multiset ℕ) : 0 ≤ cost σ := by
  rw [cost,mergedWeight]
  apply sum_nonneg
  intro u _
  split
  · exact mul_nonneg (boundBase_nonneg _) (boundBase_nonneg _)
  · exact le_rfl

theorem singleRadial_abs (σ : Multiset ℕ) {r : ℕ} (hr : r < N) :
    |singleRadial σ r| ≤ cost σ := by
  rw [singleRadial,← outer_merged,mergedWeight,cost,mergedWeight]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro u _
  split
  · rw [outerTable,squareForm,squareForm,abs_mul]
    exact mul_le_mul (base_abs _ hr) (base_abs _ hr) (abs_nonneg _) (boundBase_nonneg _)
  · exact le_of_eq abs_zero

theorem totalCost_le : (∑ σ ∈ trialMergedSignatures, cost σ) ≤ 4*10^18 := by
  have he := sum_merged (squareForm boundBase) (fun _ => 1)
  simp only [mul_one,Fintype.sum_prod_type,squareForm,← mul_sum,← sum_mul] at he
  have hb : ∑ s, boundBase s ≤ 2*10^9 := by
    rw [show (∑ s, boundBase s) = ((∑ s, coeffMass s : ℕ) : ℝ) / 10^10 by
      simp only [boundBase,Nat.cast_sum,sum_div]]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<10^10)]
    have hh : ((∑ s, coeffMass s : ℕ):ℝ) ≤ 2*10^19 := by exact_mod_cast coeffMass_le
    linarith only [hh]
  have hn : 0 ≤ ∑ s, boundBase s := sum_nonneg (fun s _ => boundBase_nonneg s)
  change ∑ σ ∈ trialMergedSignatures, mergedWeight (squareForm boundBase) σ ≤ _
  rw [← he]
  exact (mul_le_mul hb hb hn (hn.trans hb)).trans (by norm_num)

noncomputable def angular (σ : Multiset ℕ) (r : ℕ) :=
  (contracted 40 (inputSeries (outerCap r)) σ).coeff r

noncomputable def approx (A : Multiset ℕ → ℕ → ℕ) :=
  ∑ σ ∈ trialMergedSignatures, ∑ r ∈ range N, singleRadial σ r * (A σ r:ℝ) / 2^208

def Good (A : Multiset ℕ → ℕ → ℕ) : Prop :=
  ∀ σ ∈ trialMergedSignatures,
    (∑ r ∈ range N, |angular σ r - (A σ r:ℝ) / 2^208|) ≤ 3*10^17/2^208

theorem approx_bound {A : Multiset ℕ → ℕ → ℕ} (h : Good A) :
    |singleI - approx A| ≤ 1 / 10^26 := by
  rw [singleI_eq_contraction,singleContraction,sum_comm,approx,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ σ ∈ trialMergedSignatures, cost σ * (3*10^17/2^208) := by
      apply sum_le_sum
      intro σ hσ
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (h σ hσ) (cost_nonneg σ))
      rw [mul_sum]
      apply sum_le_sum
      intro r hr
      rw [mul_div_assoc,← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_right (singleRadial_abs _ (mem_range.mp hr)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right totalCost_le (by positivity)).trans (by norm_num)

end Physical186.DickmanNat
end

section
/-!
# Final packed-integer test for the physical I endpoint

There is one packed output per cap and merged signature. Each lane has 448
bits including guard space, with a common fractional scale of 2^208. The
proof consumes the global angular approximation and mass bounds.
-/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset

namespace Physical186.PackedNat

def window (w off n x : ℕ) : ℕ :=
  (x >>> (w*off)) &&& (((1:ℕ) <<< (w*n))-1)

theorem window_pack (w off n x : ℕ) :
    window w off n x = pack (2^w) n (fun j => get w x (off+j)) := by
  have he (i : ℕ) : get w x (off+i) = get w (x >>> (w*off)) i := by
    rw [get,get,mul_add,Nat.shiftRight_add]
  simp only [he,pack_get,window,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  rw [pow_mul]

end Physical186.PackedNat

namespace Physical186.DickmanNat

abbrev Rows := Fin 3 → Multiset ℕ → ℕ

def flat (A : Rows) (σ : Multiset ℕ) (i : ℕ) : ℕ := PackedNat.get 448 (A (shell i) σ) i

def Small (A : Rows) : Prop :=
  ∀ σ ∈ trialMergedSignatures, (∑ r ∈ range N, flat A σ r) ≤ 2^243

def shellDot (A : Rows) (σ : Multiset ℕ) (s : Fin 3) (off n : ℕ) : ℤ :=
  radialDot 448 off (PackedNat.window 448 off n (A s σ)) σ

def numerator (A : Rows) : ℤ :=
  ∑ σ ∈ trialMergedSignatures,
    (shellDot A σ 0 0 89197 + shellDot A σ 1 89197 6402 + shellDot A σ 2 95599 2665)

def denominator : ℕ := baseDen^2 * 2^208

private theorem cast_product (u b : ℕ) :
    ((u^2 * 2^b : ℕ):ℝ) = (u:ℝ)^2 * 2^b := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]

theorem cast_denominator :
    (denominator : ℝ) = (baseDen:ℝ)^2 * 2^208 := cast_product _ _

theorem denominator_pos : 0 < (denominator:ℝ) := by
  exact Nat.cast_pos.mpr (by decide : 0 < denominator)

private theorem shellDot_correct {A : Rows} (h : Small A) {σ : Multiset ℕ}
    (hσ : σ ∈ trialMergedSignatures) {s : Fin 3} {off n : ℕ} (hn : off+n ≤ N)
    (hs : ∀ i < n, shell (off+i) = s) :
    (∑ i ∈ range n, singleRadial σ (off+i) * (flat A σ (off+i):ℝ) / 2^208) =
      (shellDot A σ s off n:ℝ) / denominator := by
  have hm : ∑ i ∈ range n, flat A σ (off+i) ≤ 2^243 := by
    have he : ∑ i ∈ range (off+n), flat A σ i ≤ ∑ i ∈ range N, flat A σ i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => Nat.zero_le _)
    rw [sum_range_add] at he
    exact (Nat.le_add_left _ _).trans (he.trans (h σ hσ))
  have hm' : (∑ i ∈ range n, flat A σ (off+i)) * n^12 < 2^448-1 :=
    (Nat.mul_le_mul hm (Nat.pow_le_pow_left (show n ≤ N by omega) 12)).trans_lt (by decide)
  have he : PackedNat.pack (2^448) n (fun i => flat A σ (off+i)) =
      PackedNat.window 448 off n (A s σ) := by
    rw [PackedNat.window_pack,PackedNat.pack,PackedNat.pack]
    apply sum_congr rfl
    intro i hi
    rw [flat,hs i (mem_range.mp hi)]
  rw [← sum_div]
  have hh := radialDot_correct (by decide : 0 < 448) hm' off σ
  rw [he] at hh
  rw [hh,cast_denominator]
  rw [div_div]; rfl

theorem approx_eq_num {A : Rows} (h : Small A) :
    approx (flat A) = (numerator A:ℝ) / denominator := by
  rw [approx,numerator,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro σ hσ
  have h₀ := shellDot_correct h hσ (s := 0) (off := 0) (n := 89197)
    (by decide) (by intro i hi; simp [shell,show i ≤ 89196 by omega])
  have h₁ := shellDot_correct h hσ (s := 1) (off := 89197) (n := 6402)
    (by decide) (by intro i hi; rw [shell]; split_ifs <;> first | rfl | omega)
  have h₂ := shellDot_correct h hσ (s := 2) (off := 95599) (n := 2665)
    (by decide) (by intro i hi; rw [shell]; split_ifs <;> first | rfl | omega)
  simp only [zero_add] at h₀
  rw [show N = 95599 + 2665 by rfl,sum_range_add]
  conv_lhs => lhs; rw [show 95599 = 89197+6402 by rfl,sum_range_add]
  rw [h₀,h₁,h₂,Int.cast_add,Int.cast_add,add_div,add_div]

theorem trialIH_of_packed {A : Rows} (h : Small A) (he : Good (flat A))
    (hl : (23685317817:ℤ) * denominator ≤ numerator A * 10^24)
    (hu : numerator A * 10^24 ≤ (23685317861:ℤ) * denominator) :
    (23685317816:ℝ) / 10^24 ≤ trialIH ∧ trialIH ≤ (23685317890:ℝ) / 10^24 := by
  have hd := denominator_pos
  have hh : (23685317817:ℝ) / 10^24 ≤ approx (flat A) ∧
      approx (flat A) ≤ (23685317861:ℝ) / 10^24 := by
    rw [approx_eq_num h,div_le_div_iff₀ (by norm_num : (0:ℝ)<10^24) hd,
      div_le_div_iff₀ hd (by norm_num : (0:ℝ)<10^24)]
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  have hp := abs_le.mp (approx_bound he)
  exact trialIH_of_singleI (by linarith only [hh.1,hp.1]) (by linarith only [hh.2,hp.2])

end Physical186.DickmanNat
end

section
/-! Each independent shell computation only needs the initial segment ending with
its own last retained radius. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186.DickmanNat
open PackedNat

def stop (s : Fin 3) := ![89197,95599,98264] s

theorem stop_le (s : Fin 3) : stop s ≤ N := by fin_cases s <;> decide

theorem stop_shell {r : ℕ} (hr : r < N) : r < stop (shell r) := by
  unfold shell
  split_ifs <;> norm_num [stop,N] at * <;> omega

private theorem shell_total {α : Type} [AddCommMonoid α] [PartialOrder α]
    [IsOrderedAddMonoid α] (f : Fin 3 → ℕ → α) (hf : ∀ s i, 0 ≤ f s i) :
    ∑ i ∈ range N, f (shell i) i ≤ ∑ s : Fin 3, ∑ i ∈ range (stop s), f s i := by
  rw [← sum_fiberwise_of_maps_to (s := range N) (t := (univ : Finset (Fin 3)))
    (g := shell) (fun _ _ => mem_univ _) (fun i => f (shell i) i)]
  apply sum_le_sum
  intro s _
  calc
    _ = ∑ i ∈ (range N).filter (fun i => shell i = s), f s i := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hr,he⟩ := mem_filter.mp hi
        rw [← he]
        exact mem_range.mpr (stop_shell (mem_range.mp hr))
      · exact fun i _ _ => hf s i

def Ready (A : Rows) : Prop :=
  ∀ (s : Fin 3) (σ : Multiset ℕ), σ ∈ trialMergedSignatures →
    AngularRow (stop s) (contracted 40 (inputSeries (ceiling s)) σ) (A s σ)

theorem Ready.small {A : Rows} (h : Ready A) : Small A := by
  intro σ hσ
  apply (shell_total (fun s i => PackedNat.get 448 (A s σ) i) (fun _ _ => Nat.zero_le _)).trans
  calc
    _ ≤ ∑ _s : Fin 3, 40^6 * (2 * 2^208) := sum_le_sum fun s _ => (h s σ hσ).small
    _ ≤ _ := by norm_num

theorem Ready.good {A : Rows} (h : Ready A) : Good (flat A) := by
  intro σ hσ
  apply (shell_total (fun s i =>
    |(contracted 40 (inputSeries (ceiling s)) σ).coeff i -
      (PackedNat.get 448 (A s σ) i:ℝ)/2^208|) (fun _ _ => abs_nonneg _)).trans
  calc
    _ ≤ ∑ _s : Fin 3, (10^17:ℝ) / 2^208 := sum_le_sum fun s _ => (h s σ hσ).bound
    _ ≤ _ := by norm_num

theorem trialIH_of_rows {A : Rows} (h : Ready A)
    (hl : (23685317817:ℤ) * denominator ≤ numerator A * 10^24)
    (hu : numerator A * 10^24 ≤ (23685317861:ℤ) * denominator) :
    (23685317816:ℝ) / 10^24 ≤ trialIH ∧ trialIH ≤ (23685317890:ℝ) / 10^24 :=
  trialIH_of_packed h.small h.good hl hu

end Physical186.DickmanNat
end

section
/-! From thirteen packed generating series per shell to the last integer test. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial

namespace Physical186.AngularLists
open PackedNat DickmanNat

abbrev Inputs := Fin 3 → ℕ → ℕ

def generate (x : Inputs) : Rows :=
  fun s σ => combine 448 (stop s) (blocks σ) (multiplicity 40 σ) (output (stop s) (x s))

def Accurate (x : Inputs) : Prop :=
  ∀ (s : Fin 3) (e : ℕ), e ≤ 12 →
    Product (stop s) 1 e (inputSeries (ceiling s) e) (x s e)

theorem generate_ready {x : Inputs} (h : Accurate x) : Ready (generate x) := by
  intro s σ hσ
  have ⟨hc,he⟩ := trial_angular_index_data.2.2.2 σ hσ
  have hd : σ.card ≤ 40 := hc.trans (by decide)
  have hm : (∑ b ∈ blocks σ, multiplicity 40 σ b) ≤ 40^6 := by
    rw [multiplicity_sum hd]
    exact Nat.pow_le_pow_right (by decide) hc
  apply angularRow_combine (F := component 40 (inputSeries (ceiling s))) (stop_le s) he hm
  · intro i
    unfold inputSeries
    rw [contracted_patterns _ _ _ _ hd]
    simp only [finsetSum_coeff,coeff_C_mul]
  · intro b hb
    have ⟨h₁,h₂⟩ := blocks_mem hb
    have hq := output_ok (h s) (h₁.trans hc) (h₂.le.trans he)
    rwa [h₂] at hq

theorem trialIH_of_inputs {x : Inputs} (h : Accurate x)
    (hl : (23685317817:ℤ) * denominator ≤ numerator (generate x) * 10^24)
    (hu : numerator (generate x) * 10^24 ≤ (23685317861:ℤ) * denominator) :
    (23685317816:ℝ) / 10^24 ≤ trialIH ∧ trialIH ≤ (23685317890:ℝ) / 10^24 :=
  trialIH_of_rows (generate_ready h) hl hu

end Physical186.AngularLists
end

section
/-! Exact natural-number inputs for the rational profile and its normalization. -/

open PrimeGap186 Finset

namespace Physical186.ProfileInt
open DickmanNat

def D : ℕ := 2580469186560
def T (i : ℕ) := (2*i+1)*13714985
def a (i : ℕ) := 100*D + T i
def b (i : ℕ) := 5*D + 907*T i
def U (i : ℕ) := D*(2100*b i + 895*a i)
def V (i : ℕ) := 200*a i*b i
def S : ℕ := 1 <<< 208

def zterm (i : ℕ) : ℕ := up (S * (U i)^2) ((V i)^2)

def zsum : ℕ → ℕ → ℕ → ℕ
  | 0, i, _ => zterm i
  | k+1, i, n => if n = 1 then zterm i else
      let m := n/2
      zsum k i m + zsum k (i+m) (n-m)

def Zup : ℕ := zsum 17 0 N

theorem zsum_eq {k n : ℕ} (h : 0 < n) (hk : n ≤ 2^k) (i : ℕ) :
    zsum k i n = ∑ j ∈ range n, zterm (i+j) := by
  induction k generalizing i n with
  | zero =>
    rw [pow_zero] at hk
    simp [show n = 1 by omega,zsum]
  | succ k ih =>
    rw [zsum]
    split
    · subst n
      simp
    rw [pow_succ] at hk
    dsimp only
    rw [ih (by omega : 0 < n/2) (by omega),ih (by omega : 0 < n-n/2) (by omega)]
    have he := sum_range_add (fun j => zterm (i+j)) (n/2) (n-n/2)
    rw [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at he
    simp only [he,Nat.add_assoc]

theorem Zup_eq : Zup = ∑ j ∈ range N, zterm j := by
  rw [Zup,zsum_eq (by decide) (by decide)]
  simp only [zero_add]

theorem D_pos : 0 < D := by decide
theorem S_pos : 0 < S := by decide
theorem S_real : (S:ℝ) = 2^208 := by simp only [S,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem V_pos (i : ℕ) : 0 < V i := by
  have := D_pos
  unfold V a b
  positivity

theorem t_eq (i : ℕ) : t i = (T i:ℝ)/D := by
  norm_num [t,trialCellMidpoint,trialMesh,T,D]
  ring

private theorem profile_formula (x d : ℝ) (hx : 0 ≤ x) (hd : 0 < d) :
    trialProfile (x/d) = d * (2100*(5*d+907*x) + 895*(100*d+x)) /
      (200*(100*d+x)*(5*d+907*x)) := by
  have h₀ : 1 + x/d/100 ≠ 0 := by positivity
  have h₁ : 1 + 907/5*(x/d) ≠ 0 := by positivity
  unfold trialProfile
  field_simp
  ring

theorem g_eq (i : ℕ) : g i = (U i:ℝ)/V i := by
  rw [g,← trialProfile_midpoint,← t,t_eq,U,V,a,b]
  push_cast
  exact profile_formula _ _ (Nat.cast_nonneg _) (Nat.cast_pos.mpr D_pos)

end Physical186.ProfileInt
end

section
/-! Directed bounds for the profile normalizer. -/

open PrimeGap186 Finset

namespace Physical186.ProfileInt
open DickmanNat

noncomputable def Z : ℝ := (trialProfileNormalizer:ℝ)

theorem Z_sum : Z = ∑ i ∈ range N, g i^2 := by
  simp only [Z,trialProfileNormalizer,Rat.cast_sum,Rat.cast_pow,g,N]

theorem t_pos (i : ℕ) : 0 < t i := by
  rw [t_eq]
  have hd := D_pos
  unfold T
  positivity

theorem t_le {i : ℕ} (hi : i < N) : t i ≤ 21/20 := by
  have hi' : (i:ℝ) < 98264 := by exact_mod_cast hi
  rw [t_eq]
  norm_num [D,T]
  linarith

theorem t_pow {i : ℕ} (hi : i < N) (e : ℕ) :
    t i ^ e ≤ capFactor e := pow_le_pow_left₀ (t_pos i).le (t_le hi) e

theorem le_up_add_one (u d : ℕ) (hd : 0 < d) :
    (up u d:ℝ) ≤ (u:ℝ) / d + 1 := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hd
  have hm : up u d * d ≤ u+d :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  rw [← div_self hp.ne', ← add_div,le_div_iff₀ hp]
  exact_mod_cast hm

theorem zterm_bounds (i : ℕ) :
    (S:ℝ)*g i^2 ≤ zterm i ∧ (zterm i:ℝ) ≤ (S:ℝ)*g i^2 + 1 := by
  have hd : 0 < V i ^ 2 := pow_pos (V_pos i) _
  have he : (S:ℝ)*g i^2 = ((S * U i^2 : ℕ):ℝ)/(V i^2:ℕ) := by
    rw [g_eq,div_pow,← mul_div_assoc,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  rw [he]
  exact ⟨le_up _ _ hd, le_up_add_one _ _ hd⟩

theorem z_bounds : (S:ℝ) * Z ≤ Zup ∧ (Zup:ℝ) ≤ (S:ℝ) * Z + N := by
  rw [Zup_eq,Nat.cast_sum,Z_sum,mul_sum]
  constructor
  · exact sum_le_sum fun i _ => (zterm_bounds i).1
  · apply (sum_le_sum (s := range N) fun i _ => (zterm_bounds i).2).trans
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_one,le_refl]

theorem g_nonneg (i : ℕ) : 0 ≤ g i := by
  rw [g_eq]
  positivity

theorem partial_g {n : ℕ} (hn : n ≤ N) : (∑ i ∈ range n, g i^2) ≤ Z := by
  rw [Z_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => sq_nonneg _)

theorem Z_ge : 1 ≤ Z := by
  have h : (1:ℝ) ≤ ∑ i ∈ range 2, g i^2 := by
    rw [sum_range_succ,sum_range_succ,g_eq,g_eq]
    norm_num [U,V,a,b,D,T]
  exact h.trans (partial_g (by decide))

theorem Z_pos : 0 < Z := zero_lt_one.trans_le Z_ge

theorem Zup_pos : 0 < Zup := by
  exact Nat.cast_pos (α := ℝ) |>.mp
    ((mul_pos (Nat.cast_pos.mpr S_pos) Z_pos).trans_le z_bounds.1)

end Physical186.ProfileInt
end

section
namespace Physical186.ProfileInt

def zFixed : ℕ := 821144523849860855755211644277004329704975432098270526569458528045

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem zFixed_eq : Zup = zFixed := by decide +kernel

end Physical186.ProfileInt
end

section
/-! One fixed-point unit for the input floor and a relative error from Z. -/

open PrimeGap186 Finset

namespace Physical186.ProfileInt
open DickmanNat

noncomputable def ideal (c e i : ℕ) : ℝ := kernel c i * t i^e

noncomputable def bias : ℝ := 1 - (S:ℝ) * Z / Zup

theorem S_real_pos : 0 < (S:ℝ) := Nat.cast_pos.mpr S_pos
theorem Zup_real_pos : 0 < (Zup:ℝ) := Nat.cast_pos.mpr Zup_pos

theorem bias_nonneg : 0 ≤ bias := by
  rw [bias,sub_nonneg,div_le_one Zup_real_pos]
  exact z_bounds.1

theorem ideal_nonneg (c e i : ℕ) : 0 ≤ ideal c e i :=
  mul_nonneg (div_nonneg (mul_nonneg (down_nonneg _ _ _) (sq_nonneg _)) Z_pos.le)
    (pow_nonneg (t_pos _).le _)

theorem div_loss (u d : ℕ) (hd : 0 < d) :
    ((u/d:ℕ):ℝ) ≤ (u:ℝ)/d ∧ (u:ℝ)/d ≤ ((u/d:ℕ):ℝ)+1 := by
  have h : u ≤ (u/d+1)*d := by
    have := Nat.mod_lt u hd
    have := Nat.div_add_mod u d
    rw [Nat.add_mul,one_mul,mul_comm (u/d) d]
    omega
  refine ⟨Nat.cast_div_le,?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast h

end Physical186.ProfileInt
end
