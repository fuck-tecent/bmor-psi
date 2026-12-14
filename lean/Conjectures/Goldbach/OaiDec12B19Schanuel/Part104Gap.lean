import Mathlib.Data.Finset.Interval
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Cast
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part082Distance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part098Horizontal

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Veronese
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder
open Finset

/-- Cube of subsets (axes indexed 0 to d−1). -/
abbrev Tips (d : ℕ) := Finset (Fin d)

variable {d : ℕ}

section web
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Product of edge shifts. Web entry at row s column t allows transfer
from t to s if s obtained by removing axes from t. -/
def web (u : Fin d → R) : Matrix (Tips d) (Tips d) R :=
  .of fun s t => if s ⊆ t then ∏ j ∈ t \ s, u j else 0

theorem web_apply (u : Fin d → R) (s t) :
    web u s t = if s ⊆ t then ∏ j ∈ t \ s, u j else 0 := rfl

@[simp] theorem web_self (u : Fin d → R) (s) : web u s s = 1 := by simp [web_apply]

@[simp] theorem web_zero : web (0 : Fin d → R) = 1 := by
  ext s t
  rw [Matrix.one_apply]
  split
  · rename_i h
    rw [h, web_self]
  rw [web_apply]
  split
  · obtain ⟨j, hj⟩ : (t \ s).Nonempty := by
      rw [sdiff_nonempty]
      exact fun bad => ‹s ≠ t› (Subset.antisymm ‹_› bad)
    exact prod_eq_zero hj rfl
  · rfl

theorem web_add (u v : Fin d → R) : web (u + v) = web u * web v := by
  ext s t
  symm
  calc
    _ = ∑ w ∈ Icc s t, (∏ j ∈ w \ s, u j) * (∏ j ∈ t \ w, v j) := by
      have eq : Icc s t = univ.filter (· ∈ Icc s t) := by ext; simp
      rw [Matrix.mul_apply, eq, sum_filter]
      refine sum_congr rfl fun w _ => ?_
      rw [web_apply u, ite_mul]
      simp [mem_Icc, web_apply, mul_ite, ite_and]
    _ = _ := by
      rw [web_apply]
      split
      next h =>
        have c : ∀ w ∈ (t \ s).powerset, (s ∪ w) \ s = w := by
          intro w hw
          have d : Disjoint s w := disjoint_sdiff.mono_right (mem_powerset.mp hw)
          exact d.sup_sdiff_cancel_left
        rw [Icc_eq_image_powerset h, sum_image]
        · simp only [Pi.add_apply, prod_add]
          refine sum_congr rfl fun w hw => ?_
          rw [c w hw, sdiff_sdiff]
        · intro a ha b hb e
          dsimp at e
          rw [← c a ha, e, c b hb]
      next h =>
        rw [Icc_eq_empty h, sum_empty]

theorem web_map (f : R →+* S) (u : Fin d → R) :
    web (f ∘ u) = (web u).map f := by
  ext
  simp [web_apply, apply_ite f, map_prod]

/-- Off-diagonal entries of one edge shift. -/
theorem web_single_ne (j : Fin d) (u : R) (s t : Tips d) (hne : s ≠ t) :
    web (Pi.single j u) s t = if t = insert j s then u else 0 := by
  rw [web_apply]
  split
  next sub =>
    split
    next h =>
      have hj : j ∉ s := fun hj => hne (by rw [h, insert_eq_of_mem hj])
      simp [h, insert_sdiff_of_notMem _ hj]
    next h =>
      have : ∃ i ∈ t \ s, i ≠ j := by
        by_contra! bad
        have e : t \ s = {j} :=
          eq_singleton_iff_unique_mem.mpr ⟨by
            obtain ⟨i, hi⟩ : (t \ s).Nonempty := sdiff_nonempty.mpr fun sub' =>
              hne (sub.antisymm sub')
            rwa [bad i hi] at hi, bad⟩
        exact h (by rw [← singleton_union, ← e, sdiff_union_of_subset sub])
      obtain ⟨i, hi, hij⟩ := this
      exact prod_eq_zero hi (Pi.single_eq_of_ne hij _)
  next sub =>
    exact (ite_eq_right fun h => sub (by rw [h]; exact subset_insert ..)).symm

end web

/-! ## Quotient -/

/-- Grade from the all-axes subset down. -/
def rank (s : Tips d) : Fin (d + 1) :=
  ⟨d - s.card, by omega⟩

theorem card_le (s : Tips d) : s.card ≤ d := by simpa using s.card_le_univ

theorem rank_val (s : Tips d) : (rank s).val = d - s.card := rfl

theorem rank_eq (s : Tips d) (i : Fin (d + 1)) :
    rank s = i ↔ s.card = d - i.val := by
  rw [Fin.ext_iff, rank_val]; have := card_le s; omega

theorem rank_surj (i : Fin (d + 1)) : ∃ s : Tips d, rank s = i := by
  have : d - i.val ≤ (univ (α := Fin d)).card := by simp
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq this
  exact ⟨s, (rank_eq _ _).mpr hs⟩

section
variable {R : Type*} [Field R] [CharZero R]

/-- Weighted row sum on each level. -/
def stem (d : ℕ) (R : Type*) [Field R] : Matrix (Fin (d + 1)) (Tips d) R :=
  .of fun i s => if rank s = i then (s.card.factorial : R) else 0

omit [CharZero R] in
theorem stem_apply (i : Fin (d + 1)) (s) :
    stem d R i s = if rank s = i then (s.card.factorial : R) else 0 := rfl

omit [CharZero R] in
private theorem stem_web_apply (u : R) (i : Fin (d + 1)) (t) :
    (stem d R * web (fun _ : Fin d => u)) i t =
      ↑(t.card.choose (d - i.val)) *
        (↑((d - i.val).factorial) * u ^ (t.card - (d - i.val))) := by
  let k := d - i.val
  rw [Matrix.mul_apply, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  have eq : t.powersetCard k = univ.filter (fun s => rank s = i ∧ s ⊆ t) := by
    ext; simp [rank_eq, k, and_comm]
  rw [eq, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [stem_apply, web_apply]
  by_cases h : rank s = i
  · by_cases h' : s ⊆ t
    · simp [h, h', card_sdiff_of_subset, (rank_eq _ _).mp h]
    · simp [h']
  · simp [h]

/-- At equal parameters on all axes, the web descends to the Veronese shift
with the displayed entries. -/
theorem stem_web (u : R) (V : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (hV : ∀ i j, V i j = if j ≤ i then
      u ^ (i.val - j.val) / ((i.val - j.val).factorial : R) else 0) :
    stem d R * web (fun _ : Fin d => u) = V * stem d R := by
  ext i t
  rw [stem_web_apply, Matrix.mul_apply]
  simp only [stem_apply, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [hV]
  have := card_le t
  have := rank_val t
  split
  next h =>
    have hs : d - i.val ≤ t.card := by omega
    rw [show i.val - (rank t).val = t.card - (d - i.val) by omega,
      ← Nat.choose_mul_factorial_mul_factorial hs, Nat.cast_mul, Nat.cast_mul]
    rw [div_mul_eq_mul_div, mul_assoc]
    have nz : ((t.card - (d - i.val)).factorial : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff nz]
    ac_rfl
  next h =>
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- A graded section; not claiming it also intertwines the shifts. -/
theorem stem_split (d : ℕ) (R : Type*) [Field R] [CharZero R] :
    ∃ P : Matrix (Tips d) (Fin (d + 1)) R,
       stem d R * P = 1 ∧ ∀ s i, rank s ≠ i → P s i = 0 := by
  choose b hb using (rank_surj (d := d))
  refine ⟨.of fun s i => if b i = s then (s.card.factorial : R)⁻¹ else 0, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [stem_apply, hb]
    simp only [eq_comm (a := j) (b := i)]
    have nz : ((b j).card.factorial : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    split
    · exact mul_inv_cancel₀ nz
    · rw [zero_mul]
  · intro s i h
    exact ite_eq_right fun e => h (by rw [← e, hb])
end

/-! ## Along one direction, decomposition into edges -/

/-- Edges indexed by their cold endpoints, missing axis j. -/
abbrev Edge (j : Fin d) := {s : Tips d // j ∉ s}

def tip (j : Fin d) (e : Edge j) : Unit ⊕ Unit → Tips d
  | .inl _ => e
  | .inr _ => insert j e.val

theorem tip_inl (j : Fin d) (e : Edge j) : tip j e (.inl ()) = e.val := rfl

theorem tip_inr (j : Fin d) (e : Edge j) : tip j e (.inr ()) = insert j e.val := rfl

theorem tip_erase (j : Fin d) (e : Edge j) (i) : (tip j e i).erase j = e.val := by
  cases i
  · exact erase_eq_of_notMem e.property
  · exact erase_insert e.property

/-- Edge decomposition. -/
def edges (j : Fin d) : (Σ _ : Edge j, Unit ⊕ Unit) ≃ Tips d where
  toFun x := tip j x.1 x.2
  invFun s := ⟨⟨s.erase j, notMem_erase _ _⟩, if j ∈ s then .inr () else .inl ()⟩
  left_inv := by
    rintro ⟨e, i⟩
    cases i <;> simp [tip, e.property]
  right_inv s := by
    dsimp
    split
    · exact insert_erase ‹_›
    · exact erase_eq_of_notMem ‹_›

theorem edges_mk (j : Fin d) (e : Edge j) (i) : edges j ⟨e, i⟩ = tip j e i := rfl

theorem rank_adjacent (j : Fin d) (e : Edge j) :
    (rank (tip j e (.inl ()))).val = (rank (tip j e (.inr ()))).val + 1 := by
  rw [tip_inl, tip_inr, rank_val, rank_val]
  have := card_le (d := d) (insert j e.val)
  have := card_insert_of_notMem e.property
  omega

variable {R : Type*}

section
variable [CommSemiring R]

theorem web_edge_off_diag (j : Fin d) (u : R) {e e' : Edge j} (h : e ≠ e') (i i') :
    web (Pi.single j u) (tip j e i) (tip j e' i') = 0 := by
  rw [web_single_ne]
  · apply ite_eq_right
    intro he
    apply h
    apply Subtype.ext
    rw [← tip_erase j e i, ← tip_erase j e' i', he]
    simp
  · intro he
    apply h
    apply Subtype.ext
    rw [← tip_erase j e i, ← tip_erase j e' i', he]

theorem web_edge_rise (j : Fin d) (e : Edge j) (u : R) :
    web (Pi.single j u) (tip j e (.inl ())) (tip j e (.inr ())) = u := by
  rw [tip_inl, tip_inr, web_single_ne, ite_eq_left rfl]
  exact (insert_ne_self.mpr e.property).symm

theorem web_edge_other (j : Fin d) (e : Edge j) (u : R) :
    web (Pi.single j u) (tip j e (.inr ())) (tip j e (.inl ())) = 0 := by
  rw [tip_inl, tip_inr, web_apply]
  exact ite_eq_right fun h => e.property (h (mem_insert_self ..))

/-- Changing scale on each grade. -/
theorem web_scale (u : Fin d → R) (b : R) (s t : Tips d) :
    web (fun j => u j * b) s t * b ^ (rank t).val =
      web u s t * b ^ (rank s).val := by
  rw [web_apply, web_apply]
  split
  next sub =>
    rw [prod_mul_distrib, prod_const, mul_assoc, ← pow_add]
    have e : (t \ s).card + (rank t).val = (rank s).val := by
      rw [card_sdiff_of_subset sub, rank_val, rank_val]
      have := card_le t
      have := card_le_card sub
      omega
    rw [e]
  next => rw [zero_mul, zero_mul]

end

/-! ## GL version -/

section
variable [CommRing R]

def webGL : Multiplicative (Fin d → R) →* (Matrix (Tips d) (Tips d) R)ˣ :=
  MonoidHom.toHomUnits {
    toFun := fun u => web u.toAdd
    map_one' := web_zero
    map_mul' := fun _ _ => web_add _ _
  }

theorem webGL_val (u : Fin d → R) : (webGL (.ofAdd u)).val = web u := rfl

theorem webGL_axis_zpow (j : Fin d) (n : ℤ) :
    webGL (.ofAdd (Pi.single j (n : R))) =
      webGL (.ofAdd (Pi.single j (1 : R))) ^ n := by
  rw [← map_zpow, ← ofAdd_zsmul, ← Pi.single_smul, zsmul_one]
end

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Shifts
section

/-!
# Web cylindrical shifts

On a web orbit of a tight plate, in the interval below marker, we prove
shift symmetry of the finite window: needed for the Tube Principle.

More precisely, parameters bounded on full plates give shifts with
subpower entries. By quietness of the base plate, shifts differing
just by tiny noise in one parameter have arrows in both directions as
though there were no noise. When the noiseless shift difference is
an integer divided by the pitch, those arrows are weight-twistings of
integral shifts. Hence they descend to the window strongly enough to
identify objects via integral shifts (acting by permutations on labels).

Main result: `hedge_shift`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open Growth MovingFlags Register FullRegister WeightCut Filter
open scoped Alphabet Matrix

variable {ι : Type} {M : DigitScale ι} {d : ℕ}

/-! ## Web orbits -/

/-- Small (subpower) parameters. -/
def SmallParam (M : DigitScale ι) (v : Fin d → UltraGerm M.U ℂ) : Prop :=
  ∀ j, M.K.log.Sub (v j)

/-- Web shift of a tray. -/
def act [StateSpace.Facts] (x : FullRegister M (Tips d)) (v : Fin d → UltraGerm M.U ℂ) :
    FullRegister M (Tips d) :=
  push (web v) x

variable {v u : Fin d → UltraGerm M.U ℂ}

lemma SmallParam.add (hv : SmallParam M v) (hu : SmallParam M u) :
    SmallParam M (v+u) :=
  fun j => (hv j).add (hu j)

lemma SmallParam.neg (hv : SmallParam M v) : SmallParam M (-v) :=
  fun j => (hv j).neg

lemma SmallParam.sub (hv : SmallParam M v) (hu : SmallParam M u) :
    SmallParam M (v-u) :=
  fun j => (hv j).sub (hu j)

lemma small_single (j : Fin d) {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) :
    SmallParam M (Pi.single j z) := by
  intro k
  by_cases h : k = j
  · simpa [h] using hz
  · rw [Pi.single_eq_of_ne h]
    exact M.K.log.good_zero

lemma SmallParam.mat (hv : SmallParam M v) : M.Small (web v) := by
  intro s t
  rw [web_apply]
  split
  · exact Subring.prod_mem M.K.log.subRing (f := v) (t := t \ s) (fun j _ => hv j)
  · exact M.K.log.good_zero

lemma SmallParam.gl (hv : SmallParam M v) : M.SmallGL (web v) (web (-v)) :=
  ⟨⟨by rw [← web_add, add_neg_cancel, web_zero],
    by rw [← web_add, neg_add_cancel, web_zero]⟩, hv.mat, hv.neg.mat⟩

/-- Parameter assembled from a sequence. -/
def param (M : DigitScale ι) (v : ι → Fin d → ℂ) (j : Fin d) : UltraGerm M.U ℂ :=
  seqGerm M.U (fun i => v i j)

lemma small_param (M : DigitScale ι) {v : ι → Fin d → ℂ} {L : ℝ}
    (hv : ∀ᶠ i in M.U, ∀ j, ‖v i j‖ ≤ L) : SmallParam M (param M v) :=
  fun j => M.K.log.sub_of_bounded L (hv.mono fun _ h => h j)

lemma flicker_web {R : Type*} [CommSemiring R] (l : Ultrafilter ι) (v : ι → Fin d → R) :
    matrixGerm l (fun i => web (v i)) = web (fun j => seqGerm l (fun i => v i j)) := by
  let w (j : Fin d) (i : ι) := v i j
  rw [show (fun j => seqGerm l (fun i => v i j)) = (Germ.coeRingHom l.toFilter) ∘ w from rfl,
    web_map]
  ext s t
  rw [Matrix.map_apply, matrixGerm_apply]
  change (Germ.coeRingHom _ : (ι → R) →+* _) _ = _
  congr 1
  funext i
  exact congrArg (fun A => A s t) (web_map (Pi.evalRingHom (fun _ : ι => R) i) w)

lemma web_param (M : DigitScale ι) (v : ι → Fin d → ℂ) :
    web (param M v) = matrixGerm M.U (fun i => web (v i)) :=
  (flicker_web ..).symm

lemma continuous_web (d : ℕ) : Continuous (web (R := ℂ) (d := d)) := by
  refine continuous_matrix fun s t => ?_
  simp only [web_apply]
  split
  · exact continuous_finsetProd _ fun j _ => continuous_apply j
  · exact continuous_const

/-- Cube weights. -/
abbrev wt (s : Tips d) : ℕ := (rank s).val

lemma wt_le {d R : ℕ} (hR : d ≤ R) (s : Tips d) : wt s ≤ R := by
  unfold wt; omega

lemma turn_web (v : Fin d → UltraGerm M.U ℂ) :
    (dial M.K).turn wt wt (web v) = web (fun j => v j / (dial M.K).base.val) := by
  ext s t
  rw [WeightScale.turn_apply, Units.val_inv_eq_inv_val, inv_pow, mul_assoc,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (Units.ne_zero _)), mul_comm (_ ^ wt s)]
  convert web_scale (fun j => v j / (dial M.K).base.val) (dial M.K).base.val s t using 1
  simp

/-- Dyadic frequency. -/
abbrev pitch (M : DigitScale ι) (i : ι) : ℝ := 2 ^ tick (M.k i)

lemma pitch_grows (M : DigitScale ι) : Tendsto (pitch M) M.U atTop :=
  power_tendsto.comp M.K.grows

lemma small_update (M : DigitScale ι) (j : Fin d)
    {v : ι → Fin d → ℂ} {L : ℝ} (hv : ∀ i j, ‖v i j‖ ≤ L)
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ L) :
    SmallParam M (param M fun i => Function.update (v i) j (w i)) := by
  refine small_param M (L := L) (.of_forall fun i k => ?_)
  by_cases h : k = j
  · simpa [h] using hw i
  · simpa [h] using hv i k

lemma update_diff (M : DigitScale ι) (j : Fin d) (v : ι → Fin d → ℂ)
    (w w' : ι → ℂ) :
    param M (fun i => Function.update (v i) j (w i)) -
      param M (fun i => Function.update (v i) j (w' i)) =
        Pi.single j (seqGerm M.U (w-w')) := by
  funext k
  by_cases h : k = j <;> simp [h, param]

private abbrev wind (M : DigitScale ι) (n : ι → ℤ) : UltraGerm M.U ℂ :=
  seqGerm M.U (fun i => n i / pitch M i)

private def gust (j : Fin d) (n : ℤ) : GL (Tips d) ℤ :=
  webGL (.ofAdd (Pi.single j n))

private lemma gust_inv (j : Fin d) (n : ℤ) :
    (gust j n)⁻¹ = gust j (-n) := by
  rw [gust, gust, ← map_inv, ← ofAdd_neg, Pi.single_neg]

private lemma turn_gust (M : DigitScale ι) (j : Fin d) (n : ι → ℤ) :
    (dial M.K).turn wt wt
      ((matrixGerm M.U (fun i => (gust j (n i)).val)).map (glow M.U)) =
        web (Pi.single j (wind M n)) := by
  simp only [gust, webGL_val]
  rw [flicker_web, ← web_map, turn_web]
  congr 1
  funext k
  rw [Function.comp_apply, dial_val]
  by_cases h : k = j
  · simp only [h, Pi.single_eq_same]
    apply Germ.coe_eq.mpr
    refine .of_forall fun i => ?_
    simp [pitch]
  · simp only [Pi.single_eq_of_ne h]
    change glow M.U 0 / _ = _
    rw [map_zero, zero_div]

private lemma noise (M : DigitScale ι) {w w' : ι → ℂ} {n : ι → ℤ}
    (hs : ∀ i, ‖w i - w' i - n i / pitch M i‖ ≤ Real.exp (-pitch M i)) :
    M.K.Tiny (seqGerm M.U (w-w') - wind M n) := by
  apply (M.K.tiny_seqGerm (fun i => w i - w' i - n i / pitch M i)).mpr
  intro c _
  filter_upwards [M.K.grows.eventually (power_lower c)] with i hi
  rw [neg_mul]
  exact (hs i).trans (Real.exp_le_exp.mpr (neg_le_neg hi))

lemma single_tiny {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z) (j : Fin d) :
    M.K.All .tiny (web (Pi.single j z) - 1) := by
  intro s t
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases h : s = t
  · rw [ite_eq_left h, h, web_self, sub_self]
    exact M.K.good_zero
  · rw [ite_eq_right h, sub_zero, web_single_ne _ _ _ _ h]
    split
    · exact hz
    · exact M.K.good_zero

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {x : FullRegister M (Tips d)}

lemma band_act (hx : Band 0 1 x) (v) : Band 0 1 (act x v) :=
  band_push _ hx

lemma act_add (x : FullRegister M (Tips d))
    (hv : SmallParam M v) (hu : SmallParam M u) :
    act x (v+u) = act (act x u) v := by
  unfold act
  rw [web_add, push_mul hv.mat hu.mat]

/-- For a tight plate this follows by suppression. -/
def Quiet (x : FullRegister M (Tips d)) : Prop :=
  ∀ g, M.K.All .tiny g → Arrow g x x

private lemma quiet_wind (hq : Quiet x)
    (hv : SmallParam M v) (hu : SmallParam M u) (j : Fin d) (n : ι → ℤ)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z)
    (e : v - u = Pi.single j (wind M n) + Pi.single j z) :
    M.Small (web (Pi.single j (wind M n))) ∧
      Arrow (web (Pi.single j (wind M n))) (act x u) (act x v) := by
  have hz' := small_single j ((hz.toLow.stepDn M.sep).toLow.toSub)
  have hw : SmallParam M (Pi.single j (wind M n)) := by
    rw [← sub_eq_of_eq_add e]
    exact (hv.sub hu).sub hz'
  have q : Arrow (web (-(Pi.single j z))) x x := by
    rw [← Pi.single_neg, ← sub_add_cancel (web _) 1]
    exact (hq _ (single_tiny hz.neg j)).add (Arrow.one x)
  refine ⟨hw.mat, (arrow_from_push hu.mat hw.mat (push_lower _ _)).mpr ?_⟩
  rw [← web_add, ← sub_eq_of_eq_add e,
    show v - u - Pi.single j z + u = v + -(Pi.single j z) by abel, web_add]
  exact (arrow_push ..).mul q hv.mat hz'.neg.mat

lemma act_le_marker (hx : x ≤ marker M _) (hv : SmallParam M v) :
    act x v ≤ marker M _ :=
  ((arrow_marker M hv.mat).weaken hx le_rfl).push_le (band_marker ..).lower

variable [Contract] {R : ℕ}

private lemma wind_map (hR : d ≤ R)
    (hx : Band 0 1 x) (hx' : x ≤ marker M _) (hq : Quiet x)
    (hv : SmallParam M v) (hu : SmallParam M u) (j : Fin d) (n : ι → ℤ)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z)
    (e : v - u = Pi.single j (wind M n) + Pi.single j z) :
    Map (fun i => ⇑((ComplexDigits.iDual _ (gust j (n i)))⁻¹))
      (wcut M R wt (act x v)) (wcut M R wt (act x u)) := by
  obtain ⟨hm, h⟩ := quiet_wind hq hv hu j n hz e
  rw [← turn_gust] at hm h
  have a := arrow_wcut (wt_le hR) (wt_le hR) (band_act hx _) (band_act hx _)
    (act_le_marker hx' hu) (act_le_marker hx' hv) hm h
  apply a.map.congr_eventually
  exact (q_glow M.U (outer M R) (fun i => (gust j (n i)).val)).mono fun _ hi => congrFun hi

/-- Field of cut objects on sequences of parameters. -/
abbrev hedge (R : ℕ) (x : FullRegister M (Tips d)) (v : ι → Fin d → ℂ) :=
  wcut M R wt (act x (param M v))

/-- Cylindrical shifts for the Tube principle. -/
lemma hedge_shift (hR : d ≤ R)
    (hx : Band 0 1 x) (hx' : x ≤ marker M _) (hq : Quiet x) (j : Fin d) :
    ∃ g : ∀ i, Equiv.Perm (ComplexDigits (outer M R i) (Tips d)),
    ∀ (v : ι → Fin d → ℂ) (L : ℝ), (∀ i j, ‖v i j‖ ≤ L) →
    ∀ (w w' : ι → ℂ) (n : ι → ℤ),
      (∀ i, ‖w i‖ ≤ L) → (∀ i, ‖w' i‖ ≤ L) →
      (∀ i, ‖w i - w' i - n i / pitch M i‖ ≤ Real.exp (-pitch M i)) →
      ∃ e : ∀ i, ComplexDigits (outer M R i) (Tips d) ≃+ ComplexDigits (outer M R i) (Tips d),
        (∀ i, (e i).toEquiv = (g i) ^ n i) ∧
        hedge R x (fun i => Function.update (v i) j (w i)) =
          relabel (fun i => (e i).toEquiv)
            (hedge R x (fun i => Function.update (v i) j (w' i))) := by
  refine ⟨fun i => ComplexDigits.iDual _ (gust j 1), ?_⟩
  intro v L hv w w' n hw hw' hs
  let e (i : ι) : ComplexDigits (outer M R i) (Tips d) ≃+ ComplexDigits (outer M R i) (Tips d) := {
    toEquiv := ComplexDigits.iDual _ (gust j (n i))
    map_add' := (ComplexDigits.iAct _ ((gust j (n i))⁻¹.val)ᵀ).map_add
  }
  refine ⟨e, fun i => ?_, ?_⟩
  · dsimp only [e]
    rw [← map_zpow]
    congr 1
    simpa only [Int.cast_id] using! webGL_axis_zpow (R := ℤ) j (n i)
  have step {w w' : ι → ℂ} {p : ι → ℤ}
      (a : ∀ i, ‖w i‖ ≤ L) (b : ∀ i, ‖w' i‖ ≤ L)
      (s : ∀ i, ‖w i - w' i - p i / pitch M i‖ ≤ Real.exp (-pitch M i)) :=
    wind_map hR hx hx' hq (small_update M j hv a) (small_update M j hv b) j p (noise M s)
      (by rw [update_diff, ← Pi.single_add, add_sub_cancel])
  apply le_antisymm
  · apply (le_relabel (.addEquiv _)).mpr
    refine (step (p := -n) hw' hw ?_).congr ?_
    · intro i
      rw [Pi.neg_apply, Int.cast_neg, neg_div, ← neg_sub (w i) (w' i),
        neg_sub_neg, ← neg_sub, norm_neg]
      exact hs i
    · intro i
      rw [Pi.neg_apply, ← gust_inv, map_inv, inv_inv]
      exact fun _ => rfl
  · exact (relabel_le (.addEquiv _)).mpr (step hw hw' hs)

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Strip
section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Register Filter
open scoped Alphabet Matrix

variable {ι α β : Type}

namespace ComplexDigits

lemma below_retain {t : β → ℕ} {a n : ℕ} (h : ∀ j, t j ≤ a) (x : ComplexDigits n β) :
    Below a (retain t x) := by
  intro j
  rw [Bits.Below, Bits.Below, retain_val_re, retain_val_im]
  constructor <;>
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (h j))

end ComplexDigits

open Growth.LimitState

variable {M : DigitScale ι} {n b : ι → ℕ}
variable [Finite α] [Finite β]
variable {s : α → ι → ℕ} {t : β → ι → ℕ}

lemma DigitScale.quasi_retain [DigitScale.Facts] (M : DigitScale ι) (n : ι → ℕ) (t : β → ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) β) => ComplexDigits.retain (fun j => t j i) x) :=
  .sub .id ((M.quasi_injectAt ..).comp (M.quasi_slice ..))

namespace Register

lemma map_retain [StateSpace.Facts] [DigitScale.Facts] {a : ι → ℕ}
    (ht : ∀ᶠ i in M.U, ∀ j, t j i ≤ a i)
    {y : Register M.toScaledFamily n β} (hy : anchor _ _ 0 ≤ y)
    (hy' : y ≤ step M.toScaledFamily n β a) :
    Map (fun i => ComplexDigits.retain (fun j => t j i)) y y := by
  refine Map.anti_right ?_ hy'
  rw [step_eq_back]
  refine (map_to_back (M.quasi_cut ..)).mpr
    ⟨map_of_bounds (M.quasi_retain ..) hy le_rfl, ?_⟩
  apply (map_thin .zero ..).congr_eventually
  exact ht.mono fun _ h _ => ((ComplexDigits.below_retain h _).cut_zero _).symm

variable {g : Matrix β α (UltraGerm M.U ℂ)} {m : Matrix β α (UltraGerm M.U ℤ)}

/-! ### Arrow descent

Use the exact identity: discarding the contribution from retained low
bits gives the downstairs label map. Since retaining low bits is a self-map
of the wire target, the discarded summand itself works on label maps; and
we can subtract.
-/

lemma slice_q_sub_retain
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (he : ∀ j k, M.dy (t j) * g j k = M.dy (s k) * glow M.U (m j k)) :
    ∀ᶠ i in M.U, ∀ x,
      ComplexDigits.slice (fun j => s j i) (b i) (q n g i x) -
        ComplexDigits.slice (fun j => s j i) (b i) (q n g i (ComplexDigits.retain (fun j => t j i) x)) =
          q b (m.map (glow M.U)) i (ComplexDigits.slice (fun j => t j i) (b i) x) := by
  obtain ⟨g, rfl⟩ := matrixGerm_surjective M.U g
  obtain ⟨m, rfl⟩ := matrixGerm_surjective M.U m
  let := Fintype.ofFinite β
  have he' : ∀ᶠ i in M.U, ∀ k j,
      2 ^ t j i * (g i)ᵀ k j = 2 ^ s k i * (m i)ᵀ k j := by
    simp only [eventually_all]
    intro k j
    apply Germ.coe_eq.mp
    exact he j k
  filter_upwards [hs, he', q_flicker M.U n g, q_glow M.U b m] with i hs he hg hm x
  rw [hg, hm, sub_eq_iff_eq_add']
  exact ComplexDigits.slice_round_int hs he x

/-- Descending an arrow through the strip. -/
lemma Arrow.slice [StateSpace.Facts] [DigitScale.Facts]
    {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
    (h : Arrow g x y)
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (he : ∀ j k, M.dy (t j) * g j k = M.dy (s k) * glow M.U (m j k))
    {a : ι → ℕ} (ht : ∀ᶠ i in M.U, ∀ j, t j i ≤ a i)
    (hy : anchor _ _ 0 ≤ y) (hy' : y ≤ step M.toScaledFamily n β a) :
    Arrow (m.map (glow M.U)) (strip s b x) (strip t b y) := by
  refine (map_from_forward (M.quasi_slice ..)).mpr
    ⟨?_, map_of_bounds (M.quasi_q ..) le_rfl (strip_upper ..)⟩
  have h₁ := (map_strip s b x).comp h.map
  exact (h₁.sub (h₁.comp (map_retain ht hy hy'))).congr_eventually (slice_q_sub_retain hs he)

/-! ### Commuting pulls

Now the integral matrix downstairs is small. We get the label square
commuting up to Near on **all** bits (not just the cold/hot wires).
First reduce to cuts at offset zero (using exact cut-of-floor);
then use approximate multiplicativity with the small integral
matrix factor at the output.
-/

lemma slice_zero_q_glow (hb : ∀ᶠ i in M.U, ∀ _ : α, 0 + b i ≤ n i) :
    ∀ᶠ i in M.U, ∀ x,
      ComplexDigits.slice 0 (b i) (q n (m.map (glow M.U)) i x) =
        q b (m.map (glow M.U)) i (ComplexDigits.slice 0 (b i) x) := by
  let := Fintype.ofFinite β
  obtain ⟨m, rfl⟩ := matrixGerm_surjective M.U m
  filter_upwards [hb, q_flicker M.U n (fun i => (m i).map (Int.castRingHom ℂ)), q_glow M.U b m]
    with i hi hg hm x
  change q n ((matrixGerm M.U m).map (glow M.U)) i = _ at hg
  rw [hg, hm]
  have hr : ComplexDigits.retain 0 x = 0 := by
    have e := (ComplexDigits.below_retain (t := 0) (a := 0) (fun _ => le_rfl) x).cut_zero (n i)
    exact Eq.trans (funext fun _ => Prod.ext (Bits.cut_self _).symm (Bits.cut_self _).symm) e
  have hzero : ComplexDigits.slice (n := n i) (α := α) 0 (b i) 0 = 0 :=
    funext fun _ => Prod.ext (Bits.cut_zero ..) (Bits.cut_zero ..)
  rw [ComplexDigits.slice_round_int (s := 0) (t := 0) (m := (m i)ᵀ)
    (g := ((m i).map (Int.castRingHom ℂ))ᵀ) hi (fun _ _ => rfl),
    hr, ComplexDigits.round_zero, hzero, zero_add]

lemma slice_q_eq_slice_zero {h : Matrix β α (UltraGerm M.U ℂ)}
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (he : ∀ j k, g j k = M.dy (s k) * h j k) :
    ∀ᶠ i in M.U, ∀ x,
      ComplexDigits.slice (fun j => s j i) (b i) (q n g i x) =
        ComplexDigits.slice 0 (b i) (q n h i x) := by
  obtain ⟨g, rfl⟩ := matrixGerm_surjective M.U g
  obtain ⟨h, rfl⟩ := matrixGerm_surjective M.U h
  let := Fintype.ofFinite β
  have he' : ∀ᶠ i in M.U, ∀ k j, (g i)ᵀ k j = 2 ^ s k i * (h i)ᵀ k j := by
    simp only [eventually_all]
    intro k j
    apply Germ.coe_eq.mp
    exact he j k
  filter_upwards [hs, he', q_flicker M.U n g, q_flicker M.U n h] with i hs he hg hh x
  funext k
  rw [hg, hh, ComplexDigits.slice_round hs, ComplexDigits.slice_round (s := 0)
    (fun j => (Nat.add_le_add_right (Nat.zero_le _) _).trans (hs j))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he, mul_assoc, mul_div_cancel_left₀ _ (show (2 : ℂ) ^ s k i ≠ 0 by simp),
    Pi.zero_apply, pow_zero, div_one]

/-- The label-map square for small integral matrices. -/
lemma slice_q_near [DigitScale.Facts]
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (ht : ∀ᶠ i in M.U, ∀ j, t j i + b i ≤ n i)
    (he : ∀ j k, M.dy (t j) * g j k = M.dy (s k) * glow M.U (m j k))
    (hm : M.Small m) :
    M.Near (fun i x => ComplexDigits.slice (fun j => s j i) (b i) (q n g i x))
      (fun i x => q b (m.map (glow M.U)) i (ComplexDigits.slice (fun j => t j i) (b i) x)) := by
  classical
  let := Fintype.ofFinite β
  let d := Matrix.diagonal (fun j => (M.dy (t j))⁻¹)
  have hd : M.Small d := by
    intro j k
    dsimp only [d]
    by_cases h : j = k
    · subst k
      rw [Matrix.diagonal_apply_eq]
      refine M.K.log.sub_of_bounded (x := fun i => ((2 : ℂ) ^ t j i)⁻¹) 1
        (.of_forall fun i => ?_)
      rw [norm_inv, norm_pow, Complex.norm_ofNat]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    · rw [Matrix.diagonal_apply_ne _ h]
      exact M.K.log.good_zero
  have hh (j k) : g j k = M.dy (s k) * (d * m.map (glow M.U)) j k := by
    rw [Matrix.diagonal_mul, Matrix.map_apply]
    rw [mul_left_comm, ← he, inv_mul_cancel_left₀ (M.dy_ne_zero _)]
  have hd' (j k) : (1 : Matrix β β (UltraGerm M.U ℂ)) j k = M.dy (t k) * d j k := by
    by_cases h : j = k
    · subst k; simp [d]
    · simp [d, h]
  have hb : ∀ᶠ i in M.U, ∀ _ : α, 0 + b i ≤ n i :=
    hs.mono fun _ hi k => (Nat.add_le_add_right (Nat.zero_le _) _).trans (hi k)
  refine .trans (.of_eventually (slice_q_eq_slice_zero hs hh)) ?_
  refine ((M.quasi_slice n 0 b).map_near (M.q_mul n hd hm.glow)).trans (.of_eventually ?_)
  filter_upwards [slice_zero_q_glow (m := m) hb, slice_q_eq_slice_zero ht hd',
    q_one (α := β) M.U n] with i h₁ h₂ h₃ x
  refine (h₁ _).trans (congrArg _ ?_)
  rw [← h₂, h₃, id_eq]

variable [StateSpace.Facts] [DigitScale.Facts]

/-- Commuting pulls for small integral matrices. -/
lemma pull_slice
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (ht : ∀ᶠ i in M.U, ∀ j, t j i + b i ≤ n i)
    (he : ∀ j k, M.dy (t j) * g j k = M.dy (s k) * glow M.U (m j k))
    (hm : M.Small m)
    (y : Register M.toScaledFamily n β) :
    pull (m.map (glow M.U)) (strip t b y) = strip s b (pull g y) := by
  rw [pull, strip, strip, pull, ← forward_comp (M.quasi_slice ..) (M.quasi_q ..),
    ← forward_comp (M.quasi_q ..) (M.quasi_slice ..)]
  exact (forward_near ((M.quasi_slice ..).comp (M.quasi_q ..)) (slice_q_near hs ht he hm) ..).symm

/-! ## A criterion for commuting pushes

Applicable whenever strips commute with pulls. In particular, for the
integral case above.
-/

private lemma rank_push (g : Matrix β α (UltraGerm M.U ℂ))
    {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
    (hx : x ≤ anchor _ _ 1) (hy : anchor _ _ 0 ≤ y) :
    D (push g x) y = D x (pull g y) :=
  (defect_via_back (M.quasi_q ..) hy _).symm.trans (defect_via_forward (M.quasi_q ..) _ hx)

variable {p : Matrix β α (UltraGerm M.U ℂ)} {x : Register M.toScaledFamily n α}

/-- Base-change inequality. -/
lemma push_strip_le
    (sq : ∀ y : Register M.toScaledFamily n β, pull p (strip t b y) = strip s b (pull g y))
    (hx : Band 0 1 x) :
    push p (strip s b x) ≤ strip t b (push g x) := by
  rw [push_le (band_strip _ _ (band_push _ hx)).lower, ← le_pull (strip_upper ..), sq]
  exact strip_mono _ _ ((arrow_push ..).le_pull hx.upper)

/-- Propagation of base-change equality for pushes.

Suppose we have commutation of strips with pulls. Then, on an interval on
which the source strip preserves length differences, if commutation with
pushes holds at the bottom endpoint, it holds throughout. -/
lemma push_strip_range
    (sq : ∀ y : Register M.toScaledFamily n β, pull p (strip t b y) = strip s b (pull g y))
    {a z : Register M.toScaledFamily n α} (ha : anchor _ _ 0 ≤ a) (hz : z ≤ anchor _ _ 1)
    (gap : (strip s b z).length - (strip s b a).length = z.length - a.length)
    (base : push p (strip s b a) = strip t b (push g a))
    (hx : x ∈ Set.Icc a z) :
    push p (strip s b x) = strip t b (push g x) := by
  have hx' : Band 0 1 x := ⟨zero_le_one, ha.trans hx.1, hx.2.trans hz⟩
  let y := push g a
  have h₁ : strip t b y ≤ push p (strip s b x) :=
    base.ge.trans (push_mono _ (strip_mono _ _ hx.1))
  have hy : anchor _ _ 0 ≤ strip t b y :=
    (push_lower _ _).trans_eq base
  have h₂ := push_strip_le sq hx'
  refine eq_of_length_le h₂ ?_
  rw [← sub_le_sub_iff_right (length (strip t b y)), ← D_of_le (h₁.trans h₂), ← D_of_le h₁]
  refine (D_strip _ _ _ _).trans (le_of_eq ?_)
  rw [rank_push g hx'.upper (show anchor _ _ 0 ≤ y from push_lower ..),
    rank_push p (strip_upper ..) hy, sq, D_via_inf, D_via_inf]
  have h₃ : a ≤ pull g y := (arrow_push ..).le_pull (hx.1.trans hx'.upper)
  have h₄ : strip s b (x ⊓ pull g y) = strip s b x ⊓ strip s b (pull g y) :=
    forward_inf (M.quasi_slice ..) 1 ..
  rw [← h₄]
  exact ((intervalContraction_forward (M.quasi_slice ..) 1).length_sub gap hx
    ⟨le_inf hx.1 h₃, inf_le_left.trans hx.2⟩).symm

end Register

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Diagonal
section

/-!
# Diagonal interpolation via finite-volume cube

Applying the Tube principle, we get interpolation for web actions
along a string of positive edges in an interval resolved at the marker.
Taking quotient gives interpolation for the Veronese shift.

* On the web of the string, each axis interpolation comes from
  simultaneous edge shifts.
* The web orbit stays in the resolved interval (for bounded parameters).
* On a weighted cut, this gives tubular hypotheses.
* Now interpolate web disks jointly along all axes, via Tube and welding.
* Use the algebraic quotient map to descend to the Veronese shift.
-/

noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open Growth MovingFlags Register FullRegister WeightCut Filter Metric
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι} {d : ℕ}

/-! ## Finite-volume stage

For a batch alphabet with finite mass, the stage conditions in Poly
follow by the Growth slope tool (squared distance separates).
This applies to outer cut trays thanks to the width choice.
-/

lemma stage_of_mass [StateSpace.Facts] (s : Sturdy M.toScaledFamily M.k)
    {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    {c : ℝ} (h : M.mass X = algebraMap ℝ _ c) :
    SmallStage M.toScaledFamily X M.k where
  sturdy := s
  size := by
    obtain ⟨C, hC, hC'⟩ : ∃ C : ℝ, 0 < C ∧ c < C :=
      ⟨|c|+1, by positivity, by linarith [le_abs_self c]⟩
    refine ⟨C, hC, ?_⟩
    rw [ScaledFamily.mass, Scale.eval_tendsto_iff, tendsto_order] at h
    filter_upwards [h.2 _ hC'] with i hi
    rw [M.weight_eq, ← div_eq_inv_mul] at hi
    exact ⟨M.two_le i, (div_le_iff₀ (M.r_pos i)).mp hi.le⟩
  equal {f g x y} hf hg := by
    rw [← LimitState.sq_eq_zero_iff_of_mass_le h.le, ← hf.sq_eq hg, StateFamily.sq,
      Scale.eval_eq_zero_iff, tendsto_order]
    have key (ε : ℝ) (he : 0 ≤ ε) (i : ι) :
        M.weight i * dist (f i) (g i) ^ 2 ≤ ε ^ 2 ↔
          dist (f i) (g i) ≤ ε * √(M.r i) := by
      rw [M.weight_eq, ← div_eq_inv_mul, div_le_iff₀ (M.r_pos i),
        ← sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ ε * _),
        mul_pow, Real.sq_sqrt (M.r_pos i).le]
    constructor
    · intro p ε he
      filter_upwards [p.2 (ε^2) (pow_pos he _)] with i hi
      exact (key _ he.le i).mp hi.le
    · intro p
      refine ⟨fun _ ha => .of_forall fun i =>
        lt_of_lt_of_le ha (mul_nonneg (M.nonneg i) (sq_nonneg _)), ?_⟩
      intro a ha
      obtain ⟨b, hb, hba⟩ := exists_between ha
      filter_upwards [p √b (Real.sqrt_pos.mpr hb)] with i hi
      exact lt_of_le_of_lt ((key _ (Real.sqrt_nonneg b) i).mpr hi)
        (by rw [Real.sq_sqrt hb.le]; exact hba)

lemma stage_outer [StateSpace.Facts] (s : Sturdy M.toScaledFamily M.k)
    (R : ℕ) (α : Type) [Finite α] :
    SmallStage M.toScaledFamily (fun i => ComplexDigits (outer M R i) α) M.k :=
  stage_of_mass s (c := Nat.card α * (4 * (R : ℝ))) (by simp [mass_outer, map_ofNat])

/-! ## Basic properties along web -/

section
variable [StateSpace.Facts]

section

/-- Our positive string hypotheses. -/
structure PositiveChain (x : Fin (d + 1) → FullRegister M Unit) : Prop where
  anti : Antitone x
  top : x 0 ≤ marker M Unit
  tight i : Tight (x i)
  max i : Maxwell M (x i)
  edge (i : Fin d) : Signs.Pos (x i.succ) (x i.castSucc)
  resolved : Signs.Resolved (x (Fin.last d)) (marker M Unit)

/-- Populate the web from the string. -/
def base (x : Fin (d + 1) → FullRegister M Unit) : FullRegister M (Tips d) :=
  lineup (fun s => x (rank s))

end

variable {x : Fin (d + 1) → FullRegister M Unit}

lemma PositiveChain.le_marker (h : PositiveChain x) (i) : x i ≤ marker M Unit :=
  (h.anti (Fin.zero_le _)).trans h.top

variable [DigitScale.Facts]

lemma PositiveChain.tight_base (h : PositiveChain x) : Tight (base x) :=
  tight_lineup.mpr fun _ => h.tight _

lemma PositiveChain.tight_string (h : PositiveChain x) : Tight (lineup x) :=
  tight_lineup.mpr h.tight

lemma PositiveChain.base_le (h : PositiveChain x) : base x ≤ marker M _ := by
  rw [← lineup_marker]
  exact lineup_mono fun s => h.le_marker _

lemma PositiveChain.quiet (h : PositiveChain x) : Quiet (base x) :=
  fun _ => arrow_tiny h.tight_base h.tight_base

/-- Stay in the resolved interval ([lineup of last, marker]). -/
lemma PositiveChain.in_range (h : PositiveChain x) {v : Fin d → UltraGerm M.U ℂ} (hv : SmallParam M v) :
    act (base x) v ∈ Set.Icc (lineup (fun _ => x (Fin.last d))) (marker M _) := by
  refine ⟨(le_push hv.gl h.tight_base.band.lower).mpr ?_, act_le_marker h.base_le hv⟩
  refine arrow_lineup_lineup.mpr fun i j => ?_
  exact (h.max _ _ (hv.gl.bwd i j)).weaken le_rfl (h.anti (Fin.le_last _))

lemma PositiveChain.hasContinuousRep (h : PositiveChain x) {K : Type} [PseudoMetricSpace K] [CompactSpace K]
    {v : ι → K → Fin d → ℂ} (hv : ∀ i, Continuous (v i)) :
    HasContinuousRep (fun z => act (base x) (param M fun i => v i (z i))) := by
  simp only [act, web_param]
  exact (HasContinuousRep.const h.tight_base.band).push_vary
    (g := fun i k => web (v i k)) (.of_forall fun i => (continuous_web d).comp (hv i))

end

/-! ## Edge decomposition -/

section

lemma edge_blocks {R : Type*} [CommSemiring R] (j : Fin d) (u : R) :
    Matrix.reindex (edges j).symm (edges j).symm (web (Pi.single j u)) =
      Matrix.blockDiagonal' (fun _ => Signs.rise u) := by
  refine Matrix.ext fun ⟨e, i⟩ ⟨e', i'⟩ => ?_
  change web _ (tip j e i) (tip j e' i') = _
  by_cases h : e = e'
  · subst e'
    rw [Matrix.blockDiagonal'_apply_eq]
    cases i <;> cases i' <;> simp [Signs.rise]
    · exact web_edge_rise j e u
    · exact web_edge_other j e u
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, web_edge_off_diag _ _ h]

variable [StateSpace.Facts] [DigitScale.Facts]

/-- Along an axis, act on base as deck of slopes. -/
lemma edge_act (x : Fin (d + 1) → FullRegister M Unit) (j : Fin d) (u : UltraGerm M.U ℂ) :
    act (base x) (Pi.single j u) =
      reindex (edges j) (deck (fun e => Signs.graph
        (x (rank (tip j e (.inl ()))))
        (x (rank (tip j e (.inr ())))) u)) := by
  rw [← reindex_symm_cancel' (edges j) (act ..), act, base,
    ← push_reindex (edges j).symm, edge_blocks, reindex_lineup, lineup_sigma, push_deck]
  simp_rw [lineup_sum, lineup_unit]
  rfl

variable {x : Fin (d + 1) → FullRegister M Unit} {L : ℝ}

omit [DigitScale.Facts] in
lemma PositiveChain.pos (h : PositiveChain x) {i k : Fin (d + 1)} (hi : i.val = k.val + 1) :
    Signs.Pos (x i) (x k) := by
  let k' : Fin d := ⟨k.val, by omega⟩
  rw [show i = k'.succ from Fin.ext hi]
  exact h.edge k'

lemma PositiveChain.single (h : PositiveChain x) (j : Fin d)
    {u : ι → ℂ → ℂ} (hu : ∀ i, Sail L (u i)) :
    Disc (fun z => act (base x) (Pi.single j (seqGerm M.U (fun i => u i (z i))))) := by
  simp only [edge_act]
  apply Disc.reindex
  let X (e : Edge j) (z : ι → ClosedUnitDisc) :=
    Signs.graph (x (rank (tip j e (.inl ())))) (x (rank (tip j e (.inr ()))))
      (seqGerm M.U (fun i => u i (z i)))
  apply Disc.deck (x := X)
  intro e
  refine h.pos (rank_adjacent j e) u (fun i => ?_) ⟨L, fun i z hz => ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    exact (hu i).analytic.differentiableOn
  · exact (hu i).bound _ (mem_closedBall_zero_iff.mpr hz)

/-- Full tray interpolation along any parallel to a coordinate axis. -/
lemma PositiveChain.vertical (h : PositiveChain x) (j : Fin d)
    {v : ι → Fin d → ℂ} (hv : ∀ i j, ‖v i j‖ ≤ L)
    {u : ι → ℂ → ℂ} (hu : ∀ i, Sail L (u i)) :
    Disc (fun z => act (base x)
      (param M fun i => Function.update (v i) j (u i (z i)))) := by
  let b := param M fun i => Function.update (v i) j 0
  have hb : SmallParam M b := small_update M j hv fun i =>
    norm_zero.trans_le ((norm_nonneg _).trans (hv i j))
  refine ((h.single j hu).push_gl hb.gl).congr fun z => ?_
  let w : ι → ℂ := fun i => u i (z i)
  have hw (i) : ‖w i‖ ≤ L := (hu i).bound _ (z i).property
  have hs := small_single j (M.K.log.sub_of_bounded L (.of_forall hw))
  have e := update_diff M j v w 0
  rw [sub_zero, sub_eq_iff_eq_add'] at e
  rw [e]
  exact (act_add _ hb hs).symm

end

/-! ## Tubularity on the weighted cut -/

section
/- A growing polydisk for producing joint representatives -/

private lemma shrink (M : DigitScale ι) :
    ∃ g : ι → ℂ → ClosedUnitDisc, (∀ i, Continuous (g i)) ∧
      ∀ i z, ‖z‖ ≤ M.k i → (M.k i : ℂ) * g i z = z := by
  let r i (z : ℂ) := max (M.k i) ‖z‖
  have hr i z : 0 < r i z := lt_of_lt_of_le (M.k_pos i) (le_max_left _ _)
  refine ⟨fun i z => ⟨z / r i z, ?_⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr i z)]
    exact (div_le_one (hr i z)).mpr (le_max_right _ _)
  · intro i
    exact Continuous.subtype_mk
      (continuous_id'.div
        (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
        (fun z => Complex.ofReal_ne_zero.mpr (hr i z).ne')) _
  · intro i z hz
    dsimp only [r]
    rw [max_eq_left hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (M.k_pos i).ne')]

variable [StateSpace.Facts] [DigitScale.Facts] [WeightCut.Contract]
variable {x : Fin (d + 1) → FullRegister M Unit}

/-- All ingredients of the Tube principle. Shift by the dyadic
wind argument; vertical disks by cutting (discContraction) after edge decomposition;
representatives for bounded parameters jointly by getting first on
growing disks from cloudedness/PP. -/
lemma PositiveChain.tubular (h : PositiveChain x) {R : ℕ} (hR : d ≤ R)
    (he : Exact M R (x (Fin.last d))) :
    Tubular (pitch M) (hedge R (base x)) where
  grows := pitch_grows M
  shift := hedge_shift hR h.tight_base.band h.base_le h.quiet
  vertical j _ _ hv _ hu :=
    (discContraction_strip _ _).disc (he _ _ (wt_le hR)) (h.vertical j hv hu)
      fun z => h.in_range (small_update M j hv (fun i => (hu i).bound _ (z i).property))
  present := by
    obtain ⟨g, cg, eg⟩ := shrink M
    let w i (p : Fin d → ClosedUnitDisc) j := (M.k i : ℂ) * p j
    have cw i : Continuous (w i) :=
      continuous_pi fun j => continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))
    obtain ⟨f, cf, hf, sf⟩ := (h.hasContinuousRep cw).strip (offset M R wt) (outer M R)
    refine ⟨fun i v => f i (fun j => g i (v j)), ?_, fun i _ => hf i _, ?_⟩
    · exact fun i => (cf i).comp (continuous_pi fun j => (cg i).comp (continuous_apply j))
    · intro v L hv
      have e : param M (fun i => w i (fun j => g i (v i j))) = param M v := by
        funext j
        exact Germ.coe_eq.mpr ((M.K.grows.eventually (eventually_ge_atTop L)).mono
          fun i hi => eg i _ ((hv i j).trans hi))
      unfold hedge
      rw [← e]
      exact sf (fun i j => g i (v i j))

/-- Joint interpolation on uniformly bounded analytic disks. -/
theorem PositiveChain.diagonal (h : PositiveChain x) (s : Sturdy M.toScaledFamily M.k)
    {L : ℝ} (u : ι → ℂ → Fin d → ℂ) (hu : ∀ i j, Sail L (fun z => u i z j)) :
    Disc (fun z => act (base x) (param M fun i => u i (z i))) := by
  obtain ⟨R, hR, he⟩ := ((eventually_ge_atTop d).and
    (exact_eventually (h.tight _).band (h.le_marker _) h.resolved)).exists
  have small (z : ι → ClosedUnitDisc) : SmallParam M (param M fun i => u i (z i)) :=
    small_param M (L := L) (.of_forall fun i j => (hu i j).bound _ (z i).property)
  have cu i : Continuous (fun z : ClosedUnitDisc => u i z) :=
    continuous_pi fun j => continuousOn_iff_continuous_domRestrict.mp
      (hu i j).analytic.continuousOn
  apply ((discContraction_strip _ _).disc_iff (he _ _ (wt_le hR)) (h.hasContinuousRep cu)
    (fun z => h.in_range (small z))).mp
  exact (h.tubular hR he).disc (stage_outer s R _) u hu

end

/-! ## Quotient -/

section
open Interpolation (vine vine_add vine_zero)

section

/-- Veronese quotient map as matrix over motes. -/
def stemMap (M : DigitScale ι) (d : ℕ) :=
  (stem d ℂ).map (constGerm M.U)

/-- Veronese action on the string. -/
abbrev stringMat (M : DigitScale ι) (d : ℕ) (u : ι → ℂ) :=
  matrixGerm M.U fun i => vine (d + 1) (u i)

/-- Same parameter on all axes. -/
abbrev same (M : DigitScale ι) (d : ℕ) (u : ι → ℂ) :=
  param M (fun i (_ : Fin d) => u i)

end

lemma small_stem (M : DigitScale ι) (d : ℕ) : M.Small (stemMap M d) :=
  LogScale.All.constGerm _

lemma stem_section (M : DigitScale ι) (d : ℕ) :
    ∃ q : Matrix (Tips d) (Fin (d + 1)) (UltraGerm M.U ℂ),
      stemMap M d * q = 1 ∧ M.Small q ∧ ∀ s i, rank s ≠ i → q s i = 0 := by
  obtain ⟨p, hp, hp'⟩ := stem_split d ℂ
  refine ⟨p.map (constGerm M.U), ?_, LogScale.All.constGerm _, fun s i h => by simp [hp' s i h]⟩
  rw [stemMap, ← Matrix.map_mul, hp]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma intertwine (M : DigitScale ι) (d : ℕ) (u : ι → ℂ) :
    stemMap M d * web (same M d u) = stringMat M d u * stemMap M d := by
  rw [same, web_param, stemMap, ← matrixGerm_const, stringMat,
    ← matrixGerm_mul, ← matrixGerm_mul]
  exact matrixGerm_congr (.of_forall fun i => stem_web _ _ (Interpolation.vine_apply (u i)))

lemma small_string {u : ι → ℂ} (hu : SmallParam M (same M d u)) :
    M.Small (stringMat M d u) := by
  obtain ⟨q, he, hq, -⟩ := stem_section M d
  rw [← Matrix.mul_one (stringMat M d u), ← he, ← Matrix.mul_assoc, ← intertwine]
  exact ((small_stem M d).mul hu.mat).mul hq

lemma gl_string {u : ι → ℂ} (hu : SmallParam M (same M d u)) :
    M.SmallGL (stringMat M d u) (stringMat M d (-u)) := by
  refine ⟨⟨?_, ?_⟩, small_string hu, small_string hu.neg⟩ <;>
    simp only [stringMat, ← matrixGerm_mul, ← vine_add, Pi.neg_apply, add_neg_cancel,
      neg_add_cancel, vine_zero, matrixGerm_one]

variable [StateSpace.Facts] [DigitScale.Facts]
variable {x : Fin (d + 1) → FullRegister M Unit}

/-- String lineup is a graded quotient of the cube lineup.
Indeed, scalar entries give arrows both ways (via section). -/
lemma PositiveChain.stem_push (h : PositiveChain x) :
    push (stemMap M d) (base x) = lineup x := by
  obtain ⟨q, he, hq, hq'⟩ := stem_section M d
  have a : Arrow (stemMap M d) (base x) (lineup x) := by
    refine arrow_lineup_lineup.mpr fun i s => ?_
    by_cases hi : rank s = i
    · subst i
      exact h.max _ _ (small_stem M d _ _)
    · rw [stemMap, Matrix.map_apply, stem_apply, ite_eq_right hi, map_zero, zero_smul]
      exact .zero _ _
  have b : Arrow q (lineup x) (base x) := by
    refine arrow_lineup_lineup.mpr fun s i => ?_
    by_cases hi : rank s = i
    · subst i
      exact h.max _ _ (hq _ _)
    · rw [hq' s i hi, zero_smul]
      exact .zero _ _
  refine le_antisymm (a.push_le h.tight_string.band.lower) ?_
  rw [← arrow_one, ← he]
  exact (arrow_push ..).mul b (small_stem M d) hq

lemma PositiveChain.orbit (h : PositiveChain x) {u : ι → ℂ} (hu : SmallParam M (same M d u)) :
    push (stemMap M d) (act (base x) (same M d u)) =
      push (stringMat M d u) (lineup x) := by
  rw [act, ← push_mul (small_stem M d) hu.mat, intertwine,
    push_mul (small_string hu) (small_stem M d), h.stem_push]

variable [WeightCut.Contract]

/-- Interpolation of Veronese action on uniformly bounded disks.
By constant length (small GL) of this graded quotient after moving
the other wires. -/
theorem PositiveChain.veronese (h : PositiveChain x) (s : Sturdy M.toScaledFamily M.k)
    {L : ℝ} {u : ι → ℂ → ℂ} (hu : ∀ i, Sail L (u i)) :
    Disc (fun z => push (stringMat M d fun i => u i (z i)) (lineup x)) := by
  have small (z : ι → ClosedUnitDisc) : SmallParam M (same M d fun i => u i (z i)) :=
    small_param M (L := L) (.of_forall fun i _ => (hu i).bound _ (z i).property)
  have hd : Disc (fun z => act (base x) (same M d fun i => u i (z i))) :=
    h.diagonal s (fun i z _ => u i z) fun i _ => hu i
  refine (hd.push (stemMap M d) (a := (lineup x).length) ?_).congr fun z => h.orbit (small z)
  intro z
  rw [h.orbit (small z)]
  exact length_push (gl_string (small z)) h.tight_string.band.lower

theorem PositiveChain.stringDisk (h : PositiveChain x) (s : Sturdy M.toScaledFamily M.k) :
    Interpolation.VeroneseDisk x := by
  intro r hr ht
  let u (i : ι) (z : ℂ) := (min (r i) 1 : ℝ) * z
  have hu i : Sail 1 (u i) := by
    refine ⟨analyticOnNhd_const.mul analyticOnNhd_id, fun z hz => ?_⟩
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (le_min (hr i).le zero_le_one)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_right ..)).trans
      (mem_closedBall_zero_iff.mp hz)
  refine (h.veronese s hu).congr fun z => ?_
  congr 1
  refine matrixGerm_congr ?_
  filter_upwards [(tendsto_order.mp ht).2 _ zero_lt_one] with i hi
  simp only [u, min_eq_left hi.le]

end

theorem VeroneseInterpolation.of_estimates [DigitScale.Facts] [WeightCut.Contract] : VeroneseInterpolation := by
  intro _ _ _ _ x s ha hp ht hm he hr
  exact PositiveChain.stringDisk ⟨ha, hp, ht, hm, he, hr⟩ s

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Gap
section

/-!
# Weight strips retain gap

Lengths at the marker step determined by bit counts.
On a resolved interval, low-bit cuts retain length differences once wide enough.
Then weight strips too, since only differ by dropping cold low bits.

Also: digit-square results dressed for weight cuts, and commuting
push-square on exact intervals.

Assembly proof of `WeightCut.Contract`.
-/

noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.WeightCut

open Growth Growth.LimitState Register FullRegister Filter
open scoped Alphabet

section

variable {ι α : Type} {R : ℕ} {M : DigitScale ι}
variable [StateSpace.Facts] [DigitScale.Facts]

lemma marker_uniform (M : DigitScale ι) (α : Type) [Finite α] {w : ℕ} (hw : w ≤ R) :
    wcut M R (fun _ => w) (marker M α) =
      step M.toScaledFamily (outer M R) α (mid M (R-w)) := by
  let a : ι → ℕ := fun i => start R w (M.k i) (M.N i)
  change strip (fun _ => a) _ (step _ _ _ _) = _
  rw [strip_const_step M M.width _ _ a _ ((outer_le ..).mono fun _ h => end_le hw h)]
  apply step_congr
  filter_upwards [outer_le M R] with i hi
  simp only [outer, band] at hi
  simp only [Pi.sub_apply, a, start, mid]
  have e := radius_add (R-w) w (M.k i)
  rw [Nat.sub_add_cancel hw] at e
  omega

lemma marker_weight_zero (M : DigitScale ι) (R : ℕ) (α : Type) [Finite α] :
    wcut M R 0 (marker M α) = step M.toScaledFamily _ α (mid M R) :=
  marker_uniform M α (Nat.zero_le R)

lemma length_marker_uniform (M : DigitScale ι) (α : Type) [Finite α] {w : ℕ} (hw : w ≤ R) :
    (wcut M R (fun _ => w) (marker M α)).length =
      Nat.card α * (2 * ((R+w : ℕ) : RealGerm M.U)) := by
  rw [marker_uniform M α hw, length_step, ← mass_mid]
  have e (i : ι) : outer M R i - mid M (R-w) i = mid M (R+w) i := by
    have h := radius_add (R-w) w (M.k i)
    rw [Nat.sub_add_cancel hw] at h
    rw [outer, band, mid, mid, radius_add]
    omega
  simp_rw [e]

section

variable [Finite α]

lemma strip_intervalContraction (M : DigitScale ι) (n : ι → ℕ) (s : α → ι → ℕ) (b : ι → ℕ) :
    IntervalContraction (strip s b : Register M.toScaledFamily n α → _) :=
  intervalContraction_forward (M.quasi_slice ..) 1

private lemma from_bits {x y : FullRegister M α}
    (hx : Band 0 1 x) (hy : Band 0 1 y) (h : x ≤ y)
    (d : ι → ℕ) (hd : d ≤ M.width)
    (he : (lowBits d y).D (lowBits d x) = y.D x)
    (b : ι → ℕ) (hb : ∀ᶠ i in M.U, d i ≤ b i) :
    (strip 0 b y).length - (strip 0 b x).length = y.length - x.length := by
  refine (((strip_intervalContraction M b 0 d).length_eq_comp_iff (strip_intervalContraction M _ 0 b) h).mp ?_).1
  have hf : ∀ᶠ i in M.U, ∀ _ : α, 0 + d i ≤ b i := hb.mono (fun _ h' _ => by simpa using h')
  rw [strip_strip 0 b y 0 d hf, strip_strip 0 b x 0 d hf, add_zero]
  rw [← D_of_le h, ← D_of_le (strip_mono 0 d h), ← he]
  rw [← strip_zero hd hx.upper, ← strip_zero hd hy.upper]
  rfl

lemma uniform_exact {lo : FullRegister M α}
    (hl : Band 0 1 lo) (hle : lo ≤ marker M α) (hr : Signs.Resolved lo (marker M α)) :
    ∀ᶠ R in atTop, ∀ w ≤ R,
      (wcut M R (fun _ => w) (marker M α)).length - (wcut M R (fun _ => w) lo).length =
        (marker M α).length - lo.length := by
  obtain ⟨c, hc⟩ := hr
  filter_upwards [radius_lower c] with R hR w hw
  let s := offset M R (fun _ : α => w)
  let b := M.N + mid M (R+w)
  have hb : ∀ᶠ i in M.U, Signs.cut M c i ≤ b i :=
    (M.K.grows.eventually hR).mono fun _ hi => (min_le_right ..).trans
      (Nat.add_le_add_left (hi.trans (radius_mono (Nat.le_add_right ..) _)) _)
  have hf : ∀ᶠ i in M.U, ∀ a, s a i + outer M R i ≤ b i :=
    (outer_le M R).mono fun _ hi _ => (start_end hi).le
  have hwide : ∀ᶠ i in M.U, 0 + b i ≤ M.width i := by
    filter_upwards [outer_le M R] with i hi
    rw [zero_add]
    exact (start_end hi).ge.trans (end_le hw hi)
  have nest (x : FullRegister M α) :
      strip s (outer M R) (strip 0 b x) = wcut M R (fun _ => w) x := by
    rw [strip_strip 0 b x s _ hf, zero_add]
  rw [← from_bits hl (band_marker ..) hle _ (fun i => min_le_left ..) hc b hb, ← nest, ← nest]
  refine (strip_intervalContraction M b s _).length_sub ?_
    ⟨(band_strip _ _ (band_marker ..)).lower, le_rfl⟩
    ⟨(band_strip _ _ hl).lower, strip_mono _ _ hle⟩
  rw [nest, strip_anchor zero_le_one hf, length_anchor, length_anchor, map_zero, zero_mul,
    zero_mul, length_marker_uniform M α hw, ← mass_mid]
  have hstep : strip 0 b (marker M α) = step _ _ α (M.N-0) :=
    strip_const_step M _ α _ 0 b hwide
  rw [hstep, tsub_zero, length_step]
  simp [b]

end

lemma wcut_lineup [Finite α] (R : ℕ) (w : α → ℕ) (x : α → FullRegister M Unit) :
    wcut M R w (lineup x) =
      lineup (fun i => wcut M R (fun _ => w i) (x i)) :=
  strip_lineup ..

lemma length_cut_marker (M : DigitScale ι) (R : ℕ)
    {α : Type} [Fintype α] {w : α → ℕ} (hw : ∀ i, w i ≤ R) :
    (wcut M R w (marker M α)).length = 2 * ∑ i, (R + (w i : RealGerm M.U)) := by
  rw [← lineup_marker, wcut_lineup, length_lineup, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [length_marker_uniform M _ (hw i), Nat.card_unique, Nat.cast_one, one_mul, Nat.cast_add]

lemma resolved_exact {lo : FullRegister M Unit}
    (hl : Band 0 1 lo) (hle : lo ≤ marker M Unit)
    (hr : Signs.Resolved lo (marker M Unit)) :
    ∀ᶠ R in atTop, Exact M R lo := by
  filter_upwards [uniform_exact hl hle hr] with R h α _ w hw
  let := Fintype.ofFinite α
  rw [← lineup_marker (J := α), wcut_lineup, wcut_lineup]
  simp only [length_lineup, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => h _ (hw i)

/-! ## Squares -/

open MovingFlags Specialization

variable [Fintype α] [DecidableEq α] {w : α → ℕ}
variable {β : Type} [Fintype β] [DecidableEq β] {v : β → ℕ}

omit [StateSpace.Facts] [DigitScale.Facts] in
lemma turn_entry_eq (R : ℕ) (w : α → ℕ) (v : β → ℕ) (g : Matrix β α (UltraGerm M.U ℂ)) (j i) :
    M.dy (offset M R v j) * (dial M.K).turn w v g j i =
      M.dy (offset M R w i) * g j i := by
  rw [turn_entry R _ M.N]
  change _ * (_ * (M.dy (offset M R w i) / M.dy (offset M R v j))) = _
  rw [mul_left_comm, mul_div_cancel₀ _ (M.dy_ne_zero _), mul_comm]

variable {m : Matrix β α (UltraGerm M.U ℤ)}

/-- Arrow descent for weight cuts. -/
lemma descends (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    {x : FullRegister M α} {y : FullRegister M β} (hy : Band 0 1 y) (hy' : y ≤ marker M β)
    (h : Arrow ((dial M.K).turn w v (m.map (glow M.U))) x y) :
    Arrow (m.map (glow M.U)) (wcut M R w x) (wcut M R v y) :=
  h.slice (fits M R hw) (turn_entry_eq R w v _) (offset_le M R hv) hy.lower hy'

lemma pull_sq (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    (hm : M.Small m) (y : FullRegister M β) :
    pull (m.map (glow M.U)) (wcut M R v y) =
      wcut M R w (pull ((dial M.K).turn w v (m.map (glow M.U))) y) :=
  pull_slice (fits M R hw) (fits M R hv) (turn_entry_eq R w v _) hm y

lemma push_sq_le (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    (hm : M.Small m) {x : FullRegister M α} (hx : Band 0 1 x) :
    push (m.map (glow M.U)) (wcut M R w x) ≤
      wcut M R v (push ((dial M.K).turn w v (m.map (glow M.U))) x) :=
  push_strip_le (pull_sq hw hv hm) hx

omit [StateSpace.Facts] [DigitScale.Facts] in
lemma smallGL_integer (α : Type) [Fintype α] [DecidableEq α]
    {c : UltraGerm M.U ℤ} (hc : M.K.log.Sub c) (hc' : c ≠ 0) :
    M.SmallGL (glow M.U c • (1 : Matrix α α (UltraGerm M.U ℂ))) ((glow M.U c)⁻¹ • 1) := by
  have h : glow M.U c ≠ 0 := by simpa using (glow_injective M.U).ne hc'
  refine ⟨⟨?_, ?_⟩, hc.glow.smul_one, LogScale.Good.smul_one ?_⟩
  · simp [smul_smul, h]
  · simp [smul_smul, h]
  clear hc hc' h
  induction c using Germ.inductionOn with
  | _ c =>
    refine M.K.log.sub_of_bounded (x := fun i => (c i : ℂ)⁻¹) 1 (.of_forall fun i => ?_)
    by_cases hi : c i = 0
    · simp [hi]
    rw [norm_inv, Complex.norm_intCast]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs hi

private lemma base_push_sq (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    (hm : M.Small m)
    {n : Matrix α β (UltraGerm M.U ℤ)} (hn : M.Small n)
    {x : FullRegister M α} {y : FullRegister M β}
    (hx : Band 0 1 x) (hy : Band 0 1 y)
    (a : Arrow ((dial M.K).turn w v (m.map (glow M.U))) x y)
    (a' : Arrow ((dial M.K).turn v w (n.map (glow M.U))) y x)
    (len :
      (push ((m*n).map (glow M.U)) (wcut M R v y)).length = (wcut M R v y).length) :
    push (m.map (glow M.U)) (wcut M R w x) =
      wcut M R v (push ((dial M.K).turn w v (m.map (glow M.U))) x) := by
  have h : push (n.map (glow M.U)) (wcut M R v y) ≤ wcut M R w x :=
    (push_sq_le hv hw hn hy).trans (strip_mono _ _ (a'.push_le hx.lower))
  rw [Matrix.map_mul, push_mul hm.glow hn.glow] at len
  refine eq_of_length_le (push_sq_le hw hv hm hx) ?_
  exact (length_mono (strip_mono _ _ (a.push_le hy.lower))).trans
    (len.ge.trans (length_mono (push_mono _ h)))

private lemma turn_arrow
    (hm : M.Small m) (hwt : PreservesWeights w v m) {lo : FullRegister M Unit} (hl : Maxwell M lo) :
    Arrow ((dial M.K).turn w v (m.map (glow M.U)))
      (lineup (fun _ => lo)) (lineup (fun _ => lo)) := by
  have hg : M.Small ((dial M.K).turn w v (m.map (glow M.U))) :=
    (dial M.K).turn_sub _ _ hm.glow (fun {_ _} hij => by rw [Matrix.map_apply, hwt hij, map_zero])
  exact arrow_lineup_lineup.mpr fun i j => hl _ (hg i j)

lemma push_sq (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
    (hm : M.Small m) (hwt : PreservesWeights w v m)
    (hsec : ∃ c : UltraGerm M.U ℤ, M.K.log.Sub c ∧ c ≠ 0 ∧
      ∃ n : Matrix α β (UltraGerm M.U ℤ), m * n = c • 1 ∧ M.Small n ∧ PreservesWeights v w n)
    {lo : FullRegister M Unit} (hl : Band 0 1 lo) (hmx : Maxwell M lo)
    (he : Exact M R lo)
    {x : FullRegister M α} (hx : x ∈ Set.Icc (lineup (fun _ => lo)) (marker M α)) :
    push (m.map (glow M.U)) (wcut M R w x) =
      wcut M R v (push ((dial M.K).turn w v (m.map (glow M.U))) x) := by
  obtain ⟨c,hc,hc',n,sec,hn,hwt'⟩ := hsec
  have h₀ (J : Type) [Finite J] : Band 0 1 (lineup (fun _ : J => lo)) :=
    band_lineup.mpr ⟨zero_le_one, fun _ => hl⟩
  refine push_strip_range (pull_sq hw hv hm) (h₀ _).lower (band_marker ..).upper
    (he _ _ hw) ?_ hx
  refine base_push_sq hw hv hm hn (h₀ α) (h₀ β)
    (turn_arrow hm hwt hmx) (turn_arrow hn hwt' hmx) ?_
  rw [sec, Matrix.map_smulₛₗ _ (glow M.U) _ (fun _ => map_mul ..),
    ← RingHom.mapMatrix_apply, map_one]
  exact length_push (smallGL_integer β hc hc') (band_strip _ _ (h₀ β)).lower

end

theorem Contract.of_estimates [DigitScale.Facts] : Contract where
  wcut_marker := marker_weight_zero
  length_wcut_marker := length_cut_marker
  exact_eventually := resolved_exact
  arrow_wcut hw hv _ _ _ hy _ hy' _ _ h := descends hw hv hy hy' h
  pull_wcut hw hv _ hm _ _ := pull_sq hw hv hm _
  push_wcut hw hv _ hm := push_sq hw hv hm

end OAI.NumberTheory.Transcendence.Schanuel.WeightCut

end
end
