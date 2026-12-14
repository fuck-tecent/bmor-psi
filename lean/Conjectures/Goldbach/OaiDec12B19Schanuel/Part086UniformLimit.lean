import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part037Gram
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Uniformity
section

/-!
# A hub estimate for small generators
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

/-- Uniform estimate for the approach to the volume.

The finite-hub expression is at most the volume plus a small error,
uniformly for generators with the same port layout, bounded log singular values,
and a smallness certificate. The error is on the scale of the smallness
error, port layout radius, and temperature, times the size allowance.

Cf. MH §B4: the complementary bound, here applied in particular
asymmetrically between two different hub distances. -/
def Uniform : Prop :=
  ∀ (m : PortLayout) (X : Type) [Fintype X] [DecidableEq X] (t K : ℝ), 0 < t →
    ∀ᶠ h : ℝ in atTop,
      ∀ (b : VolumeData), b.t = t →
        ∀ (g : Gen X), g.portLayout = m →
          ∀ s : Spectrum.LogSVD g.mat, (∀ i, |s.pitch i| ≤ K) →
            ∀ a d : ℝ, g.Small a d →
              (Fintype.card X : ℝ) * g.fee b h ≤ g.total b + 100 * d * (a + m.rad + b.t)

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Translations
section

/-!
# Opposite translations of tensor sectors

We compare cold and thermal prices by partitioning tensor powers into
sectors of constant total column score.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

open OAI.NumberTheory.Transcendence.PeriodRelations

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical

open ModeTests ThermalPrice Places Presentation

/-!
We compare thermal and exact prices on a generator row test, at finite horizontal
hub coordinate h (before subtracting length slopes). Denote

* H(h): cold price of coefficient tensor in layout h, with score t × column score;
* P(h): thermal price at one archimedean sample of the evaluated generator there.

Target estimate

    E P(h) ≥ 2 H(h+2g) − H(h) + rate * log d − t*p.

Here d is a room bound for both port and hub, and p the arithmetic height budget.
We follow K5, using variable-size rectangular sectors. Pass to large tensor powers
and restrict to one sector (of port indices) at a time: this freezes the total
column score, reducing to ordinary cold prices and enabling the bridge. Compress
to the sector's own layout; if the compressed tensor does not vanish then the
sector has at most d^n elements, thanks to the product-mass room certificate.
The bridge can now effectively trade log d nats in opposite directions.
Sum back to estimate H(h+2g) from above. This and bounding H(h) from below
by restricting are handled entirely in the cold score calculus.
-/

private theorem encode (X : Type) [Finite X] [Nonempty X] :
    Nonempty (X ↪ (Fin ⌈bits X⌉₊ → Bool)) := by
  let := Fintype.ofFinite X
  rw [Function.Embedding.nonempty_iff_card_le]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have := (bits_le_iff X _).mp (Nat.le_ceil (bits X))
  rw [Real.rpow_natCast] at this
  exact_mod_cast this

/-- One additional bit per site suffices to encode the local labels. -/
lemma exists_bit_encoding {S X : Type} [Finite X] [Nonempty X] [Nonempty S]
    (L : Layout S X) {V : Finset S} (hV : L.supp ⊆ V)
    {m : ℕ} (hm : bits X + V.card ≤ m) :
    ∃ (a : Fin m → S) (A : Fin m → X → Bool),
      (∀ i, L.At (a i) (A i)) ∧
      (∀ s x y, (∀ i, a i = s → A i x = A i y) → L.rel s x y) := by
  let I := (s : V) × Fin ⌈bits (L.Leg s)⌉₊
  have hi : (Fintype.card I : ℝ) ≤ m := by
    refine le_trans ?_ hm
    rw [bits_congr (L.legEquivOn V hV), bits_pi]
    simpa [I, Finset.sum_add_distrib] using (Finset.sum_le_sum
      (s := Finset.univ) (fun (s : V) _ =>
        (Nat.ceil_lt_add_one (bits_nonneg (L.Leg s))).le))
  obtain ⟨e⟩ : Nonempty (I ↪ Fin m) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
    exact_mod_cast hi
  let f (s : S) := (encode (L.Leg s)).some
  refine ⟨Function.extend e (fun i => (i.1 : S)) (fun _ => Classical.arbitrary _),
    Function.extend e (fun i x => f i.1 (L.coord i.1 x) i.2) (fun _ _ => false), ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [e.injective.extend_apply, e.injective.extend_apply]
      exact (L.at_coord i.1).then_apply (fun y => f i.1 y i.2)
    rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
    exact fun _ _ _ => rfl
  · intro s x y h
    by_cases hs : s ∈ V
    · rw [← L.coord_eq_iff]
      refine (f s).injective (funext fun k => ?_)
      have := h (e ⟨⟨s,hs⟩,k⟩)
      rw [e.injective.extend_apply, e.injective.extend_apply] at this
      exact this rfl
    exact L.rel_of_notMem (fun h' => hs (hV h')) _ _

lemma opposite_translation {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (K : Layout Plane Y)
    {V W : Finset Plane} (hV : L.supp ⊆ V) (hW : K.supp ⊆ W)
    (t : ℝ) {d : Plane} (hd : d ≠ 0) {m : ℕ}
    (hx : bits X + V.card ≤ m)
    (hy : bits Y + W.card ≤ m) :
    ThermalPrice.Move t (L.prod K) ((L.map (· + d)).prod (K.map (· - d)))
      (m * ThermalPrice.reward t ‖d‖) := by
  obtain ⟨a,A,hA,lA⟩ := exists_bit_encoding L hV hx
  obtain ⟨b,B,hB,lB⟩ := exists_bit_encoding K hW hy
  refine ⟨Fin m, inferInstance, fun _ => d, a, b, fun i x => A i x.1, fun i x => B i x.2,
    fun i => ⟨hd, (hA i).pull (L.local_fst K), (hB i).pull (L.local_snd K)⟩, ?_, by simp⟩
  intro s x y _ ha hb
  constructor
  · intro t et
    exact lA t _ _ (fun i ei => ha i (by rw [ei]; exact et))
  · intro t et
    exact lB t _ _ (fun i ei => hb i (by rw [ei]; exact et))

/-- Per nat asymptotic bridge reward (slight underestimate). -/
def rate (t g : ℝ) : ℝ := t / 2 - 4*g - t^2/g

lemma rate_le (t : ℝ) {g : ℝ} (hg : 0 < g) :
    rate t g * Real.log 2 ≤ ThermalPrice.reward t g := by
  unfold rate ThermalPrice.reward
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  field_simp
  linear_combination (t^2) * h2

/-- The bridge move needed in sector selection. A single-location hub
isn't essential here. -/
lemma opposite_translation_of_card_le {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (K : Layout Plane Y)
    {V W : Finset Plane} (hV : L.supp ⊆ V) (hW : K.supp ⊆ W)
    (t : ℝ) {d : Plane} {g : ℝ} (hg : 0 < g) (hd : ‖d‖ = g)
    {D : ℝ} (hD : 1 ≤ D) (n : ℕ)
    (hx : Nat.card X ≤ D ^ n) (hy : Nat.card Y ≤ D ^ n)
    {c : ℝ} (hx' : (V.card : ℝ) ≤ c) (hy' : (W.card : ℝ) ≤ c) :
    ThermalPrice.Move t (L.prod K) ((L.map (· + d)).prod (K.map (· - d)))
      (n * (Real.log D * rate t g) - (c+1) * |ThermalPrice.reward t g|) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let w := (n : ℝ) * Real.log D / Real.log 2
  have hw : 0 ≤ w := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hD)) hl.le
  let m := ⌈w + c⌉₊
  have wm : w + c ≤ m := Nat.le_ceil _
  have hc := (Nat.cast_nonneg _).trans hx'
  have den (Z : Type) [Finite Z] [Nonempty Z] (h : Nat.card Z ≤ D ^ n) :
      bits Z ≤ w := by
    apply div_le_div_of_nonneg_right _ hl.le
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) h
  obtain ⟨I,i,d',a,b,A,B,h,j,k⟩ := opposite_translation L K hV hW t
    (norm_pos_iff.mp (hd.symm ▸ hg))
    ((add_le_add (den X hx) hx').trans wm) ((add_le_add (den Y hy) hy').trans wm)
  refine ⟨I,i,d',a,b,A,B,h,j, le_trans ?_ k⟩
  rw [hd]
  have h0 : 0 ≤ m - w := by linarith only [wm, hc]
  have h1 : m - w ≤ c + 1 := by
    linarith only [show (m:ℝ) < w + c + 1 from Nat.ceil_lt_add_one (add_nonneg hw hc)]
  have e : n * Real.log D = w * Real.log 2 := (div_mul_cancel₀ _ hl.ne').symm
  rw [← mul_assoc (n : ℝ), e]
  linear_combination w * rate_le t hg + (m-w) * neg_abs_le (ThermalPrice.reward t g) +
    |ThermalPrice.reward t g| * h1

/-! ### Packing -/

variable {μ : Places.Law} {v : Profile} {t : ℝ} {X : Type}
variable (r : RowTest X) {n : ℕ}

/-- Sectors and packed tensors. -/
abbrev RowSector (n : ℕ) := Sector r.g.portLayout.net n

abbrev SectorEntries (s : RowSector r n) := (Fin n → X) × s.Seat

def sectorEmbedding (s : RowSector r n) (p : SectorEntries r s) (i : Fin n) : X × r.g.portLayout.port :=
  (p.1 i, p.2.val i)

def sectorLayout (s : RowSector r n) (a : Plane) : Layout Plane (SectorEntries r s) :=
  (Layout.atom a _).prod (s.net.map wall)

def sectorTensor (s : RowSector r n) : SectorEntries r s → ℂ :=
  tpow (vec r.g.mat) n ∘ sectorEmbedding r s

def sectorScore (s : RowSector r n) : ℝ := ∑ i, r.score (s.rep i)

/-- Layout at an arbitrary hub. -/
abbrev rowLayout (a : Plane) := r.g.portLayout.scene a X

/-- Score for cold comparison. -/
def scaledScore (t : ℝ) (p : X × r.g.portLayout.port) := t * r.score p.2

lemma scored (hs : Score.IsScore r.g.portLayout.net r.score) (a : Plane) (t : ℝ) :
    Score.IsScore (rowLayout r a) (scaledScore r t) :=
  ((hs.mul t).map wall).pull (Layout.local_snd _ _)

lemma sectorEmbedding_injective (s : RowSector r n) : Function.Injective (sectorEmbedding r s) := by
  intro p q h
  exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
    (Subtype.ext (funext fun i => congrArg Prod.snd (congrFun h i)))

lemma sectorEmbedding_local (s : RowSector r n) (a : Plane) :
    (sectorLayout r s a).Local ((rowLayout r a).pow n) (sectorEmbedding r s) := by
  intro z p q h i
  exact ⟨fun e => congrFun (h.1 e) i, fun y e => h.2 y e i⟩

lemma sectorEmbedding_score (hs : Score.IsScore r.g.portLayout.net r.score)
    (s : RowSector r n) (p : SectorEntries r s) (t : ℝ) :
    Score.total (scaledScore r t) n (sectorEmbedding r s p) = t * sectorScore r s := by
  have h := sector_tpow_eq hs (p.2.property.trans s.sector_rep.symm)
  rw [tpow_apply, tpow_apply] at h
  have h' := congrArg Multiplicative.toAdd h
  simp at h'
  simp [Score.total, scaledScore, sectorEmbedding, ← Finset.mul_sum, h', sectorScore]

lemma sectorEmbedding_eval (hs : Score.IsScore r.g.portLayout.net r.score)
    (s : RowSector r n) (σ : Places.Arch) :
    tpow (vec (r.eval σ).mat) n ∘ sectorEmbedding r s =
      (Real.exp (sectorScore r s) : ℂ) • (σ ∘ sectorTensor r s) := by
  funext p
  have h := sectorEmbedding_score r hs s p 1
  simp only [Score.total, scaledScore, one_mul] at h
  simp [sectorTensor, vec, r.eval_mat, ← h, Real.exp_sum, Finset.prod_mul_distrib, mul_comm]

lemma room (s : RowSector r n) (hne : sectorTensor r s ≠ 0) {d : ℝ} (hd : 0 ≤ d) (hr : r.HasRoom d) :
    Nat.card s.Seat ≤ d ^ n := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hne
  apply Room.card_seat hr hd p.2
  intro i
  simp only [sectorTensor, Function.comp_apply, tpow_apply, Pi.zero_apply] at hp
  exact ⟨p.1 i, Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)⟩

def slice (s : RowSector r n) (w : Fin n → X × r.g.portLayout.port) : ℂ :=
  if sector r.g.portLayout.net (fun i => (w i).2) = s then tpow (vec r.g.mat) n w else 0

lemma cover (n : ℕ) : ∑ s : RowSector r n, slice r s = tpow (vec r.g.mat) n := by
  funext w; simp [slice]

variable [Fintype X]

lemma extend (s : RowSector r n) (w : Fin n → X × r.g.portLayout.port) :
    slice r s w = ∑ p, sectorTensor r s p * (if sectorEmbedding r s p = w then 1 else 0) := by
  unfold slice
  split_ifs with hw
  · let p : SectorEntries r s := (fun i => (w i).1, ⟨fun i => (w i).2, hw⟩)
    have hp : sectorEmbedding r s p = w := rfl
    rw [← hp]
    simp [(sectorEmbedding_injective r s).eq_iff, sectorTensor]
  · symm
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact hw p.2.property

variable [Nonempty X]

/-! ### Cold decomposition -/

def coldPrice (v : Profile) (t : ℝ) (a : Plane) : ℝ :=
  Score.fee v (rowLayout r a) (vec r.g.mat) (scaledScore r t)

lemma sectorPrice_le (hs : Score.IsScore r.g.portLayout.net r.score)
    (v : Profile) (t : ℝ) (a : Plane) (s : RowSector r n) (hne : sectorTensor r s ≠ 0) :
    ice v (sectorLayout r s a) (sectorTensor r s) + t * sectorScore r s ≤ n * coldPrice r v t a := by
  rw [coldPrice, ← Score.fee_pow, ice, ← Score.fee_const _ _ hne]
  apply Score.fee_of_rate_le hne
  exact Score.rate_pull _ ((scored r hs _ _).pow n) (sectorEmbedding_local r s a)
    (fun _ => rfl) (fun p _ => (sectorEmbedding_score r hs s p t).ge)

/-- An affine bound on packed prices implies an exact bound. -/
lemma of_sectorPrice_le (hs : Score.IsScore r.g.portLayout.net r.score)
    (v : Profile) (t : ℝ) (a : Plane) {b c : ℝ}
    (h : ∀ n (s : RowSector r n), sectorTensor r s ≠ 0 →
      ice v (sectorLayout r s a) (sectorTensor r s) + t * sectorScore r s ≤ n * b + c) :
    coldPrice r v t a ≤ b := by
  let S := (rowLayout r a).finite_supp.toFinset
  have hv := v.overhead_nn S
  have slice_bound (n : ℕ) :
      n * coldPrice r v t a ≤ n * b + c + v.overhead S * Real.log (Fintype.card (RowSector r n)) := by
    rw [coldPrice, ← Score.fee_pow, ← cover]
    apply Score.fee_sum ((scored r hs a t).pow n)
    · simpa [S] using (rowLayout r a).supp_pow n
    · rw [cover]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp r.g.vec_ne
      exact Function.ne_iff.mpr ⟨fun _ => i, by
        simpa [tpow_apply] using pow_ne_zero n hi⟩
    intro s hslice
    have hne : sectorTensor r s ≠ 0 := by
      intro he
      exact hslice (funext fun w => by simp [extend, he])
    refine le_trans ?_ (h n s hne)
    rw [ice, ← Score.fee_const _ _ hne]
    apply Score.fee_of_rate_le hslice
    exact Score.rate_push _ (sectorEmbedding_local r s a) (.const ..) (extend r s)
      (fun p _ => (sectorEmbedding_score r hs s p t).le)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (v.overhead S * Real.log 2 + 1)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn,hc,hbits⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c/δ))).and
      (eventually_bits_types r.g.portLayout.port hδ))).exists
  rw [bits_eq, Real.logb, div_le_iff₀ hl] at hbits
  have small : Real.log (Fintype.card (RowSector r n)) ≤ δ * n * Real.log 2 := by
    refine le_trans ?_ hbits
    apply Real.log_le_log (by positivity)
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast card_sector r.g.portLayout.net n
  rw [div_le_iff₀ hδ] at hc
  have hδε : δ * (v.overhead S * Real.log 2 + 1) = ε :=
    div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  linear_combination slice_bound n + hc + v.overhead S * small + n * hδε

/-! ### Bridge -/

lemma shift (s : RowSector r n) (hne : sectorTensor r s ≠ 0)
    {d g : ℝ} (hd : 1 ≤ d) (hx : Fintype.card X ≤ d) (hr : r.HasRoom d)
    (side : Side) (h t : ℝ) (hg : 0 < g) :
    Move t (sectorLayout r s (side.hub h)) ((sectorLayout r s (side.hub (h+2*g))).map
      (· + -side.hub g))
      (n * (Real.log d * rate t g) -
        ((r.g.portLayout.sites.card : ℝ) + 1) * |ThermalPrice.reward t g|) := by
  have e : side.hub (h + 2*g) + -side.hub g = side.hub h + side.hub g := by
    ext i
    fin_cases i <;> simp
    ring
  have norm : ‖side.hub g‖ = g := by
    simpa [abs_of_pos hg] using side.dist_hub g 0
  let W := r.g.portLayout.sites.image wall
  have hw : (s.net.map wall).supp ⊆ W := by
    rw [Layout.supp_map]
    rintro y ⟨z,⟨a,b,h⟩,rfl⟩
    have hz := r.g.portLayout.net.supp_pow n (a := z) ⟨a.val,b.val,h⟩
    exact Finset.mem_image_of_mem _ ((r.g.portLayout.mem_sites z).mpr (.inr hz))
  let M := Layout.atom (side.hub h) (Fin n → X)
  have hm : M.supp ⊆ (↑({side.hub h} : Finset Plane) : Set Plane) := by
    simpa using Layout.supp_atom (side.hub h) (Fin n → X)
  have small : Nat.card (Fin n → X) ≤ d ^ n := by
    simpa [Nat.card_eq_fintype_card] using pow_le_pow_left₀ (Nat.cast_nonneg _) hx n
  simpa only [M, sectorLayout, Layout.map_prod, Layout.map_atom, e, sub_eq_add_neg] using
    opposite_translation_of_card_le _ _ hm hw t hg norm hd n small
      (room r s hne ((by norm_num : (0:ℝ) ≤ 1).trans hd) hr)
      (c := (r.g.portLayout.sites.card : ℝ))
      (by rw [Finset.card_singleton, Nat.cast_le]; exact r.g.portLayout.sites_nonempty.card_pos)
      (Nat.cast_le.mpr Finset.card_image_le)

lemma ice_translate (hc : Score.Conic v)
    {Y : Type} [Finite Y] [Nonempty Y] (L : Layout Plane Y) (z : Plane) (x : Y → ℂ) :
    ice v (L.map (· + z)) x = ice v L x := by
  have h := hc.log_translate L x id z
  simp only [id_eq, Layout.map_id] at h
  simp only [ice, Score.logρ_eq, h]

/-- Evaluated thermal pre-price. -/
def thermalPrice (a : Plane) (w : Sample v t) : ℝ :=
  w.P.log (rowLayout r a) (vec (r.eval w.σ).mat)

lemma restriction (hs : Score.IsScore r.g.portLayout.net r.score)
    (s : RowSector r n) (hne : sectorTensor r s ≠ 0) (a : Plane) (w : Sample v t) :
    w.P.log (sectorLayout r s a) (w.σ ∘ sectorTensor r s) ≤ n * thermalPrice r a w - t * sectorScore r s := by
  have hz : (Real.exp (sectorScore r s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h := w.P.log_smul (sectorLayout r s a) hz (conjugated_ne w.σ hne)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp] at h
  rw [le_sub_iff_add_le', ← h, thermalPrice, ← Thermal.log_pow]
  apply Real.log_le_log (w.P.pos _ (smul_ne_zero hz (conjugated_ne w.σ hne)))
  rw [← sectorEmbedding_eval r hs s]
  exact w.P.pull_le (sectorEmbedding_local r s a) (sectorEmbedding_injective r s) _

lemma finite_mean_le {p : ℝ} (ha : MatrixHeight.MeanBound μ p r.g.mat)
    (s : RowSector r n) (hne : sectorTensor r s ≠ 0) :
    μ.fin (fun w => (Place.fin w).lmax (sectorTensor r s)) ≤ n * p := by
  obtain ⟨B,hB,h0,hp,hB'⟩ := ha
  calc
    _ ≤ μ.fin (fun w => n * B (.fin w)) := by
      refine μ.fin_mono (.lmax _) (hB.fin.const_mul _) (fun w => Place.lmax_le _ hne ?_)
      intro i
      simp only [sectorTensor, Function.comp_apply, tpow_apply, vec, map_prod]
      rw [Real.exp_nat_mul]
      conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => AbsoluteValue.nonneg ..)
        (fun _ _ => (hB' _).entry _ _)
    _ ≤ _ := by
      rw [mean_const_mul]
      rw [Places.Law.mean_apply] at hp
      exact mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (μ.arch_nonneg hB.arch (fun σ => h0 _))).trans hp)
        (Nat.cast_nonneg _)

/-- The mean of every logarithmically bounded majorant dominates the translated cold prices. -/
lemma lower (hc : Score.Conic v) (b : JointMean μ v t)
    {d p g : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hx : Fintype.card X ≤ d)
    (hs : Score.IsScore r.g.portLayout.net r.score)
    (hr : r.HasRoom d) (ha : MatrixHeight.MeanBound μ p r.g.mat)
    (side : Side) (h : ℝ)
    {f : Sample v t → ℝ} (hf : SampleLogBounded f) (hw : ∀ w, thermalPrice r (side.hub h) w ≤ f w) :
    2 * coldPrice r v t (side.hub (h+2*g)) - coldPrice r v t (side.hub h) +
      Real.log d * rate t g - t * p ≤ b.arch f := by
  rw [sub_le_iff_le_add, ← le_sub_iff_add_le, sub_le_iff_le_add,
    ← le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  refine of_sectorPrice_le r hs _ _ _
    (c := ((r.g.portLayout.sites.card : ℝ)+1) * |reward t g| / 2) ?_
  intro n s hne
  have move := b.bridge (shift r s hne hd hx hr side h t hg) (sectorTensor r s) hne
  rw [ice_translate hc] at move
  have arch := b.mono (SampleLogBounded.price _ _)
    ((hf.const_mul n).sub (SampleLogBounded.const _))
    (fun w => (restriction r hs s hne (side.hub h) w).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)) _))
  rw [mean_sub, mean_const_mul, b.const] at arch
  have := b.tpos
  linear_combination (sectorPrice_le r hs v t (side.hub h) s hne + move + arch + t*finite_mean_le r ha s hne)/2

/-! ### Norm budgets for upper and uniform estimates -/

section

open scoped Matrix.Norms.L2Operator Matrix

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]

lemma log_frobeniusNorm_le (A : Matrix I J ℂ) (hn : vec A ≠ 0) (σ : Places.Arch)
    {B : ℝ} (h : ‖A.map σ‖ ≤ Real.exp B) :
    Real.log (eu (σ ∘ vec A)) ≤ Real.log (Fintype.card I) / 2 + B := by
  have hop := (op_iff ..).mpr h
  rw [Real.log_le_iff_le_exp (eu_pos (conjugated_ne _ hn)), Real.exp_add,
    ← sq_le_sq₀ (eu_nonneg _) (by positivity), eu_sq, Fintype.sum_prod_type,
    mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num), Real.exp_log (by positivity)]
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
    (show ∑ _ : I, Real.exp B ^ 2 = _ from by simp)
  simpa [eu_sq, vec] using hop.transpose.sq (Pi.single i 1)

lemma exists_logNorm_bound [Nonempty J] [DecidableEq J] (A : Matrix I J ℂ) :
    ∃ B, ArchLogBounded B ∧ ∀ σ : Places.Arch, ‖A.map σ‖ ≤ Real.exp (B σ) := by
  refine ⟨_, (ArchLogBounded.const (Real.log (Fintype.card I * Fintype.card J))).add
    (.lmax (vec A)), fun σ => ?_⟩
  rw [Real.exp_add, Real.exp_log (by positivity)]
  exact Matrix.l2_opNorm_le_of_entry _ (fun i j =>
    (Place.arch σ).le_exp_lmax (vec A) (i,j))

/-- Logarithmic bounds for the norms of the evaluated matrix and a right inverse. -/
lemma exists_rightInverse_bound [DecidableEq X] :
    ∃ B : Places.Arch → ℝ, ArchLogBounded B ∧ (∀ σ, 0 ≤ B σ) ∧ ∀ σ,
      ‖(r.eval σ).mat‖ ≤ Real.exp (B σ) ∧
        ∃ N, (r.eval σ).mat * N = (1 : Matrix X X ℂ) ∧ ‖N‖ ≤ Real.exp (B σ) := by
  obtain ⟨T,hT⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp r.g.surj
  let D := Matrix.diagonal (fun j => (Real.exp (r.score j) : ℂ))
  let E := Matrix.diagonal (fun j => (Real.exp (-r.score j) : ℂ))
  have hD : D * E = 1 := by
    simp [D, E, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul,
      ← Real.exp_add, -Complex.ofReal_exp]
  obtain ⟨M,hM,m⟩ := exists_logNorm_bound r.g.mat
  obtain ⟨P,hP,p⟩ := exists_logNorm_bound T
  refine ⟨_, LogBoundedOn.zero.max ((hM.add (ArchLogBounded.const (Real.log ‖D‖))).max
    ((ArchLogBounded.const (Real.log ‖E‖)).add hP)), fun σ => le_max_left _ _, fun σ => ?_⟩
  have he : (r.eval σ).mat = (r.g.mat.map σ) * D := by
    ext; simp [r.eval_mat, D]
  rw [he]
  constructor
  · refine le_trans (Matrix.l2_opNorm_mul ..) (le_trans ?_
      (Real.exp_le_exp.mpr (le_max_of_le_right (le_max_left ..))))
    rw [Real.exp_add]
    exact mul_le_mul (m σ) (Real.le_exp_log _) (norm_nonneg _) (Real.exp_nonneg _)
  refine ⟨E * T.map σ, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hD, Matrix.one_mul,
      ← Matrix.map_mul, hT, Matrix.map_one σ (map_zero _) (map_one _)]
  · refine le_trans (Matrix.l2_opNorm_mul ..) (le_trans ?_
      (Real.exp_le_exp.mpr (le_max_of_le_right (le_max_right ..))))
    rw [Real.exp_add]
    exact mul_le_mul (Real.le_exp_log _) (p σ) (norm_nonneg _) (Real.exp_nonneg _)

end

/-! ### Testing with truncated deviation -/

/-- Abstract version of the hub-limit estimate. `C` and `V` are
pre-limit cold and thermal total fees; `z` and `Z` are the total volumes.
The thermal pre-limit approaches volume uniformly (up to `err`) on
pieces cut out by the light tail gauge `B`.

Since means needn't be countably additive, we work with a bounded test,
using it to construct an upper bound at a large but **finite** hub.
-/
lemma truncate (b : JointMean μ v t)
    (C : ℝ → ℝ) (z : ℝ) (hc : Tendsto C atTop (𝓝 z))
    (V : ℝ → Sample v t → ℝ) (Z : Sample v t → ℝ)
    (hz : ∀ h w, Z w ≤ V h w)
    (A B : Sample v t → ℝ)
    (ha : SampleLogBounded A) (hb : SampleLogBounded B)
    (ha0 : ∀ w, 0 ≤ A w) (hb0 : ∀ w, 0 ≤ B w)
    (hu : ∀ h w, V h w ≤ C h + A w)
    (step D : ℝ)
    (hl : ∀ h f, SampleLogBounded f → (∀ w, V h w ≤ f w) →
      2 * C (h+step) - C h - D ≤ b.arch f)
    {err : ℝ} (herr : 0 ≤ err)
    (he : ∀ K, 0 < K → ∀ᶠ h in atTop, ∀ w, B w ≤ K → V h w ≤ Z w + err)
    (M : ℝ) :
    b.arch (fun w => min M |Z w - z|) ≤ D + 2 * b.arch A + err := by
  let W := fun w => min M |Z w - z|
  have hw : SampleLogBounded W := by
    refine SampleLogBounded.bdd |M| ?_
    intro w
    exact abs_le.mpr ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg M)).trans
      (abs_nonneg _)), (min_le_left ..).trans (le_abs_self _)⟩
  have hz' (w) : Z w ≤ z + A w :=
    ge_of_tendsto' (hc.add_const _) (fun h => (hz h w).trans (hu h w))
  have approx (K : ℝ) (hK : 0 < K) :
      2 * z - z - D ≤ max z z + err + 2 * b.arch A +
        |M| * b.arch B / K - b.arch W := by
    have hs : Tendsto (fun h => C (h + step)) atTop (𝓝 z) :=
      hc.comp (tendsto_atTop_add_const_right _ step tendsto_id)
    refine le_of_tendsto_of_tendsto ((hs.const_mul _ |>.sub hc).sub_const _)
      ((((hc.max tendsto_const_nhds).add_const _).add_const _).add_const _ |>.sub_const _) ?_
    filter_upwards [he K hK] with h hh
    rw [← b.const (max (C h) z + err), ← mean_const_mul, ← mean_const_mul,
      ← mean_div_const, ← mean_add, ← mean_add, ← mean_sub]
    apply hl
    · exact (((SampleLogBounded.const _).add (ha.const_mul _)).add
        ((hb.const_mul _).div_const _)).sub hw
    intro w
    rcases le_total (B w) K with hgood | hbad
    · have h1 : W w ≤ z - Z w + 2 * A w := by
        refine (min_le_right ..).trans (abs_le.mpr ⟨?_, ?_⟩)
        · linear_combination 2 * ha0 w
        · linear_combination 2 * hz' w
      have h2 : 0 ≤ |M| * B w / K :=
        div_nonneg (mul_nonneg (abs_nonneg _) (hb0 w)) hK.le
      linear_combination hh w hgood + h1 + le_max_right (C h) z + h2
    · have h1 : W w ≤ |M| * B w / K :=
        ((min_le_left ..).trans (le_abs_self _)).trans
          ((le_div_iff₀ hK).mpr (mul_le_mul_of_nonneg_left hbad (abs_nonneg _)))
      linear_combination hu h w + le_max_left (C h) z + herr + ha0 w + h1
  have tail := tendsto_const_nhds (x := |M| * b.arch B) |>.div_atTop
    (tendsto_id (α := ℝ) (x := atTop))
  have h := ge_of_tendsto ((tail.const_add _).sub_const _)
    (by filter_upwards [eventually_gt_atTop 0] with K hk using approx K hk)
  rw [max_self] at h
  change b.arch W ≤ _
  linear_combination h

def scaledColdPrice (v : Profile) (t : ℝ) (side : Side) (h : ℝ) :=
  let N : ℝ := Fintype.card X
  N * (coldPrice r v t (side.hub h) - h * Real.log N)

def scaledThermalPrice (side : Side) (h : ℝ) (w : Sample v t) :=
  Fintype.card X * (r.eval w.σ).fee ⟨t,w.P,side⟩ h

lemma scaledThermalPrice_eq (side : Side) (h : ℝ) (w : Sample v t) :
    scaledThermalPrice r side h w = Fintype.card X *
      (thermalPrice r (side.hub h) w - (h + t/2) * Real.log (Fintype.card X)) := by
  rw [scaledThermalPrice, Gen.fee, Gen.face_eq]
  rfl

lemma le_mean_of_majorant (hc : Score.Conic v) (b : JointMean μ v t)
    {d p g : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hx : Fintype.card X ≤ d)
    (hs : Score.IsScore r.g.portLayout.net r.score)
    (hr : r.HasRoom d) (ha : MatrixHeight.MeanBound μ p r.g.mat)
    (side : Side) (h : ℝ) (f : Sample v t → ℝ)
    (hf : SampleLogBounded f) (hw : ∀ w, scaledThermalPrice r side h w ≤ f w) :
    2 * scaledColdPrice r v t side (h+2*g) - scaledColdPrice r v t side h -
      d * (t*p + 4*g + t^2/g * Real.log d) ≤ b.arch f := by
  let N : ℝ := Fintype.card X
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd' := hn.trans_le hx
  have hl := lower r hc b hd hg hx hs hr ha side h
    ((hf.div_const N).add (SampleLogBounded.const ((h + t/2) * Real.log N)))
    (fun w => sub_le_iff_le_add.mp ((le_div_iff₀' hn).mpr (by
      simpa only [scaledThermalPrice_eq] using hw w)))
  rw [mean_add, mean_div_const, b.const, ← sub_le_iff_le_add, le_div_iff₀' hn, rate] at hl
  have hlog : N * (Real.log d - Real.log N) ≤ d := by
    rw [← le_div_iff₀' hn, ← Real.log_div hd'.ne' hn.ne']
    exact Real.log_le_self (div_nonneg hd'.le hn.le)
  have hlog' := Real.log_le_log hn hx
  have := b.tpos
  have := ha.nonneg
  have := Real.log_nonneg hd
  simp only [scaledColdPrice]
  linear_combination hl + 4*g*hlog + N*(t/2)*hlog' + (t*p + t^2/g * Real.log d)*hx

lemma scaledThermalPrice_le (b : JointMean μ v t) {d p : ℝ} (hx : Fintype.card X ≤ d)
    (ha : MatrixHeight.MeanBound μ p r.g.mat) (side : Side)
    (hu : ∀ a (w : Sample v t), thermalPrice r a w ≤ coldPrice r v t a +
      t * Real.log (eu (w.σ ∘ vec r.g.mat))) :
    ∃ A : Sample v t → ℝ, SampleLogBounded A ∧ (∀ w, 0 ≤ A w) ∧
      b.arch A ≤ d * (t*p) ∧ ∀ h w, scaledThermalPrice r side h w ≤ scaledColdPrice r v t side h + A w := by
  obtain ⟨M,hM,h0,hp,hm⟩ := ha
  have ht := b.tpos
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hx
  refine ⟨_, ((hM.arch.comp Sample.σ).const_mul t).const_mul d,
    fun w => mul_nonneg hd (mul_nonneg ht.le (h0 _)), ?_, ?_⟩
  · rw [mean_const_mul, mean_const_mul, b.project (fun σ => M (.arch σ))]
    rw [Places.Law.mean_apply] at hp
    gcongr
    exact (le_add_of_nonneg_right (μ.fin_nonneg hM.fin (fun _ => h0 _))).trans hp
  · intro h w
    have hz := h0 (.arch w.σ)
    rw [scaledThermalPrice_eq]
    simp only [scaledColdPrice]
    linear_combination (Fintype.card X : ℝ) * hu (side.hub h) w +
      (Fintype.card X * t) * log_frobeniusNorm_le r.g.mat r.g.vec_ne w.σ (hm _).arch +
      (t * M (.arch w.σ)) * hx

end OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Deviation
section

/-!
# Truncated deviation of thermal volume

For a matrix with scored columns, we bound the archimedean mean of the
truncated absolute deviation of thermal volume from its cold value.
The estimate uses the matrix height, an operator norm bound and product
probabilities for the active columns. It is uniform in the truncation
level. The matrix has no analytic phase parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

open OAI.NumberTheory.Transcendence.PeriodRelations

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical

open ModeTests Presentation

def error (t d R p e g : ℝ) : ℝ :=
  1000000 * d * (t*p + g + t^2 * Real.log d/g + t + R + e)

class DeviationBound : Prop where
  compare {μ : Places.Law} {v : Profile} (ht : v.Tight) (hc : Score.Conic v)
      {t : ℝ} (b : Places.JointMean μ v t) (side : Side)
      {X : Type} [Fintype X] (r : RowTest X)
      {d p e g : ℝ} (hd : 1 ≤ d) (hg : 0 < g)
      (hs : Score.IsScore r.g.portLayout.net r.score)
      (hr : r.HasRoom d) (ha : MatrixHeight.MeanBound μ p r.g.mat)
      (hm : ∀ σ, (r.eval σ).Small e d)
      (M : ℝ) :
    b.arch (fun w => min M
      |(r.eval w.σ).total ⟨t, w.P, side⟩ -
        r.g.coldTotal v side (fun j => t * r.score j)|)
      ≤ error t d r.g.portLayout.rad p e g

end OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal
section

/-!
# Thermal comparison on scored tensors

Following MH §B7. A thermal price of the exponentially weighted tensor
has the same sector formula as the cold fee, except with the plain
thermal price in place of the plain cold price. In particular,
`thermal_upper` compares them quantitatively.
`bath_bridge` lifts the bath lower bound to scored tensors, sectorwise.
`bath_abs` gives a two-sided estimate in mean.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

open Schanuel Schanuel.ThermalPrice
open scoped Matrix

/-- Apply the exponential diagonal weights. -/
def weigh (t : ℝ) (T : X → ℂ) (s : X → ℝ) : X → ℂ :=
  fun x => (Real.exp (s x / t) : ℂ) * T x

variable {t : ℝ} {L : Layout S X} {s : X → ℝ} {T : X → ℂ} {n : ℕ}

lemma weigh_apply (t : ℝ) (T : X → ℂ) (s : X → ℝ) (x) :
    weigh t T s x = (Real.exp (s x / t) : ℂ) * T x := rfl

@[simp] lemma weigh_apply_eq_zero (x) : weigh t T s x = 0 ↔ T x = 0 := by
  rw [weigh_apply, mul_eq_zero]
  simp only [Complex.ofReal_eq_zero, Real.exp_ne_zero, false_or]

@[simp] lemma weigh_eq_zero : weigh t T s = 0 ↔ T = 0 := by simp [funext_iff]

lemma weigh_plain (t : ℝ) (T : X → ℂ) : weigh t T 0 = T := by ext; simp [weigh]

lemma tpow_weigh (t : ℝ) (T : X → ℂ) (s) (n) :
    tpow (weigh t T s) n = weigh t (tpow T n) (total s n) := by
  ext x
  simp only [tpow_apply, weigh_apply, Finset.prod_mul_distrib, total,
    Finset.sum_div, Real.exp_sum, Complex.ofReal_prod]

lemma piece_map {K F : Type} [CommSemiring K] [CommSemiring F]
    {H : Type*} [FunLike H K F] [RingHomClass H K F]
    [Finite X] (σ : H) (T : X → K) (q : Sector L n) :
    σ ∘ piece q T = piece q (σ ∘ T) := by
  funext x
  simp [piece, mask, apply_ite σ]

variable [Fintype X] [Nonempty X]

lemma piece_weigh (hs : IsScore L s) (t : ℝ) (T : X → ℂ) (q : Sector L n) :
    piece q (weigh t T s) =
    (Real.exp (total s n (sample q) / t) : ℂ) • piece q T := by
  rw [piece, tpow_weigh]
  ext x
  rw [Pi.mul_apply, weigh_apply, mul_assoc, Pi.smul_apply]
  change _ * piece q T x = _ * piece q T x
  by_cases h : piece q T x = 0
  · simp [h]
  rw [total_piece hs h]

lemma piece_weigh_eq_zero (hs : IsScore L s) (q : Sector L n) :
    piece q (weigh t T s) = 0 ↔ piece q T = 0 := by
  rw [piece_weigh hs, smul_eq_zero]
  simp only [Complex.ofReal_eq_zero, Real.exp_ne_zero, false_or]

variable {A : Layout Plane X}

lemma thermal_piece_weigh (P : Thermal t) (hs : IsScore A s) (T : X → ℂ) (q : Sector A n) :
    P.ρ (A.pow n) (piece q (weigh t T s)) =
      P.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) := by
  rw [piece_weigh hs, P.smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_mul, div_mul_cancel₀ _ P.tpos.ne', mul_comm]

lemma thermal_piece_le (P : Thermal t) (hs : IsScore A s)
    (q : Sector A n) (T : X → ℂ) :
    P.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      P.ρ A (weigh t T s) ^ n := by
  rw [← thermal_piece_weigh P hs T q, ← P.pow, piece, mul_comm]
  exact P.mask (mask_pure _ q) (fun _ => by unfold mask; split <;> simp) _

lemma thermal_le_iff (P : Thermal t) (hs : IsScore A s) {b} (hb : 0 ≤ b) :
    P.ρ A (weigh t T s) ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n,
      P.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n := by
  refine ⟨fun h n _ q => (thermal_piece_le P hs q T).trans
    (pow_le_pow_left₀ (P.nonneg ..) h n), fun h => ?_⟩
  let B := insert 0 A.finite_supp.toFinset
  have hw : 0 ≤ Tensor.Flat.width B + t := add_nonneg (TensorCost.width_nonneg _) P.tpos.le
  refine Profile.le_of_slow (Keys A) hb hw (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg hw (bits_nonneg _))
  rw [← P.pow, ← sum_piece A, mul_comm (Tensor.Flat.width B + t), Real.rpow_mul (by positivity),
      rpow_bits, mul_comm]
  have hsupp : (A.pow n).supp ⊆ B := (A.supp_pow _).trans (by simp [B])
  exact P.sum_le (Finset.insert_nonempty ..) hsupp
    (fun q => (thermal_piece_weigh P hs T q).le.trans (h n hn q))

lemma thermal_log_le_iff (P : Thermal t) (hs : IsScore A s) (hT : T ≠ 0) {b} :
    P.log A (weigh t T s) ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n, piece q T ≠ 0 →
      P.log (A.pow n) (piece q T) + total s n (sample q) ≤ n * b := by
  rw [← Real.exp_le_exp, P.exp_log _ (weigh_eq_zero.not.mpr hT),
    thermal_le_iff P hs (Real.exp_pos _).le]
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun q => ?_
  by_cases h : piece q T = 0
  · rw [h, P.zero, zero_mul]
    exact iff_of_true (by positivity) (by simp)
  · rw [imp_iff_right h]
    conv_rhs => rw [← Real.exp_le_exp, Real.exp_add, P.exp_log _ h, Real.exp_nat_mul]

lemma thermal_mono (P : Thermal t) (hs : IsScore A s) {r} (hr : IsScore A r)
    {c : ℝ} (hT : T ≠ 0) (h : ∀ x, T x ≠ 0 → s x ≤ r x + c) :
    P.log A (weigh t T s) ≤ P.log A (weigh t T r) + c := by
  rw [thermal_log_le_iff P hs hT]
  intro n hn q hq
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hq
  have hb := (thermal_log_le_iff P hr hT).mp le_rfl n hn q hq
  have he : total s n x ≤ total r n x + n * c := by
    simpa [total, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ (piece_ne hx i))
  rw [total_piece hs hx, total_piece hr hx] at he
  linear_combination he + hb

/-! ### Archimedean comparison -/

variable {P : Thermal t} {v : Profile} {σ : ℂ ≃ₐ[ℚ] ℂ}

omit [Nonempty X] in
lemma eu_piece_le (q : Sector L n) (T : X → ℂ) :
    eu (piece q T) ≤ eu T ^ n := by
  rw [← eu_tpow]
  apply eu_mono
  intro x
  rw [piece, Pi.mul_apply, mask]
  split
  · rw [mul_one]
  · rw [mul_zero, norm_zero]
    exact norm_nonneg _

lemma thermal_upper_rate (hp : ProfileBound P v σ ⊤) (hs : IsScore A s) (T : X → ℂ) :
    P.ρ A (weigh t (σ ∘ T) s) ≤ rate v A T s * eu (σ ∘ T) ^ t := by
  rw [thermal_le_iff P hs (mul_nonneg (rate_nonneg ..) (Real.rpow_nonneg (eu_nonneg _) _))]
  intro n _ q
  rw [← piece_map]
  apply (mul_le_mul_of_nonneg_right (hp.upper _ (fun _ => trivial)) (Real.exp_pos _).le).trans
  rw [mul_right_comm, mul_pow, piece_map, Real.rpow_pow_comm (eu_nonneg _)]
  exact mul_le_mul (piece_le v hs q T)
    (Real.rpow_le_rpow (eu_nonneg _) (eu_piece_le ..) P.tpos.le)
    (Real.rpow_nonneg (eu_nonneg _) _) (pow_nonneg (rate_nonneg ..) n)

theorem thermal_upper (hp : ProfileBound P v σ ⊤) (hs : IsScore A s) (T : X → ℂ) :
    P.log A (weigh t (σ ∘ T) s) ≤ fee v A T s + t * Real.log (eu (σ ∘ T)) := by
  by_cases hT : T = 0
  · subst T
    have h : σ ∘ (0 : X → ℂ) = 0 := by ext; simp
    rw [h, weigh_eq_zero.mpr rfl, Thermal.log, P.zero]
    simp [eu]
  have hn := Places.conjugated_ne σ hT
  rw [← Real.exp_le_exp, Real.exp_add, exp_fee _ _ _ hT,
    P.exp_log _ (weigh_eq_zero.not.mpr hn), mul_comm t, Real.exp_mul, Real.exp_log (eu_pos hn)]
  exact thermal_upper_rate hp hs T

/-! ### JointMean comparison -/

open Places

lemma light_thermal (hs : IsScore A s) (T : X → ℂ) :
    SampleLogBounded (fun a : Sample v t => a.P.log A (weigh t (a.σ ∘ T) s)) := by
  obtain ⟨x,hx⟩ := Finite.exists_min s
  let c := min 0 (s x)
  refine LogBoundedOn.sandwich
    ((SampleLogBounded.price A T).add (SampleLogBounded.const c))
    ((SampleLogBounded.const (fee v A T s)).add ((SampleLogBounded.eu T).const_mul t))
    (fun a => ?_) (fun a => thermal_upper a.friendly hs T)
  by_cases hz : a.σ ∘ T = 0
  · rw [hz, weigh_eq_zero.mpr rfl]
    exact add_le_of_nonpos_right (min_le_left ..)
  have hm := thermal_mono a.P (IsScore.zero A) hs (c := -c) hz
    (fun y _ => sub_nonneg.mpr ((min_le_right ..).trans (hx y)))
  rw [weigh_plain] at hm
  exact le_sub_iff_add_le.mp hm

omit [Nonempty X] in
lemma lmax_piece (w : Place) {q : Sector L n} (hq : piece q T ≠ 0) :
    w.lmax (piece q T) ≤ n * w.lmax T := by
  apply w.lmax_le hq
  intro x
  rw [piece, Pi.mul_apply, mask, Real.exp_nat_mul]
  split
  · rw [mul_one, tpow_apply, map_prod]
    simpa using Finset.prod_le_prod₀
      (s := Finset.univ) (fun _ _ => w.abv.nonneg _)
      (fun i _ => w.le_exp_lmax T (x i))
  · rw [mul_zero, map_zero]
    positivity

lemma fee_le_of_sector (hs : IsScore L s) (hT : T ≠ 0) {b}
    (h : ∀ n, 0 < n → ∀ q : Sector L n, piece q T ≠ 0 →
      ice v (A.pow n) (piece q T) + total s n (sample q) ≤ n * b) :
    fee v A T s ≤ b := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hT]
  refine rate_le_of_sector hs (Real.exp_pos _).le ?_
  intro n hn q
  by_cases hq : piece q T = 0
  · rw [hq, v.zero, zero_mul]
    positivity
  have hp := zero_lt_one.trans_le (v.one_le (A.pow n) hq)
  rw [← Real.exp_log hp, ← Real.exp_add, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (h n hn q hq)

variable {μ : Law} (B : JointMean μ v t)

theorem bath_bridge (hs : IsScore A s) (hT : T ≠ 0)
    {A' : Layout Plane X} {r : ℝ} (hm : Move t A A' r) :
    2 * fee v A' T s - fee v A T s + r ≤
      B.arch (fun a => a.P.log A (weigh t (a.σ ∘ T) s))
        + t * μ.fin (fun w => (Place.fin w).lmax T) := by
  rw [← le_sub_iff_add_le, sub_le_iff_le_add, mul_comm 2,
    ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply fee_le_of_sector hs hT
  intro n hn q hq
  have h := B.bridge (hm.pow n) _ hq
  have hc := (fee_le_iff_sector (v := v) hs hT).mp le_rfl n hn q hq
  have ha := B.mono
    ((SampleLogBounded.price (A.pow n) (piece q T)).add (SampleLogBounded.const (total s n (sample q))))
    ((light_thermal hs T).const_mul n)
    (fun a => by
      rw [piece_map]
      exact (thermal_log_le_iff a.P hs (conjugated_ne _ hT)).mp le_rfl n hn q
        (by rw [← piece_map]; exact conjugated_ne _ hq))
  have hf := μ.fin_mono (LogBoundedOn.lmax (piece q T)) ((LogBoundedOn.lmax T).const_mul n)
    (fun _ => lmax_piece _ hq)
  rw [mean_add, B.const, mean_const_mul] at ha
  rw [mean_const_mul] at hf
  have ht := B.tpos
  unfold ice at h ⊢
  linear_combination (h + hc + ha + t * hf) / 2

theorem bath_lower (hs : IsScore A s) (hT : T ≠ 0) :
    fee v A T s ≤
      B.arch (fun a => a.P.log A (weigh t (a.σ ∘ T) s))
        + t * μ.fin (fun w => (Place.fin w).lmax T) := by
  linarith only [bath_bridge B hs hT (Move.refl t A)]

/-- Quantitative cold limit; uniform in scores, positions and profile. -/
theorem bath_abs (hs : IsScore A s) (hT : T ≠ 0) :
    B.arch (fun a => |a.P.log A (weigh t (a.σ ∘ T) s) - fee v A T s|) ≤
      t * (μ.fin (fun w => (Place.fin w).lmax T) +
        2 * μ.arch (fun σ => |Real.log (eu (σ ∘ T))|)) := by
  have h := (light_thermal (v := v) (t := t) hs T).sub (SampleLogBounded.const (fee v A T s))
  apply le_trans (B.mono h.abs
    (h.neg.add ((SampleLogBounded.eu T).abs.const_mul (2 * t)))
    (fun a => by
      have h0 := thermal_upper a.friendly hs T
      have h1 := mul_le_mul_of_nonneg_left
        (le_abs_self (Real.log (eu (a.σ ∘ T)))) B.tpos.le
      have h2 := mul_nonneg B.tpos.le (abs_nonneg (Real.log (eu (a.σ ∘ T))))
      exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h0, h1]⟩))
  rw [mean_add, mean_neg, mean_sub, B.const, mean_const_mul,
    B.project (fun σ => |Real.log (eu (σ ∘ T))|)]
  linear_combination bath_lower B hs hT

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.Score.Selection
section

/-!
# Selecting the cold world

For *every* fixed generator in a suitable class defined around ℚ, and every
fixed score schedule, we want the volumes in a cooling sequence to have
the correct cold value in the limit. We choose a net of prices.

The mean is finitely additive here, so we explain compatibility even as
the hub tends to infinity. At fixed temperature and with finitely many
tests, use compactness of prices. The conditions at the various hub
coordinates cohere: the volume expressions decrease along this ray, and
the upper comparison holds one-sidedly everywhere on the samples.
-/

section
noncomputable section

open Filter Topology
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score

open Flat Presentation ThermalPrice Places

variable {v : Profile} {μ : Law}

/-- Test of a volume along a hub ray. -/
private structure Test (μ : Law) (v : Profile) where
  warm : ∀ t, Thermal t → ℝ
  cold : ℝ
  f : ℝ → ∀ t, Thermal t → ℝ
  g : ℝ → ℝ
  f_cont (h t : ℝ) : Continuous (f h t)
  f_anti (t : ℝ) (P : Thermal t) : Antitone (fun h => f h t P)
  f_limit (t : ℝ) (P : Thermal t) : Tendsto (fun h => f h t P) atTop (𝓝 (warm t P))
  g_limit : Tendsto g atTop (𝓝 cold)
  U : ℝ
  D : ℝ
  light (h t : ℝ) : SampleLogBounded (fun a : Sample v t => f h t a.P)
  upper (h t : ℝ) (a : Sample v t) : f h t a.P ≤ g h + t * U
  lower (h t : ℝ) (b : JointMean μ v t) : g h - t * D ≤ b.arch (fun a => f h t a.P)

private lemma finite_height {t : ℝ} (b : JointMean μ v t) (h : ℝ)
    (s : Finset (Test μ v)) :
    ∃ a : Sample v t, ∀ i ∈ s, i.g h + t * i.U - i.f h t a.P ≤
      t * (1 + ∑ j ∈ s, (j.U + j.D)) := by
  let r := t * (1 + ∑ j ∈ s, (j.U + j.D))
  let d (i : Test μ v) (a : Sample v t) := i.g h + t * i.U - i.f h t a.P
  suffices ∃ a, ∑ i ∈ s, d i a ≤ r by
    exact this.imp fun a ha i hi =>
      (Finset.single_le_sum (f := fun i => d i a)
        (fun j _ => sub_nonneg.mpr (j.upper h t a)) hi).trans ha
  by_contra! hn
  have hl := b.mono (SampleLogBounded.const r)
    (LogBoundedOn.sum (F := d) s (fun i _ => (SampleLogBounded.const _).sub (i.light h t)))
    (fun a => (hn a).le)
  rw [b.const, mean_sum] at hl
  have he : ∀ i, b.arch (d i) ≤ t * (i.U + i.D) := by
    intro i
    unfold d
    rw [mean_sub, b.const]
    linear_combination i.lower h t b
  have he' := hl.trans (Finset.sum_le_sum (fun i _ => he i))
  rw [← Finset.mul_sum] at he'
  exact (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) b.tpos).not_ge he'

private lemma finite_batch {t : ℝ} (b : JointMean μ v t) (s : Finset (Test μ v)) :
    ∃ P : Thermal t, ∀ i ∈ s, i.warm t P ≤ i.cold + t * i.U ∧
      i.cold + t * i.U - i.warm t P ≤ t * (1 + ∑ j ∈ s, (j.U + j.D)) := by
  choose a ha using fun h => finite_height b h s
  let u := Ultrafilter.of (atTop : Filter ℝ)
  let P := (u.map fun h => (a h).P).lim
  have hc : Tendsto (fun h => (a h).P) u (𝓝 P) := Ultrafilter.le_nhds_lim _
  refine ⟨P, fun i hi => ?_⟩
  have hc' (h) : Tendsto (fun k => i.f h t (a k).P) u (𝓝 (i.f h t P)) :=
    ((i.f_cont h t).tendsto P).comp hc
  constructor
  · exact le_of_tendsto_of_tendsto' (i.f_limit t P) (i.g_limit.add_const _)
      (fun h => le_of_tendsto' (hc' h) (fun k => i.upper h t (a k)))
  · apply le_of_tendsto' ((i.f_limit t P).const_sub _)
    intro h
    apply le_of_tendsto (((i.g_limit.add_const _).mono_left (Ultrafilter.of_le _)).sub (hc' h))
    filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop h)] with k hk
    exact (sub_le_sub_left (i.f_anti t (a k).P hk) _).trans (ha k i hi)

private lemma batch_limit (h : Source v μ) (s : Finset (Test μ v)) :
    ∃ u : Ultrafilter (Σ t : ℝ, Thermal t),
      Tendsto (fun r : Σ t : ℝ, Thermal t => r.1) u (𝓝 0) ∧
      ∀ i ∈ s, Tendsto (fun r : Σ t : ℝ, Thermal t => i.warm r.1 r.2) u (𝓝 i.cold) := by
  let t (n : ℕ) := 1 / (n + 1 : ℝ)
  choose P hP using fun n => finite_batch ((h (t n) (by unfold t; positivity)).some) s
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto t u (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  refine ⟨u.map (fun n => ⟨t n, P n⟩), ?_, fun i hi => ?_⟩
  · exact fun _ hh => ht hh
  have ht' : Tendsto (fun n => i.cold + t n * i.U) u (𝓝 i.cold) := by
    simpa using (ht.mul_const i.U).const_add i.cold
  suffices Tendsto (fun n => i.warm (t n) (P n)) u (𝓝 i.cold) from fun _ hh => this hh
  have hl (n) := sub_le_comm.mp (hP n i hi).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ht' hl (fun n => (hP n i hi).1)
  simpa using ht'.sub (ht.mul_const (1 + ∑ j ∈ s, (j.U + j.D)))

private lemma simultaneous (h : Source v μ) :
    ∃ u : Ultrafilter (Σ t : ℝ, Thermal t),
      Tendsto (fun r : Σ t : ℝ, Thermal t => r.1) u (𝓝 0) ∧
      ∀ i : Test μ v,
        Tendsto (fun r : Σ t : ℝ, Thermal t => i.warm r.1 r.2) u (𝓝 i.cold) := by
  choose u hu hi using batch_limit h
  let w := Ultrafilter.of (atTop : Filter (Finset (Test μ v)))
  refine ⟨w.bind u, ?_, fun i => ?_⟩
  · intro s hs
    exact Eventually.of_forall (f := ↑w) (fun j => hu j hs)
  · intro s hs
    have hmem : ∀ᶠ j in (w : Filter (Finset (Test μ v))), i ∈ j :=
      Ultrafilter.of_le _ (eventually_finset_mem_atTop i)
    exact hmem.mono (fun j hj => hi j i hj hs)

section
variable {X : Type} {L : Layout Plane X}

/-- Conjugation amounts to local phases. -/
def PhaseStable (L : Layout Plane X) (T : X → ℂ) : Prop :=
  ∀ σ : Arch, ∃ m : X → ℂ, L.Pure m ∧ (∀ x, ‖m x‖ = 1) ∧ ∀ x, σ (T x) = m x * T x

namespace PhaseStable

variable [Fintype X] {T : X → ℂ}

lemma eu_eq (h : PhaseStable L T) (σ : Arch) : eu (σ ∘ T) = eu T := by
  obtain ⟨m, -, hm, he⟩ := h σ
  exact le_antisymm (eu_mono (by simp [he, hm]))
    (eu_mono (by simp [he, hm]))

variable [Nonempty X] {t : ℝ}

lemma thermal_eq (h : PhaseStable L T) (σ : Arch) (P : Thermal t) (s : X → ℝ) :
    P.log L (weigh t (σ ∘ T) s) = P.log L (weigh t T s) := by
  obtain ⟨m, hm, hn, he⟩ := h σ
  apply congrArg Real.log
  have hT : weigh t (σ ∘ T) s = (fun x => m x * weigh t T s x) := by
    ext; simp [weigh, he, mul_left_comm]
  rw [hT]
  refine le_antisymm (P.mask hm (fun x => (hn x).le) _) ?_
  have hnz : ∀ x, m x ≠ 0 := fun x => norm_ne_zero_iff.mp (by rw [hn]; simp)
  simpa [hnz] using P.mask (hm.hom (invMonoidHom (α := ℂ))) (by simp [hn])
    (fun x => m x * weigh t T s x)

lemma upper (h : PhaseStable L T) (a : Sample v t) {s} (hs : IsScore L s) :
    a.P.log L (weigh t T s) ≤ fee v L T s + t * Real.log (eu T) := by
  rw [← h.thermal_eq a.σ, ← h.eu_eq a.σ]
  exact thermal_upper a.friendly hs T

lemma light (h : PhaseStable L T) {s} (hs : IsScore L s) :
    SampleLogBounded (fun a : Sample v t => a.P.log L (weigh t T s)) := by
  simpa only [h.thermal_eq] using light_thermal (v := v) (t := t) hs T

lemma lower (h : PhaseStable L T) (b : JointMean μ v t) {s} (hs : IsScore L s) (hT : T ≠ 0) :
    fee v L T s - t * μ.fin (fun w => (Place.fin w).lmax T) ≤
      b.arch (fun a => a.P.log L (weigh t T s)) := by
  rw [sub_le_iff_le_add]
  simpa only [h.thermal_eq] using bath_lower b hs hT

end PhaseStable
end

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

open Flat ThermalPrice Places Score

variable {X : Type}

/-- Conjugation amounts to local phases on the ports. -/
def Firm (g : Gen X) : Prop :=
  ∀ σ : Arch, ∃ d : g.portLayout.port → ℂ, g.portLayout.net.Pure d ∧ (∀ j, ‖d j‖ = 1) ∧
    ∀ x j, σ (g.mat x j) = d j * g.mat x j

lemma Firm.phaseStable {g : Gen X} (hg : g.Firm) (p) :
    PhaseStable (g.portLayout.scene p X) (vec g.mat) := by
  intro σ
  obtain ⟨d,hd,hn,he⟩ := hg σ
  exact ⟨fun z => d z.2, (hd.map wall).pull (Layout.local_snd _ _),
    fun _ => hn _, fun _ => he _ _⟩

/-- Exponentially weighted generator, applying `Score.weigh` on columns. -/
abbrev thaw (g : Gen X) (t : ℝ) (s : g.portLayout.port → ℝ) : Gen X where
  portLayout := g.portLayout
  mat := Matrix.of fun (x : X) (j : g.portLayout.port) => (Real.exp (s j / t) : ℂ) * g.mat x j
  surj := by
    intro u
    obtain ⟨w, rfl⟩ := g.surj u
    refine ⟨fun j => (Real.exp (s j / t) : ℂ)⁻¹ * w j, ?_⟩
    ext x
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [Matrix.of_apply, mul_mul_mul_comm, mul_inv_cancel₀, one_mul]
    exact_mod_cast Real.exp_ne_zero _

@[simp] lemma thaw_mat (g : Gen X) (t : ℝ) (s) (x : X) (j : g.portLayout.port) :
    (g.thaw t s).mat x j = (Real.exp (s j / t) : ℂ) * g.mat x j := rfl

lemma thaw_zero (g : Gen X) (t : ℝ) : g.thaw t 0 = g := by cases g; simp [thaw]; rfl

variable [Fintype X]

lemma thaw_fee [Nonempty X] (g : Gen X) (t : ℝ) (s : g.portLayout.port → ℝ)
    (P : Thermal t) (side : Side) (h : ℝ) :
    (g.thaw t s).fee ⟨t,P,side⟩ h =
      P.log (g.portLayout.scene (side.hub h) X) (weigh t (vec g.mat) (fun z => s z.2))
        - (h + t/2) * Real.log (Fintype.card X) :=
  fee_eq ..

variable {g : Gen X} {s : g.portLayout.port → ℝ} {t : ℝ} {v : Profile}

lemma Firm.fee_le [Nonempty X] (hg : g.Firm) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) (h : ℝ) :
    (g.thaw t s).fee ⟨t,a.P,side⟩ h ≤
      (Score.fee v (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun z => s z.2)
        - h * Real.log (Fintype.card X))
      + t * (Real.log (eu (vec g.mat)) - Real.log (Fintype.card X) / 2) := by
  rw [thaw_fee]
  linear_combination (hg.phaseStable (side.hub h)).upper a (g.portLayout.score_scene hs _ _)

lemma Firm.vol_le [Nonempty X] (hg : g.Firm) (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) :
    (g.thaw t s).vol ⟨t,a.P,side⟩ ≤ g.coldVolume v side s +
      t * (Real.log (eu (vec g.mat)) - Real.log (Fintype.card X) / 2) :=
  le_of_tendsto_of_tendsto' (tends_fee ..) ((g.tendsto_coldVolume hv hs side).add_const _)
    (hg.fee_le hs a side)

private def test [Nonempty X] (μ : Law) (hv : v.Tight) (hg : g.Firm)
    (hs : IsScore g.portLayout.net s) (side : Side) : Test μ v where
  warm t P := (g.thaw t s).vol ⟨t,P,side⟩
  cold := g.coldVolume v side s
  f h t P := (g.thaw t s).fee ⟨t,P,side⟩ h
  g h := Score.fee v (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun z => s z.2)
        - h * Real.log (Fintype.card X)
  f_cont h t := by
    simp only [thaw_fee]
    exact (Thermal.continuous_log ..).sub continuous_const
  f_anti _ _ := fee_anti _ _
  f_limit _ _ := tends_fee _ _
  g_limit := g.tendsto_coldVolume hv hs side
  U := Real.log (eu (vec g.mat)) - Real.log (Fintype.card X) / 2
  D := μ.fin (fun w => (Place.fin w).lmax (vec g.mat)) + Real.log (Fintype.card X) / 2
  light h t := by
    simp only [thaw_fee]
    exact ((hg.phaseStable _).light (g.portLayout.score_scene hs _ _)).sub (SampleLogBounded.const _)
  upper _ _ _ := hg.fee_le hs _ _ _
  lower h t b := by
    simp only [thaw_fee, mean_sub, b.const]
    linear_combination (hg.phaseStable (side.hub h)).lower b (g.portLayout.score_scene hs _ _) g.vec_ne

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Flat Presentation ThermalPrice Places

/-- A selected cold limit simultaneously valid on phase-stable generators. -/
structure ColdLimit (v : Profile) where
  ι : Type
  U : Ultrafilter ι
  t : ι → ℝ
  price : ∀ i, Thermal (t i)
  zero : Tendsto t U (𝓝 0)
  vol {X : Type} [Fintype X] (g : Gen X) (hg : g.Firm) {s}
    (hs : IsScore g.portLayout.net s) (side : Side) :
      Tendsto (fun i => (g.thaw (t i) s).vol ⟨_, price i, side⟩)
        U (𝓝 (g.coldVolume v side s))

theorem ColdLimit.nonempty {v : Profile} {μ : Law}
    (hv : v.Tight) (h : Source v μ) : Nonempty (ColdLimit v) := by
  obtain ⟨u,hu,he⟩ := simultaneous h
  let e := equivShrink.{0} (Σ t : ℝ, Thermal t)
  have hback : Tendsto (⇑e.symm) (u.map e : Filter _) (u : Filter (Σ t : ℝ, Thermal t)) := by
    change Tendsto _ (map e ↑u) _
    rw [tendsto_map'_iff]
    simpa using tendsto_id
  refine ⟨⟨_, u.map e, fun i => (e.symm i).1, fun i => (e.symm i).2, hu.comp hback, ?_⟩⟩
  intro X _ g hg s hs side
  rcases isEmpty_or_nonempty X with hX | hX
  · simp only [Gen.vol_empty, Gen.coldVolume_empty]
    exact tendsto_const_nhds
  · exact (he (Gen.test μ hv hg hs side)).comp hback

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Concentration
section

/-!
# Concentration of thermal volume

Uniform approximation and opposite translation estimates bound the
truncated absolute deviation from the cold volume.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

open OAI.NumberTheory.Transcendence.PeriodRelations

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical

open ModeTests Presentation Places

private theorem absorb {t d R p e g : ℝ} (ht : 0 < t) (hd : 1 ≤ d)
    (hR : 0 ≤ R) (hp : 0 ≤ p) (he : 0 ≤ e) (hg : 0 < g) :
    d * (t*p + 4*g + t^2/g * Real.log d) + 2 * (d * (t*p)) +
      100*d*(e + R + t) ≤ error t d R p e g := by
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  have hlog := Real.log_nonneg hd
  simp only [error, div_eq_mul_inv]
  linarith only [show 0 ≤ d * t * p by positivity, show 0 ≤ d * g by positivity,
    show 0 ≤ d * t^2 * Real.log d * g⁻¹ by positivity,
    show 0 ≤ d * (e + R + t) by positivity]

open ThermalPrice in
private theorem thermalPrice_le {v : Profile} {t : ℝ}
    {X : Type} [Fintype X] [Nonempty X]
    (r : RowTest X) (hs : Score.IsScore r.g.portLayout.net r.score)
    (a : Plane) (w : Sample v t) :
    thermalPrice r a w ≤ coldPrice r v t a + t * Real.log (eu (w.σ ∘ vec r.g.mat)) := by
  have hw : vec (r.eval w.σ).mat =
      Score.weigh t (w.σ ∘ vec r.g.mat) (scaledScore r t) := by
    funext z
    dsimp [vec, Score.weigh, scaledScore]
    rw [mul_comm t, mul_div_cancel_right₀ _ w.P.tpos.ne', mul_comm]
  unfold thermalPrice
  rw [hw]
  exact Score.thermal_upper w.friendly (scored r hs _ _) _

theorem DeviationBound.of_estimates (u : TensorBound.Uniform) : DeviationBound := by
  constructor
  intro μ v hv hc t b side X _ r d p e g hd hg hs hr ha hm M
  have hx := (hm 1).card
  have he := (hm 1).err_nonneg
  have hp := ha.nonneg
  have hR := r.g.portLayout.rad_nonneg
  have ht := b.tpos
  have hlog := Real.log_nonneg hd
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  cases isEmpty_or_nonempty X
  · simp only [Gen.total_empty, Gen.coldTotal_empty, sub_zero, abs_zero, JointMean.const]
    exact min_le_of_right_le (by unfold error; positivity)
  apply le_trans _ (absorb ht hd hR hp he hg)
  obtain ⟨A, hl, hA, hpA, hu⟩ := scaledThermalPrice_le r b hx ha side (thermalPrice_le r hs)
  apply le_trans _ (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hpA zero_le_two) _) _)
  obtain ⟨B, hb, hB, hbill⟩ := exists_rightInverse_bound r
  refine truncate b (scaledColdPrice r v t side) _ ?_ (scaledThermalPrice r side) _ ?_
    A (fun w => B w.σ) hl (hb.comp _) hA (fun w => hB _) hu
    (2*g) _ (le_mean_of_majorant r hc b hd hg hx hs hr ha side)
    (err := 100*d*(e + r.g.portLayout.rad + t)) (by positivity) ?_ M
  · exact (r.g.tendsto_coldVolume hv (hs.mul t) side).const_mul _
  · exact fun h w => mul_le_mul_of_nonneg_left ((r.eval w.σ).vol_le _ h) (by positivity)
  intro K _
  filter_upwards [u r.g.portLayout X t K ht] with h hh w hw
  obtain ⟨s⟩ := Spectrum.LogSVD.nonempty (r.eval w.σ).surj
  refine hh ⟨t,w.P,side⟩ rfl (r.eval w.σ) rfl s ?_ e d (hm _)
  obtain ⟨hg,N,hi,hn⟩ := hbill w.σ
  exact fun i => (s.abs_pitch_le hg hi hn i).trans hw

end OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.GramBound
section

section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Flat ThermalPrice Spectrum Places Score
open Matrix hiding vec
open scoped Classical

variable {X Y : Type}

lemma Surj.galois [Fintype Y] {A : Matrix X Y ℂ} (h : Surj A) (σ : Arch) :
    Surj (A.map σ) := by
  intro u
  obtain ⟨y, hy⟩ := h (σ.symm ∘ u)
  refine ⟨σ ∘ y, funext fun x => ?_⟩
  simpa [mulVec, dotProduct] using congrArg σ (congrFun hy x)

namespace Gen

/-- Apply a field automorphism to generator entries. -/
abbrev galois (g : Gen X) (σ : Arch) : Gen X :=
  ⟨g.portLayout, g.mat.map σ, g.surj.galois σ⟩

lemma galois_mat (g : Gen X) (σ : Arch) :
    (g.galois σ).mat = g.mat.map σ := rfl

lemma galois_fixed (g : Gen X) (σ : Arch)
    (h : ∀ x j, σ (g.mat x j) = g.mat x j) : g.galois σ = g := by
  have e : g.mat.map σ = g.mat := by ext x j; exact h x j
  unfold galois
  conv_rhs => change mk g.portLayout g.mat g.surj
  congr 1

variable [Fintype X] (g : Gen X) {v : Profile} {s : g.portLayout.port → ℝ} {t : ℝ}

lemma sample_fee_upper [Nonempty X] (hs : IsScore g.portLayout.net s) (a : Sample v t)
    (side : Side) (h : ℝ) :
    ((g.galois a.σ).thaw t s).fee ⟨_, a.P, side⟩ h ≤
      (Score.fee v (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun z => s z.2) -
        h * Real.log (Fintype.card X)) +
      t * (Real.log (eu (vec (g.galois a.σ).mat)) - Real.log (Fintype.card X) / 2) := by
  rw [thaw_fee]
  refine (sub_le_sub
    (thermal_upper a.friendly (g.portLayout.score_scene hs (side.hub h) X) (vec g.mat))
    le_rfl).trans ?_
  change _ + t * Real.log (eu (vec (g.galois a.σ).mat)) - _ ≤ _
  exact le_of_eq (by ring)

lemma sample_upper_eu [Nonempty X] (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) :
    ((g.galois a.σ).thaw t s).vol ⟨_, a.P, side⟩ ≤
      g.coldVolume v side s +
        t * (Real.log (eu (vec (g.galois a.σ).mat)) - Real.log (Fintype.card X) / 2) :=
  le_of_tendsto_of_tendsto' (tends_fee ..)
    ((g.tendsto_coldVolume hv hs side).add_const _) (g.sample_fee_upper hs a side)

variable [DecidableEq X]

lemma eu_sq_iso [Fintype Y] {A : Matrix X Y ℂ} (ha : A * Aᴴ = 1) :
    eu (vec A) ^ 2 = Fintype.card X := by
  have row (x) : ∑ y, ‖A x y‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
      congrArg (fun M => M x x) ha
  simp [eu_sq, Fintype.sum_prod_type, ThermalPrice.vec, row]

/-- Rotate **and** rescale samples to orthonormal rows. -/
private lemma whiten [Fintype Y] (A : Matrix X Y ℂ) (σ : Arch)
    (w : LogSVD (A.map σ)) :
    ∃ B : Matrix X X ℂ, Surj B ∧ (B * A).map σ = w.right := by
  let L := keys (-w.pitch) * w.leftᴴ
  have e : L * A.map σ = w.right := by
    conv_lhs => rhs; rw [w.eq_mul]
    simp only [L, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ w.leftᴴ, w.mul_left, Matrix.mul_one, keys_neg_mul,
      Matrix.one_mul]
  have hL : Surj L := by
    intro x
    refine ⟨_, (mulVec_mulVec x L (A.map σ * w.rightᴴ)).trans ?_⟩
    rw [← Matrix.mul_assoc, e, w.right_mul, one_mulVec]
  refine ⟨_, hL.galois σ.symm, ?_⟩
  refine Eq.trans ?_ e
  ext x y
  simp [Matrix.mul_apply]

/-- After whitening, recover sample pricing by row scores and a unitary. -/
private lemma colored [Fintype Y] {A : Matrix X Y ℂ} (w : LogSVD A) (ht : t ≠ 0)
    (s : Y → ℝ) :
    (Matrix.of fun x y => (Real.exp (s y / t) : ℂ) * A x y) =
      w.left * (Matrix.of fun x y =>
        (Real.exp ((s y + t * w.pitch x) / t) : ℂ) * w.right x y) := by
  ext x y
  conv_lhs => rw [w.eq_mul, Matrix.mul_assoc]
  simp only [of_apply, Matrix.mul_apply, keys_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_div, mul_div_cancel_left₀ _ ht, Real.exp_add, Complex.ofReal_mul]
  ring

theorem sample_upper (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) :
    ((g.galois a.σ).thaw t s).vol ⟨_, a.P, side⟩ ≤
      g.coldVolume v side s + t * depth (g.galois a.σ).mat / Fintype.card X := by
  cases isEmpty_or_nonempty X
  · simp [vol_empty, coldVolume_empty]
  obtain ⟨w⟩ := LogSVD.nonempty (g.galois a.σ).surj
  obtain ⟨B,hB,e⟩ := whiten g.mat a.σ w
  let f := g.push B hB
  have ve : a.σ ∘ vec f.mat = vec w.right := congrArg vec e
  let r x := t * w.pitch x
  have endpt : f.coldVolume v side s + (∑ x, r x) / Fintype.card X =
      g.coldVolume v side s + t * depth (g.galois a.σ).mat / Fintype.card X := by
    rw [g.coldVolume_push v hs side B hB, w.depth_eq, Finset.mul_sum]
  rw [← endpt]
  refine le_of_tendsto_of_tendsto' (tends_fee ..)
    (f.tendsto_coldVolume_hub hv hs side r) fun h => ?_
  let p := side.hub h
  let L := g.portLayout.scene p X
  have hscore : IsScore L (fun z => s z.2 + r z.1) :=
    (g.portLayout.score_scene hs p X).add
      ((IsScore.atom p r).pull (Layout.local_fst _ _))
  rw [Gen.fee, face_eq]
  change Real.log (a.P.ρ L (vec (Matrix.of fun x y =>
    (Real.exp (s y / t) : ℂ) * (g.galois a.σ).mat x y)))
      - (h + t / 2) * Real.log (Fintype.card X) ≤ _
  erw [colored w a.P.tpos.ne' s]
  unfold L PortLayout.scene
  rw [a.P.iso_left w.mul_left]
  have b := thermal_upper a.friendly hscore (vec f.mat)
  rw [ve] at b
  have euLog : Real.log (eu (vec w.right)) = Real.log (Fintype.card X) / 2 := by
    rw [← eu_sq_iso w.right_mul, Real.log_pow]
    push_cast; ring
  rw [euLog] at b
  refine (sub_le_sub b le_rfl).trans (le_of_eq ?_)
  change _ + t * _ - _ = Score.fee v L (vec f.mat) (fun z => s z.2 + r z.1) - _
  ring

theorem sample_upper_fixed (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) (fixed : ∀ x j, a.σ (g.mat x j) = g.mat x j) :
    (g.thaw t s).vol ⟨_, a.P, side⟩ ≤
      g.coldVolume v side s + t * depth g.mat / Fintype.card X := by
  have e : g.mat.map a.σ = g.mat := by ext x j; exact fixed x j
  have t' : (g.galois a.σ).thaw t s = g.thaw t s := by
    unfold thaw galois
    dsimp
    congr 1
    ext x j; simp only [Matrix.of_apply, fixed]
  have b := g.sample_upper hv hs a side
  rw [t', galois_mat, e] at b
  exact b

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformEstimate
section

/-!
# Uniformity on fresh small resources
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open TensorBound
open TensorBound.Cross (led trail)
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {a : ℝ}

namespace TensorBound

def breeze (m : PortLayout) (h : ℝ) := (far m h - h) * Real.log (Fintype.card m.port)

lemma tends_breeze (m : PortLayout) : Tendsto (breeze m) atTop (𝓝 0) := by
  unfold breeze
  simpa using (tends_far m).mul_const (Real.log (Fintype.card m.port))

lemma sheetTransport_small (g : Gen X) {d : ℝ}
    (s : g.Shade a d) (k : OrthonormalRows g.mat) (b : VolumeData)
    {h : ℝ} (hp : 0 < h) (hc : breeze g.portLayout h ≤ b.t) :
    (Fintype.card X : ℝ) * g.fee b h ≤
      g.total b + 9 * d * (a + g.portLayout.rad + b.t) := by
  obtain ⟨Y,_,l,t,n,rfl⟩ := s.expand k
  have c : (far l.portLayout h - h) * Real.log (Fintype.card (X ⊕ Y)) ≤ b.t := by
    rcases isEmpty_or_nonempty (X ⊕ Y) with _|_
    · rw [Fintype.card_eq_zero,Nat.cast_zero,Real.log_zero,mul_zero]; exact b.tpos.le
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr l.surj.dim_bound))
      (sub_nonneg.mpr (le_far ..))).trans hc
  apply (t.led_fee_le b hp).trans
  have tw := (abs_le.mp (t.complements b)).1
  change _ ≤ (led l).total b + 9 * d * (a + l.portLayout.rad + b.t)

  have hd := add_nonneg t.nonneg l.portLayout.rad_nonneg
  linarith only [tw, mul_le_mul_of_nonneg_right n (add_nonneg hd b.tpos.le),
    mul_le_mul_of_nonneg_left (c.trans (le_add_of_nonneg_left hd))
      (Nat.cast_nonneg (Fintype.card (X ⊕ Y)))]

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformLimit
section

/-!
# Hub uniformity also on wet generators
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

theorem Uniform.of_estimates : Uniform := by
  intro m X _ _ t K ht
  filter_upwards [Gen.uniform_glide X m (t*K) ht, eventually_gt_atTop 0,
    (tends_breeze m).eventually (gt_mem_nhds ht)] with h hu hp hc b et g em s hs a d hg
  subst m
  subst t
  have dry := sheetTransport_small (g.dry s) (hg.shade.stave s)
    (fresh_iff.mpr s.right_mul) b hp (le_of_lt hc)
  rw [Gen.total] at dry ⊢
  change _ ≤ _ + 9 * d * (a + g.portLayout.rad + b.t) at dry
  have wet := mul_le_mul_of_nonneg_left (abs_le.mp (hu b g rfl s (by
    intro i
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hs i) ht.le))).2 (Nat.cast_nonneg (Fintype.card X))
  rw [g.vol_dry s]
  linarith only [dry,wet, mul_le_mul_of_nonneg_right hg.card ht.le,
    mul_nonneg hg.size_nonneg ht.le,
    mul_nonneg hg.size_nonneg (add_nonneg hg.err_nonneg g.portLayout.rad_nonneg)]

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
