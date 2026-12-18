import Conjectures.Erdos.Oai14Beal.CalibrationPart04
import Conjectures.Erdos.P364.SpectralData
import Conjectures.Erdos.P364.Total

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QTaperAux.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

theorem radical_of_unramified {p : ℕ} (hp : p.Prime)
    (hu : ¬(p : ℤ) ∣ discr K) : IsRadical (p : 𝓞 K) := by
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hu
  intro n x h
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral ℤ ((x : K) / p) by
    exact ⟨⟨_,ht⟩, RingOfIntegers.ext (by exact (mul_div_cancel₀ _ hp0).symm)⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_div₀, div_le_one (w.abv.pos hp0)]
  by_cases hw : w.resPrime.val = p
  · subst p
    have he : w.e = 1 := hun.ramificationIdx_eq_one ⟨w.under_int.symm⟩
    have hs : w.step = w.resPrime.val := by simpa only [he, pow_one] using w.step_pow_e
    have hx : x ∈ w.asIdeal := by
      apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
      obtain ⟨y, hy⟩ := h
      rw [hy]
      exact Ideal.mul_mem_right _ _ w.resPrime_mem
    rw [w.abv_resPrime]
    simpa [hs] using (w.mem_pow_iff x 1).mp (by simpa)
  · have : w.abv p = 1 := by
      simpa using (w.abv_eq_one_iff (p : 𝓞 K)).mpr (by rwa [w.prime_mem_iff p hp])
    rw [this]
    exact w.abv_le_one x

structure Aux (s : QInput K) (v : FinPlace K) (y : Fin 2) : Prop where
  unram : v.abv (discr K) = 1
  simple : s.band.hi ≤ v.resPrime.val * s.band.lo
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv (s.x y) = 1

theorem Aux.radical {s : QInput K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y) :
    IsRadical (v.resPrime.val : 𝓞 K) := by
  apply radical_of_unramified v.resPrime.property
  rw [← v.intCast_mem, ← v.abv_eq_one_iff]
  simpa using h.unram

theorem Aux.unit_slot {s : QInput K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y)
    (τ : s.B.H) : v.abv (τ.val⁻¹ ((s.L (s.slot τ) y) : K)) = 1 := by
  rw [s.slot_eq]
  simpa using h.unit

theorem exists_aux (s : QInput K) : ∃ v y, Aux s v y := by
  obtain ⟨y,hy⟩ : ∃ y, s.x y ≠ 0 := by
    by_contra! h; exact s.x_ne_zero (funext h)

  have ex (p : Nat.Primes) : ∃ v : FinPlace K, v.resPrime.val = p.val := by
    have : Fact p.val.Prime := ⟨p.property⟩
    exact ⟨_,(Classical.ofNonempty : PPlace K p.val).property⟩
  choose v hv using ex
  have inj : Function.Injective v := fun p q e => Subtype.ext (by rw [← hv p, ← hv q, e])
  have good (x : K) (hx : x ≠ 0) : ∀ᶠ p in cofinite, (v p).abv x = 1 :=
    inj.tendsto_cofinite.eventually (Place.eventually_iff_fin.mp (Place.eventually_one hx))
  have large : Tendsto (fun p : Nat.Primes => (p.val : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (by
      rw [← Nat.cofinite_eq_atTop]
      exact Subtype.val_injective.tendsto_cofinite)
  have discr_ne : (discr K : K) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  have x_ne : (s.x y : K) ≠ 0 := by exact_mod_cast hy
  suffices h : ∀ᶠ p in cofinite, Aux s (v p) y by
    obtain ⟨p,hp⟩ := h.exists
    exact ⟨_,_,hp⟩
  filter_upwards [good _ discr_ne, good _ x_ne,
    large.eventually (eventually_ge_atTop (s.band.hi / s.band.lo)),
    (Real.tendsto_log_atTop.comp large).eventually (eventually_ge_atTop s.band.hi)]
    with p hu hx hp he
  exact ⟨hu, by rw [hv]; exact (div_le_iff₀ s.band.pos).mp hp, by rw [hv]; exact he, hx⟩

end OAI.NumberTheory.Beal.QCalibration.Taper

end
end
end
end

/- QCrop.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.Taper

open Calibration.Taper
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {q : ℕ} {a : Angle} {D : Band} {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack a D H N)

variable (s : QInput K)

def crop (i : Fin q) (d : ℝ) :=
  (Finset.univ.sup' Finset.univ_nonempty ((fun τ : s.B.H => piece J i τ.val))) ⊔ Probe.tap (up d)

variable {d : ℝ}

theorem crop_ge (i : Fin q) (d : ℝ) : Probe.tap (up d) ≤ crop J s i d := le_sup_right

theorem crop_le (h : 0 < H) (i : Fin q) (hd : d ≤ H) :
    crop J s i d ≤ Probe.tap (up H) :=
  sup_le ((Finset.sup'_le_iff _ _).mpr fun τ _ => piece_le J h i τ.val)
    (Probe.tap_mono (by simp [hd]))

theorem rebate_le [IsGalois ℚ K] (h : 0 < H) (i : Fin q) (hd : 0 ≤ d) :
    Asymptotic.const L.U (a.ω * rebate a D (s.k) H d i) ≤
      (crop J s i d).cap (up d) := by
  change _ ≤ (Finset.univ.sup' Finset.univ_nonempty ((fun τ : s.B.H => piece J i τ.val))).defect (Probe.tap (up d))
  let b : s.B.H → Gal(K/ℚ) := Subtype.val
  let T := Finset.univ.image b
  have ht : T.Nonempty := Finset.univ_nonempty.image b
  have hc : T.card = s.k := by
    rw [show T = Finset.univ.image b from rfl,
      Finset.card_image_of_injective _ (show Function.Injective b from Subtype.val_injective),
      Finset.card_univ]
  have he : Finset.univ.sup' Finset.univ_nonempty (fun τ : s.B.H => piece J i τ.val) =
      T.sup' ht (piece J i) := by
    unfold T
    rw [Finset.sup'_image] <;> rfl
  rw [he]
  unfold piece
  rw [J.joint _ (fun _ => top₁ a H i) (fun _ => top₂ a H i) (fun _ _ => tops a h i) hd]
  rw [Asymptotic.const_le, Finset.sum_const, hc, nsmul_eq_mul, rebate,
    show top₁ a H i + top₂ a H i - 2 * d = (top₁ a H i - d) + (top₂ a H i - d) by ring,
    mul_comm (s.k : ℝ) D.len, mul_assoc D.len, ← mul_assoc a.ω]
  have hω := a.omega_pos
  have hD := D.len_pos
  gcongr <;> exact le_max_left ..

variable {x : W.Val (fun _ => 𝓞 K)}

theorem has_crop (i : Fin q) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : ∀ τ, W.HasResidue (((fun τ : s.B.H => piece J i τ.val) τ).focus a.all 0) x) :
    W.HasResidue ((crop J s i d).focus a.all 0) x := by
  rw [World.HasResidue, crop, Probe.focus_sup _ _ _ a.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (fun P => Probe.focus P a.all 0)
      (fun P Q => Probe.focus_sup P Q 0 a.mid_le),
    World.has_sup, World.has_sup']
  exact ⟨fun τ _ => hx' τ, hx.hasResidue_exact le_rfl⟩

end OAI.NumberTheory.Beal.QCalibration.Taper

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.Taper

open Calibration.Taper
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : QInput K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

open scoped Matrix

def packet (s : QInput K) (x : A) (τ : s.B.H) : A × Letter s.m :=
  (x, .inl (.inl (s.slot τ)))

def signal (j : A × Fin q) (τ : s.B.H) (b : Bool) (z : S.P.Assign) : 𝓞 K :=
  let i := packet s j.1 τ
  (S.P.stage.M *ᵥ ((S.P.leaf i).sig (z i b))) j.2

def tintWin (j : A × Fin q) (τ : s.B.H) (b : Bool) : Win K S.P.env :=
  Win.marker (S.P.angle.side b) (fun z => τ.val⁻¹ • signal S j τ b z)
    ((S.P.typed_proj (packet s j.1 τ) b).post
      (fun x => τ.val⁻¹ • (S.P.stage.M *ᵥ ((S.P.leaf _).sig x)) j.2))

def tint (H : ℝ) : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun j => Finset.univ.sup fun τ => Finset.univ.sup fun b =>
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) (ramp H j.2) 0

variable {L} {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}

theorem realizesProfile_signal {H : ℝ} (ht : W.Sees (tint S L H) z)
    (j : A × Fin q) (τ : s.B.H) (b : Bool) :
    L.RealizesProfile W (.full (S.P.angle.side b))
      ((S.P.angle.leaf S.band).up 0 (ramp H j.2))
      (fun i w => τ.val⁻¹ • signal S j τ b (z i w)) := by
  simp only [tint, World.sees_finset_sup, Win.sees_read, Band.lid_zero, Finset.mem_univ,
    forall_true_left] at ht
  exact (((ht.2 j).2 τ).2 b).2

variable (L) [L.WindowLaws]

private theorem low_le (j : A × Fin q) (τ : s.B.H) (b : Bool) :
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) S.top 0 ≤ S.newMarks.read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [Win.sees_read, Band.lid_zero]
  refine ⟨hz.assigns, ?_⟩
  simp only [S.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker, Finset.mem_univ, forall_true_left] at hz
  let x (k : Fin q) (i w) := τ.val⁻¹ • S.P.sig (packet s j.1 τ) b k (z i w)
  let D := S.P.angle.leaf S.band
  let c := Cut.full (S.P.angle.side b)
  have hx (k) : L.RealizesProfile W c (D.up 0 S.top) (x k) := ((hz.2 j.1).2 τ).2 b k
  have hs : L.RealizesProfile W c (D.up 0 S.top) (∑ k, (τ.val⁻¹ • S.P.stage.M j.2 k) • x k) :=
    .sum fun k _ => (hx k).smul (D.window_up ..).toRadial _
  refine hs.congr (.of_forall fun i => funext fun w => ?_)
  change _ = τ.val⁻¹ • signal S j τ b (z i w)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signal, Matrix.mulVec,
    dotProduct, Finset.smul_sum, smul_mul']
  rfl

theorem tint_ub [IsGalois ℚ K] (H : ℝ) :
    (tint S L H).UB (S.newMarks.read L)
      (Asymptotic.const L.U (∑ j : A × Fin q,
        S.P.angle.ω * charge S.P.angle S.band (s.k) H S.top j.2)) := by
  refine collect fun j => ?_
  rw [show S.P.angle.ω * charge S.P.angle S.band (s.k) H S.top j.2 =
      Fintype.card s.B.H * (Fintype.card Bool *
        (S.P.angle.ω * (S.P.angle.leaf S.band).len * max (ramp H j.2 - S.top) 0)) by
    rw [charge, Fintype.card_bool, QInput.k]
    norm_num; ring]
  refine collect_const fun τ => collect_const fun b => ?_
  rw [show S.P.angle.ω = (tintWin S j τ b).cut.J.mass from (S.P.angle.mass_side b).symm]
  refine ((tintWin _ _ _ _).read_ub_top L (le_max_right ..) ?_).mono le_rfl
    (low_le S L j τ b)
  intro r _
  simpa only [zero_div, add_zero] using
    sub_le_iff_le_add'.mp (le_max_left (ramp H j.2 - S.top) 0)

end OAI.NumberTheory.Beal.QCalibration.Taper

end
end
end
end

/- QTaper.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.Taper

open Calibration.Taper
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : QInput K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack S.P.angle S.band H N)

variable {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}
variable (h : 0 < H) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
  (ht : W.Sees (tint S L H) z)
include h hδ ht

theorem out (x : A) (k : Fin q) (τ : s.B.H) :
    W.HasResidue ((piece J k τ.val).focus S.P.angle.all 0)
      (fun n w => S.P.out (packet s x τ) k (z n w)) := by
  obtain ⟨ha,hb,hc⟩ := tops S.P.angle h k
  let sig (i b n w) := signal S (x,i) τ b (z n w)
  have leaf (i : Fin q) (b : Bool) := realizesProfile_signal S ht (x,i) τ b
  unfold Packet.out Stage.gate Stage.mul
  apply World.hasResidue_pointwise_sum
  intro i _
  apply World.hasResidue_pointwise_sum
  intro j _
  split_ifs with he he'
  · have hh := J.supply τ.val 1 (x := sig i false) (y := sig j true)
      (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
      (.inl (tops_feed S.P.angle h he))
    simp only [one_mul] at hh
    exact hh
  · exact J.supply τ.val S.P.stage.δ (x := sig i false) (y := sig j true)
      (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
      (.inr ⟨hδ,tops_wrap S.P.angle he'⟩)
  · exact World.hasResidue_zero

theorem primed (j : A × Fin q) (τ : s.B.H) :
    W.HasResidue ((piece J j.2 τ.val).focus S.P.angle.all 0)
      (fun n w => S.X j (z n w) (.inl (s.slot τ))) := by
  have hp := (piece_stable J h j.2 τ.val).focus S.P.angle.mid_le
  unfold State.X State.primed
  apply World.hasResidue_pointwise_sum
  intro x _
  exact (out S J h hδ ht x j.2 τ).smul hp (S.B j.1 x)

def endpoint (s : QInput K) (y : Fin 2) : Letter s.m := .inl (.inr y)

variable {U t : ℝ}

omit [NeZero N] h hδ ht in

private theorem cipher_gap (j : A × Fin q) (y : Fin 2)
    (reserve : ∀ i, i ≠ endpoint s y →
      W.HasTapMod S.P.angle.cut H N
        (fun n w => S.resp (.pure s U t) j (z n w) i))
    (k : XCoord s.m) :
    W.HasTapMod S.P.angle.cut H N (fun n w =>
      S.X j (z n w) (.inl k) - s.L k y * S.X j (z n w) (.inr y)) := by
  have ck := reserve (.inl (.inl k)) (by simp [endpoint])
  simp only [S.resp_pure, Sum.elim_inl, cipherVal, smul_eq_mul] at ck
  have rest : W.HasTapMod S.P.angle.cut H N (fun n w =>
      ∑ l ∈ Finset.univ.erase y, s.L k l * S.X j (z n w) (.inr l)) := by
    apply World.hasTapMod_pointwise_sum
    intro l hl
    have rl := reserve (.inl (.inr l)) (by simpa [endpoint] using Finset.mem_erase.mp hl |>.1)
    simp only [S.resp_pure, Sum.elim_inl, Sum.elim_inr] at rl
    exact rl.mul_left (s.L k l)
  refine (ck.add rest).congr (.of_forall fun n => funext fun w => ?_)
  simp only [Pi.add_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), ← sub_sub, sub_add_cancel]

theorem harvest (j : A × Fin q) {y : Fin 2} (hv : Aux s v y) {d : ℝ}
    (floor : W.HasTapMod S.P.angle.cut d 0
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint s y)))
    (reserve : ∀ i, i ≠ endpoint s y →
      W.HasTapMod S.P.angle.cut H N (fun n w => S.resp (.pure s U t) j (z n w) i)) :
    W.HasResidue ((crop J s j.2 d).focus S.P.angle.all 0)
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint s y)) := by
  simp only [S.resp_pure, endpoint, Sum.elim_inl, Sum.elim_inr] at floor ⊢
  refine has_crop J s _ floor fun τ => ?_
  refine has_piece_of_unit J h j.2 τ.val _ (hv.unit_slot τ) floor ?_
  let x (i : Coord s.m) (n w) := S.X j (z n w) i
  have hx : W.HasResidue ((piece J j.2 τ.val).focus S.P.angle.all 0)
      (x (.inl (s.slot τ)) - s.L (s.slot τ) y • x (.inr y)) :=
    (cipher_gap S j y reserve (s.slot τ)).hasResidue dvd_rfl (piece_le J h _ _)
  have hp : W.HasResidue ((piece J j.2 τ.val).focus S.P.angle.all 0) (x (.inl (s.slot τ))) :=
    primed S J h hδ ht j τ
  have hsub := hp.sub hx
  rw [sub_sub_cancel] at hsub
  exact hsub

end OAI.NumberTheory.Beal.QCalibration.Taper

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.Taper

open Calibration.Taper
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : QInput K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack S.P.angle S.band H N)

private theorem read_ask {m : ℕ} {f : S.P.Assign → 𝓞 K} :
    (S.ask f H m).read L = Read.tapMod S.P.angle.cut H m f := by
  rw [State.ask, Test.read_tap]
  rfl

variable {y : Fin 2} {U t : ℝ}
include J

theorem reserve_ub [IsGalois ℚ K]
    (h : 0 < H) (hv : Aux s v y) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    ((S.reserve a N H).read L).UB ((S.taps a).read L ⊔ tint S L H)
      (Asymptotic.const L.U (S.denom * S.resCost a N H -
        ∑ j : A × Fin q, S.P.angle.ω *
          rebate S.P.angle S.band (s.k) H (S.d j.1 + t) j.2)) := by
  intro a
  rw [S.reserve_eq, S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  simp only [Test.read_sum]
  refine collect fun j => ?_
  let f (i) (z) := S.resp a j z i
  let c := S.P.angle.cut
  have cm : S.P.angle.ω = c.J.mass := S.P.angle.mass_mid.symm
  have ft (i) : S.P.env.Typed c.I (f i) := S.P.typed _
  let d i := S.d j.1 + a.h i
  have free (i) : Read.tapMod c (d i) N (f i) ≤ (S.taps a).read L ⊔ tint S L H := by
    refine le_sup_of_le_left (Read.le_iff.mpr fun W z hz => ?_)
    exact World.sees_tapMod_of (ft i) hz.assigns
      (((State.sees_taps.mp hz).2 j i).dvd (dvd_zero _))
  have dh (i) : d i ≤ H := (hd _ _).2
  let k := endpoint s y
  refine last_rebate k ?_ ?_
  · intro i
    rw [read_ask, cm, ← mul_assoc]
    exact (Read.tapMod_grow (ft i) (dh i) (NeZero.ne N)).mono le_rfl (free i)
  intro R hR hothers
  let Q := crop J s j.2 (d k)
  have qfree : (Q.focus c.I 0).read (fun _ z => modO N (f k z)) ≤ R := by
    refine Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_read (by exact .of_forall fun _ => (ft k).post (modO N))]
    refine ⟨hz.assigns, ?_⟩
    obtain ⟨ht,hr⟩ := World.sees_sup.mp (hz.mono hR)
    exact harvest S J h hδ hr j hv ((State.sees_taps.mp ht).2 j k)
      (fun i hi => (State.sees_ask.mp (hz.mono (hothers i hi))).2)
  rw [read_ask, map_sub]
  refine ((Read.tapMod_upgrade_probe (Q := Q) (ft k) (dh k) (NeZero.ne N) dvd_rfl
    (crop_ge J s _ _) (crop_le J s h _ (dh k))).mono le_rfl
      (sup_le ((free k).trans hR) qfree)).weaken (sub_le_sub ?_ ?_)
  · rw [cm, mul_assoc]
  · exact rebate_le J s h _ (hd j.1 k).1

end OAI.NumberTheory.Beal.QCalibration.Taper

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.Taper

open Calibration.Taper
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : QInput K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K}
  {H : ℝ}

def gain (H t : ℝ) : ℝ :=
  2 * s.k * s.band.len * (S.top - (𝔼 x, S.d x) - t) -
    waste S.P.angle s.band (s.k) H S.top q

variable [Nonempty A]

private theorem total (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (t : ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω *
      charge S.P.angle S.band (s.k) H S.top j.2) -
    (∑ j : A × Fin q, S.P.angle.ω *
      rebate S.P.angle S.band (s.k) H (S.d j.1 + t) j.2)
    ≤ S.denom * (- gain S H t) := by
  let e : ℝ := s.k
  have eq : - gain S H t = 𝔼 x,
      (waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * (S.top - (S.d x + t))) := by
    rw [gain, Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_add_distrib]
    simp only [waste, State.band, Band.len_scale, e, Finset.expect_const Finset.univ_nonempty]
    rw [neg_sub, sub_sub]
  rw [eq, ← S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← mul_sub, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ramp_account S.P.angle S.band h hq hm (Nat.cast_nonneg _) (S.d x + t))
    S.P.angle.omega_pos.le

variable [IsGalois ℚ K] [JetAPI K] {y : Fin 2} {U t : ℝ}

omit [Fintype A] [Nonempty A] in
private theorem pack (L : ScaledModel v (H * S.κ)) (h : 0 < H) (hv : Aux s v y)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack S.P.angle S.band H N) := by
  have hk := mul_pos h S.κ_pos
  refine JetAPI.taper L hk hv.unram S.P.angle S.band ?_ H h ?_ N hN
  · rw [State.band, Band.hi_scale, Band.lo_scale, mul_left_comm (v.resPrime.val : ℝ)]
    exact mul_le_mul_of_nonneg_left hv.simple S.κ_pos.le
  · rw [State.band, Band.hi_scale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.large hk.le

theorem thermal (L : ScaledModel v (H * S.κ)) [L.WindowLaws]
    (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    L.testPrice.cost (S.oldMarks + S.taps a + S.reserve a N H) ≤
      L.testPrice.cost (S.marks + S.taps a) + S.denom * (S.resCost a N H - gain S H t) := by
  intro a
  apply L.testPrice_le_of_ub
  obtain ⟨J⟩ := pack S L h hv hN
  let R := (S.oldMarks + S.taps a).read L
  rw [Test.read_add]
  refine ((Read.UB.trans (reserve_ub S J h hv hδ hd)
    ((tint_ub S L H).sup_left _)).sup_left R |>.mono le_rfl ?_).weaken ?_
  · simp only [State.marks, Test.read_add, R]
    exact sup_le
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  · rw [← map_add, Asymptotic.const_le, sub_add, mul_sub]
    linear_combination total S h hq hm t

end OAI.NumberTheory.Beal.QCalibration.Taper

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration
open Calibration.Taper
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.PriceSystem K)

namespace Taper

variable {s : QInput K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A)
    {v : FinPlace K} {y : Fin 2} {U t H : ℝ}

private theorem cold (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    O.C.cost (S.oldMarks + S.taps a + S.reserve a N H) / S.denom ≤
      O.C.cost (S.marks + S.taps a) / S.denom
      + (S.resCost a N H - gain S H t)
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom) := by
  intro a
  let W := O.W v (H * S.κ)
  have hk := mul_pos h S.κ_pos
  let R := S.oldMarks + S.taps a + S.reserve a N H
  let M := S.marks + S.taps a
  have hR : R.Pure := (Test.all_add ..).mpr
    ⟨(Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps a).pure⟩,
      (S.reserve_taps a N H).pure⟩
  have hM : M.Pure := (Test.all_add ..).mpr ⟨S.marks_pure, (S.taps_taps a).pure⟩
  have hf : R.fee = S.oldMarks.fee := by
    simp only [R, map_add, (S.taps_taps a).fee, (S.reserve_taps a N H).fee, add_zero]
  have hw : W.cost R ≤ W.cost M + S.denom * (S.resCost a N H - gain S H t) := by
    unfold W
    refine TestPrice.transferLE (O.W_transfer v hk) (fun oracle => oracle.cost R) (fun oracle => oracle.cost M + S.denom * (S.resCost a N H - gain S H t)) (TestPrice.Aff.cost R) (TestPrice.Aff.add (id (TestPrice.Aff.cost M)) (id (TestPrice.Aff.const (S.denom * (S.resCost a N H - gain S H t))))) ?_
    intro L
    exact thermal S L h hq hm hv hδ hN hd
  have hp := O.pf_single v hk hR
  rw [hf] at hp
  have p := S.denom_pos hq
  rw [div_le_iff₀ p, add_mul, add_mul, div_mul_cancel₀ _ p.ne',
    mul_assoc (H / _), div_mul_cancel₀ _ p.ne']
  linear_combination hp + hw + O.dom v hk hM

end Taper

open Taper

theorem taper (s : QInput K) : Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := exists_aux s
  refine ⟨v.resPrime.val, v.resPrime.property.ne_zero, ?_⟩
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n (s.k), Rate.big_r s.band.len]
    with g hold hw he hlen D hD hp q A _ _ S ε U t hε hr hδ ht htU hU
  intro a H
  have : NeZero (D^2) := ⟨pow_ne_zero _ hD⟩
  have hpδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ := by
    obtain ⟨n,hn⟩ := hδ
    exact hv.radical n _ ((Nat.cast_dvd_cast hp).trans hn)
  have hd (x : A) (i) : S.d x + a.h i ∈ Set.Icc 0 H := by
    have hi : a.h i ∈ Set.Icc 0 (g.r 12000) := by
      rcases i with (i|i)|i
      · exact ⟨ht.trans htU, hU⟩
      · exact ⟨ht, htU.trans hU⟩
      · exact ⟨le_rfl,(g.r_pos _).le⟩
    constructor
    · exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.zero g) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hr.d_bounds x).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (hr.d_bounds x).2)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) hi.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) hi.2))) (Eq.refl true)
    · exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hr.d_bounds x).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (hr.d_bounds x).2)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) hi.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) hi.2))) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)) (Eq.refl true)
  have err : waste S.P.angle s.band (s.k) H S.top q
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom)
      ≤ g.r (-10000) := by
    unfold waste
    exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (s.k)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (s.k) (g.n 1) he))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlen) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.add (Rate.Ladder.Fits.div (Rate.Ladder.Fits.div (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 10000000) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (g.n 10000000) q hr.q_lo))) (Rate.Ladder.Fits.lit g 2)) (Rate.Ladder.Fits.div (Rate.Ladder.Fits.sq (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top)))) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 2) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true))))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 6) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true))))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.div (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hw)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 9999999) (Eq.refl true)) (hold S hr hε)))) (Rate.Ladder.Fits.home g (Int.negSucc 9999) (Eq.refl true)) (Eq.refl true)
  have est := cold O S (g.r_pos 500000) hr.q_pos hr.top_pos.le hv hpδ
    (pow_dvd_pow_of_dvd hp 2) hd
  dsimp only [QCalibration.Taper.gain] at est
  linear_combination est + err

end OAI.NumberTheory.Beal.QCalibration

end
end
end
end

/- QPolar.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.PolarAux
open ProbeCalculus Cone Spectral
open Matrix NumberField Real Module

variable {K : Type} [Field K] [NumberField K] {s : QInput K}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} {A : Env X}

structure Row (s : QInput K) (A : Env X) where
  c : Cut
  sig : X → Letter s.m → 𝓞 K
  typed : A.Typed c.I sig
  d : ℝ
  U : ℝ
  t : ℝ
  H : ℝ
  T : Trans s
  m : ℕ
  M : ℕ
  ht : 0 ≤ t
  hU : t ≤ U
  hH : d + U ≤ H
  hM : M ≠ 0
  hm : m * T.N ∣ M

namespace Row

variable (r : Row s A)

section

def ans (a : Act K s.m) (x : X) : Letter s.m → 𝓞 K :=
  a.mat *ᵥ r.sig x

def fwd := Act.pure s r.U r.t
def bwd := Act.neg s r.U r.t r.T

section
variable [Finite X] [Nonempty X]

def taps (a : Act K s.m) (h : Letter s.m → ℝ) (m : ℕ) : Read L (fun _ => A) :=
  Finset.univ.sup fun i => Read.tapMod r.c (h i) m (fun x => r.ans a x i)

def path (a : Act K s.m) : Read L (fun _ => A) :=
  r.taps a (fun i => r.d + a.h i) 0

def endpt (a : Act K s.m) (m : ℕ) : Read L (fun _ => A) :=
  r.path a ⊔ r.taps a (fun _ => r.H) m

end

def price (a : Act K s.m) (m : ℕ) : ℝ :=
  ∑ i, r.c.J.mass * ((r.H - (r.d + a.h i)) * (finrank ℚ K * log m))

end

lemma trans_eq (x : X) (i : Fin 2) :
    r.ans r.bwd x (.inl (.inr i)) =
      r.T.N * r.ans r.fwd x (.inl (.inr i)) +
        ∑ j, r.T.A i j * r.ans r.fwd x (.inl (.inl j)) := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inl]
  simp only [mulVec, r.T.row, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]

lemma z_eq (x : X) (i : Coord s.m) :
    r.ans r.fwd x (.inr i) = r.ans r.bwd x (.inr i) := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, Sum.elim_inr]

def hybrid (x : X) (i : Letter s.m) : 𝓞 K :=
  match i with
  | .inl (.inr _) => r.ans r.bwd x i
  | _ => r.ans r.fwd x i

lemma fwd_unit : IsUnit r.fwd.mat := Act.pure_unit ..
lemma bwd_unit : IsUnit r.bwd.mat := Act.neg_unit ..

lemma typed_ans (a : Act K s.m) (i : Letter s.m) :
    A.Typed r.c.I (fun x => r.ans a x i) :=
  r.typed.post (fun v => (a.mat *ᵥ v) i)

lemma typed_hybrid (i : Letter s.m) :
    A.Typed r.c.I (fun x => r.hybrid x i) := by
  rcases i with ((i | i) | i) <;> exact r.typed_ans _ _

def mult : Letter s.m → ℕ
  | .inl (.inr _) => r.T.N
  | _ => 1

lemma mult_dvd (i : Letter s.m) : r.mult i ∣ r.T.N := by
  rcases i with ((i | i) | i) <;> simp [mult]

lemma bwd_h (i : Letter s.m) : r.bwd.h i = -r.fwd.h i := Act.neg_h ..

lemma fwd_h (i : Letter s.m) : r.fwd.h i ∈ Set.Icc 0 r.U :=
  Act.pure_h_mem _ r.ht r.hU _

section

open World

variable {W : World L} {x : W.Val (fun _ => X)}

lemma has_trans (i : Fin 2) {t : ℝ} {m : ℕ}
    (hy : W.HasTapMod r.c t m
      (fun k w => r.ans r.fwd (x k w) (.inl (.inr i))))
    (hc : ∀ j, W.HasTapMod r.c t 0
      (fun k w => r.ans r.fwd (x k w) (.inl (.inl j)))) :
    W.HasTapMod r.c t (m * r.T.N) (fun k w => r.ans r.bwd (x k w) (.inl (.inr i))) := by
  simp only [r.trans_eq]
  exact (hy.natCast_mul _).add
    (hasTapMod_pointwise_sum fun j _ => ((hc j).dvd (dvd_zero _)).mul_left _)

lemma basis_change {a : Act K s.m} (ha : IsUnit a.mat) {t : ℝ} {m : ℕ}
    (h : ∀ i, W.HasTapMod r.c t m (fun k w => r.ans a (x k w) i))
    (b : Act K s.m) (i : Letter s.m) :
    W.HasTapMod r.c t m (fun k w => r.ans b (x k w) i) :=
  hasTapMod_mulVec b.mat ((hasTapMod_mulVec_iff ha).mp h) i

lemma recover {t : ℝ}
    (h : ∀ i, W.HasTapMod r.c t 0 (fun k w => r.hybrid (x k w) i))
    (a : Act K s.m) (i : Letter s.m) :
    W.HasTapMod r.c t 0 (fun k w => r.ans a (x k w) i) := by
  refine r.basis_change r.fwd_unit ?_ a i
  rintro ((j | j) | j)
  · exact h (.inl (.inl j))
  · have hj := h (.inl (.inr j))
    simp only [hybrid, r.trans_eq] at hj
    apply HasTapMod.of_mul (a := (r.T.N : 𝓞 K)) _ (by exact_mod_cast r.T.pos.ne')
    have hc := hasTapMod_pointwise_sum (s := Finset.univ)
      (fun k _ => (h (.inl (.inl k))).mul_left (r.T.A j k))
    simp only [hybrid] at hc
    refine (hj.sub hc).congr (.of_forall fun _ => funext fun _ => ?_)
    exact add_sub_cancel_right ..
  · exact h (.inr j)

end

variable [Finite X] [Nonempty X]
open World

def bundle (i : Letter s.m) (d y z : ℝ) : Read L (fun _ => A) :=
  Read.tapMod r.c d 0 (fun x => r.hybrid x i) ⊔
    Read.tapMod r.c y r.m (fun x => r.ans r.bwd x i) ⊔
    Read.tapMod r.c z (r.m * r.mult i) (fun x => r.ans r.bwd x i)

variable [Fact (¬ CountableInterFilter u.toFilter)] {W : World L} {x : W.Val (fun _ => X)}

lemma sees_bundle (ha : W.Assigns (fun _ => A) x) {i : Letter s.m} {d y z : ℝ} :
    W.Sees (r.bundle i d y z) x ↔
      W.HasTapMod r.c d 0 (fun k w => r.hybrid (x k w) i) ∧
      W.HasTapMod r.c y r.m (fun k w => r.ans r.bwd (x k w) i) ∧
      W.HasTapMod r.c z (r.m * r.mult i) (fun k w => r.ans r.bwd (x k w) i) := by
  simp only [bundle, sees_sup, sees_tapMod (r.typed_hybrid _), sees_tapMod (r.typed_ans _ _),
    ha, true_and, and_assoc]

lemma sees_taps (ha : W.Assigns (fun _ => A) x)
    {a : Act K s.m} {t : Letter s.m → ℝ} {m : ℕ} :
    W.Sees (r.taps a t m) x ↔
      ∀ i, W.HasTapMod r.c (t i) m (fun k w => r.ans a (x k w) i) := by
  simp [taps, sees_finset_sup, sees_tapMod (r.typed_ans _ _), ha]

lemma bundle_fwd (i : Letter s.m) :
    r.bundle (L := L) i (r.d + r.fwd.h i) r.H (r.d + r.U) ≤ r.endpt r.fwd r.m := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [endpt, path, sees_sup, r.sees_taps ha, r.sees_taps ha] at hx
  obtain ⟨hp, hm⟩ := hx
  have hz := r.basis_change r.fwd_unit hm r.bwd i
  rw [r.sees_bundle ha]
  have hc (j) : W.HasTapMod r.c (r.d + r.U) 0
      (fun k w => r.ans r.fwd (x k w) (.inl (.inl j))) :=
    hp (.inl (.inl j))
  refine ⟨?_, hz, ?_⟩
  · rcases i with ((i | i) | i)
    · exact hp _
    · have hi := r.has_trans i (hp _) (fun j => (hc j).mono (add_le_add le_rfl r.hU))
      rw [zero_mul] at hi
      exact hi
    · exact hp _
  · rcases i with ((i | i) | i)
    · simpa [mult] using hz.mono r.hH
    · exact r.has_trans i ((hm _).mono r.hH) hc
    · simpa [mult] using hz.mono r.hH

lemma bundle_bwd (i : Letter s.m) :
    r.bundle (L := L) i (r.d + r.bwd.h i) (r.d + r.bwd.h i) (r.d + r.bwd.h i) ≤ r.path r.bwd := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [path, r.sees_taps ha] at hx
  rw [r.sees_bundle ha]
  refine ⟨?_, (hx _).dvd (dvd_zero _), (hx _).dvd (dvd_zero _)⟩
  rcases i with ((i | i) | i)
  · refine r.basis_change r.bwd_unit ?_ r.fwd (.inl (.inl i))
    intro j
    apply (hx j).mono
    rw [r.bwd_h, r.bwd_h]
    exact add_le_add le_rfl (neg_le_neg (r.fwd_h j).2)
  · exact hx _
  · simp only [hybrid, r.z_eq]
    exact hx _

def hi (i : Letter s.m) : ℝ :=
  r.d + (r.H - (r.d + r.fwd.h i)) / 2

def lo (i : Letter s.m) : ℝ :=
  r.d + (r.U - r.fwd.h i) / 2

def mid : Read L (fun _ => A) :=
  Finset.univ.sup fun i => r.bundle i r.d (r.hi i) (r.lo i)

lemma interp_mid :
    Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) (r.mid (L := L)) := by
  refine (Read.interp_finset_sup ?_).mono
    (Finset.sup_le fun i _ => r.bundle_fwd i)
    (Finset.sup_le fun i _ => r.bundle_bwd i) le_rfl
  intro i _
  exact ((Read.interp_tapMod (r.typed_hybrid _) (by rw [r.bwd_h]; ring)).sup
    (Read.interp_tapMod (r.typed_ans _ _) (by rw [r.bwd_h, hi]; ring))).sup
    (Read.interp_tapMod (r.typed_ans _ _) (by rw [r.bwd_h, lo]; ring))

omit [Fact (¬ CountableInterFilter u.toFilter)] in
lemma bundle_le_mid (i : Letter s.m) :
    r.bundle i r.d (r.hi i) (r.lo i) ≤ r.mid (L := L) :=
  Finset.le_sup (f := fun i => r.bundle i r.d (r.hi i) (r.lo i)) (Finset.mem_univ i)

lemma base_le_mid (a : Act K s.m) (m : ℕ) (i : Letter s.m) :
    Read.tapMod r.c r.d m (fun x => r.ans a x i) ≤ r.mid (L := L) := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tapMod_of (r.typed_ans _ _) hx.assigns ?_
  refine (r.recover ?_ a i).dvd (dvd_zero _)
  intro j
  exact ((r.sees_bundle hx.assigns).mp (hx.mono (r.bundle_le_mid j))).1

def testPrice (i : Letter s.m) : ℝ :=
  r.c.J.mass * ((r.H - r.d) * (finrank ℚ K * log r.M)) -
  (r.c.J.mass * ((r.H - (r.d + r.fwd.h i)) * (finrank ℚ K * log r.m)) +
    r.c.J.mass * ((r.U - r.fwd.h i) * (finrank ℚ K * log (r.mult i)))) / 2

lemma ub_letter (i : Letter s.m) :
    (Read.tapMod r.c r.H r.M (fun x => r.ans r.bwd x i)).UB
      (r.mid (L := L)) (Asymptotic.const u (r.testPrice i)) := by
  obtain ⟨hl, hu⟩ := r.fwd_h i
  have hH := r.hH
  have hlo : r.d ≤ r.lo i := by rw [lo]; linarith
  have hmid : r.lo i ≤ r.hi i := by rw [lo, hi]; linarith
  have hhi : r.hi i ≤ r.H := by rw [hi]; linarith
  have hd : r.m * r.mult i ∣ r.M := (mul_dvd_mul_left _ (r.mult_dvd i)).trans r.hm
  have hd' : r.m ∣ r.M := (dvd_mul_right ..).trans hd
  have t := r.typed_ans r.bwd i

  have raise₁ := Read.tapMod_upgrade (L := L) t hlo r.hM hd
  have raise₂ := Read.tapMod_upgrade (L := L) t hmid r.hM hd'
  have raise₃ := Read.tapMod_grow (L := L) t hhi r.hM
  have raise := raise₃.trans (raise₂.trans (raise₁.sup_right _))
  refine (raise.mono le_rfl ?_).weaken ?_
  · have hmid := r.bundle_le_mid (L := L) i
    rw [bundle, sup_le_iff, sup_le_iff] at hmid
    exact sup_le (sup_le (r.base_le_mid _ _ _) hmid.2) hmid.1.2
  have hn : (r.m : ℝ) * r.mult i ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero r.hM hd
  rw [← map_add, ← map_add, Asymptotic.const_le,
    Nat.cast_mul, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  apply le_of_eq
  unfold lo hi testPrice
  ring

lemma ub_mid :
    (r.endpt .idle r.M).UB (r.mid (L := L)) (Asymptotic.const u (∑ i, r.testPrice i)) := by
  have hu : (r.taps r.bwd (fun _ => r.H) r.M).UB
      (r.mid (L := L)) (Asymptotic.const u (∑ i, r.testPrice i)) := by
    rw [map_sum]
    exact (Read.ub_finset_sup fun i _ => r.ub_letter i).mono le_rfl
      (Finset.sup_le fun _ _ => le_rfl)
  refine (hu.sup_left (r.path .idle)).mono (sup_le_sup le_rfl ?_) (sup_le ?_ le_rfl)
  · refine Read.le_iff.mpr fun W x hx => ?_
    have ha := hx.assigns
    rw [r.sees_taps ha] at hx ⊢
    exact r.basis_change r.bwd_unit hx _
  · unfold path taps
    refine Finset.sup_le fun i _ => ?_
    simp only [Act.idle, add_zero]
    exact r.base_le_mid _ _ _

omit [Finite X] [Nonempty X] in
lemma sum_testPrice :
    ∑ i, r.testPrice i =
      r.price .idle r.M -
        (r.price r.fwd r.m +
          r.c.J.mass * ((r.U - r.t) * 2 * finrank ℚ K * log r.T.N)) / 2 := by
  simp only [testPrice, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    price, Act.idle, add_zero]
  congr 3
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [mult, fwd, Act.pure, Act.xOnly, pureH]
  ring

theorem polar :
    ∃ S : Read L (fun _ => A),
      Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) S ∧
      (r.endpt .idle r.M).UB S
        (Asymptotic.const u (r.price .idle r.M -
          (r.price r.fwd r.m + r.c.J.mass * ((r.U - r.t) * 2 * finrank ℚ K * log r.T.N)) / 2)) := by
  rw [← r.sum_testPrice]
  exact ⟨_, r.interp_mid, r.ub_mid⟩

end Row
end OAI.NumberTheory.Beal.QCalibration.PolarAux

end
end

 
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration
open ProbeCalculus Cone WindowPrice Spectral PolarAux
open Real Module OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

lemma aggregate {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J : Type} [Fintype J] {P Q R : J → Read L (fun _ => A)} {f : J → ℝ}
    (h : ∀ j, ∃ S, Read.Interp (1 / 2) (P j) (Q j) S ∧
      (R j).UB S (Asymptotic.const u (f j)))
    (B : Read L (fun _ => A)) :
    (B ⊔ Finset.univ.sup R).cost ≤
      (1 / 2 : ℝ) • (B ⊔ Finset.univ.sup P).cost +
      (1 / 2 : ℝ) • (B ⊔ Finset.univ.sup Q).cost +
      Asymptotic.const u (∑ j, f j) := by
  choose S hI hU using h
  rw [map_sum]
  refine ((Read.ub_finset_sup fun j _ => hU j).sup_left B).cost.trans ?_
  apply add_le_add _ le_rfl
  have hm := ((Read.interp_refl _ B).sup (Read.interp_finset_sup (d := Finset.univ)
    fun j _ => hI j)).cost (by constructor <;> norm_num)
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hm

lemma normalize {x y z p q d b : ℝ} (hd : 0 < d)
    (h : x ≤ (1 / 2) * y + (1 / 2) * z + (d * p - (d * q + d * b) / 2)) :
    2 * (x / d - p) + b ≤ (y / d - q) + z / d := by
  field_simp
  linarith

lemma polar_lab (s : QInput K) (L : ScaledModel v κ) [L.WindowLaws] :
    Polar s L.testPrice := by
  intro q hq A _ _ S U t T m M H ht hU hH hM hm
  let r (j : A × Fin q) : Row s S.P.env := {
    c := S.P.angle.cut
    sig := S.primed j
    typed := S.P.typed _
    d := S.d j.1
    U, t, T, m, M, H, ht, hU, hM, hm
    hH := hH j.1
  }
  have path (a) : (S.taps a).read L = Finset.univ.sup fun j => (r j).path a := by
    simp only [S.taps_eq, Test.read_sum, State.ask, Test.read_tap]
    rfl
  have endpt (a) (n) : (S.oldMarks + S.taps a + S.reserve a n H).read L =
      S.oldMarks.read L ⊔ Finset.univ.sup fun j => (r j).endpt a n := by
    simp only [Test.read_add, path, S.reserve_eq, Test.read_sum, State.ask, Test.read_tap]
    rw [sup_assoc, ← Finset.sup_sup]
    rfl
  have price (a) (n) : S.denom * S.resCost a n H = ∑ j, (r j).price a n := by
    simp only [S.denom_mul_resCost, Row.price, r, Angle.cut_J, Angle.mass_mid]
  unfold State.resNet State.cost
  refine normalize (S.denom_pos (NeZero.pos _)) ?_
  rw [price, price, ← S.sum_j_const, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← S.P.angle.mass_mid]
  apply (Asymptotic.const_le (u := L.U)).mp
  rw [map_add, map_add, Asymptotic.const_mul, Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice, endpt, endpt, Test.read_add, path]
  exact aggregate (fun j => (r j).polar) _

theorem polar [Profiles] (s : QInput K) (P : PriceSystem K) :
    Polar s P.C := by
  intro q hq A _ _ S U t T m M H ht hU hH hM hm
  refine TestPrice.transferLE (PriceSystem.C_transfer P) (fun oracle => 2 * S.resNet oracle Act.idle M H + (U - t) * 2 * ↑(finrank ℚ K) * log ↑T.N) (fun oracle => S.resNet oracle (Act.pure s U t) m H + S.cost oracle (S.oldMarks + S.taps (Act.neg s U t T))) (TestPrice.Aff.add (id (TestPrice.Aff.const_mul 2 (id (TestPrice.Aff.sub (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.oldMarks + S.taps Act.idle + S.reserve Act.idle M H))) S.denom)) (id (TestPrice.Aff.const (S.resCost Act.idle M H))))))) (id (TestPrice.Aff.const ((U - t) * 2 * ↑(finrank ℚ K) * log ↑T.N)))) (TestPrice.Aff.add (id (TestPrice.Aff.sub (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.oldMarks + S.taps (Act.pure s U t) + S.reserve (Act.pure s U t) m H))) S.denom)) (id (TestPrice.Aff.const (S.resCost (Act.pure s U t) m H))))) (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.oldMarks + S.taps (Act.neg s U t T)))) S.denom))) ?_
  intro L
  exact polar_lab s L S U t T m M H ht hU hH hM hm

end OAI.NumberTheory.Beal.QCalibration

end
end
end
