import Conjectures.Erdos.Oai14Beal.JetBoundsPart04
import Conjectures.Erdos.P364.Branches
import Conjectures.Erdos.P364.SpectralData

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QMarker.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open scoped Classical
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : QInput K}
variable {b : Budget v.resPrime}

variable {I : Sector}

variable (F : Fold v.resPrime s.band)

namespace Frame

variable (T : Frame L P b)

def qEntry (i : s.Rows) (k) : (s.Rows → b.alphabet K) →+ T.X k :=
  (T.lit k).comp (Pi.evalAddMonoidHom _ i)

def qMark (I : Sector) (j : ℕ) (g : Band → Strip b) :
    BProbe L I (fun _ => s.Rows → b.alphabet K) :=
  F.parts.sup fun D =>
    (F.shifts D).sup fun m =>
      Finset.univ.sup fun τ : s.B.H =>
        (T.jet I (branch v m τ.val) j (g D)).pull (T.qEntry (s.slot τ))

theorem qMark_le {j : ℕ} {g : Band → Strip b} {Q} :
    T.qMark F I j g ≤ Q ↔
      ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, ∀ τ,
        (T.jet I (branch v m τ.val) j (g D)).pull (T.qEntry (s.slot τ)) ≤ Q := by
  simp [qMark, Finset.sup_le_iff]

end Frame

namespace Fold

def qGroup (D : Band) (i : s.Rows) : Finset (ℕ × s.B.H) :=
  ((F.shifts D) ×ˢ Finset.univ).filter fun k => s.slot k.2 = i

theorem qGroup_mem {D : Band} {i : s.Rows} {k} :
    k ∈ F.qGroup D i ↔ k.1 ∈ F.shifts D ∧ s.slot k.2 = i := by simp [qGroup]

set_option maxHeartbeats 1200000 in
theorem qGroup_card [IsGalois ℚ K] (D : Band) :
    ∑ i, ((F.qGroup D i).card : ℝ) =
      (F.shifts D).card * (s.k : ℝ) := by
  simpa [qGroup, QInput.k] using
    Finset.sum_fiberwise ((F.shifts D) ×ˢ Finset.univ)
      (fun k => s.slot k.2) (fun _ => (1:ℝ))

def qChannel (s : QInput K) (v : FinPlace K) (k : ℕ × s.B.H) : Slot v.resPrime K :=
  branch v k.1 k.2.val

theorem qChannel_inj (s : QInput K) (v : FinPlace K) : Function.Injective (qChannel s v) :=
  fun _ _ he =>
    let h := congrArg Prod.fst he
    Prod.ext h (Subtype.ext (emb_inj v (congrArg Prod.snd he)))

def qCollisions (P : Prism v.resPrime K) (D : Band) (i : s.Rows) : ℝ :=
  letI : LinearOrder (ℕ × s.B.H) := IsWellOrder.linearOrder WellOrderingRel
  P.contacts (F.qGroup D i) (qChannel s v)

def qLoss (P : Prism v.resPrime K) : ℝ :=
  ∑ D ∈ F.parts, D.width * ∑ i, F.qCollisions P D i

theorem qLoss_nonneg (P : Prism v.resPrime K) : 0 ≤ F.qLoss P := by
  let : LinearOrder (ℕ × s.B.H) := IsWellOrder.linearOrder WellOrderingRel
  exact Finset.sum_nonneg fun D _ => mul_nonneg D.width_pos.le
    (Finset.sum_nonneg fun i _ => P.contacts_nonneg (F.qGroup D i) (qChannel s v))

end Fold

namespace Frame

variable (T : Frame L P b)

def qBatch (I : Sector) (j : ℕ) (g : Band → Strip b) (D : Band) (i : s.Rows) :
    BProbe L I T.X :=
  T.joint I j (F.qGroup D i) (Fold.qChannel s v) (g D)

theorem qRegroup (I : Sector) (j : ℕ) (g : Band → Strip b) :
    T.qMark F I j g =
      Finset.univ.sup fun i =>
        ((F.parts.sup (fun D => T.qBatch F I j g D i)).pull T.lit).pull
          (fun _ => Pi.evalAddMonoidHom _ i) := by
  apply eq_of_forall_ge_iff
  intro Q
  simp only [qMark_le, pull_pull, qBatch, joint, pull_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, F.qGroup_mem]
  constructor
  · rintro h _ D hd ⟨m,τ⟩ ⟨hm, rfl⟩
    exact h D hd m hm τ
  · exact fun h D hd m hm τ => h _ D hd (m, τ) ⟨hm, rfl⟩

end Frame

namespace Fold

structure qActive (P : Prism v.resPrime K) (j : ℕ) (g : Band → Strip b)
    (t x : ℝ) (hx : 0 < x) : Prop where
  pos : 0 ≤ t
  shifts_ok D : D ∈ F.parts → ∀ m ∈ F.shifts D, m ≤ b.shifts
  flat D : D ∈ F.parts → (g D).Flat (D.scale x hx) t
  high D : D ∈ F.parts → ∀ i, (g D).High (D.scale x hx) ((j:ℝ)^2 * F.qCollisions P D i)

theorem qEventually_active (P : Prism v.resPrime K) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ t in atTop, ∀ᶠ b in ample v.resPrime,
      F.qActive P j (fun D => Strip.rect b (D.scale x hx) t) t x hx := by
  have h : ∀ᶠ t in atTop, ∀ D ∈ F.parts, ∀ i,
      (j:ℝ)^2 * F.qCollisions P D i / (D.scale x hx).lo ≤ t := by
    simp only [eventually_all_finset]
    exact fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 0, h] with t ht h
  have flat : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts,
      (Strip.rect b (D.scale x hx) t).Flat (D.scale x hx) t :=
    (eventually_all_finset _).mpr fun _ _ => ample_rect _ _ ht
  have sh : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts := by
    simp only [eventually_all_finset]
    exact fun _ _ _ _ => ample_shifts ..
  filter_upwards [sh, flat] with b hsh hf
  refine ⟨ht, hsh, hf, fun D hd i => ⟨(hf D hd).onBand, fun r hr => ?_⟩⟩
  rw [(hf D hd).of_mem hr]
  exact ((div_le_iff₀' (D.scale x hx).pos).mp (h D hd i)).trans
    (mul_le_mul_of_nonneg_right hr.1 ht)

end Fold

variable {F} {j : ℕ} {g : Band → Strip b} {t x : ℝ} {hx : 0 < x}

namespace Fold.qActive
variable (a : F.qActive P j g t x hx)
include a

theorem qSeparated : (F.parts : Set Band).Pairwise fun D E => Disjoint (g D) (g E) :=
  fun D hd E he ne =>
    (a.flat D hd).onBand.disjoint (a.flat E he).onBand
      (Set.disjoint_left.mpr fun _ hr hr' =>
        Set.disjoint_left.mp (F.disjoint hd he ne)
          ((D.mem_scale _ _).mp hr) ((E.mem_scale _ _).mp hr'))

theorem qBound (D) (hd : D ∈ F.parts) :
    g D ≤ Strip.rect b ((base v.resPrime s.band).scale x hx) t := by
  refine (Strip.le_rect a.pos).mpr ⟨(a.flat D hd).onBand.mono ?_, (a.flat D hd).ceil⟩
  exact fun _ hr => (Band.mem_scale ..).mpr (F.sub D hd ((D.mem_scale ..).mp hr))

theorem qSimple : (F.parts.sup g).Simple := by
  refine ⟨(base v.resPrime s.band).scale x hx, ?_,
    ((Strip.le_rect a.pos).mp (Finset.sup_le a.qBound)).1⟩
  exact mul_left_comm ..

end Fold.qActive

namespace Frame

variable (T : Frame L P b)
variable (a : F.qActive P j g t x hx)
include a

theorem qSum_batch (I : Sector) :
    (T.qMark F I j g).cap = ∑ D ∈ F.parts, ∑ i, (T.qBatch F I j g D i).cap := by
  rw [qRegroup, cap_tuple, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have le (D) (_ : D ∈ F.parts) : T.qBatch F I j g D i ≤ T.F I (g D) :=
    T.joint_le _ _ _ _ _
  rw [T.cap_lit a.qSimple (T.le_F_sup _ _ le)]
  exact T.additive_split _ _ le a.qSeparated

theorem qCap_batch (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (D) (hd : D ∈ F.parts) (i : s.Rows) :
    (T.qBatch F I j g D i).cap =
      (j:ℝ) * (F.qGroup D i).card * (D.len * t : ℝ)
      - ((j:ℝ)^2 / x) * (D.width * F.qCollisions P D i) := by
  let : LinearOrder (ℕ × s.B.H) := IsWellOrder.linearOrder WellOrderingRel
  have high : (g D).High (D.scale x hx)
      ((j:ℝ)^2 * P.contacts (F.qGroup D i) (Fold.qChannel s v)) :=
    a.high D hd i
  rw [qBatch, T.cap_joint I
      (fun k hk => a.shifts_ok D hd _ ((F.qGroup_mem).mp hk).1)
      (Fold.qChannel_inj s v).injOn hj₀ hj high,
    (a.flat D hd).area, Band.len_scale, Band.width_scale, Fold.qCollisions]
  ring

theorem qCap_mark [IsGalois ℚ K] (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2) :
    (T.qMark F I j g).cap =
      (j:ℝ) * s.k * s.band.len * t - ((j:ℝ)^2 / x) * F.qLoss P := by
  rw [T.qSum_batch a, ← F.sum_len', Finset.mul_sum, Finset.sum_mul, Fold.qLoss,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D hd => ?_
  simp_rw [T.qCap_batch a I hj₀ hj D hd]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, F.qGroup_card,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end Frame
end OAI.NumberTheory.Beal.Jets

end
end
end
end

/- QLeaf.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Filter Profile
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

namespace ScaledModel
abbrev qOverlapCoords (s : QInput K) := s.Rows ⊕ Fin 2

structure QLeafPack (L : ScaledModel v κ) (hk : 0 < κ) (s : QInput K)
    (I : Sector) (t loss : ℝ) where
  N : ℕ
  [ne : NeZero N]
  probe : Probe L.series I (fun _ => s.Rows → ModO K N)
  floor : Probe.tap 0 ≤ probe
  cap : probe.cap 0 = Asymptotic.const L.U (I.mass *
    (s.k * s.band.len * t - 2 * loss))
  supply {W : World L.series} (x : s.Rows → W.Val (fun _ => 𝓞 K))
      (htyped : ∀ i, W.Typed I (x i)) (hfloor : ∀ i, W.At 0 (x i))
      (hp : W.Has probe (fun i w j => modO N (x j i w))) (τ : s.B.H) :
    L.RealizesProfile W (.full I) ((s.band.scale (κ/2) (by positivity)).up 0 t) (τ.val⁻¹ • x (s.slot τ))

instance instQLeafNe : OAI.fieldType (@QLeafPack.ne) := @QLeafPack.ne

structure QFlagOverlap (L : ScaledModel v κ) (hk : 0 < κ) (s : QInput K)
    (c : Cut) (d U₀ U loss : ℝ) (N : ℕ) [NeZero N] where
  probe : Probe L.series c.J (fun _ => qOverlapCoords s → ModO K N)
  floor : Probe.tap (up d) ≤ probe
  ceil : probe ≤ Probe.tap (up (d + U))
  le_cap : Asymptotic.const L.U (c.J.mass *
    (s.k * (2 * s.band.len * U₀ + (s.flag v).psi s.band +
        2 * s.band.width * s.δ v) -
      s.band.width * s.rel v -
      4 * loss)) ≤ probe.cap (up d)
  by_marker {W : World L.series} (x : qOverlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (feed : ∀ τ : s.B.H, L.Feeds W c ⟨τ.val, s.band.scale κ hk⟩ (d+U) (x (.inl (s.slot τ)))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))
  by_taps {W : World L.series} (x : qOverlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (cipher : ∀ i, W.HasTapMod c (d+U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
      (alpha : W.HasTapMod c (d+(U₀ + (s.flag v).w/2)) 0
        (∑ j, (s.flag v).α j • x (.inr j)))
      (beta : W.HasTapMod c (d+(U₀ - (s.flag v).w/2)) 0
        (∑ j, (s.flag v).β j • x (.inr j))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))


end ScaledModel

end OAI.NumberTheory.Beal
end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable [Profiles] {s : QInput K} {F : Fold v.resPrime s.band}

theorem Ready.qLeafPack [IsGalois ℚ K] {g : Band → Strip b} {t : ℝ}
    (h : Ready T) (a : F.qActive P 1 g t (1/2) (by norm_num)) (I : Sector) :
    Nonempty (L.QLeafPack h.pos s I t (F.qLoss P)) := by
  let M := T.qMark F I 1 g
  refine ⟨⟨v.resPrime.val ^ b.n, M.raw, M.floor, ?_, ?_⟩⟩
  · rw [Probe.cap_zero, M.len_raw, T.qCap_mark a I le_rfl (by decide)]
    norm_num
  intro W x ht hf hp τ
  let D₀ := s.band.scale (κ/2) (div_pos h.pos (by norm_num))
  refine ScaledModel.RealizesProfile.of_cover (s := F.parts.sigma F.shifts)
    (f := fun i r => g i.1 (r / freq v κ i.2)) ?_
    (fun _ _ => (scaled_win h.pos _ _).toRadial) (D₀.window_up ..).toRadial ?_
  · rintro ⟨D, m⟩ hi
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hi
    apply (h.iff_realizesProfile (a.shifts_ok D hd m hm) (ht _) (hf _)).mp
    apply World.supplies_full.mpr
    have sl := (T.qMark_le F (Q := M)).mp le_rfl D hd m hm τ
    exact (has_pull.mp (hp.mono (raw_mono sl))).2
  · intro r _
    by_cases hr : r ∈ D₀
    · obtain ⟨D, hd, m, hm, he⟩ := F.tile_cover ((Band.mem_scale ..).mp hr)
      refine ⟨⟨D,m⟩, Finset.mem_sigma.mpr ⟨hd,hm⟩, ?_⟩
      rw [D₀.up_of_mem _ _ hr, max_eq_right a.pos]
      apply le_of_eq
      symm
      apply (a.flat D hd).of_mem
      rw [Band.mem_scale]
      rw [tile, Band.mem_scale] at he
      rwa [show r / freq v κ m / (1/2) = r / (κ/2) / factor v.resPrime m by
        simp only [freq, factor, div_eq_mul_inv, mul_inv_rev, inv_inv]; ring]
    · obtain ⟨D, hd, m, hm, _⟩ := F.tile_cover s.band.lo_mem
      refine ⟨⟨D,m⟩, Finset.mem_sigma.mpr ⟨hd,hm⟩, ?_⟩
      rw [D₀.up_of_notMem _ _ hr]
      exact (g D).nonneg _

theorem qEventually_leaf [IsGalois ℚ K] (h : Available v P) (F : Fold v.resPrime s.band) :
    ∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.QLeafPack hk s I t (F.qLoss P)) := by
  filter_upwards [F.qEventually_active P 1 (1/2) (by norm_num)] with t ht
  obtain ⟨b, hb⟩ := ht.exists
  intro κ L hk I
  obtain ⟨T, hr⟩ := h L hk b
  exact Ready.qLeafPack (T := T) ⟨hk, hr⟩ hb I

end OAI.NumberTheory.Beal.Jets

end
end
end
end

/- QOverlap.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open scoped Classical
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : QInput K}
variable {b : Budget v.resPrime}

namespace QFlagOverlap
open ScaledModel (qOverlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

abbrev Coord (s : QInput K) (b : Budget v.resPrime) :=
  qOverlapCoords s → b.alphabet K

def entry (r : s.Rows) : Coord s b →+ b.alphabet K :=
  Pi.evalAddMonoidHom _ (.inl r)

def rows : Coord s b →+ (s.Rows → b.alphabet K) :=
  AddMonoidHom.pi entry

theorem rows_surj : Function.Surjective (rows (s := s) (b := b)) :=
  fun x => ⟨Sum.elim x 0, rfl⟩

def cipher (r : s.Rows) : Coord s b →+ b.alphabet K where
  toFun x := x (.inl r) - ∑ i, modO _ (s.L r i) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

def flag (f : Fin 2 → 𝓞 K) : Coord s b →+ b.alphabet K where
  toFun x := ∑ i, modO _ (f i) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

abbrev alpha (s : QInput K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).α

abbrev beta (s : QInput K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).β

theorem slot_eq (τ : s.B.H) (x : Coord s b) :
    entry (s.slot τ) x = cipher (s.slot τ) x +
      (modO _ (qHot s v τ) * alpha s b x + modO _ (qCold s v τ) * beta s b x) := by
  have he (i) : s.L (s.slot τ) i =
      qHot s v τ * (s.flag v).α i + qCold s v τ * (s.flag v).β i :=
    QFlag.coords _ _ _
  change x _ = x _ - (∑ i, modO _ (s.L (s.slot τ) i) * x (.inr i)) +
    (_ * (∑ i, modO _ ((s.flag v).α i) * x (.inr i)) +
     _ * (∑ i, modO _ ((s.flag v).β i) * x (.inr i)))
  simp only [he, map_add, map_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, sub_add_cancel]

def listen (t : ℝ) (f : Coord s b →+ b.alphabet K) : BProbe L I (fun _ => Coord s b) :=
  (tap t).pull (fun _ => f)

def taps (A U : ℝ) : BProbe L I (fun _ => Coord s b) :=
  Finset.univ.sup (fun r => listen U (cipher r)) ⊔
  (listen (A + (s.flag v).w/2) (alpha s b) ⊔ listen (A - (s.flag v).w/2) (beta s b))

variable (T : Frame L P b)

def lit (f : Coord s b →+ b.alphabet K) (i) : Coord s b →+ T.X i :=
  (T.lit i).comp f

theorem covers {Q : BProbe L I (fun _ => Coord s b)} (f) {t : ℝ}
    (ht : 0 ≤ t) (h : listen t f ≤ Q) :
    T.Covers (lit T f) Q t := by
  intro R hr
  unfold lit
  rw [← pull_pull]
  exact (pull_mono _ ((le_tap ht).mpr (hr.pull ht _))).trans h

def want (I : Sector) (U : ℝ) (D : Band) (m : ℕ) (τ : s.B.H) :
    BProbe L I (fun _ => Coord s b) :=
  (T.jet I (branch v m τ.val) 2 (Strip.rect b D U)).pull (lit T (entry (s.slot τ)))

def marker (F : Fold v.resPrime s.band) (I : Sector) (U : ℝ) :=
  F.parts.sup fun D => (F.shifts D).sup fun m => Finset.univ.sup (want (s := s) T I U D m)

theorem marker_ceil (hu : 0 ≤ U) : (marker T F I U).Ceil U :=
  ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ =>
    (T.ceil_jet I _ 2 ((Strip.le_rect hu).mp le_rfl).2).pull hu _

theorem cap_marker :
    (marker T F I U).cap = (T.qMark F I 2 (fun D => Strip.rect b D U)).cap := by
  rw [← cap_pull (fun _ => rows) (T.qMark F I 2 _) (Eventually.of_forall fun _ => rows_surj)]
  simp only [Frame.qMark, pull_finset_sup, pull_pull]
  rfl

def meet (F : Fold v.resPrime s.band) (I : Sector) (A U : ℝ) :=
  marker T F I U ⊓ taps A U

theorem supply_slot (hu : 0 ≤ U) (D : Band) (m : ℕ) :
    Finset.univ.sup (want T I U D m) ≤ taps A U ⊔
      T.qRequests (lit T (alpha s b)) (lit T (beta s b)) I s D m U := by
  apply Finset.sup_le
  intro τ _
  let j := s.slot τ
  let f := lit T (cipher j)
  let g := T.C.row (lit T (alpha s b)) (lit T (beta s b))
    (P.of (qHot s v τ)) (P.of (qCold s v τ))
  have he : ∀ᶠ i in u, ∀ x, lit T (entry j) i x = (f+g) i x := by
    filter_upwards [T.compatible (qHot s v τ), T.compatible (qCold s v τ)] with i h1 h2 x
    have lp (a) : lit T a i x = T.literal i (a x) := rfl
    simp only [f, g, lp, j, Pi.add_apply, AddMonoidHom.add_apply, Coeff.row_apply,
      slot_eq, map_add, map_mul, h1, h2]
  refine (pull_congr _ he).trans_le ((pull_add_le _ _ _).trans (sup_le_sup ?_ ?_))
  · apply covers T _ hu
    · exact le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
    · exact T.ceil_jet _ _ _ ((Strip.le_rect hu).mp le_rfl).2
  · unfold Frame.qRequests
    exact Finset.le_sup_of_le (Finset.mem_univ τ) le_rfl

private theorem defect_sum {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {α : Type} (d : Finset α) (f : α → BProbe L I X) (Q : BProbe L I X) :
    (d.sup f).defect Q ≤ ∑ i ∈ d, (f i).defect Q :=
  (defect_mono le_rfl (Finset.sup_le (f := fun _ => Q) (fun _ _ => le_rfl))).trans
    (defect_finset_sup d f (fun _ => Q))

theorem defect_marker (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U)
    (h : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, QPriced s v P b A U D m) :
    (marker T F I U).defect (taps A U) ≤ qRemainder s v A U s.band := by
  rw [← qSum_remainder s v F]
  refine (defect_sum ..).trans (Finset.sum_le_sum fun D hd =>
    (defect_sum ..).trans (Finset.sum_le_sum fun m hm => ?_))
  refine (defect_mono (supply_slot T (A := A) hu D m) le_rfl).trans ?_
  rw [sup_comm, defect, sup_right_idem, ← defect]
  apply h D hd m hm T
  · apply covers
    · linarith only [hA, (s.flag v).w_nonneg]
    · exact le_sup_of_le_right le_sup_left
  · exact covers T _ (sub_nonneg.mpr hA) (le_sup_of_le_right le_sup_right)

def gain (s : QInput K) (v : FinPlace K) (A loss : ℝ) : ℝ :=
  s.k * (2 * s.band.len * A + (s.flag v).psi s.band +
    2 * s.band.width * s.δ v) -
    s.band.width * s.rel v - 4 * loss

theorem eventually_gain [IsGalois ℚ K] (P : Prism v.resPrime K) (hP : P.Transfer)
    (F : Fold v.resPrime s.band) (hA : (s.flag v).w/2 ≤ A) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b) (I : Sector),
        gain s v A (F.qLoss P) ≤ (meet T F I A U).cap := by
  have h : ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D,
      QPriced s v P b A U D m := by
    apply double_finset
    intro D _
    apply double_finset
    exact fun m _ => qEventually_priced s v P hP hA D m
  filter_upwards [h, F.qEventually_active P 2 1 one_pos] with U hp ha
  filter_upwards [hp, ha] with b price active
  simp only [Band.scale_one] at active
  intro ι u L T I
  have hd := defect_marker T (I := I) hA active.pos price
  rw [defect_inf, cap_marker, T.qCap_mark active I (by decide) le_rfl, qRemainder,
    Nat.cast_ofNat] at hd
  rw [gain, meet]
  linear_combination hd

end QFlagOverlap
end OAI.NumberTheory.Beal.Jets

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open scoped Classical
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : QInput K}
variable {b : Budget v.resPrime}

namespace QFlagOverlap
open ScaledModel (qOverlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

section
omit [NumberField K]

def lower {n n' : ℕ} {α : Type} (h : n ∣ n') (i : ι) :
    (α → ModO K n') →+ (α → ModO K n) :=
  AddMonoidHom.pi (fun k => (down h i).comp (Pi.evalAddMonoidHom _ k))

theorem surj_lower {n n' : ℕ} (α : Type) (h : n ∣ n') :
    ∀ᶠ (i : ι) in u, Function.Surjective (lower (K := K) (α := α) h i) := by
  filter_upwards [surj_down (K := K) h] with i hi x
  choose y hy using fun k => hi (x k)
  exact ⟨y, funext hy⟩

theorem lower_modO {n n' : ℕ} {α : Type} (h : n ∣ n') (i : ι) (x : α → 𝓞 K) :
    lower h i (fun k => modO _ (x k)) = fun k => modO _ (x k) :=
  funext (fun _ => down_modO h i _)

end

def mulAll (n : ℕ) (i : ι) : Coord s b →+ Coord s b :=
  AddMonoidHom.pi (fun k => (mulBy (n : 𝓞 K) i).comp (Pi.evalAddMonoidHom _ k))

variable (T : Frame L P b)

theorem kill_jet {i : Slot v.resPrime K} (hi : i.1 ≤ b.shifts)
    {g : Strip b} {e : ℕ} (hl : g.Low (e * threshold v.resPrime i.1)) :
    T.C.star ((v.resPrime.val ^ (e*2) : ℕ) : P.R) (T.jet I i 2 g) = ⊥ := by
  let a := (v.resPrime.val : P.R)
  let t := P.teich i.1 v.resPrime.val
  have k := T.C.kill_down (T.jet_le I i 2 g) (T.kill_teich_p_pow I _ _ hl)
  have d : P.eta i ∣ a - t := (P.xi_def i.1) ▸ P.eta_dvd_xi i
  have d' : P.eta i ^ 2 ∣ (a^e - t^e)^2 :=
    pow_dvd_pow_of_dvd (d.trans (sub_dvd_pow_sub_pow ..)) 2
  have d'' : t^e ∣ (a^e)^2 - (a^e - t^e)^2 :=
    (dvd_of_eq (sub_sub_cancel (a^e) (t^e)).symm).trans (sub_dvd_pow_sub_pow ..)
  rw [Nat.cast_pow, pow_mul, T.C.star_congr (T.C.kill_dvd k d'')]
  exact T.C.kill_dvd (T.kill_jet I hi le_rfl g) d'

theorem kill_marker (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val) :
    (marker T F I U).pull (mulAll (v.resPrime.val ^ (e*2))) = ⊥ := by
  simp only [marker, pull_finset_sup]
  refine le_bot_iff.mp (Finset.sup_le fun D hd =>
    Finset.sup_le fun m hm => Finset.sup_le fun τ _ => ?_)
  let i := branch v m τ.val
  let a := v.resPrime.val ^ (e*2)
  have hl : (Strip.rect b D U).Low (e * threshold v.resPrime m) := by
    obtain ⟨onD, hc⟩ := (Strip.le_rect (b := b) (D := D) hu).mp le_rfl
    refine (onD.low hc).mono ?_
    rw [threshold, ← mul_div_assoc, ← factor, le_div_iff₀' (factor_pos v.resPrime m), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Band.le_iff.mp (F.tile_le hd hm)).2 hu).trans h
  let Q := T.jet I i 2 (Strip.rect b D U)
  have hk : (Q.pull T.lit).pull (mulBy (a : 𝓞 K)) = ⊥ := by
    rw [T.lit_mulBy, map_natCast, kill_jet T (i := i) (hs D hd m hm) hl, pull_bot]
  have he := congrArg (fun q => q.pull (fun _ => entry (s.slot τ))) hk
  simp only [pull_pull, pull_bot] at he
  rw [want, pull_pull]
  exact he.le

theorem descend (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val)
    (hd : v.resPrime.val ^ (e*2) ∣ v.resPrime.val ^ b.n) :
    ∃ Q : BProbe L I (fun _ => qOverlapCoords s → ModO K (v.resPrime.val ^ (e*2))),
      Q.pull (lower hd) = meet T F I A U ∧ Q.Ceil U := by
  apply exists_descend hu ((marker_ceil T hu).of_le inf_le_left) (lower hd) (surj_lower _ hd)
    (mulAll (v.resPrime.val ^ (e*2)))
  · exact le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq (kill_marker T hu hs h))
  · intro i x hx
    choose y hy using fun k => down_ker hd i (x k) (congrFun hx k)
    exact ⟨y, funext hy⟩

end QFlagOverlap
end OAI.NumberTheory.Beal.Jets

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

namespace QFlagOverlap
open scoped Classical
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open ScaledModel (qOverlapCoords)

variable {c : Cut} {d : ℝ}

section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {G : BProbe L c.J Y} {x : W.Val X}

def Gets (W : World L) (c : Cut) (d : ℝ) (P : BProbe L c.J X) (x : W.Val X) : Prop :=
  W.Has ((P.raw.shift (up d)).focus c.I 0) x

theorem Gets.mono (hx : Gets W c d P x) (h : Q ≤ P) : Gets W c d Q x :=
  World.Has.mono hx (Probe.focus_mono c.le (Probe.shift_le_shift_iff.mpr h))

theorem gets_sup : Gets W c d (P ⊔ Q) x ↔ Gets W c d P x ∧ Gets W c d Q x := by
  unfold Gets
  rw [raw_sup, Probe.shift_sup, Probe.focus_sup _ _ _ c.le, World.has_sup]

theorem gets_bot :
    Gets W c d ⊥ x ↔ W.Has (Probe.mask c.J 0 (up d) : Probe L c.I X) x := by
  rw [Gets, raw_bot, Probe.shift_tap, zero_add]; rfl

theorem gets_all {α : Type*} {S : Finset α} {f : α → BProbe L c.J X}
    (hx : Gets W c d ⊥ x) (h : ∀ i ∈ S, Gets W c d (f i) x) :
    Gets W c d (S.sup f) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, gets_sup]
    rw [Finset.forall_mem_insert] at h
    exact ⟨h.1, ih h.2⟩

theorem gets_pull (hd : 0 ≤ d) {f : ∀ i, X i →+ Y i}
    (hx : Gets W c d ⊥ x) :
    Gets W c d (G.pull f) x ↔ Gets W c d G (fun i w => f i (x i w)) := by
  have h : ∀ r ∈ c.J, temp r 0 ≤ temp r (up d) := fun _ _ => by simpa
  rw [gets_bot] at hx
  unfold Gets
  rw [raw_pull, Probe.shift_pull, zero_add, Probe.pull_raise _ _ h, Probe.focus_sup _ _ _ c.le,
    ← Probe.pull_focus _ _ _ c.le, World.has_sup, World.has_pull]
  exact ⟨fun hh => hh.1.2, fun hy => ⟨⟨hx.mono (Probe.tap_le_mask c.le h), hy⟩, hx⟩⟩

theorem gets_cool (hd : 0 ≤ d) (hx : Gets W c d ⊥ x)
    (hp : W.Supplies c P x) : Gets W c d (P.cool d) x := by
  rw [Gets, shift_cool P hd, Probe.focus_sup _ _ _ c.le, World.has_sup]
  exact ⟨hp, gets_bot.mp hx⟩

variable {K : Type} [Field K] [NumberField K]
variable {α : Type} {x : α → W.Val (fun _ => 𝓞 K)}

def reduceTuple (n : ℕ) (W : World L) (x : α → W.Val (fun _ => 𝓞 K)) :
    W.Val (fun _ => α → ModO K n) :=
  fun i w j => modO n (x j i w)

theorem basal [Finite α] (hx : ∀ i, W.HasTapMod c d 0 (x i)) (n : ℕ) [NeZero n] :
    Gets W c d ⊥ (reduceTuple n W x) :=
  gets_bot.mpr ((World.has_mask_pi (X := (fun _ _ => ModO K n)) c.le _).mpr fun i =>
    (hx i).send_exact (fun _ => (modO n).toAddMonoidHom))

theorem gets_lower [Finite α] {n m : ℕ} [NeZero m] [NeZero n]
    {P : BProbe L c.J (fun _ => α → ModO K m)}
    (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) (h : m ∣ n) :
    Gets W c d (P.pull (lower h)) (reduceTuple n W x) ↔ Gets W c d P (reduceTuple m W x) := by
  rw [gets_pull hd (basal hx n)]
  exact iff_of_eq (congrArg (Gets W c d P)
    (funext fun i => funext fun w => lower_modO h i (fun j => x j i w)))

end

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b}

variable {s : QInput K} {F : Fold v.resPrime s.band}
variable {A U : ℝ} {x : qOverlapCoords s → W.Val (fun _ => 𝓞 K)}

theorem gets_listen (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) {t : ℝ} (ht : 0 ≤ t)
    (f : Coord s b →+ b.alphabet K) {y} (hy : W.HasTapMod c (d+t) 0 y)
    (he : ∀ i w, f (reduceTuple _ W x i w) = modO _ (y i w)) :
    Gets W c d (listen t f) (reduceTuple _ W x) := by
  rw [listen, gets_pull hd (basal hx _), Gets, raw_tap ht, Probe.shift_tap, add_comm, ← up_add]
  simp_rw [he]
  exact hy.send_exact fun _ => (modO _).toAddMonoidHom

theorem gets_flag (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) {t : ℝ} (ht : 0 ≤ t)
    {f : Fin 2 → 𝓞 K} (hy : W.HasTapMod c (d+t) 0 (∑ j, f j • x (.inr j))) :
    Gets W c d (listen t (flag (b := b) f)) (reduceTuple _ W x) := by
  refine gets_listen hd hx ht _ hy fun i w => ?_
  simp [flag, reduceTuple, smul_eq_mul]

theorem by_taps (hd : 0 ≤ d) (hu : 0 ≤ U) (hA : (s.flag v).w/2 ≤ A)
    (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hc : ∀ i, W.HasTapMod c (d+U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
    (ha : W.HasTapMod c (d+(A + (s.flag v).w/2)) 0 (∑ j, (s.flag v).α j • x (.inr j)))
    (hb : W.HasTapMod c (d+(A - (s.flag v).w/2)) 0 (∑ j, (s.flag v).β j • x (.inr j))) :
    Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
  rw [meet]
  refine Gets.mono ?_ inf_le_right
  rw [taps, gets_sup, gets_sup]
  refine ⟨?_, gets_flag hd hx (by linarith only [hA, (s.flag v).w_nonneg]) ha,
    gets_flag hd hx (sub_nonneg.mpr hA) hb⟩
  refine gets_all (basal hx _) fun i _ => gets_listen hd hx hu _ (hc i) fun _ _ => ?_
  simp [cipher, reduceTuple]

structure Sized (F : Fold v.resPrime s.band) (b : Budget v.resPrime) (d U : ℝ) : Prop where
  shifts D : D ∈ F.parts → ∀ m ∈ F.shifts D, m ≤ b.shifts
  flat D : D ∈ F.parts → (Strip.rect b D (d+U)).Flat D (d+U)

theorem eventually_sized (F : Fold v.resPrime s.band) (hd : 0 ≤ d) (hu : 0 ≤ U) :
    ∀ᶠ b in ample v.resPrime, Sized F b d U := by
  have hs : ∀ᶠ b in ample v.resPrime,
      ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts := by
    simp only [eventually_all_finset]; exact fun _ _ _ _ => ample_shifts ..
  have hf : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts,
      (Strip.rect b D (d+U)).Flat D (d+U) :=
    (eventually_all_finset _).mpr fun _ _ => ample_rect _ _ (add_nonneg hd hu)
  filter_upwards [hs, hf] with b hs hf
  exact ⟨hs,hf⟩

theorem by_marker [Profiles] (h : Ready T) (hd : 0 ≤ d) (hu : 0 ≤ U) (hs : Sized F b d U)
    (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hf : ∀ τ : s.B.H, L.Feeds W c ⟨τ.val, s.band.scale κ h.pos⟩ (d+U) (x (.inl (s.slot τ)))) :
    Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
  rw [meet]
  refine Gets.mono ?_ inf_le_left
  refine gets_all (basal hx _) fun D hD => gets_all (basal hx _) fun m hm =>
    gets_all (basal hx _) fun τ _ => ?_
  rw [want, gets_pull hd (basal hx _)]
  let y := x (.inl (s.slot τ))
  change Gets W c d _ (T.push W y)
  have h₀ : Gets W c d ⊥ (T.push W y) :=
    gets_bot.mpr ((hx _).send_exact fun i => (T.global i).toAddMonoidHom)
  let g := Strip.rect b D (d+U)
  have flat : g.Flat D (d+U) := hs.flat D hD
  have wants : g.Wants (freq v κ m) (s.band.scale κ h.pos) (d+U) := by
    refine ⟨flat.ceil, fun r _ hr => flat.onBand fun hmem => hr ?_⟩
    rw [freq, mul_assoc, Band.mul_mem_scale]
    exact F.tile_le hD hm ((D.mul_mem_scale ..).mpr hmem)
  refine (gets_cool hd h₀ (h.feeds (hs.shifts D hD m hm) (hf τ) wants)).mono ?_
  rw [T.jet_cool _ _ _ _ hd]
  obtain ⟨ho,hc⟩ := (Strip.le_rect (b := b) (D := D) hu).mp le_rfl
  refine T.jet_mono _ _ _ (ho.le fun r hr => (hc r (D.mem_pos hr)).trans ?_)
  rw [g.cool_apply hd, flat.of_mem hr, add_sub_cancel_left]
  exact le_max_right ..

end QFlagOverlap
end OAI.NumberTheory.Beal.Jets

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open scoped Classical
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable [Profiles] {s : QInput K}

namespace QFlagOverlap
open ScaledModel (qOverlapCoords)

variable {F : Fold v.resPrime s.band} {A U d : ℝ} {c : Cut} {N : ℕ} [NeZero N]

theorem build (h : Ready T)
    (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U) (hd : 0 ≤ d) (hs : Sized F b d U)
    {e : ℕ} (he : s.band.hi * U ≤ e * Real.log v.resPrime.val) (hb : e*2 ≤ b.n)
    (dvd : v.resPrime.val ^ (e*2) ∣ N)
    (hg : gain s v A (F.qLoss P) ≤ (meet T F c.J A U).cap) :
    Nonempty (L.QFlagOverlap h.pos s c d A U (F.qLoss P) N) := by
  have bd := pow_dvd_pow v.resPrime.val hb
  obtain ⟨Q, hq, ceil⟩ := descend (A := A) (I := c.J) T hu hs.shifts he bd
  let R := Q.pull (lower dvd)
  have hc : gain s v A (F.qLoss P) ≤ R.cap := by
    unfold R
    rwa [cap_pull _ _ (surj_lower ..), ← cap_pull (lower bd) Q (surj_lower ..), hq]
  have via {W : World L.series} {x : qOverlapCoords s → W.Val (fun _ => 𝓞 K)}
      (hx : ∀ i, W.HasTapMod c d 0 (x i)) :
      Gets W c d R (reduceTuple _ W x) ↔
      Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
    rw [← hq, gets_lower hd hx bd]
    exact gets_lower hd hx dvd
  refine ⟨⟨R.raw.shift (up d), ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [Probe.shift_tap, zero_add] using
      (Probe.shift_le_shift_iff (a := up d)).mpr R.floor
  · rw [add_comm d U, up_add, ← Probe.shift_tap]
    exact Probe.shift_le_shift_iff.mpr (ceil.pull hu _)
  · rw [Probe.cap, Probe.len_shift, add_sub_cancel_right, ← R.scale_cap]
    exact (scale_le _ _).mpr hc
  · intro W x hx hf
    exact (via hx).mpr (by_marker h hd hu hs hx hf)
  · intro W x hx hc ha hb
    exact (via hx).mpr (by_taps hd hu hA hx hc ha hb)

end QFlagOverlap

open QFlagOverlap

theorem qFlagOverlap [IsGalois ℚ K]
    (s : QInput K) (v : FinPlace K) (A : ℝ) (hA : (s.flag v).w/2 ≤ A) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.QLeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (L.QFlagOverlap hk s c d A U loss N)) := by
  obtain ⟨P, hp, ht⟩ := relative_lower inferInstance v
  obtain ⟨F⟩ := Fold.exists_fold v.resPrime s.band
  refine ⟨F.qLoss P, F.qLoss_nonneg P, qEventually_leaf hp F, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_gain P ht F hA] with U hu hg
  obtain ⟨e, he⟩ := exists_nat_gt (s.band.hi * U / Real.log v.resPrime.val)
  rw [div_lt_iff₀ (log_prime_pos _)] at he
  refine ⟨v.resPrime.val ^ (e*2), pow_pos v.resPrime.prop.pos _, ?_⟩
  intro κ L hk N _ dvd c d hd
  obtain ⟨b, price, size, _, _, big⟩ :=
    (hg.and ((eventually_sized F hd hu).and (ample_ge _ 0 0 (e*2)))).exists
  obtain ⟨T, hr⟩ := hp L hk b
  exact QFlagOverlap.build ⟨hk, hr⟩ hA hu hd size he.le big dvd (price T _)

end OAI.NumberTheory.Beal.Jets

end
end
end
end
