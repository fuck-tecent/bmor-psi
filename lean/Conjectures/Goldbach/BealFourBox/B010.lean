import Mathlib
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B007
import Conjectures.Goldbach.BealFourBox.B009
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.F002
import Conjectures.Goldbach.BealFourBox.G002
import Conjectures.Goldbach.BealFourBox.G003
import Conjectures.Goldbach.BealFourBox.L003
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.BealFourBox.W002

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Sensor.Raise
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y : ι → Type} {I : Sector} {A : ∀ i, Env (X i)}
section
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
theorem World.has_shift_neg {W : World L} {P : Probe L I Y} {a : Plane} {y : W.Val Y} :
    (W.shift (-a)).Has P y ↔ W.Has (P.shift a) y := by
  rw [← has_shift (a := a), shift_shift, neg_add_cancel, shift_zero]
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {f : ∀ i, X i → Y i} {t : ℝ}
theorem Probe.raise_read (P : Probe L I Y) (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (ht : 0 ≤ t) :
    (P.read f : Read L A).raise t = Read.raise ⊥ t ⊔ (P.shift (up t)).read f := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_raise ht, World.sees_read hf, World.has_shift_neg, World.sees_sup,
    World.sees_raise ht, World.sees_bot, World.sees_read hf, and_iff_right hx]
theorem Probe.ub_raise_read (P Q : Probe L I Y)
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (ht : 0 ≤ t) :
    ((P.read f : Read L A).raise t).UB ((Q.read f).raise t) (P.defect Q) := by
  rw [P.raise_read hf ht, Q.raise_read hf ht, ← defect_shift _ _ (up t)]
  exact (read_ub hf _ _).sup_left _
end
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}
theorem Read.cost_tap_drift [Costs] (ht : 0 ≤ t) :
    (tap (up t) (fun _ => id) : Read L A).cost =
      Asymptotic.mk u (fun i => (A i).drift (up t)) := by
  have hz : (tap (-up t) (fun _ => id) : Read L A) = ⊥ := by
    refine le_bot_iff.mp (le_iff.mpr (fun W x hx => ?_))
    exact W.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool (by simp [ht])⟩
  rw [← zero_add (Asymptotic.mk _ _), ← cost_bot (L := L) (A := A), ← hz,
    (realizes_tap ..).cost, (realizes_tap ..).cost, ← Asymptotic.mk_add]
  congr 1
  funext i
  rw [← Costs.cost_shift _ ((Body.sep_tap _).add_right _)]
  simp [add_comm]
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Listening
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {c : Cut} {I : Sector} {f : ℝ → ℝ} {a : ℝ}
  {x : W.Val L.R}
section Sectors
theorem has_piece_iff (hx : W.Typed c.J x) :
    W.Has (L.view c .id a f) x ↔ W.Has (L.win c.J .id a f) x := by
  rw [← L.view_res (c := c), World.has_res c.le, and_iff_right hx]
theorem has_auto_apart (hx : W.Typed I x) (hy : W.At (up a) x)
    (hi : I ≤ c.I) (ha : c.J.Apart I) :
    W.Has (L.view c .id a f) x := by
  refine ((World.has_res hi).mp ?_).2
  rw [ScaledModel.view, Probe.res_focus_apart _ _ c.le hi ha]
  exact World.has_tap.mpr ⟨hx, hy⟩
theorem has_full_iff [L.WindowLaws] {p : Finset Sector} (hp : I.Partition p)
    (hne : Nonempty ↥p) (hf : Radial a f) :
    W.Has (L.win I .id a f) x ↔
    ∀ J : p, W.Has (L.view ⟨I,J,hp.le J.property⟩ .id a f) x := by
  refine ⟨fun h J => h.mono (L.view_le_win hf), fun h => ?_⟩
  let P (J : p) : Probe L.series I L.R := L.view ⟨I,J,hp.le J.property⟩ .id a f
  have hu : W.Has (Finset.univ.sup' Finset.univ_nonempty P) x :=
    World.has_sup'.mpr (fun J _ => h J)
  refine hu.mono ((Probe.le_partition hp).mpr ?_)
  intro J hJ
  refine le_trans ?_ (Probe.res_mono (hp.le hJ) (Finset.le_sup' P (Finset.mem_univ (⟨J,hJ⟩ : p))))
  rw [L.win_res hf (hp.le hJ)]
  exact (L.view_res (c := ⟨I,J,hp.le hJ⟩)).ge
end Sectors
section Listen
variable [L.WindowLaws] {u : ∀ k, L.R k} {d : ℝ}
theorem has_mul_iff (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : L.Val u d) (hx : W.Typed c.I x) (ht : W.At (up a) x) :
    W.Has (L.view c .id 0 f) (fun k w => u k * x k w) ↔
      (W.shift (-up a)).Has (L.view c .id 0 (listen a d f)) x := by
  have he : (fun r => listen a d f r + a) =
      (fun r => max a (max 0 (f r - d / r))) := by
    ext r
    rw [listen, ← max_add_add_right, zero_add,
      ← max_assoc, max_eq_left ha]
    congr 1
    ring
  have hz : W.At (up 0) x := ht.cool (by simp [ha])
  rw [World.has_shift_neg, L.view_shift (radial_listen ha hu.nonneg hf), zero_add, he,
    ← L.view_raise (hf.tilt hu.nonneg) ha, ← L.view_pull_scale hf hu,
    World.has_sup, World.has_pull, World.has_tap, World.has_tap,
    and_iff_left ⟨hx,ht⟩, and_iff_right ⟨hx,hz⟩]
  rfl
theorem has_mul_auto (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : L.Val u d) (hx : W.Typed c.I x) (ht : W.At (up a) x)
    (h : ∀ r, 0 < r → listen a d f r = 0) :
    W.Has (L.view c .id 0 f) (fun k w => u k * x k w) := by
  rw [has_mul_iff hf ha hu hx ht,
    L.view_congr (radial_listen ha hu.nonneg hf) (.const _) h,
    L.view_const, World.has_tap, World.shift_typed, World.shift_at,
    sub_neg_eq_add, up_zero, zero_add]
  exact ⟨hx,ht⟩
end Listen
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Signals
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
open World
section
variable {W : World L.series} {I : Sector} {p : Probe L.series I L.R}
    {x y : W.Val L.R}
theorem has_add_left (hx : W.Has p x) :
    W.Has p (x+y) ↔ W.Has p y :=
  ⟨fun h => by simpa using h.sub hx, hx.add⟩
theorem has_add_right (hy : W.Has p y) :
    W.Has p (x+y) ↔ W.Has p x := by
  rw [add_comm, has_add_left hy]
theorem has_of_sum {ι : Type} [Fintype ι] (j : ι) {f : ι → W.Val L.R}
    (hs : W.Has p (∑ i, f i))
    (hf : ∀ i ≠ j, W.Has p (f i)) :
    W.Has p (f j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  exact (has_add_right (has_sum fun i hi => hf i (Finset.mem_erase.mp hi).1)).mp hs
end
section
variable (W : World L.series)
def sIn (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sig i k (x k w (P.page i j))
def sOut (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sigCoeff i j k * R.sIn W x i j k w
def sMix (x : W.Val (fun _ => J → X)) (i : D) : W.Val L.R :=
  fun k w => R.sigMix i k (x k w)
variable {W} {x : W.Val (fun _ => J → X)}
theorem sMix_eq (i : D) :
    R.sMix W x i = ∑ j, R.sOut W x i j := by
  funext k w
  simp [sMix, sOut, sIn, sigMix]
variable [Finite X] [Nonempty X] [Fintype J]
theorem sees_pageBase :
    W.Sees R.pageBase x ↔
      ∀ s, (W.shift (-up (S.raiseBy T s))).Sees (R.bare s) (fun k w => x k w s) := by
  rw [pageBase, sees_pi]
  exact forall_congr' fun _ => sees_raise (R.raise_nonneg _)
theorem typed_sIn (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.Typed (P.win i).cut.I (R.sIn W x i j) :=
  (assigns_pi.mp hx.assigns (P.page i j)).typed (R.sig_typed i)
theorem at_sIn (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.At (up ((S.port T i).level j)) (R.sIn W x i j) := by
  have h := ((R.sees_pageBase.mp hx (P.page i j)).assigns.zero.map (R.sig i))
  rw [shift_at, sub_neg_eq_add, zero_add, at_slot] at h
  exact h
variable [Profiles]
def channel (_R : S.Run T L) (lower : Bool) (i : D) (j : Fin N) : ℝ → ℝ :=
  (S.port T i).channel (S.curve T i (P.core i)) lower j
theorem channel_iff (hx : W.Sees R.pageBase x) (lower : Bool) (i : D) (j : Fin N) :
    W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) ↔
      (W.shift (-up (S.raiseBy T (P.page i j)))).Has
        (L.view (P.win i).cut .id 0 (S.depth T lower i j)) (R.sIn W x i j) := by
  rw [at_slot]
  exact has_mul_iff ((S.port T i).radial_channel _ _ (R.ok.curve _ _))
    ((R.ok.port i).level j) (R.val_sigCoeff i j) (R.typed_sIn hx i j) (R.at_sIn hx i j)
variable [Fintype D]
theorem sees_pages (lower : Bool) :
    W.Sees (R.pages lower) x ↔ W.Sees R.pageBase x ∧
      ∀ i j, W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) := by
  rw [pages, sees_pi]
  simp only [sees_raise (R.raise_nonneg _), pageRead, sees_sup,
    sees_finset_sup, Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    have hb := R.sees_pageBase.mpr fun s => (h s).1
    refine ⟨hb, fun i j => (R.channel_iff hb _ _ _).mpr ?_⟩
    have hh := ((h (P.page i j)).2.2 i).2 j
    rw [ite_eq_left rfl, sees_read (R.sig_typed i)] at hh
    exact hh.2
  · rintro ⟨hb, hh⟩ s
    have h := R.sees_pageBase.mp hb s
    refine ⟨h, h.assigns, fun i => ⟨h.assigns, fun j => ?_⟩⟩
    split
    · subst s
      exact (sees_read (R.sig_typed i)).mpr ⟨h.assigns, (R.channel_iff hb lower i j).mp (hh i j)⟩
    · exact sees_bot.mpr h.assigns
theorem signal_upper (hx : W.Sees (R.pages false) x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.sMix W x i) := by
  obtain ⟨hb, hs⟩ := (R.sees_pages false).mp hx
  rw [sMix_eq]
  refine has_sum fun j _ => ?_
  by_cases ha : a = P.core i
  · subst a
    specialize hs i j
    rw [channel, Port.channel_upper] at hs
    exact hs
  · exact has_mul_auto (R.radial_cap _ _) ((R.ok.port i).level j)
      (R.val_sigCoeff i j) (R.typed_sIn hb i j) (R.at_sIn hb i j)
      (fun r hr => listen_eq_zero.mpr (R.ok.exterior i j ha r hr))
theorem signal_lower (hb : W.Sees R.pageBase x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.sMix W x i)) :
    W.Sees (R.pages true) x := by
  refine (R.sees_pages true).mpr ⟨hb, fun i j => ?_⟩
  specialize hs i (P.core i)
  rw [sMix_eq] at hs
  have hc := R.ok.curve i (P.core i)
  have hrad := (S.port T i).radial_channel true j hc
  refine has_of_sum j (hs.mono ?_) ?_
  · exact L.view_mono hrad hc.radial_cap (fun _ => (S.port T i).channel_le true j hc)
  · exact fun k hne => has_mul_auto hrad ((R.ok.port i).level k)
      (R.val_sigCoeff i k) (R.typed_sIn hb i k) (R.at_sIn hb i k)
      (fun _ => (R.ok.port i).listen_other j hne)
end
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Noises
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
open World
variable (W : World L.series)
def nIn (x : W.Val R.Random) (u : P.Noise) : W.Val L.R :=
  fun k w => R.noise k (x k w u)
def nOut (x : W.Val R.Random) (i : D) (a : P.Piece i) (j : Fin (N+1)) : W.Val L.R :=
  fun k w => R.noiseCoeff i j a k * R.nIn W x ⟨i,j,a⟩ k w
def nBlock (x : W.Val R.Random) (i : D) (a : P.Piece i) : W.Val L.R :=
  fun k w => R.noiseMix i a k (x k w)
def nMix (x : W.Val R.Random) (i : D) : W.Val L.R :=
  ∑ a, R.nBlock W x i a
variable {W} {x : W.Val R.Random}
theorem nBlock_eq (i : D) (a : P.Piece i) :
    R.nBlock W x i a = ∑ j, R.nOut W x i a j := by
  funext k w
  simp [nBlock, noiseMix, nOut, nIn]
variable [Fintype D]
theorem sees_noiseBase :
    W.Sees R.noiseBase x ↔
      ∀ u, (W.shift (-up (P.level S.h T u))).Assigns (R.atom u) (fun k w => x k w u) := by
  rw [noiseBase, sees_pi]
  exact forall_congr' fun _ => (sees_raise (R.level_nonneg _)).trans sees_bot
theorem typed_nIn (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.Typed u.2.2.val (R.nIn W x u) :=
  (assigns_pi.mp hx.assigns u).typed (R.noise_typed u)
theorem at_nIn (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.At (up (P.level S.h T u)) (R.nIn W x u) := by
  have h := ((R.sees_noiseBase.mp hx u).zero.map R.noise)
  rw [shift_at, sub_neg_eq_add, zero_add] at h
  exact h
theorem apart_block (hx : W.Sees R.noiseBase x) (i : D)
    (a b : P.Piece i) (hne : b ≠ a) (f : ℝ → ℝ) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nBlock W x i b) := by
  have ha : a.val.Apart b.val :=
    (P.win i).cut.partition_parts.apart a.property b.property
      (fun h => hne (Subtype.ext h.symm))
  rw [nBlock_eq]
  refine has_sum fun j _ => has_auto_apart ?_ ?_ (focus P i b).le ha
  · exact (R.typed_nIn hx ⟨i,j,b⟩).map (fun k z => R.noiseCoeff i j b k * z)
  · rw [up_zero]
    exact hx.assigns.zero.map (fun k y => R.noiseCoeff i j b k * R.noise k (y ⟨i,j,b⟩))
variable [Profiles]
theorem auto_cap (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.nMix W x i) := by
  refine has_sum fun b _ => ?_
  by_cases h : b = a
  · subst b
    rw [nBlock_eq]
    exact has_sum fun j _ =>
      has_mul_auto (R.radial_cap _ _) (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
        ((R.typed_nIn hx ⟨i,j,a⟩).mono (focus P i a).le)
        (R.at_nIn hx ⟨i,j,a⟩) (fun r _ => (S.curve T i a).listen_cap r j)
  · exact R.apart_block hx _ _ _ h _
theorem ear_iff (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) (j : Fin (N+1))
    {f : ℝ → ℝ} (hf : Radial 0 f) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nOut W x i a j) ↔
      (W.shift (-up (P.level S.h T ⟨i,j,a⟩))).Has
        (L.win a.val .id 0 (R.ear ⟨i,j,a⟩ f)) (R.nIn W x ⟨i,j,a⟩) :=
  (has_mul_iff (c := focus P i a) hf (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
    ((R.typed_nIn hx ⟨i,j,a⟩).mono (focus P i a).le) (R.at_nIn hx ⟨i,j,a⟩)).trans
      (has_piece_iff (shift_typed.mpr (R.typed_nIn hx ⟨i,j,a⟩)))
theorem sees_noises {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    W.Sees (R.noises f) x ↔ W.Sees R.noiseBase x ∧
      ∀ i a j, W.Has (L.view (focus P i a) .id 0 (f ⟨i,j,a⟩)) (R.nOut W x i a j) := by
  rw [noises, sees_pi]
  simp only [sees_raise (R.level_nonneg _), noiseRead, sees_read (R.noise_typed _)]
  constructor
  · intro h
    have hb := R.sees_noiseBase.mpr fun u => (h u).1
    exact ⟨hb, fun i a j => (R.ear_iff hb _ _ _ (hf _)).mpr (h ⟨i,j,a⟩).2⟩
  · rintro ⟨hb, h⟩ ⟨i,j,a⟩
    exact ⟨R.sees_noiseBase.mp hb _, (R.ear_iff hb i a j (hf _)).mp (h i a j)⟩
theorem noise_recover (hx : W.Sees (R.noises R.extraMode) x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.full i a)) (R.nMix W x i)) :
    W.Sees (R.noises R.winMode) x := by
  obtain ⟨hb, h⟩ := (R.sees_noises R.radial_extra).mp hx
  refine (R.sees_noises R.radial_win).mpr ⟨hb, fun i a j => ?_⟩
  have hc := R.ok.curve i a
  have hBlock := has_of_sum a (hs i a) (fun _ hne => R.apart_block hb _ _ _ hne _)
  let c := S.curve T i a
  have e : R.winMode ⟨i,j,a⟩ = fun r => max (c.pay j r) (c.comp j r) :=
    funext fun _ => (c.max_pay_comp ..).symm
  rw [e, ← L.view_sup (hc.radial_pay j) (hc.radial_comp j), has_sup]
  refine ⟨?_, h i a j⟩
  rw [nBlock_eq] at hBlock
  refine has_of_sum j (hBlock.mono (L.view_mono (hc.radial_pay j) hc.radial_full
    (fun r _ => c.pay_le_full j r))) ?_
  exact fun k hne => (h i a k).mono
    (L.view_mono (hc.radial_pay j) (hc.radial_comp k) (fun r _ => c.pay_le_comp hne.symm r))
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Combine
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
open World
variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable {W : World L.series} {z : W.Val R.Data}
theorem sees_transcript (f : ∀ i, P.Piece i → ℝ → ℝ) :
    W.Sees (R.transcript f) z ↔
      W.Sees R.pageBase (fun k w => (z k w).1) ∧
      W.Sees R.noiseBase (fun k w => (z k w).2) ∧
      ∀ i a, W.Has (L.view (focus P i a) .id 0 (f i a))
        (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
  have he i :
      (fun k w => R.mix i k (z k w)) =
      (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
    funext k w
    simp [mix, nMix, nBlock, sMix]
  rw [transcript, sees_sup, ← and_assoc, ← sees_prod]
  refine and_congr_right (a := W.Sees R.base z) fun h => ?_
  simp only [send, sees_finset_sup, sees_read (R.mix_typed _), he, h.assigns,
    Finset.mem_univ, forall_true_left, true_and]
variable [Profiles]
theorem cap_upper :
    R.transcript R.cap ≤ (R.pages false).prod R.noiseBase := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hx, hy⟩ := sees_prod.mp hz
  exact (R.sees_transcript _).mpr ⟨((R.sees_pages _).mp hx).1, hy,
    fun i a => (R.signal_upper hx i a).add (R.auto_cap hy i a)⟩
theorem pages_lower :
    (R.pages true).left R.seedEnv ≤ R.transcript R.full := by
  refine Read.le_iff.mpr fun W z hz => sees_left.mpr ⟨hz.assigns, ?_⟩
  obtain ⟨hb, hy, h⟩ := (R.sees_transcript _).mp hz
  refine R.signal_lower hb fun i a => ?_
  exact (has_add_right (R.auto_cap hy i a)).mp
    ((h i a).mono (L.view_mono (R.radial_cap i a) (R.radial_full i a)
      (fun r _ => (S.curve T i a).cap_le_full r)))
theorem recover :
    (R.noises R.winMode).right R.pageEnv ≤ R.padded ⊔ R.side.left R.seedEnv := by
  refine Read.le_iff.mpr fun W z hz => sees_right.mpr ⟨hz.assigns, ?_⟩
  rw [padded, sees_sup, sees_sup, R.sees_transcript, sees_right, sees_left] at hz
  have hs := hz.2.2
  have ha := hs.assigns
  simp only [side, sees_finset_sup, sees_read (R.sigMix_typed _), ha, true_and,
    Finset.mem_univ, forall_true_left] at hs
  exact R.noise_recover hz.1.2.2 (fun i a => (has_add_left (hs i a)).mp (hz.1.1.2.2 i a))
theorem padded_lower :
    (R.pages true).cost + (R.noises R.winMode).cost ≤ R.padded.cost :=
  Read.cost_decouple' (R.pages_lower.trans le_sup_left) R.side R.recover
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Bounded
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N)
  (v : FinPlace K) (κ : ℝ) (δ : D → ℝ)
private theorem tap_le_id {Y : Type} {a t : ℝ} (h : a ≤ t) {L : ScaledModel v κ} (f : X → Y) :
    (Read.tap (up a) (fun _ => f) : Read L.series (fun _ => A)) ≤
      Read.tap (up t) (fun _ => id) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ht := (World.sees_tap.mp hx).2
  exact World.sees_tap.mpr ⟨hx.assigns, (ht.map (fun _ => f)).cool (by simp [h])⟩
private theorem eventually_list (b : TapList X) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, b.read L.series A ≤ Read.tap (up t) (fun _ => id) := by
  induction b using TapList.induct with
  | zero => simp
  | ask f a =>
    filter_upwards [eventually_ge_atTop a] with t ht L
    rw [TapList.read_ask]
    exact tap_le_id _ _ ht f
  | add _ _ hs hr =>
    filter_upwards [hs, hr] with t h₁ h₂ L
    rw [TapList.read_add]
    exact sup_le (h₁ L) (h₂ L)
variable [Profiles]
private theorem eventually_slot (i : D) (j : Fin N) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, P.slot L δ i j ≤ Read.tap (up t) (fun _ => id) := by
  obtain ⟨a, ha⟩ :=
    ((P.band i j).window_lid 0 (P.top i j) (δ i + (P.win i).slope v κ)).bdd
  filter_upwards [eventually_ge_atTop a] with t ht L
  unfold slot
  refine ((P.win i).read_le_tap_top L ?_).trans (tap_le_id _ _ ht _)
  intro r hr
  specialize ha r ((P.band i j).pos.trans_le hr.1)
  rw [Band.lid_of_mem _ _ _ _ hr] at ha
  exact (le_max_right ..).trans ha
variable [Fintype D] [Costs]
theorem read_bounded (s : J) :
    ∃ M, ∀ L : ScaledModel v κ, (P.read L δ s).cost ≤ const L.U M := by
  obtain ⟨t, ht, hb, hw⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_list (A := A) v κ (P.tap s)).and
      (eventually_all.mpr fun i => eventually_all.mpr (P.eventually_slot v κ δ i)))).exists
  refine ⟨A.drift (up t), fun L => ?_⟩
  rw [← mk_const, ← Read.cost_tap_drift ht]
  apply Read.cost_mono
  refine sup_le (hb L) (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
  split
  · exact hw i j L
  · exact bot_le
variable [Fintype J] {v κ}
theorem cost_eq (L : ScaledModel v κ) :
    const L.U (P.cost L δ) = ∑ s, (P.read L δ s).cost := by
  rw [cost, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨M, h⟩ := P.read_bounded v κ δ s
  exact const_st_of_nonneg (Read.cost_nonneg _) (h L)
theorem bounded : P.Bounded := by
  intro v κ δ
  choose M hM using P.read_bounded v κ δ
  refine ⟨∑ s, M s, fun L => (const_le (u := L.U)).mp ?_⟩
  rw [const_abs, cost_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Read.cost_nonneg _), map_sum]
  exact Finset.sum_le_sum fun s _ => hM s L
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Toll
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {f g : ℝ → ℝ}
def toll (I : Sector) (f : ℝ → ℝ) : Asymptotic L.U :=
  Asymptotic.mk L.U fun k => ∫ r, f r ∂(L.lab k.1).μ I (L.b k.1)
theorem len_win [L.WindowLaws] (I : Sector) (hf : Radial 0 f) :
    (L.win I .id 0 f).len = toll L I f := by
  simpa only [up_zero, Probe.cap_zero, sub_zero, LocalModel.μShape_id, toll] using
    L.win_cap_μ (I := I) (S := .id) hf
theorem toll_sub [Bose] (I : Sector) (hf : Radial 0 f) (hg : Radial 0 g) :
    toll L I f - toll L I g = toll L I (fun r => f r - g r) := by
  rw [toll, toll, ← mk_sub, toll]
  exact congrArg _ (funext fun _ =>
    (integral_sub (integral_ready _ _ _ hf) (integral_ready _ _ _ hg)).symm)
section Curve
variable [Bose] {N : ℕ} {c : Curve N}
theorem toll_resid [L.WindowLaws] (p : Cut) (hc : c.Valid) :
    (L.view p .id 0 c.full).defect (L.view p .id 0 c.cap) = toll L p.J c.resid := by
  rw [ScaledModel.view, ScaledModel.view, Probe.defect_focus _ _ _ p.le,
    Probe.defect_of_ge
      (L.win_mono hc.radial_cap hc.radial_full (fun r _ => c.cap_le_full r)),
    len_win _ _ hc.radial_full, len_win _ _ hc.radial_cap,
    toll_sub _ _ hc.radial_full hc.radial_cap]
  rfl
theorem toll_savings (I : Sector) (hc : c.Valid) :
    ∑ j, (toll L I (listen (c.level j) (c.slope j) c.full) -
      toll L I (listen (c.level j) (c.slope j) (c.comp j))) =
      toll L I c.resid := by
  have hf j := radial_listen (hc.level j) (hc.slope j) hc.radial_full
  have hg j := radial_listen (hc.level j) (hc.slope j) (hc.radial_comp j)
  simp only [toll_sub L I (hf _) (hg _)]
  unfold toll
  rw [← mk_sum]
  congr 1
  funext k
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((μ_ae_pos _ _ _).mono fun _ hr => hc.sum_savings hr)
  · exact fun j _ => (integral_ready _ _ _ (hf j)).sub (integral_ready _ _ _ (hg j))
end Curve
theorem slot_defect [L.WindowLaws] (p : Cut) (hf : Window 0 f) (hg : Window 0 g) :
    (L.view p .id 0 f).defect (L.view p .id 0 g) ≤
      const L.U (p.J.mass * ∫ r, |f r - g r| ∂logHaar) := by
  have hi : Integrable (fun r => f r - g r) logHaar := by
    simpa only [sub_zero] using hf.logIntegrable.sub' hg.logIntegrable
  have hp : Integrable (fun r => max (f r - g r) 0) logHaar :=
    hi.sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hp, Shape.card_id, Nat.cast_one, one_mul, const_le]
  refine mul_le_mul_of_nonneg_left (integral_mono hp hi.abs ?_) measureReal_nonneg
  exact fun _ => max_le (le_abs_self _) (abs_nonneg _)
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.PageCost
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
open MeasureTheory
variable [Finite X] [Nonempty X] [Fintype D]
private theorem at_target (s : J) :
    R.pageRead S.target s = if R.live then P.read L S.δ s else ⊥ := by
  by_cases h : R.live
  · unfold pageRead bare sig
    simp only [h, ite_true]
    rfl
  rw [ite_eq_right h, pageRead, bare, ite_eq_right h, TapList.read_zero, bot_sup_eq]
  refine le_bot_iff.mp (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
  split
  · refine Read.le_iff.mpr fun W x hx => (World.sees_read (R.sig_typed i)).mpr ⟨hx.assigns, ?_⟩
    simp only [sig, ite_eq_right h]
    exact W.has_const _ _
  · exact le_rfl
variable [Fintype J]
private theorem sum_price_le (lower : Bool) {f g : D → Fin N → ℝ → ℝ}
    (h : ∀ i j,
      (L.view (P.win i).cut .id 0 (f i j)).defect (L.view (P.win i).cut .id 0 (g i j)) ≤
        const L.U (S.slotErr T lower i j)) :
    ∑ s, (R.pageRead f s).cost ≤ ∑ s, (R.pageRead g s).cost + const L.U (S.error T lower) := by
  rw [error, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => Read.UB.cost ?_
  rw [pageRead, pageRead, map_sum]
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => ?_) _
  rw [map_sum]
  refine Read.ub_finset_sup fun j _ => ?_
  split
  · exact (Probe.read_ub (R.sig_typed i) _ _).weaken (h i j)
  · exact (Read.ub_refl _).weaken ((Probe.defect_nonneg _ _).trans (h i j))
def pageBill (_R : S.Run T L) :=
  ∑ s, const L.U (A.drift (up (S.raiseBy T s)))
variable [Costs] [Profiles]
private theorem sum_target :
    ∑ s, (R.pageRead S.target s).cost = const L.U R.protocol := by
  simp only [R.at_target, protocol]
  split
  · rw [P.cost_eq]
  · simp
theorem pages_cost (lower : Bool) :
    |(R.pages lower).cost - R.pageBill - const L.U R.protocol| ≤
      const L.U (S.error T lower) := by
  rw [pages, Read.pi_cost]
  simp only [Read.cost_raise _ (R.raise_nonneg _),
    Read.cost_tap_drift (R.raise_nonneg _), onPage, mk_const]
  rw [Finset.sum_add_distrib, pageBill, add_sub_cancel_right, ← R.sum_target,
    abs_sub_le_iff]
  have ht i j : Window 0 (S.target i j) := (P.band i j).window_lid ..
  constructor
  · exact sub_le_iff_le_add'.mpr (R.sum_price_le lower fun i j =>
      slot_defect L _ (R.ok.window lower i j) (ht i j))
  · refine sub_le_iff_le_add'.mpr (R.sum_price_le lower fun i j => ?_)
    rw [slotErr]
    simpa only [abs_sub_comm (S.target i j _)] using
      slot_defect L (P.win i).cut (ht i j) (R.ok.window lower i j)
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Seed
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Asymptotic Filter Topology
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [Bose]
variable {b : L.I → ℝ} (hb : ∃ g > 0, ∀ i, L.b i = g * b i)
include hb
private theorem loss (h : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => Seed.loss v.resPrime h (b i) (s / L.b i)) L.u (𝓝 0) := by
  obtain ⟨g, hg, hbg⟩ := hb
  have beq i : L.b i / g = b i := by rw [hbg, mul_div_cancel_left₀ _ hg.ne']
  have bt : Tendsto b L.u atTop := (L.tendsto_b.atTop_div_const hg).congr beq
  refine Bose.tends_seed_loss _ _ bt (div_pos hs hg) (.of_forall fun i => ?_)
  exact le_of_eq (by
    rw [← beq]
    have hp := L.b_pos i
    field_simp)
variable [L.WindowLaws]
theorem win_seed (I : Sector)
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (σ : F →+* L.B)
    (h : ℝ) {s : ℝ} (hs : 0 < s) :
    let P := L.win I .id 0 (fun r => max 0 (h - s / r))
    P.len ≤
      (P.read (fun j x => L.red j (σ (Seed.value F x))) :
        Read L.series (fun j => Env.atom I (Seed (b j.1)))).cost := by
  let d i := Seed.loss v.resPrime h (b i) (s / L.b i)
  have h0 : Asymptotic.pack L.u (LocalModel.U L.B) (fun i => const _ (d i)) = 0 := by
    rw [pack_const, mk_eq_zero.mpr (L.loss hb h hs), map_zero]
  dsimp only
  rw [win_hinge hs, up_zero,
    ← Read.pack_read (A := fun i _ => Env.atom I (Seed (b i)))
      (f := fun i k x => (L.lab i).red k (σ (Seed.value F x)))
      _ (.of_forall fun _ => .of_forall fun _ => Env.typed_atom),
    ← add_zero (Read.cost _), ← h0,
    Probe.len_pack, Read.cost_pack, ← pack_add]
  refine monotone_pack fun i => ?_
  simpa only [Probe.cap_zero] using
    (L.lab i).bose.ask_seed I h (b i) σ (div_pos hs (L.b_pos i))
end OAI.NumberTheory.Beal.ScaledModel
end
end
end

-- OAI.NumberTheory.Beal.Sensor.NoiseCost
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
variable [Fintype D]
def space (f : P.Noise → ℝ → ℝ) :=
  ∑ u : P.Noise, toll L u.2.2.val (R.ear u (f u))
def excess (_R : S.Run T L) :=
  ∑ i, ∑ a : P.Piece i, toll L a.val (S.curve T i a).resid
theorem space_sub [Bose] : R.space R.winMode - R.space R.extraMode = R.excess := by
  rw [space, space, ← Finset.sum_sub_distrib]
  unfold Noise
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    toll_savings (c := S.curve T i a) L a.val (R.ok.curve i a)
variable [Profiles]
theorem noises_ub {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    (R.noises f).UB R.noiseBase (R.space f) := by
  refine Read.ub_finset_sup fun u _ => ?_
  refine Read.UB.comap (.of_forall fun _ _ _ _ h => h u) ?_
  let p : Probe L.series u.2.2.val L.R := .tap 0
  have h := Probe.ub_raise_read (L.win u.2.2.val .id 0 (R.ear u (f u))) p
    (R.noise_typed u) (R.level_nonneg u)
  have hr := R.radial_ear u (hf u)
  unfold p at h
  rw [Probe.read_tap (R.noise_typed u), Read.tap_zero,
    Probe.defect_tap_right (L.tap_le_win_zero hr), Probe.cap_zero, len_win _ _ hr] at h
  exact h
variable [Bose]
omit [Fintype D] in
private theorem fill (u : P.Noise) :
    toll L u.2.2.val (R.ear u (R.winMode u)) ≤
      (R.noiseRead u (R.winMode u)).cost := by
  have hr := R.radial_ear u (R.radial_win u)
  rw [← len_win _ _ hr, noiseRead]
  rcases u with ⟨i,j,a⟩
  let c := S.curve T i a
  have hc : c.Valid := R.ok.curve i a
  have hpos := add_pos_of_pos_of_nonneg hc.Q (hc.slope j)
  rw [L.win_congr hr (Radial.hinge 0 (c.H - c.level j) hpos) (fun _ h => hc.listen_full h j)]
  exact L.win_seed R.scale _ R.σ _ hpos
theorem noise_full :
    (R.noises R.winMode).cost = R.noiseBase.cost + R.space R.winMode := by
  refine le_antisymm (R.noises_ub R.radial_win).cost ?_
  rw [noises, noiseBase, Read.pi_cost, Read.pi_cost, space, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Read.cost_raise _ (R.level_nonneg u), Read.cost_bot, zero_add,
    Read.cost_raise _ (R.level_nonneg u), add_comm]
  exact add_le_add (R.fill u) le_rfl
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Account
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
omit [Finite X] [Nonempty X] in
theorem outer_backing [Costs] :
    outer L.u (LocalModel.U L.B) R.backing = R.pageBill + R.noiseBase.cost + R.excess := by
  rw [backing, outer_mk, mk_add, mk_add,
    pageBill, noiseBase, Read.pi_cost, excess]
  rw [mk_const, map_sum, mk_sum, mk_sum]
  simp only [Read.raise_bot (R.level_nonneg _),
    Read.cost_tap_drift (R.level_nonneg _), mk_sum]
  rfl
variable [Profiles]
theorem padding :
    R.padded.cost ≤ (R.transcript R.full).cost + R.space R.extraMode := by
  have hb : R.noiseBase.right R.pageEnv ≤ R.transcript R.full :=
    (le_trans (b := R.base) le_sup_right le_sup_left)
  exact ((((R.noises_ub R.radial_extra).comap (.of_forall fun _ => Env.local_snd)).sup_left
    (R.transcript R.full)).mono le_rfl (sup_le le_rfl hb)).cost
variable [Bose]
theorem residual_ub :
    (R.transcript R.full).UB (R.transcript R.cap) R.excess := by
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun a _ => ?_) _
  exact (Probe.read_ub (R.mix_typed i) _ _).weaken
    (toll_resid L (focus P i a) (R.ok.curve i a)).le
theorem cost_upper :
    (R.transcript R.full).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  rw [← Read.prod_cost]
  exact R.residual_ub.cost.trans (add_le_add (Read.cost_mono R.cap_upper) le_rfl)
theorem cost_lower :
    (R.pages true).cost + R.noiseBase.cost + R.excess ≤ (R.transcript R.full).cost := by
  have h := R.padded_lower.trans R.padding
  rw [noise_full, ← add_assoc] at h
  rw [← space_sub, ← add_sub_assoc, sub_le_iff_le_add]
  exact h
omit [Profiles] [Bose] in
private theorem subBacking {G : Type} [AddCommGroup G] (p b e a z : G) :
    p + b + e - (a + b + e) - z = p - a - z := by abel
theorem bracket_of_cost [Costs]
    (h : (R.transcript R.full).cost = outer L.u (LocalModel.U L.B) R.raw) : R.Bracket := by
  constructor
  · rw [← outer_le (v := LocalModel.U L.B), map_neg, map_sub, map_sub,
      outer_const, outer_const, ← h, R.outer_backing]
    refine le_trans ?_ (sub_le_sub (sub_le_sub R.cost_lower le_rfl) le_rfl)
    rw [subBacking]
    exact (abs_le.mp (R.pages_cost true)).1
  · rw [← outer_le (v := LocalModel.U L.B), map_sub, map_sub,
      outer_const, outer_const, ← h, R.outer_backing]
    refine le_trans (sub_le_sub (sub_le_sub R.cost_upper le_rfl) le_rfl) ?_
    rw [subBacking]
    exact (abs_le.mp (R.pages_cost false)).2
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.BaseReading
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.TapList
open Cone ProbeCalculus
variable {X : Type} [Finite X] (M : PriceModel)
def body : TapList X →+ Body M X where
  toFun b := Body.view M b.view
  map_zero' := by simp
  map_add' _ _ := by rw [view_add, Body.view_sup]
theorem body_ask {Y : Type} (f : X → Y) (h : ℝ) :
    body M (ask f h) = Body.tap M (up h) f := by
  rw [body, AddMonoidHom.coe_mk, ZeroHom.coe_mk, view_ask]
  rfl
theorem body_pull {Y : Type} [Finite Y] (b : TapList X) (f : Y → X) :
    body M (b.pull f) = (body M b).comap f := by
  induction b using induct <;> simp_all [body_ask]
variable [Nonempty X] {ι : Type} {u : Ultrafilter ι} (L : Series u) (A : Env X)
theorem realizes (b : TapList X) :
    (b.read L A).Realizes (fun k => body (L.lab k) b) := by
  induction b using induct with
  | zero => simpa only [read_zero, map_zero] using Read.realizes_bot (L := L) (A := fun _ => A)
  | ask => simp only [read_ask, body_ask]; exact Read.realizes_tap ..
  | add _ _ ih kh => simp only [read_add, map_add]; exact ih.sup kh
theorem read_raise (b : TapList X) {t : ℝ} (ht : 0 ≤ t) :
    (b.raise t).read L A = (b.read L A).raise t := by
  rw [raise, read_add, read_ask, ← Read.raise_bot ht]
  induction b using induct with
  | zero => simp
  | ask => rw [shift_ask, read_ask, read_ask, Read.raise_tap _ _ ht, up_add]
  | add _ _ ih kh =>
    rw [map_add, read_add, read_add, Read.raise_sup _ _ ht, ← ih, ← kh, sup_sup_sup_comm,
      sup_idem]
end OAI.NumberTheory.Beal.WindowPrice.TapList
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
section Realize
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
private theorem realize_pi {α : Type} [Fintype α] {X : α → ι → Type}
    [∀ j k, Finite (X j k)] [∀ j k, Nonempty (X j k)]
    {A : ∀ j k, Env (X j k)}
    {p : ∀ j, Read C (A j)}
    {b : ∀ j k, Body (C.lab k) (X j k)}
    (h : ∀ j, (p j).Realizes (b j)) :
    (Read.pi p).Realizes (fun k => ∑ j, (b j k).comap (fun x => x j)) := by
  exact Read.realizes_finset_sup (A := fun k => Env.pi (fun j => A j k))
    (R := fun j => (p j).comap (fun _ x => x j))
    (b := fun j k => (b j k).comap (fun x => x j))
    (fun j _ => (h j).comap (.of_forall fun _ _ _ _ hr => hr j))
private theorem realize_prod {X Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A : ∀ k, Env (X k)} {B : ∀ k, Env (Y k)}
    {p : Read C A} {q : Read C B}
    {b : ∀ k, Body (C.lab k) (X k)}
    {d : ∀ k, Body (C.lab k) (Y k)}
    (hp : p.Realizes b) (hq : q.Realizes d) :
    (p.prod q).Realizes (fun k => (b k).comap Prod.fst + (d k).comap Prod.snd) :=
  (hp.comap (.of_forall fun _ => Env.local_fst)).sup
    (hq.comap (.of_forall fun _ => Env.local_snd))
end Realize
variable [Fintype J] [Fintype D]
abbrev hardware (k : L.I) := P.rig R.e S.h T R.live (R.b k)
variable [Finite X] [Nonempty X]
theorem realizes_base :
    R.base.Realizes (fun k => Body.view (L.series.lab k) (R.hardware k.1).tap) := by
  have hp s :
      ((R.bare s).raise (S.raiseBy T s)).Realizes
        (fun k => TapList.body (L.series.lab k)
          ((if R.live then P.tap s else 0).raise (S.raiseBy T s))) := by
    rw [bare, ← TapList.read_raise _ _ _ (R.raise_nonneg s)]
    exact TapList.realizes ..
  have hn u :
      (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u)).Realizes
        (fun k => Body.tap (L.series.lab k) (up (P.level S.h T u)) id) := by
    rw [Read.raise_bot (R.level_nonneg u)]
    exact Read.realizes_tap ..
  refine ((realize_prod (realize_pi hp) (realize_pi hn)).add_tap_zero (fun _ => id)).congr ?_
  apply Eventually.of_forall
  intro k
  change _ = TapList.body _ (P.rigTap S.h T R.live (R.b k.1))
  simp only [rigTap, map_add, map_sum, TapList.body_pull, TapList.body_ask, up_zero,
    Body.comap_sum, Body.comap_comap, Body.comap_tap]
  rfl
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Lift
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
open NumberField
private def Codes (L : ScaledModel v κ) (k : L.ι) (x : L.B) (y : L.R k) : Prop :=
  x ∈ (L.lab k.1).S k.2 ∧ L.red k x = y
private theorem Codes.add {k : L.ι} {x x' : L.B} {y y' : L.R k}
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x + x') (y + y') :=
  ⟨add_mem h.1 h'.1, ((L.lab k.1).red_add h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩
private theorem Codes.mul {k : L.ι} {x x' : L.B} {y y' : L.R k}
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x * x') (y * y') :=
  ⟨mul_mem h.1 h'.1, ((L.lab k.1).red_mul h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩
private theorem codes_zero {k : L.ι} : Codes L k 0 0 :=
  ⟨zero_mem _, (L.lab k.1).red_zero _⟩
private theorem codes_sum {k : L.ι} {ι : Type} {x : ι → L.B} {y : ι → L.R k}
    {s : Finset ι} (h : ∀ j, Codes L k (x j) (y j)) :
    Codes L k (∑ j ∈ s, x j) (∑ j ∈ s, y j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (codes_zero (k := k))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j).add ih
private theorem codes_glob (k : L.ι) (x : 𝓞 K) :
    Codes L k (R.σ (R.e x)) (L.glob k x) := by
  rw [← RingHom.comp_apply, R.emb]
  exact ⟨L.emb_mem x _ _, L.red_emb ..⟩
private theorem eventually_seed :
    ∀ᶠ k in L.U, ∀ x : Seed (R.b k.1),
      Codes L k (R.σ (Seed.value R.F x)) (R.noise k x) := by
  rw [L.eventually_iff]
  apply Eventually.of_forall
  intro m
  dsimp only
  refine eventually_all.mpr fun x => ?_
  have h := (L.lab m).mem_O_of_isIntegral ((Seed.value_integral R.F x).map R.σ.toIntAlgHom)
  exact ((L.lab m).eventually_mem_S h).mono fun _ hk => ⟨hk, rfl⟩
private theorem eventually_phase (i : D) :
    ∀ᶠ k in L.U, ∀ t, Codes L k (R.phase i t k.1) (L.red k (R.phase i t k.1)) := by
  rw [L.eventually_iff]
  exact .of_forall fun m => eventually_all.mpr fun t =>
    ((L.lab m).eventually_mem_S (R.phase_O i t m)).mono fun _ hk => ⟨hk, rfl⟩
variable [Fintype J] [Fintype D]
def sensed (i : D) (m : L.I) : P.Assign (R.b m) → L.B :=
  (R.hardware m).signal R.σ (R.z m) i
def lifted (i : D) (k : L.ι) : R.Data k → L.B :=
  (R.hardware k.1).signal R.σ (fun j t => R.phase j t k.1) i
theorem sensed_integral (i : D) (m : L.I) (x : P.Assign (R.b m)) :
    (L.lab m).av (R.sensed i m x) ≤ 1 := by
  refine ((R.hardware m).av_signal_lt (L.lab m).toPriceAt R.σ (R.z m) i zero_lt_one
    (fun t => ?_) x).le
  rw [R.av, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos ((P.floorScore_pos S.pos R.ok.t_pos i).trans (R.ok.score_gt i t)) (L.b_pos m)
theorem scaled (i : D) (k : L.ι) (x : R.Data k) :
    R.gauge i k.1 * R.lifted i k x = R.sensed i k.1 x := by
  rw [lifted, PowerPrice.Rig.signal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, phase, mul_div_cancel₀ _ (R.gauge_ne i k.1)]
theorem typed_lifted (i : D) (k : L.ι) :
    (R.env k).Typed (P.win i).cut.I (R.lifted i k) :=
  (R.hardware k.1).signal_typed (P.rig_typed _ _ _ _ _) _ _ _
theorem lift (i : D) :
    ∀ᶠ k in L.U, ∀ x,
      R.lifted i k x ∈ (L.lab k.1).S k.2 ∧ L.red k (R.lifted i k x) = R.mix i k x := by
  filter_upwards [R.eventually_seed, R.eventually_phase i] with k hs hp x
  change Codes L k _ _
  rw [lifted, PowerPrice.Rig.signal]
  unfold Term
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option]
  rw [Finset.sum_add_distrib, mix]
  refine Codes.add ?_ ?_
  · rw [Fin.sum_univ_castSucc]
    have hz : (R.hardware k.1).coeff i (Fin.last _, none) x = 0 := by
      simp [hardware, rig, coefficient, carrier]
    rw [hz, map_zero, mul_zero, add_zero]
    refine codes_sum fun j => Codes.mul (hp _) ?_
    change Codes L k (R.σ (R.e (P.carrier _ _ _ _))) _
    rw [carrier, sig]
    split
    · rw [Fin.lastCases_castSucc]
      exact R.codes_glob ..
    · change Codes L k (R.σ (R.e 0)) _
      rw [map_zero, map_zero]
      exact codes_zero
  · rw [Finset.sum_comm]
    refine codes_sum fun a => codes_sum fun j => ?_
    change Codes L k (_ * R.σ (R.e (P.win i).d * _)) _
    rw [map_mul, ← mul_assoc]
    exact ((hp _).mul (R.codes_glob ..)).mul (hs _)
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Send
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable [Profiles]
theorem send_full (i : D) :
    R.send i (R.full i) =
      (L.win (P.win i).cut.I .id 0 (R.full i (P.core i))).read (R.mix i) := by
  refine Read.ext fun W x hx => ?_
  simp only [send, World.sees_finset_sup, World.sees_read (R.mix_typed i), hx,
    Finset.mem_univ, true_and, forall_true_left]
  exact (has_full_iff (P.win i).cut.partition_parts ⟨P.core i⟩ (R.radial_full i (P.core i))).symm
def signalBody (i : D) (k : L.ι) : Body (L.series.lab k) (R.Data k) :=
  (Leg.power (L.series.lab k) (R.sensed i k.1)).atSite (up (height S.h T))
variable [Bose]
theorem realizes_send (i : D) :
    (R.send i (R.full i)).Realizes (R.signalBody i) := by
  have hl : ∀ᶠ k in L.U, R.mix i k = fun x => L.red k (R.lifted i k x) :=
    (R.lift i).mono fun _ hk => funext fun x => (hk x).2.symm
  rw [send_full, Probe.read_congr (R.mix_typed i) hl]
  have hu := Eventually.of_forall (f := L.u.toFilter) (R.av_gauge i)
  have hx := (R.lift i).mono fun k hk => And.intro (R.typed_lifted i k) (fun x => (hk x).1)
  refine (L.realizes_hinge (t := height S.h T)
    (P.floorScore_pos S.pos R.ok.t_pos i) hu hx).congr ?_
  exact .of_forall fun k => by simp only [R.scaled i k, signalBody]
theorem cost_full :
    (R.transcript R.full).cost = outer L.u (LocalModel.U L.B) R.raw := by
  have h := R.realizes_base.sup (Read.realizes_finset_sup
    (d := Finset.univ) (fun i _ => R.realizes_send i))
  rw [transcript, h.cost, raw, Mux.raw, outer_mk]
  congr 1
  funext k
  rw [← add_assoc, add_comm (Body.tap ..), PowerPrice.Rig.absorb_tap]
  exact ((R.hardware k.1).cost_eq_power _ _ _ (fun i => R.sensed_integral i k.1)).symm
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Main
section
namespace OAI.NumberTheory.Beal.WindowPrice
theorem sensorFormula [Cone.Costs] [Bose] [Profiles] : SensorFormula := by
  intro K _ _ X _ _ A J D _ _ N P
  refine ⟨Mux.formula_limit ?_, P.bounded⟩
  exact fun R => R.bracket_of_cost R.cost_full
end OAI.NumberTheory.Beal.WindowPrice
end

-- OAI.NumberTheory.Beal.WindowProtocol.Fee
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith
variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)
def fee [Finite X] [Fintype D] : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms)
def discount (κ : ℝ) (i : D) := -κ * (P.win i).tau
def Covered (V : Finset (FinPlace K)) : Prop :=
  ∀ i v, v ∉ V → v.abv (P.win i).d = 1
omit [NumberField K] in
lemma weight_pos (i : D) : 0 < P.weight i :=
  div_pos (P.win i).cut.I.mass_pos (P.base i).pos
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.WindowProtocol.Page
section
section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : GHZSystem e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)
structure Page : Prop where
  bounded (v : FinPlace K) (κ : ℝ) (δ : D → ℝ) :
    ∃ M : ℝ, ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M
  equal (v v' : FinPlace K) (δ : D → ℝ) :
    P.cost (Z.coldLab v) δ = P.cost (Z.coldLab v') δ
  dom (v₀ : FinPlace K) (hd : ∀ i, (P.win i).d = 1)
      {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ) :
    P.cost (Z.thermalLab hk z) δ ≤ P.cost (Z.coldLab v₀) δ
  pf (v₀ : FinPlace K) {V : Finset (FinPlace K)} (hc : P.Covered V) {κ : ℝ} (hk : 0 < κ) :
    ∑ v ∈ V, v.place.weight *
        (P.cost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0)) ≤
      P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ * P.fee
  hom (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    (P.scale g 1 one_pos).cost (Z.coldLab v) (g • δ) = g * P.cost (Z.coldLab v) δ
  cold_scale (v : FinPlace K) (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    P.cost ((Z.coldLab v).scale g hg) δ =
      g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost (Z.coldLab v) δ
  thermal_scale {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ)
      {g : ℝ} (hg : 0 < g) :
    P.cost ((Z.thermalLab hk z).scale g hg) δ =
      g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost (Z.thermalLab hk z) δ
def WindowProtocol : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N),
      Page Z P
end OAI.NumberTheory.Beal.Gauss.Zoom
end
end

-- OAI.NumberTheory.Beal.PowerPrice.Trial
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S : Type} {ι : S → Type} {A X B : Type} [Field A] [Field B]
abbrev Var (X : Type) (ι : S → Type) :=
  Sigma ι ⊕ S × Fin (Nat.card X)
def sig {C : Type} (z : Var X ι → C) (s : S) (i : ι s) :=
  z (.inl ⟨s, i⟩)
def mark {C : Type} [One C] (z : Var X ι → C) (s : S) (k : Fin (Nat.card X)) : C :=
  if k.val = 0 then 1 else z (.inr ⟨s, k⟩)
def extend (X : Type) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) : Var X ι → ℝ :=
  Sum.elim (fun p => w p.1 p.2) (fun p => f p.1 p.2.val)
lemma smul_extend (w : ∀ s, ι s → ℝ) (g : ℝ) :
    g • extend X w 0 = extend X (g • w) 0 := by
  ext (p|p)
  · rfl
  · simp [extend]
variable [Fintype S] [∀ s, Fintype (ι s)]
def vars (X : Type) (a : Arena A B) (w : ∀ s, ι s → ℝ) :=
  sig (a.x (extend X w 0))
lemma av_vars {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (s : S) (i : ι s) :
    p.av (vars X a w s i) = Real.exp (-w s i) :=
  ha _ _
namespace Rig
variable (R : Rig A X ι) [Finite X] [Nonempty X]
def trial : Trial A (Var X ι) X where
  env := R.env
  tap := R.tap
  S := S
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s k x := mark MvPolynomial.X s k *
    R.signal MvPolynomial.C (sig MvPolynomial.X) s x ^ k.val
  sep := R.separates
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun x => by simp [mark]⟩
  integral s k x := by
    apply mul_mem
    · unfold mark
      split
      · exact one_mem _
      · exact intPoly_X _
    · apply pow_mem
      exact sum_mem fun i _ =>
        mul_mem (intPoly_X _) (intPoly_C (R.integral s i x))
lemma trial_dim : R.trial.dim = (1 + Fintype.card S) * Real.log (Nat.card X) := by
  change Real.log _ + (∑ _s : S, Real.log (Nat.card (Fin (Nat.card X)))) = _
  simp [add_mul]
lemma trial_scale (g : ℝ) : (R.scale g).trial = R.trial.scale g := by
  unfold Trial.scale trial
  simp only [scale, up_mul]
  rfl
lemma trial_eval (σ : A →+* B) (z : Var X ι → B) (s : S) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.eval₂Hom σ z (R.trial.coeff s k x) =
      mark z s k * R.signal σ (sig z) s x ^ k.val := by
  dsimp only [trial]
  rw [map_mul, map_pow]
  congr 1
  · unfold mark
    split <;> simp
  simp [signal, sig]
lemma trial_eval_gauss (a : Arena A B) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ)
    (s : S) (k : Fin (Nat.card X)) (x : X) :
    a.eval (extend X w f) (R.trial.coeff s k x) =
      mark (a.x (extend X w f)) s k * R.signal a.emb (vars X a w) s x ^ k.val :=
  R.trial_eval _ (a.x (extend X w f)) s k x
omit [Finite X] [Nonempty X] in
lemma av_mark {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) (s : S) (hf : f s 0 = 0)
    (k : Fin (Nat.card X)) :
    p.av (mark (a.x (extend X w f)) s k) = Real.exp (-f s k.val) := by
  unfold mark
  split
  · rename_i h
    rw [map_one, h, hf, neg_zero, Real.exp_zero]
  exact ha _ _
end Rig
end OAI.NumberTheory.Beal.PowerPrice
end
end
end

-- OAI.NumberTheory.Beal.PowerPrice.Penalty
section
section
noncomputable section
open Real Finset
open scoped BigOperators
namespace OAI.NumberTheory.Beal.PowerPrice
open OAI.Combinatorics
def pen (r b : ℝ) (k : ℕ) : ℝ :=
  k * (max 0 (log k - log (b*r) - 1)) / (2*b)
@[simp] lemma pen_zero (r b : ℝ) : pen r b 0 = 0 := by
  simp [pen]
lemma pen_mono (r : ℝ) {b : ℝ} (hb : 0 < b) : Monotone (pen r b) := by
  intro k l h
  unfold pen
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, zero_mul]; positivity
  have hk' : 0 < k := k.pos_of_ne_zero hk
  gcongr
private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x + 1) ≤ y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hy.le
  rw [← log_div hy.ne' h.ne', mul_comm, ← le_div_iff₀ h, ← le_sub_iff_add_le]
  exact log_le_sub_one_of_pos (by positivity)
lemma pow_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    exp (-b * pen r b k) * z^k ≤ exp (b*r/2 * z^2) := by
  by_cases hk : k = 0
  · rw [hk, pen_zero, mul_zero, exp_zero, pow_zero, mul_one]
    exact one_le_exp (by positivity)
  rcases hz.eq_or_lt with h | h
  · rw [← h, zero_pow hk, mul_zero]
    positivity
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_exp]
  have t := tangent (Nat.cast_nonneg (α := ℝ) k) (show 0 < b*r*z^2 by positivity)
  rw [log_mul (by positivity) (by positivity), log_pow] at t
  push_cast at t
  have l : (k : ℝ) * (log k - log (b*r) - 1) ≤ pen r b k * (2*b) := by
    rw [pen, div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
  linear_combination t / 2 + l / 2
def G (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 / 2 * (log (p.2 + p.1) - log r - eulerMascheroniConstant) + r / 2
lemma G_continuousAt (r : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousAt (G r) (0,m) := by
  unfold G
  fun_prop (disch := simp; positivity)
lemma G_limit {m : ℝ} (hm : 0 < m) (α : ℝ) :
    G (m * exp (-2*α)) (0,m) =
      m * (α - eulerMascheroniConstant/2 + exp (-2*α)/2) := by
  simp only [G, add_zero]
  rw [log_mul hm.ne' (by positivity), log_exp]
  ring
private lemma pen_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (k : ℕ) :
    pen r b k ≤ ((k : ℝ) * log k - k * (log (b*r) + 1) + b*r) / (2*b) := by
  rw [pen]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · linear_combination tangent (Nat.cast_nonneg (α := ℝ) k) (show 0 < b*r by positivity)
  · linear_combination mul_nonneg hb.le hr.le
lemma expect_pen_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) {n : ℕ} (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, pen r b (k.val i) ≤ G r (1/b, d/n/b) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  refine (expect_le_expect fun k _ => pen_le hr hb (k.val i)).trans ?_
  rw [← expect_div, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← expect_mul _ _ (log (b*r)+1), WeakComposition.expect_val]
  simp only [G]
  rw [← add_div, log_div (by positivity) hb.ne', log_mul hb.ne' hr.ne']
  linear_combination WeakComposition.expect_mul_log_le d i / (2*b) + r/2 * mul_inv_cancel₀ hb.ne'
end OAI.NumberTheory.Beal.PowerPrice
end
end
end

-- OAI.NumberTheory.Beal.PowerPrice.Torus
section
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Real Finset
open scoped BigOperators RealInnerProductSpace
private lemma sign_energy {ν ι : Type} [Fintype ι] [Fintype (ν → Bool)]
    (v : ι → ν) (hv : Function.Injective v) (z : ι → ℂ) :
    (𝔼 d : ν → Bool, ‖∑ i, if d (v i) then -z i else z i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [← Fintype.expect_const (ι := ν → Bool) ⟪z i, z i⟫]
    refine expect_congr rfl fun d _ => ?_
    split
    · rw [inner_neg_left, inner_neg_right, neg_neg]
    · rfl
  · intro j _ h
    rw [← neg_eq_self, ← expect_neg_distrib]
    let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
      if v i = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
    apply Fintype.expect_equiv e
    intro d
    rw [← inner_neg_left]
    congr 1
    · cases hd : d (v i) <;> simp [e, hd]
    · simp [e, hv.ne h.symm]
  · simp
open Gauss
variable {K A X S : Type} {ι : S → Type} [Field K] [Field A]
def Rig.RMS [∀ s, Fintype (ι s)] [NumberField K] [Fintype X]
    (R : Rig A X ι) (e : K →+* A) (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ) : Prop :=
  ∃ B : (K →+* ℂ) → S → ℝ,
    (∀ (σ : A →+* ℂ) s, ∑ i, exp (2 * ρ (σ.comp e) s i) *
      (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B (σ.comp e) s) ∧
    (∀ s, 𝔼 σ, B σ s ≤ 1)
def charges (m : S → ℝ) (α b ε : ℝ) (s : S) (k : ℕ) :=
  ε * pen (m s * exp (-2*α)) b k
@[simp] public lemma charges_zero (m : S → ℝ) (α b ε : ℝ) (s : S) :
    charges m α b ε s 0 = 0 := by simp [charges]
private def signed (z : Var X ι → ℂ) (d : Var X ι → Bool) (j : Var X ι) :=
  if d j then -z j else z j
private def radius (ρ : ∀ s, ι s → ℝ) (m : S → ℝ) (α b : ℝ) : Var X ι → ℝ :=
  extend X (fun s i => α + ρ s i) (charges m α b (-b))
variable [∀ s, Fintype (ι s)] (R : Rig A X ι)
section Single
variable (σ : A →+* ℂ) {ρ : ∀ s, ι s → ℝ} {m : S → ℝ} {α b : ℝ}
  {z : Var X ι → ℂ} (hz : ∀ j, ‖z j‖ = exp (radius ρ m α b j))
include hz
private lemma entry [Fintype S] [Finite X] [Nonempty X] (d : Var X ι → Bool) (x : X)
    (s : S) (k : Fin (Nat.card X)) (hb : 0 < b) (hm : 0 < m s) :
    ‖MvPolynomial.eval₂Hom σ (signed z d) (R.trial.coeff s k x)‖ ≤
      exp (b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signed z d)) s x‖ ^ 2) := by
  have h : ‖mark (signed z d) s k‖ =
      exp (-b * pen (m s * exp (-2*α)) b k.val) := by
    unfold mark
    split
    · rename_i h
      rw [norm_one, h, pen_zero, mul_zero, exp_zero]
    unfold signed
    split
    · rw [norm_neg]; exact hz _
    · exact hz _
  rw [R.trial_eval, norm_mul, norm_pow, h]
  exact pow_le (by positivity) hb _ (norm_nonneg _)
variable [Fintype (Var X ι → Bool)]
private lemma energy (x : X) (s : S) :
    (𝔼 d, ‖R.signal σ (sig (signed z d)) s x‖ ^ 2) =
      exp (2 * α) * ∑ i, exp (2 * ρ s i) * ‖σ (R.coeff s i x)‖ ^ 2 := by
  simp only [Rig.signal, sig, signed, ite_mul, neg_mul]
  rw [sign_energy, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, hz,
      show radius (X:=X) ρ m α b _ = α + ρ s i from rfl]
    simp only [sq, two_mul, exp_add]; ac_rfl
  · intro i j h
    simpa using h
private lemma average [Fintype X] (s : S) {B : ℝ} (hb : 0 < b) (hm : 0 < m s)
    (h : ∑ i, exp (2 * ρ s i) * (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B) :
    (𝔼 d, 𝔼 x, b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signed z d)) s x‖ ^ 2)
      ≤ b * (m s / 2 * B) := by
  rw [expect_comm]
  simp_rw [← mul_expect, energy R σ hz, ← mul_expect, expect_sum_comm, ← mul_expect]
  rw [neg_mul, exp_neg]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) hb.le)
  field_simp
end Single
def wt (Q : ∀ s, ι s → ℝ) (b : ℝ) (s : S) (i : ι s) :=
  Q s i / b
def shift (Q : ∀ s, ι s → ℝ) (κ α : ℝ) (ρ : ∀ s, ι s → ℝ)
    (s : S) (i : ι s) :=
  Q s i + κ * (α + ρ s i)
lemma arch_exists [NumberField K] [Fintype S] [Fintype X] [Nonempty X]
    [Fintype (Var X ι → Bool)]
    {e : K →+* A} (Q : ∀ s, ι s → ℝ) (α : ℝ) {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ}
    (hR : R.RMS e ρ) {m : S → ℝ} (hm : ∀ s, 0 < m s)
    {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    ∃ M : (K →+* ℂ) → ℝ, (𝔼 σ, M σ ≤ b * ∑ s, m s / 2) ∧
      R.trial.Arch e (fun σ j =>
        let w := extend X (wt Q b) (charges m α b (κ/(1+q))) j
        (extend X (wt (shift Q κ α (ρ σ)) b) 0 j - w +
          q * (extend X (wt Q b) 0 j - w)) / (κ/b)) M id := by
  obtain ⟨B,hB,hmean⟩ := hR
  refine ⟨fun σ => ∑ s, b * (m s / 2 * B σ s), ?_, ?_⟩
  · rw [expect_sum_comm, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_expect, ← mul_expect]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (div_nonneg (hm s).le (by norm_num)) (hmean s)) hb.le
  intro σ z hz'
  have hz (j) : ‖z j‖ = exp (radius (ρ (σ.comp e)) m α b j) := by
    rw [hz']
    congr 1
    cases j <;>
      simp only [radius, extend, wt, shift, charges, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, sub_self, mul_zero, add_zero] <;>
      field_simp <;> ring
  refine ⟨fun d x => ∑ s, b * (m s * exp (-2*α)) / 2 *
    ‖R.signal σ (sig (signed z d)) s x‖ ^ 2, ?_, ?_⟩
  · intro d x k
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun s _ => entry R σ hz d x s (k s) hb (hm s))
  · simp_rw [expect_sum_comm]
    exact sum_le_sum fun s _ => average R σ hz s hb (hm s) (hB σ s)
end OAI.NumberTheory.Beal.PowerPrice
end
end

-- OAI.NumberTheory.Beal.WindowProtocol.RMS
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset
open scoped Classical BigOperators
variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N) [Finite X]
def rad (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) : ℝ :=
  log (prob (P.base i) j)/2 - (P.win i).rms - log ‖σ (P.win i).d‖
def radius (σ : K →+* ℂ) (i : D) (t : P.Term i) : ℝ :=
  P.rad σ i t.1 + if t.2.isSome then 0 else (P.win i).tau
private def partsBound (c : Cut) : ℝ := if c.J = c.I then 1 else 3
private lemma parts_le (c : Cut) : (c.parts.card : ℝ) ≤ partsBound c := by
  unfold partsBound
  split
  · simp [c.parts_self ‹_›]
  · exact_mod_cast c.card_parts_le_three
local instance : Fintype X := Fintype.ofFinite X
private def moment (w : Win K A) (σ : K →+* ℂ) :=
  𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2
private def mass (w : Win K A) (σ : K →+* ℂ) :=
  (partsBound w.cut + exp (2*w.tau) * moment w σ) / exp (2*w.rms)
private lemma mean_mass (w : Win K A) : 𝔼 σ, mass w σ = 1 := by
  unfold mass
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  let E := partsBound w.cut + exp (2*w.tau) * (𝔼 σ, moment w σ)
  have h : 0 < E := add_pos_of_pos_of_nonneg
    (by unfold partsBound; split <;> norm_num)
    (mul_nonneg (exp_pos _).le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
  change E * (exp (2 * (log E / 2)))⁻¹ = 1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log h, mul_inv_cancel₀ h.ne']
omit [Finite X] [NumberField K] in
private lemma d_ne (σ : K →+* ℂ) (i : D) : σ (P.win i).d ≠ 0 :=
  (map_ne_zero σ).mpr (fun h => (P.win i).ne (NumberField.RingOfIntegers.ext h))
private lemma rad_norm (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    exp (2*P.rad σ i j) * ‖σ (P.win i).d‖^2 =
      prob (P.base i) j / exp (2*(P.win i).rms) := by
  have hd := norm_pos_iff.mpr (d_ne P σ i)
  rw [rad, mul_sub, mul_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_sub, exp_sub, exp_log (prob_pos _ _), two_mul (log _), exp_add, ← sq, exp_log hd,
    div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
variable [Nonempty X] [Fintype J] [Fintype D] {b : ℝ} [Fintype (P.Assign b)]
omit [NumberField K] in
private lemma marginal (s : J) (f : X → ℝ) : (𝔼 x : P.Assign b, f (x.1 s)) = 𝔼 x, f x := by
  let Y : Type := (({ j // j ≠ s } → X) × (P.Noise → Seed b))
  let e : P.Assign b ≃ X × Y :=
    (Equiv.prodCongr (Equiv.piSplitAt s (fun _ => X)) (Equiv.refl _)).trans
      (Equiv.prodAssoc ..)
  let : Fintype Y := Fintype.ofFinite _
  refine (Fintype.expect_equiv e _ (fun p => f p.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp
omit [NumberField K] in
private lemma carrier_second (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    (𝔼 x : P.Assign b, ‖σ (P.carrier true i j x.1)‖^2) ≤
      ‖σ (P.win i).d‖^2 * moment (P.win i) σ := by
  cases j using Fin.lastCases with
  | last =>
    refine le_trans (b := 0) (by simp [carrier]) (mul_nonneg (sq_nonneg _) ?_)
    exact expect_nonneg fun _ _ => sq_nonneg _
  | cast k =>
    simp only [carrier, ↓reduceIte, Fin.lastCases_castSucc]
    rw [marginal P _ (fun x => ‖σ ((P.win i).x x)‖^2), moment, mul_expect]
    apply expect_le_expect
    intro x _
    rw [map_div₀, norm_div, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (d_ne P σ i)))]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable (e : K →+* F)
private lemma rms_slot_bound (σ : F →+* ℂ) (i : D) (j : Fin (N+1)) :
    ∑ o, exp (2*P.radius (σ.comp e) i (j,o)) *
      (𝔼 x, ‖σ (P.coefficient e true b i (j,o) x)‖^2) ≤
        prob (P.base i) j * mass (P.win i) (σ.comp e) := by
  let τ := σ.comp e
  let w := P.win i
  let d := ‖τ w.d‖
  let r := exp (2*P.rad τ i j)
  let s := exp (2*(P.rad τ i j + w.tau))
  rw [Fintype.sum_option]
  refine le_trans (b := s * (d^2 * moment w τ) + partsBound w.cut * (r * d^2))
    (add_le_add (mul_le_mul_of_nonneg_left (carrier_second P τ i j) (exp_pos _).le) ?_) ?_
  · refine le_trans (b := ∑ _o : P.Piece i, r * d^2) (sum_le_sum ?_) ?_
    · intro o _
      simp [coefficient, radius, r, d, w, τ]
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (parts_le _) (by unfold r; positivity)
  · have hs : s = r * exp (2*w.tau) := by rw [← exp_add, ← mul_add]
    have hr : r * d^2 = prob (P.base i) j / exp (2*w.rms) := rad_norm P τ i j
    change _ ≤ prob (P.base i) j * mass w τ
    apply le_of_eq
    rw [hs, mass, ← mul_div_assoc, mul_div_right_comm, ← hr]
    ring
lemma rms_rig (h T : ℝ) :
    (P.rig e h T true b).RMS e P.radius := by
  refine ⟨fun σ i => mass (P.win i) σ, ?_, fun i => (mean_mass _).le⟩
  intro σ i
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum fun j _ => rms_slot_bound P e σ i j).trans_eq (by rw [← sum_mul, sum_prob, one_mul])
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

-- OAI.NumberTheory.Beal.PowerPrice.Empirical
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset
open scoped BigOperators
variable {K A X S B : Type} {ι : S → Type} [Field A] [Field B]
lemma charges_mono (m : S → ℝ) (α : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (s : S) :
    Monotone (charges m α b ε s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pen_mono _ hb h) hε
namespace Rig
variable [Fintype S] [∀ s, Fintype (ι s)] (R : Rig A X ι)
section Finite
variable [Finite X] [Nonempty X]
variable {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
variable (w : ∀ s, ι s → ℝ)
def bid (a : Arena A B) (p : PriceAt B) (w : ∀ s, ι s → ℝ) : ℝ :=
  R.trial.price a p (extend X w 0)
include ha
lemma leg_eq {f : S → ℕ → ℝ} (s : S) (hf : f s 0 = 0) :
    R.trial.leg a p (extend X w f) s = R.leg p a.emb (vars X a w) s (f s) := by
  apply (R.trial.gen_leg ..).unique
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => mark (a.x (extend X w f)) s k •
          R.signal a.emb (vars X a w) s ^ k.val)
      from funext fun k => funext fun x => R.trial_eval_gauss a w f s k x]
  exact (Leg.gen_series_card _ _ hf).rescale fun k =>
    (av_mark ha w f s hf k).trans (p.lab.av_scl _).symm
lemma price_eq {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) :
    R.trial.price a p (extend X w f) = R.charge p a.emb (vars X a w) f := by
  unfold Trial.price charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body body
  change Body.view p.lab R.tap + (∑ s : S, _) = _
  congr 1
  exact sum_congr rfl fun s _ => congrArg (Leg.atSite · _) (R.leg_eq ha w s (hf s))
lemma bid_eq :
    R.bid a p w = R.cost p a.emb (vars X a w) :=
  R.price_eq ha w (fun _ => rfl)
lemma price_le [Costs] {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0)
    (hm : ∀ s, Monotone (f s)) :
    R.trial.price a p (extend X w f) ≤ R.bid a p w := by
  rw [R.bid_eq ha, R.price_eq ha w hf]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  apply (Leg.gen_series_card p.lab _ (hf s)).le
  intro k
  exact p.lab.shrink_scl ((hf s).ge.trans (hm s (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)
end Finite
variable [Field K] [NumberField K] {e : K →+* A} {P : GHZSystem e}
section Finite
variable [Finite X] [Nonempty X]
def cold (P : GHZSystem e) (w : ∀ s, ι s → ℝ) :=
  R.bid P.arena P.cold w
lemma cold_scale (h : P.Valid) (w : ∀ s, ι s → ℝ) {g : ℝ} (hg : 0 < g) :
    (R.scale g).cold P (g • w) = g * R.cold P w := by
  unfold cold bid
  rw [trial_scale, ← smul_extend]
  exact h.hom _ _ hg
def drop (P : GHZSystem e) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  R.cold P w - P.coldPrice R.trial (extend X w f)
def debit (P : GHZSystem e) (V : Finset (FinPlace K)) (t : ℝ)
    (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  ∑ v ∈ V, v.place.weight * P.mean v t (P.loss R.trial (extend X w f))
lemma debit_transfer [Costs] (h : P.Valid) (V : Finset (FinPlace K))
    {t : ℝ} (ht : 0 < t) (w : ∀ s, ι s → ℝ)
    {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    R.debit P V t w 0 ≤
      R.debit P V t w f + (∑ v ∈ V, v.place.weight) * R.drop P w f := by
  rw [debit, debit, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
  apply (P.mean v t).le_const ((h.bdd _ _ _ ht).sub (h.bdd _ _ _ ht))
  intro s
  rw [Pi.sub_apply, GHZSystem.loss, GHZSystem.loss, sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (R.price_le (P.generic_lab s) w hf hm))
end Finite
private lemma estimate {ι' : Type} [Fintype ι'] [Nonempty ι']
    {b κ q d c p a z z' W : ℝ} {M c' : ι' → ℝ}
    (hb : 0 < b) (hk : 0 < κ) (hM : 𝔼 i, M i ≤ b * a)
    (ht : z ≤ z' + W * (c-p))
    (hpf : z' ≤ 𝔼 i, (κ/b * (M i + d) + (c' i - p) + q * (c-p))) :
    z ≤ (𝔼 i, (c' i - c)) + κ/b * d + κ*a + (1+q+W) * (c-p) := by
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  have ub : κ/b * (𝔼 i, M i) ≤ κ*a :=
    (mul_le_mul_of_nonneg_left hM (div_nonneg hk.le hb.le)).trans_eq (by field_simp)
  linear_combination ht + hpf + ub
lemma empirical [Costs] [Fintype X] [Nonempty X] (h : P.Valid)
    (V : Finset (FinPlace K)) (Q : ∀ s, ι s → ℝ) (α : ℝ)
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : R.RMS e ρ)
    {m : S → ℝ} (hm : ∀ s, 0 < m s) {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    R.debit P V (κ/b) (wt Q b) 0 ≤
      (𝔼 σ, (R.cold P (wt (shift Q κ α (ρ σ)) b) - R.cold P (wt Q b)))
      + κ/b * R.trial.dim + κ * (∑ s, m s / 2)
      + (1 + q + ∑ v ∈ V, v.place.weight) *
        R.drop P (wt Q b) (charges m α b (κ/(1+q))) := by
  classical
  obtain ⟨M,hM,harch⟩ := arch_exists R Q α hR hm hk hb hq
  have ht : 0 < κ/b := by positivity
  exact estimate hb hk hM
    (R.debit_transfer h V ht _ (charges_zero m α b (κ/(1+q)))
      (charges_mono m α hb (by positivity)))
    (h.pf R.trial _ V ht M
      (fun σ => extend X (wt (shift Q κ α (ρ σ)) b) 0)
      (fun _ => extend X (wt Q b) 0)
      q hq id harch)
end Rig
end OAI.NumberTheory.Beal.PowerPrice
end
end
end

-- OAI.NumberTheory.Beal.PowerPrice.Zoom
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Topology
open scoped BigOperators
variable {K A S : Type} [Field K] [NumberField K] [Field A]
variable {e : K →+* A} {P : GHZSystem e} (Z : Zoom P)
variable {ι : S → Type} [Fintype S] [∀ s, Fintype (ι s)]
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)
section
variable [∀ n, Finite (X n)]
def frozen : Asymptotic Z.U :=
  mk Z.U fun j => (R (Z.b j)).cold P (wt Q (Z.b j))
lemma frozen_eq (h : P.Valid) (v : FinPlace K) :
    frozen Z R Q =
      mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (Z.cold v j)) (wt Q (Z.b j)) :=
  mk_eq.mpr (Z.loss_cold h v (fun n => (R n).trial) (fun n => extend _ (wt Q n) 0))
lemma frozen_scale (h : P.Valid) {g : ℝ} (hg : 0 < g) :
    frozen Z (fun n => (R n).scale g) (g • Q) = g • frozen Z R Q := by
  rw [frozen, frozen, ← mk_const_mul]
  apply congrArg
  funext j
  rw [← (R (Z.b j)).cold_scale h _ hg]
  apply congrArg
  funext s i
  exact mul_div_assoc ..
def warm {v : FinPlace K} {κ : ℝ} (z : Z.Z v κ) : Asymptotic Z.U :=
  mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (Z.pr z j)) (wt Q (Z.b j))
lemma warm_le (h : P.Valid) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) :
    warm Z R Q z ≤ frozen Z R Q := by
  refine monotone_mk fun j => ?_
  have ht : 0 < κ / Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  exact h.dominated _ _ ht _
private lemma debit_lower (h : P.Valid) (V : Finset (FinPlace K))
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z) :
    const Z.U (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      mk Z.U fun j => (R (Z.b j)).debit P V (κ/Z.b j) (wt Q (Z.b j)) 0 := by
  unfold Rig.debit
  rw [map_sum, mk_sum]
  refine sum_le_sum fun v hv => ?_
  rw [const_mul, mk_const_mul]
  apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
  rw [← mk_const, mk_le]
  have ht (j) : 0 < κ / Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  refine Z.fatou _ (fun j => h.bdd _ _ _ (ht j)) (fun j => h.nonneg _ _ (ht j))
    (hb v hv) (fun z => ?_)
  specialize hg v hv z
  rw [frozen, warm, ← mk_const, ← mk_sub] at hg
  exact mk_le.mp hg
open Real
def rate (α : ℝ) := α + (1-eulerMascheroniConstant)/2 + exp (-2*α)/2
def lossRate (α : ℝ) := α - eulerMascheroniConstant/2 + exp (-2*α)/2
def Payable (m : S → ℝ) : Prop :=
  ∀ α ε : ℝ, 0 < ε →
    (mk Z.U fun j =>
      (R (Z.b j)).drop P (wt Q (Z.b j)) (charges m α (Z.b j) ε)) ≤
        const Z.U (ε * ∑ s, m s * lossRate α)
end
private lemma arch_expect {I J : Type} [Fintype I] (U : Ultrafilter J)
    (f : J → I → ℝ) (F : I → ℝ)
    (h : ∀ i, mk U (fun j => f j i) ≤ const U (F i)) :
    mk U (fun j => 𝔼 i, f j i) ≤ const U (𝔼 i, F i) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [mk_const_mul, const_mul]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  rw [mk_sum, map_sum]
  exact sum_le_sum fun i _ => h i
private lemma close {a c κ W x y : ℝ}
    (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + κ*x + (1+q+W) * (κ/(1+q) * y)) :
    a ≤ c + κ*(x+y) := by
  have ht : Tendsto (fun q : ℝ => κ/(1+q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
  have ht' : Tendsto (fun q => c + κ*(x+y) + W * (κ/(1+q) * y)) atTop
      (𝓝 (c + κ*(x+y))) := by
    simpa using ((ht.mul_const y).const_mul W).const_add (c + κ*(x+y))
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact (h q hq).trans_eq (by field_simp; ring)
variable [∀ n, Fintype (X n)]
private lemma dim_vanish
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0)) (κ : ℝ) :
    (mk Z.U fun j => κ/Z.b j * (R (Z.b j)).trial.dim) = 0 := by
  rw [mk_eq_zero]
  have h := (hX.comp Z.tendsto_b).const_mul (κ * (1 + Fintype.card S))
  rw [mul_zero] at h
  refine h.congr (fun j => ?_)
  rw [Function.comp_apply, Rig.trial_dim]
  simp only [div_eq_mul_inv]
  ac_rfl
theorem pf [Costs] (h : P.Valid) {m : S → ℝ} (hm : ∀ s, 0 < m s)
    (hp : Payable Z R Q m)
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0))
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : ∀ n, (R n).RMS e ρ)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z)
    (H : (K →+* ℂ) → ℝ)
    (hH : ∀ σ, frozen Z R (shift Q κ α (ρ σ)) - frozen Z R Q ≤ const Z.U (H σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, H σ) + κ * ∑ s, m s * rate α := by
  have split : (∑ s, m s * rate α) = (∑ s, m s/2) + ∑ s, m s * lossRate α := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold rate lossRate
    ring
  rw [split]
  apply close (W := ∑ v ∈ V, v.place.weight)
  intro q hq
  apply (const_le (u := Z.U)).mp
  refine (debit_lower Z R Q h V hk g hb hg).trans ?_
  refine (monotone_mk fun j =>
    (R (Z.b j)).empirical h V Q α (hR _) hm hk (Nat.cast_pos.mpr (Z.b_pos j)) hq).trans ?_
  rw [mk_add, mk_add, mk_add, dim_vanish Z R hX, add_zero, map_add, map_add]
  apply add_le_add
  · apply add_le_add
    · apply arch_expect
      intro σ
      rw [mk_sub]
      exact hH σ
    · rw [mk_const]
  · rw [mk_const_mul, const_mul]
    exact smul_le_smul_of_nonneg_left (hp α _ (by positivity))
      (add_nonneg (by positivity) (sum_nonneg fun v _ => v.place.weight_pos.le))
end OAI.NumberTheory.Beal.PowerPrice
end
end
end

-- OAI.NumberTheory.Beal.WindowProtocol.Balance
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators
private lemma entropy_trunc (B : Band) (N : ℕ) :
    log (1-ratio B) + ratio B * log (ratio B) / (1-ratio B) ≤
      ∑ j : Fin (N+1), prob B j * log (prob B j) := by
  let q := ratio B
  have hq : 0 < q := ratio_pos B
  have hq' : q < 1 := ratio_lt B
  have hp := sub_pos.mpr hq'
  change log (1-q) + q * log q / (1-q) ≤ _
  induction N with
  | zero =>
    simpa [prob] using add_nonpos (log_nonpos hp.le (by linarith))
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq.le (log_nonpos hq.le hq'.le)) hp.le)
  | succ N ih =>
    rw [Fin.sum_univ_succ, prob_zero]
    simp_rw [prob_succ, log_mul (ratio_pos _).ne' (prob_pos _ _).ne', mul_assoc, ← mul_sum,
      mul_add, sum_add_distrib]
    rw [← sum_mul, sum_prob]
    simp only [← show q = ratio B from rfl]
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) q * ih
variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)
section
variable [Finite X]
def beta (κ α : ℝ) (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :=
  κ * (α + P.rad σ i j)
lemma shift (h T κ α : ℝ) (σ : K →+* ℂ) :
    PowerPrice.shift (P.score h T 0 0) κ α (P.radius σ) =
      P.score h T (P.discount κ) (P.beta κ α σ) := by
  funext i t
  simp only [PowerPrice.shift, score, radius, beta, discount, Pi.zero_apply]
  split <;> ring
private lemma sensor_balance (B : Band) (N : ℕ) (c d : ℝ) {κ : ℝ} (hk : 0 < κ)
    (α : ℝ) :
    κ * PowerPrice.rate α -
      (∑ j : Fin (N+1), prob B j * (κ * (α + (log (prob B j)/2 - c - d)))) ≤
        κ * (psi (ratio B) + c + d + exp (-2*α)/2) := by
  simp only [mul_left_comm _ κ, ← mul_sum]
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simp only [mul_add, mul_sub, ← mul_div_assoc, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_div, sum_prob]
  unfold psi PowerPrice.rate
  linear_combination (entropy_trunc B N) / 2
end
variable [Fintype D]
def dues (κ : ℝ) (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -log (v.abv (P.win i).d))
private def duesInf (κ : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)
open Weighted in
private lemma dues_eq {V : Finset (FinPlace K)} (hc : P.Covered V) (κ : ℝ) :
    ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ := by
  have ht : Total (P.dues κ) (𝔼 σ, P.duesInf κ σ) := by
    simp only [duesInf, expect_sum_comm, ← mul_expect]
    refine Total.sum (fun i _ => Total.mul _ (Total.mul _ ?_))
    simpa using (total_log ((P.win i).d : K)).neg
  rw [← ht.eq, wsum, finsum_eq_sum_of_support_subset]
  intro v hv
  by_contra hn
  exact hv (by simp [dues, hc _ v hn])
variable [Finite X]
def offset (κ α : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * ∑ j, prob (P.base i) j * P.beta κ α σ i j
private lemma balance (σ : K →+* ℂ) {κ : ℝ} (hk : 0 < κ) (α : ℝ) :
    κ * (∑ i, P.weight i * PowerPrice.rate α) - P.offset κ α σ ≤
      κ * P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2) + P.duesInf κ σ := by
  rw [offset, fee, duesInf, mul_assoc _ _ (_ / 2), sum_mul]
  simp only [mul_sum _ _ κ, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm κ, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (sensor_balance (P.base i) N (P.win i).rms (log ‖σ (P.win i).d‖) hk α)
    (P.weight_pos i).le).trans_eq ?_
  ring
open Filter Topology
lemma payable {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) {g : FinPlace K → ℝ} {a : ℝ}
    (h : ∀ α,
      ∑ v ∈ V, v.place.weight * (g v + P.dues κ v) ≤
        (𝔼 σ, (a - P.offset κ α σ)) + κ * ∑ i, P.weight i * PowerPrice.rate α) :
    ∑ v ∈ V, v.place.weight * g v ≤ a + κ * P.fee := by
  have ht : Tendsto
      (fun α => a + κ*P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2))
      atTop (𝓝 (a + κ*P.fee)) := by
    have ht' : Tendsto (fun α => exp (-2*α)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa using ((ht'.div_const 2).const_mul (κ * ∑ i, P.weight i)).const_add (a + κ*P.fee)
  refine ge_of_tendsto' ht fun α => ?_
  have hb := expect_le_expect (s := univ) fun σ _ => P.balance σ hk α
  rw [expect_sub_distrib, Fintype.expect_const, expect_add_distrib, Fintype.expect_const] at hb
  specialize h α
  simp_rw [mul_add, sum_add_distrib, P.dues_eq hc, expect_sub_distrib, Fintype.expect_const] at h
  linear_combination hb + h
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
