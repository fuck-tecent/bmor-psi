import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart03
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart03
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart04
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart05
import Conjectures.Erdos.Oai14Beal.Projection

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeMasks.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]

namespace World
open Probe

theorem Has.mask_map
    (hx : W.Has (Probe.mask J a b : Probe L I X) x)
    (h : J ≤ I) (f : ∀ i, X i →+ Y i) :
    W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w)) := by

  have e : (mask J a b : Probe L I X).ask (mask J a b : Probe L I Y) f = mask J a b := by
    apply eq_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact pull_tap ..
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact pull_tap ..
  exact ((has_ask le_rfl).mp (e.symm ▸ hx)).2

theorem has_mask_of_injective (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    (hf : ∀ᶠ i in u, Function.Injective (f i))
    (hx : W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w))) :
    W.Has (Probe.mask J a b : Probe L I X) x := by
  have ht : W.Typed I x := hx.typed.of_factors (hf.mono fun _ hi _ _ e => hi e)
  obtain ⟨P,hp⟩ : ∃ P : Probe L I X, W.Has P x := by
    obtain ⟨_,ha⟩ := ht.1.exists_at
    exact ⟨_,has_tapSeq.mpr ⟨ht,ha⟩⟩

  have key {K} (Q : Probe L K X) (c : Plane) :
      tap c ≤ Q.ask (tap c : Probe L K Y) f := by
    intro W z hz
    obtain ⟨hq,hc⟩ := (has_ask le_rfl).mp hz
    exact has_tap.mpr ⟨hq.typed, (has_tap.mp hc).2.of_factors (hf.mono fun _ hi _ _ e => hi e)⟩
  have le : mask J a b ≤ P.ask (mask J a b : Probe L I Y) f := by
    apply le_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact key _ _
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact key _ _
  exact le _ _ ((has_ask le_rfl).mpr ⟨hp,hx⟩)

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) := by
  constructor
  · exact fun hx j => hx.mask_map h (fun _ => Pi.evalAddMonoidHom _ j)
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = ∑ j, (fun i w => Pi.single j (x i w j)) := by
      funext i w
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum fun j _ => (hx j).mask_map h (fun i => AddMonoidHom.single (X · i) j)

theorem split (h : I.Split J K) (hx : W.Has (Probe.tap a : Probe L I X) x)
    (b : Plane) :
    ∃ y z, W.Has (Probe.tap a : Probe L J X) y ∧
      W.Has (Probe.tap a : Probe L K X) z ∧ W.At b (x - (y + z)) := by

  have le : (tap a : Probe L J X).patch
      ((tap a : Probe L K X).patch (tap b : Probe L I X)) ≤ tap a := by
    rw [le_split h, res_patch _ _ h.left_le, res_patch_bisect _ _ h.bisect,
      res_patch _ _ h.right_le, res_tap a h.left_le, res_tap a h.right_le]
    exact ⟨inf_le_left,inf_le_left⟩
  obtain ⟨y,hy,hxy⟩ := (has_patch h.left_le).mp (hx.mono le)
  obtain ⟨z,hz,ha⟩ := (has_patch h.right_le).mp hxy
  exact ⟨y,z,hy,hz, by rw [← sub_sub]; exact (has_tap.mp ha).2⟩

theorem fragment (h : J ≤ I) (hx : W.Has (Probe.tap a : Probe L I X) x)
    (b : Plane) :
    ∃ y, W.Has (Probe.tap a : Probe L J X) y ∧
      W.Has (Probe.mask J a b : Probe L I X) (x-y) := by
  rw [← has_patch h]
  apply hx.mono
  apply le_of_res h
  · rw [res_patch _ _ h, res_tap _ h]
    exact inf_le_left
  · intro K k ha
    refine (res_mono k (patch_le _ _ h)).trans ?_
    rw [res_mask_apart _ _ h k ha, res_tap _ k]

theorem has_focus_iff {P : Probe L J X} (h : J ≤ I)
    (hp : P ≤ Probe.tap b) (ht : W.Typed J x')
    (hd : W.Has (Probe.mask J a b : Probe L I X) (x-x')) :
    W.Has (P.focus I a) x ↔ W.Has P x' := by
  have hf := hd.mono (focus_mono h hp)
  have e : W.Has P x' ↔ W.Has (P.focus I a) x' := by
    simpa only [res_focus _ _ h, and_iff_right ht] using
      (has_res (x := x') (P := P.focus I a) h)
  rw [e]
  exact ⟨fun hx => by simpa using hx.sub hf, fun hx => by simpa using hf.add hx⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeLaws.lean -/
section


end

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadBridge.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

def Probe.read (P : Probe L I Y) (f : ∀ i, X i → Y i) : Read L A :=
  Read.mk A ⟨_,P.rep,f⟩

namespace World

variable {x : W.Val X}

theorem sees_read
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    {P : Probe L I Y} :
    W.Sees (P.read f : Read L A) x ↔
      W.Assigns A x ∧ W.Has P (fun i w => f i (x i w)) := by
  rw [Probe.read, sees_mk, has_iff]
  exact and_congr_right fun hx => (and_iff_right (hx.typed hf)).symm

end World

theorem Probe.read_mk (p : Raw L Y) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (mk I p).read f = Read.mk A ⟨_,p,f⟩ :=
  Read.ext fun _ _ hx => by
    rw [World.sees_read hf, World.has_mk, World.sees_mk, and_iff_right (hx.typed hf)]

end

variable [Costs]

namespace Probe
open World

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem cost_read_id (P : Probe L I Y) :
    (P.read (fun _ => id) : Read L (fun i => Env.atom I (Y i))).cost =
      P.defect (tap 0) := by
  rw [Read.cost, read, Ctx.eval_mk (Ctx.assigns_base ..)]
  have h := defect_mk_tap I P.rep 0
  rw [mk_rep] at h
  exact h.symm

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

theorem read_ub (P Q : Probe L I Y) :
    (P.read f : Read L A).UB (Q.read f) (P.defect Q) := by
  intro D _ _ Γ x hx
  rw [read, read, Ctx.eval_mk hx, Ctx.eval_mk hx]
  apply Ctx.charge_le_add hx
  intro D' _ _ Δ y hy hq
  have k := Ctx.inc_le_defect (P := P.rep) (Q := Q.rep) (hy.typed hf) hq
  rw [mk_rep, mk_rep] at k
  exact k

theorem read_mono {P Q : Probe L I Y} (h : P ≤ Q) :
    (P.read f : Read L A) ≤ Q.read f := by
  rw [Read.le_iff]
  intro W x
  rw [sees_read hf, sees_read hf]
  exact fun k => ⟨k.1,k.2.mono h⟩

theorem read_sup (P Q : Probe L I Y) :
    ((P ⊔ Q).read f : Read L A) = P.read f ⊔ Q.read f :=
  Read.ext fun _ _ hx => by simp [sees_read hf, hx]

theorem read_tapSeq (s : ι → Plane) :
    ((tapSeq s : Probe L I Y).read f : Read L A) = Read.tapSeq s f :=
  Read.ext fun _ _ hx => by simp [sees_read hf, sees_tapSeq, has_tapSeq, hx.typed hf]

theorem read_tap (a : Plane) :
    ((tap a : Probe L I Y).read f : Read L A) = Read.tap a f :=
  read_tapSeq hf _

omit [Costs] in
theorem read_congr {g : ∀ i, X i → Y i} (h : ∀ᶠ i in u, f i = g i)
    (P : Probe L I Y) :
    (P.read f : Read L A) = P.read g := by
  have hg : ∀ᶠ i in u, (A i).Typed I (g i) := by
    filter_upwards [hf,h] with i hi ki using ki ▸ hi
  refine Read.ext fun _ _ hx => ?_
  simp only [sees_read hf, sees_read hg, hx, true_and]
  constructor <;> exact fun k => k.congr (h.mono fun _ hi => by rw [hi])

theorem read_ub_bot (P : Probe L I Y) :
    (P.read f : Read L A).UB ⊥ (P.defect (tap 0)) := by
  simpa [read_tap hf] using read_ub hf P (tap 0)

end Probe

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) := by
  simp only [Probe.shift, Probe.shiftSeq, Probe.read_mk _ hf]
  exact interp_ticket_shift ⟨_,P.rep,f⟩ h

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_read [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {g : ∀ i, X i → Z i} (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Z) :
    ((P.read g : Read L A).comap f : Read L B) =
      P.read (fun i y => g i (f i y)) := by
  have h : ∀ᶠ i in u, (B i).Typed I (fun y => g i (f i y)) := by
    filter_upwards [hg,hf] with i hi ki using hi.comp ki
  exact ext fun _ _ hx => by
    simp [World.sees_comap hf, World.sees_read hg, World.sees_read h, hx, hx.map hf]

end Read

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)}

theorem realizes_read_ofBody [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Valid L b)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Typed I (f i)) :
    ((ofBody L I b).read f : Read L B).Realizes (fun i => (b i).comap (f i)) := by
  rw [← mk_ofBody h, read_mk _ hf]
  exact Read.realizes_mk_ofBody h f

end Probe

namespace Read

variable {κ : Type} {v : Ultrafilter κ}
variable {L : ι → Series v} {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)}
variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]

theorem pack_read [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
    (P : ∀ i, Probe (L i) I (Y i))
    {f : ∀ i j, X i j → Y i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (A i j).Typed I (f i j)) :
    pack u (fun i => ((P i).read (f i) : Read (L i) (A i))) =
      (Probe.pack u P).read (fun z => f z.1 z.2) := by
  have p := Probe.mk_pack u I (fun i => (P i).rep)
  simp only [Probe.mk_rep] at p
  rw [← p, Probe.read_mk _ ((eventually_tensor ..).mpr hf)]
  exact pack_eq_mk (p := fun i => ⟨_,(P i).rep,f i⟩) _ (.of_forall fun _ => rfl)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Definitions.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
local instance instNumberTheoryBealProbeCalculusDefinitionsConecosts : OAI.fieldType (@Cone.costs) := @Cone.costs

variable {ι : Type} {u : Ultrafilter ι}

def Probe (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] : Type 1 :=
  Internal.Probe L I X

def Read (L : Series u) {X : ι → Type} (A : ∀ i, Env (X i))
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] : Type 1 :=
  Internal.Read L A

def World (L : Series u) : Type 1 :=
  Internal.World L

def Samples (L : Series u) : Type 1 :=
  Internal.Samples L

instance (L : Series u) : Nonempty (Samples L) :=
  (inferInstance : Nonempty (Internal.Samples L))

variable {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane}

namespace World

abbrev Ω (_W : World L) := Samples L

abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i

def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  Internal.World.Typed W I x

def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  Internal.World.AtSeq W s x

def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x

def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  Internal.World.Assigns W A x

def Has [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Probe L I X) (x : W.Val X) : Prop :=
  Internal.World.Has W P x

def Sees [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (W : World L) (R : Read L A) (x : W.Val X) : Prop :=
  Internal.World.Sees W R x

def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  Internal.World.shiftSeq W s

def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)

end World

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

instance : Lattice (Probe L I X) :=
  Internal.Probe.instLattice

def len (P : Probe L I X) : Asymptotic u :=
  Internal.Probe.len P

def defect (P Q : Probe L I X) : Asymptotic u :=
  (P ⊔ Q).len - Q.len

def tapSeq (s : ι → Plane) : Probe L I X :=
  Internal.Probe.tapSeq s

def tap (a : Plane) : Probe L I X :=
  tapSeq (fun _ => a)

def cap (P : Probe L I X) (a : Plane) : Asymptotic u :=
  P.len - (tap a : Probe L I X).len

def shiftSeq (P : Probe L I X) (s : ι → Plane) : Probe L I X :=
  Internal.Probe.shiftSeq P s

def shift (P : Probe L I X) (a : Plane) : Probe L I X :=
  P.shiftSeq (fun _ => a)

def pull (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  Internal.Probe.pull P a f

def transfer (Q : Probe L I Y) (f : ∀ i, X i →+ Y i)
    (P : Probe L I X) : Probe L I Y :=
  Internal.Probe.transfer Q f P

def pi {κ : Type} [Finite κ] {Y : κ → ι → Type}
    [∀ j i, Finite (Y j i)] [∀ j i, AddCommGroup (Y j i)]
    (Q : ∀ j, Probe L I (Y j)) : Probe L I (fun i => ∀ j, Y j i) :=
  Internal.Probe.pi Q

def prod (P : Probe L I X) (Q : Probe L I Y) :
    Probe L I (fun i => X i × Y i) :=
  Internal.Probe.prod P Q

def res (P : Probe L I X) (J : Sector) : Probe L J X :=
  Internal.Probe.res P J

def focus (P : Probe L J X) (I : Sector) (a : Plane) : Probe L I X :=
  Internal.Probe.focus P I a

def mask (J : Sector) (a b : Plane) : Probe L I X :=
  (tap b : Probe L J X).focus I a

def Close (P Q : Probe L I X) (d : Asymptotic u) : Prop :=
  P.defect Q ≤ d ∧ Q.defect P ≤ d

end Probe

def Probe.read [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    (P : Probe L I Y) (f : ∀ i, X i → Y i) : Read L A :=
  Internal.Probe.read P f

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]

instance : SemilatticeSup (Read L A) :=
  Internal.Read.instSemilatticeSup
instance : OrderBot (Read L A) :=
  (inferInstance : OrderBot (Internal.Read L A))

def cost (R : Read L A) : Asymptotic u :=
  Internal.Read.cost R

def tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) : Read L A :=
  Internal.Read.tapSeq s f

def tap (a : Plane) (f : ∀ i, X i → Y i) : Read L A :=
  tapSeq (fun _ => a) f

def comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (R : Read L A) (f : ∀ i, Y i → X i) : Read L B :=
  Internal.Read.comap R f

def raise (R : Read L A) (t : ℝ) : Read L A :=
  Internal.Read.raise R t

def Bound (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d

def UB (R S : Read L A) (d : Asymptotic u) : Prop :=
  Internal.Read.UB R S d

def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  Internal.Read.Interp t R₀ R₁ Rm

end Read

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadingLaws.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
local instance instNumberTheoryBealProbeCalculusReadingLawsConecosts : OAI.fieldType (@Cone.costs) := @Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

namespace World

theorem Typed.mono (hx : W.Typed I x) (h : I ≤ J) : W.Typed J x :=
  Internal.World.Typed.mono hx h

theorem AtSeq.cool (hx : W.AtSeq s x)
    (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) :
    W.AtSeq t x :=
  Internal.World.AtSeq.cool hx h

theorem At.cool (hx : W.At a x) (h : ∀ r, temp r b ≤ temp r a) :
    W.At b x :=
  Internal.World.At.cool hx h

theorem AtSeq.cool_on (hx : W.AtSeq s x) (hi : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) :
    W.AtSeq t x :=
  Internal.World.AtSeq.cool_on hx hi h

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x)
    (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x :=
  Internal.World.At.cool_on hx hi h

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  Internal.World.typed_const W I f

theorem Typed.of_factors (hx : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Typed I y :=
  Internal.World.Typed.of_factors hx h

theorem Typed.congr (hx : W.Typed I x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Typed I x' :=
  Internal.World.Typed.congr hx h

theorem Typed.map (hx : W.Typed I x) (f : ∀ i, X i → Y i) :
    W.Typed I (fun i w => f i (x i w)) :=
  Internal.World.Typed.map hx f

theorem Typed.pair (hx : W.Typed I x) (hy : W.Typed I y) :
    W.Typed I (fun i w => (x i w, y i w)) :=
  Internal.World.Typed.pair hx hy

theorem Typed.map₂ (hx : W.Typed I x) (hy : W.Typed I y)
    (f : ∀ i, X i → Y i → Z i) :
    W.Typed I (fun i w => f i (x i w) (y i w)) :=
  Internal.World.Typed.map₂ hx hy f

theorem typed_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Typed I x ↔ ∀ j, W.Typed I (fun i w => x i w j) :=
  Internal.World.typed_pi

theorem atSeq_const (W : World L) (s : ι → Plane) (f : ∀ i, X i) :
    W.AtSeq s (fun i _ => f i) :=
  Internal.World.atSeq_const W s f

theorem AtSeq.of_factors (hx : W.AtSeq s x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.AtSeq s y :=
  Internal.World.AtSeq.of_factors hx h

theorem AtSeq.congr (hx : W.AtSeq s x) (h : ∀ᶠ i in u, x i = x' i) :
    W.AtSeq s x' :=
  Internal.World.AtSeq.congr hx h

theorem AtSeq.map (hx : W.AtSeq s x) (f : ∀ i, X i → Y i) :
    W.AtSeq s (fun i w => f i (x i w)) :=
  Internal.World.AtSeq.map hx f

theorem AtSeq.pair (hx : W.AtSeq s x) (hy : W.AtSeq s y) :
    W.AtSeq s (fun i w => (x i w, y i w)) :=
  Internal.World.AtSeq.pair hx hy

theorem AtSeq.map₂ (hx : W.AtSeq s x) (hy : W.AtSeq s y)
    (f : ∀ i, X i → Y i → Z i) :
    W.AtSeq s (fun i w => f i (x i w) (y i w)) :=
  Internal.World.AtSeq.map₂ hx hy f

theorem atSeq_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.AtSeq s x ↔ ∀ j, W.AtSeq s (fun i w => x i w j) :=
  Internal.World.atSeq_pi

theorem at_const (W : World L) (a : Plane) (f : ∀ i, X i) :
    W.At a (fun i _ => f i) :=
  Internal.World.at_const W a f

theorem At.of_factors (hx : W.At a x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.At a y :=
  Internal.World.At.of_factors hx h

theorem At.congr (hx : W.At a x) (h : ∀ᶠ i in u, x i = x' i) :
    W.At a x' :=
  Internal.World.At.congr hx h

theorem At.map (hx : W.At a x) (f : ∀ i, X i → Y i) :
    W.At a (fun i w => f i (x i w)) :=
  Internal.World.At.map hx f

theorem At.pair (hx : W.At a x) (hy : W.At a y) :
    W.At a (fun i w => (x i w, y i w)) :=
  Internal.World.At.pair hx hy

theorem At.map₂ (hx : W.At a x) (hy : W.At a y)
    (f : ∀ i, X i → Y i → Z i) :
    W.At a (fun i w => f i (x i w) (y i w)) :=
  Internal.World.At.map₂ hx hy f

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.At a x ↔ ∀ j, W.At a (fun i w => x i w j) :=
  Internal.World.at_pi

@[simp] theorem typed_zero [∀ i, Zero (X i)] : W.Typed I (0 : W.Val X) :=
  W.typed_const _ (fun _ => 0)

theorem Typed.neg [∀ i, Neg (X i)] (hx : W.Typed I x) : W.Typed I (-x) :=
  hx.map fun _ a => -a

theorem Typed.add [∀ i, Add (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

theorem Typed.sub [∀ i, Sub (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

theorem Typed.mul [∀ i, Mul (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x * x') :=
  hx.map₂ hx' fun _ a b => a * b

theorem typed_sum {κ : Type*} [∀ i, AddCommMonoid (X i)]
    {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.Typed I (x j)) :
    W.Typed I (∑ j ∈ d, x j) := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

@[simp] theorem atSeq_zero [∀ i, Zero (X i)] : W.AtSeq s (0 : W.Val X) :=
  W.atSeq_const _ (fun _ => 0)

theorem AtSeq.neg [∀ i, Neg (X i)] (hx : W.AtSeq s x) : W.AtSeq s (-x) :=
  hx.map fun _ a => -a

theorem AtSeq.add [∀ i, Add (X i)] (hx : W.AtSeq s x) (hx' : W.AtSeq s x') :
    W.AtSeq s (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

theorem AtSeq.sub [∀ i, Sub (X i)] (hx : W.AtSeq s x) (hx' : W.AtSeq s x') :
    W.AtSeq s (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

theorem AtSeq.mul [∀ i, Mul (X i)] (hx : W.AtSeq s x) (hx' : W.AtSeq s x') :
    W.AtSeq s (x * x') :=
  hx.map₂ hx' fun _ a b => a * b

theorem atSeq_sum {κ : Type*} [∀ i, AddCommMonoid (X i)]
    {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.AtSeq s (x j)) :
    W.AtSeq s (∑ j ∈ d, x j) := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

@[simp] theorem at_zero [∀ i, Zero (X i)] : W.At a (0 : W.Val X) :=
  W.at_const _ (fun _ => 0)

theorem At.neg [∀ i, Neg (X i)] (hx : W.At a x) : W.At a (-x) :=
  hx.map fun _ a => -a

theorem At.add [∀ i, Add (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

theorem At.sub [∀ i, Sub (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

theorem At.mul [∀ i, Mul (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x * x') :=
  hx.map₂ hx' fun _ a b => a * b

theorem at_sum {κ : Type*} [∀ i, AddCommMonoid (X i)]
    {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.At a (x j)) :
    W.At a (∑ j ∈ d, x j) := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

theorem Assigns.zero (hx : W.Assigns A x) : W.At 0 x :=
  Internal.World.Assigns.zero hx

theorem Assigns.congr (hx : W.Assigns A x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Assigns A x' :=
  Internal.World.Assigns.congr hx h

theorem assigns_const (W : World L) (A : ∀ i, Env (X i)) (f : ∀ i, X i) :
    W.Assigns A (fun i _ => f i) :=
  Internal.World.assigns_const W A f

theorem Assigns.typed (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  Internal.World.Assigns.typed hx hf

theorem Assigns.map (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Assigns B (fun i w => f i (x i w)) :=
  Internal.World.Assigns.map hx hf

theorem assigns_atom :
    W.Assigns (fun i => Env.atom I (X i)) x ↔ W.Typed I x ∧ W.At 0 x :=
  Internal.World.assigns_atom

theorem assigns_prod {z : W.Val (fun i => X i × Y i)} :
    W.Assigns (fun i => (A i).prod (B i)) z ↔
      W.Assigns A (fun i w => (z i w).1) ∧ W.Assigns B (fun i w => (z i w).2) :=
  Internal.World.assigns_prod

theorem assigns_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Assigns (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Assigns (A j) (fun i w => x i w j) :=
  Internal.World.assigns_pi

@[simp] theorem shiftSeq_zero (W : World L) : W.shiftSeq 0 = W :=
  Internal.World.shiftSeq_zero W
@[simp] theorem shift_zero (W : World L) : W.shift 0 = W := W.shiftSeq_zero

theorem shiftSeq_shiftSeq (W : World L) (s t : ι → Plane) :
    (W.shiftSeq s).shiftSeq t = W.shiftSeq (s+t) :=
  Internal.World.shiftSeq_shiftSeq W s t

theorem shift_shift (W : World L) (a b : Plane) :
    (W.shift a).shift b = W.shift (a+b) :=
  Internal.World.shift_shift W a b

@[simp] theorem shiftSeq_typed : (W.shiftSeq s).Typed I x ↔ W.Typed I x :=
  Internal.World.shiftSeq_typed
@[simp] theorem shift_typed : (W.shift a).Typed I x ↔ W.Typed I x :=
  Internal.World.shift_typed

theorem shiftSeq_atSeq : (W.shiftSeq t).AtSeq s x ↔ W.AtSeq (s-t) x :=
  Internal.World.shiftSeq_atSeq
theorem shift_at : (W.shift b).At a x ↔ W.At (a-b) x :=
  Internal.World.shift_at

end World

section Logic

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : Probe L I X}

theorem Probe.le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x :=
  Internal.Probe.le_iff

namespace World

theorem Has.mono (hx : W.Has Q x) (h : P ≤ Q) : W.Has P x :=
  Probe.le_iff.mp h W x hx

theorem Has.typed (hx : W.Has P x) : W.Typed I x :=
  Internal.World.Has.typed hx

theorem Has.congr (hx : W.Has P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Has P x' :=
  Internal.World.Has.congr hx h

theorem has_const (W : World L) (P : Probe L I X) (f : ∀ i, X i) :
    W.Has P (fun i _ => f i) :=
  Internal.World.has_const W P f

@[simp] theorem has_zero : W.Has P 0 :=
  W.has_const _ (fun _ => 0)

theorem Has.add (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x + x') :=
  Internal.World.Has.add hx hx'

theorem Has.neg (hx : W.Has P x) : W.Has P (-x) :=
  Internal.World.Has.neg hx

theorem Has.sub (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x - x') := by rw [sub_eq_add_neg]; exact hx.add hx'.neg

theorem has_sum {κ : Type*} {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.Has P (x j)) :
    W.Has P (∑ j ∈ d, x j) :=
  Internal.World.has_sum h

@[simp] theorem has_sup : W.Has (P ⊔ Q) x ↔ W.Has P x ∧ W.Has Q x :=
  Internal.World.has_sup

theorem has_inf :
    W.Has (P ⊓ Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) :=
  Internal.World.has_inf

theorem has_sup' {κ : Type*} {d : Finset κ} {hd : d.Nonempty} {P : κ → Probe L I X} :
    W.Has (d.sup' hd P) x ↔ ∀ j ∈ d, W.Has (P j) x :=
  Internal.World.has_sup'

theorem has_inf' {κ : Type*} {d : Finset κ} {hd : d.Nonempty} {P : κ → Probe L I X} :
    W.Has (d.inf' hd P) x ↔
      ∃ y : κ → W.Val X, (∀ j ∈ d, W.Has (P j) (y j)) ∧ ∑ j ∈ d, y j = x :=
  Internal.World.has_inf'

theorem has_tapSeq :
    W.Has (Probe.tapSeq s : Probe L I X) x ↔ W.Typed I x ∧ W.AtSeq s x :=
  Internal.World.has_tapSeq

theorem has_tap :
    W.Has (Probe.tap a : Probe L I X) x ↔ W.Typed I x ∧ W.At a x :=
  has_tapSeq

theorem has_shiftSeq :
    (W.shiftSeq s).Has (P.shiftSeq s) x ↔ W.Has P x :=
  Internal.World.has_shiftSeq

theorem has_shift :
    (W.shift a).Has (P.shift a) x ↔ W.Has P x :=
  has_shiftSeq

theorem has_pull {P : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (P.pull a f) x ↔ W.Has (Probe.tap a : Probe L I X) x ∧
      W.Has P (fun i w => f i (x i w)) :=
  Internal.World.has_pull

theorem has_transfer {Q : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (Q.transfer f P) y ↔
      ∃ x : W.Val X, W.Has P x ∧ W.Has Q (fun i w => y i w - f i (x i w)) :=
  Internal.World.has_transfer

theorem has_res (h : J ≤ I) :
    W.Has (P.res J) x ↔ W.Typed J x ∧ W.Has P x :=
  Internal.World.has_res h

theorem has_prod {Q : Probe L I Y} {z : W.Val (fun i => X i × Y i)} :
    W.Has (P.prod Q) z ↔
      W.Has P (fun i w => (z i w).1) ∧ W.Has Q (fun i w => (z i w).2) :=
  Internal.World.has_prod

theorem has_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Probe L I (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.pi P) x ↔ ∀ j, W.Has (P j) (fun i w => x i w j) :=
  Internal.World.has_pi

theorem has_of_approx (hx : W.Typed I x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Probe L I X, W.Has Q x ∧ P.defect Q ≤ Asymptotic.const u ε) :
    W.Has P x :=
  Internal.World.has_of_approx hx h

end World
end Logic

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

theorem len_strictMono : StrictMono (len : Probe L I X → Asymptotic u) :=
  Internal.Probe.len_strictMono

theorem len_mono : Monotone (len : Probe L I X → Asymptotic u) :=
  len_strictMono.monotone

theorem eq_of_len (h : P ≤ Q) (hl : P.len = Q.len) : P = Q :=
  Internal.Probe.eq_of_len h hl

theorem eq_of_len_le (h : P ≤ Q) (hl : Q.len ≤ P.len) : P = Q :=
  Internal.Probe.eq_of_len_le h hl

theorem len_sup_add_len_inf (P Q : Probe L I X) :
    (P ⊔ Q).len + (P ⊓ Q).len = P.len + Q.len :=
  Internal.Probe.len_sup_add_len_inf P Q

theorem modular (Q : Probe L I X) (h : P ≤ R) :
    P ⊔ (Q ⊓ R) = (P ⊔ Q) ⊓ R :=
  Internal.Probe.modular Q h

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q :=
  Internal.Probe.defect_nonneg P Q

@[simp] theorem defect_eq_zero : P.defect Q = 0 ↔ P ≤ Q :=
  Internal.Probe.defect_eq_zero

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q :=
  Internal.Probe.defect_le_zero

@[simp] theorem defect_self (P : Probe L I X) : P.defect P = 0 := by simp

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.len - Q.len := by
  rw [defect, sup_eq_left.mpr h]

theorem defect_eq_sub_inf (P Q : Probe L I X) :
    P.defect Q = P.len - (P ⊓ Q).len :=
  Internal.Probe.defect_eq_sub_inf P Q

theorem len_sub_le_defect (P Q : Probe L I X) : P.len - Q.len ≤ P.defect Q :=
  Internal.Probe.len_sub_le_defect P Q

theorem defect_triangle (P Q R : Probe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R :=
  Internal.Probe.defect_triangle P Q R

theorem defect_mono {P' Q' : Probe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' :=
  Internal.Probe.defect_mono hp hq

theorem defect_sup_right (P Q R : Probe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q :=
  Internal.Probe.defect_sup_right P Q R

theorem defect_inf_right (P Q R : Probe L I X) :
    (P ⊓ R).defect (Q ⊓ R) ≤ P.defect Q :=
  Internal.Probe.defect_inf_right P Q R

theorem cap_nonneg (h : tap a ≤ P) : 0 ≤ P.cap a :=
  sub_nonneg.mpr (len_mono h)

theorem defect_tap_right (h : tap a ≤ P) : P.defect (tap a) = P.cap a :=
  defect_of_ge h

theorem len_prod (P : Probe L I X) (Q : Probe L I Y) :
    (P.prod Q).len = P.len + Q.len :=
  Internal.Probe.len_prod P Q

theorem len_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Probe L I (X j)) :
    (pi P).len = ∑ j, (P j).len :=
  Internal.Probe.len_pi P

theorem exists_limit (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    (F : ℕ → Probe L I X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (F m).defect (F n) ≤ Asymptotic.const u ε) :
    ∃ P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (F n).Close P (Asymptotic.const u ε) :=
  Internal.Probe.exists_limit hu F h

section

variable {a b : ι → Plane}

theorem len_tapSeq (a : ι → Plane) :
    (tapSeq a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot (a i) * Real.log (Nat.card (X i))) :=
  Internal.Probe.len_tapSeq a

theorem defect_tapSeq (a b : ι → Plane) :
    (tapSeq a : Probe L I X).defect (tapSeq b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) * Real.log (Nat.card (X i))) :=
  Internal.Probe.defect_tapSeq a b

theorem tapSeq_mono (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    (tapSeq a : Probe L I X) ≤ tapSeq b :=
  Internal.Probe.tapSeq_mono h

@[simp] theorem shiftSeq_zero (P : Probe L I X) : P.shiftSeq 0 = P :=
  Internal.Probe.shiftSeq_zero P

theorem shiftSeq_shiftSeq (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).shiftSeq b = P.shiftSeq (a+b) :=
  Internal.Probe.shiftSeq_shiftSeq P a b

theorem shiftSeq_tapSeq (a b : ι → Plane) :
    (tapSeq a : Probe L I X).shiftSeq b = tapSeq (a+b) :=
  Internal.Probe.shiftSeq_tapSeq a b

theorem len_shiftSeq (P : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).len = P.len + (tapSeq a : Probe L I X).len :=
  Internal.Probe.len_shiftSeq P a

@[simp] theorem defect_shiftSeq (P Q : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).defect (Q.shiftSeq a) = P.defect Q :=
  Internal.Probe.defect_shiftSeq P Q a

@[simp] theorem shiftSeq_le_shiftSeq_iff : P.shiftSeq a ≤ Q.shiftSeq a ↔ P ≤ Q :=
  Internal.Probe.shiftSeq_le_shiftSeq_iff

theorem shiftSeq_sup (P Q : Probe L I X) (a : ι → Plane) :
    (P ⊔ Q).shiftSeq a = P.shiftSeq a ⊔ Q.shiftSeq a :=
  Internal.Probe.shiftSeq_sup P Q a

theorem shiftSeq_inf (P Q : Probe L I X) (a : ι → Plane) :
    (P ⊓ Q).shiftSeq a = P.shiftSeq a ⊓ Q.shiftSeq a :=
  Internal.Probe.shiftSeq_inf P Q a

theorem defect_shiftSeq_le (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).defect (P.shiftSeq b) ≤
      (tapSeq a : Probe L I X).defect (tapSeq b) :=
  Internal.Probe.defect_shiftSeq_le P a b

theorem shiftSeq_mono (P : Probe L I X) (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    P.shiftSeq a ≤ P.shiftSeq b :=
  Internal.Probe.shiftSeq_mono P h

end

section

variable {a b : Plane}

theorem len_tap (a : Plane) :
    (tap a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot a * Real.log (Nat.card (X i))) :=
  Internal.Probe.len_tap a

theorem defect_tap (a b : Plane) :
    (tap a : Probe L I X).defect (tap b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) * Real.log (Nat.card (X i))) :=
  Internal.Probe.defect_tap a b

theorem tap_mono (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ tap b :=
  Internal.Probe.tap_mono h

@[simp] theorem shift_zero (P : Probe L I X) : P.shift 0 = P :=
  Internal.Probe.shift_zero P

theorem shift_shift (P : Probe L I X) (a b : Plane) :
    (P.shift a).shift b = P.shift (a+b) :=
  Internal.Probe.shift_shift P a b

theorem shift_tap (a b : Plane) :
    (tap a : Probe L I X).shift b = tap (a+b) :=
  Internal.Probe.shift_tap a b

theorem len_shift (P : Probe L I X) (a : Plane) :
    (P.shift a).len = P.len + (tap a : Probe L I X).len :=
  Internal.Probe.len_shift P a

@[simp] theorem defect_shift (P Q : Probe L I X) (a : Plane) :
    (P.shift a).defect (Q.shift a) = P.defect Q :=
  Internal.Probe.defect_shift P Q a

@[simp] theorem shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ P ≤ Q :=
  Internal.Probe.shift_le_shift_iff

theorem shift_sup (P Q : Probe L I X) (a : Plane) :
    (P ⊔ Q).shift a = P.shift a ⊔ Q.shift a :=
  Internal.Probe.shift_sup P Q a

theorem shift_inf (P Q : Probe L I X) (a : Plane) :
    (P ⊓ Q).shift a = P.shift a ⊓ Q.shift a :=
  Internal.Probe.shift_inf P Q a

theorem defect_shift_le (P : Probe L I X) (a b : Plane) :
    (P.shift a).defect (P.shift b) ≤
      (tap a : Probe L I X).defect (tap b) :=
  Internal.Probe.defect_shift_le P a b

theorem shift_mono (P : Probe L I X) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.shift a ≤ P.shift b :=
  Internal.Probe.shift_mono P h

end

@[simp] theorem len_tap_zero : (tap 0 : Probe L I X).len = 0 :=
  Internal.Probe.len_tap_zero

@[simp] theorem cap_zero (P : Probe L I X) : P.cap 0 = P.len := by simp [cap]

theorem exists_tapSeq_le (P : Probe L I X) :
    ∃ t : ι → ℝ, tapSeq (fun i => up (t i)) ≤ P :=
  Internal.Probe.exists_tapSeq_le P

theorem exists_le_tapSeq (P : Probe L I X) :
    ∃ t : ι → ℝ, P ≤ tapSeq (fun i => up (t i)) :=
  Internal.Probe.exists_le_tapSeq P

section

variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem tap_le_pull (a : Plane) : tap a ≤ F.pull a f :=
  Internal.Probe.tap_le_pull f F a

theorem pull_tap (a : Plane) : (tap a : Probe L I Y).pull a f = tap a :=
  Internal.Probe.pull_tap f a

theorem pull_sup (a : Plane) :
    (F ⊔ G).pull a f = F.pull a f ⊔ G.pull a f :=
  Internal.Probe.pull_sup f F G a

theorem pull_mono {F G : Probe L I Y} (h : F ≤ G) :
    F.pull a f ≤ G.pull a f :=
  Internal.Probe.pull_mono f h

theorem shift_pull (a b : Plane) :
    (F.pull a f).shift b = (F.shift b).pull (a+b) f :=
  Internal.Probe.shift_pull f F a b

theorem pull_raise (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    F.pull b f = F.pull a f ⊔ tap b :=
  Internal.Probe.pull_raise f F h

theorem defect_pull_le (a : Plane) :
    (F.pull a f).defect (G.pull a f) ≤ F.defect G :=
  Internal.Probe.defect_pull_le f F G a

theorem cap_pull_le (h : tap a ≤ F) : (F.pull a f).cap a ≤ F.cap a :=
  Internal.Probe.cap_pull_le f F h

theorem cap_pull_of_surjective (h : tap a ≤ F)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).cap a = F.cap a :=
  Internal.Probe.cap_pull_of_surjective f F h hf

theorem transfer_le (P : Probe L I X) : F.transfer f P ≤ F :=
  Internal.Probe.transfer_le f F P

theorem len_transfer (h : tap a ≤ P) :
    (F.transfer f P).len = F.len - (F.pull a f).defect P :=
  Internal.Probe.len_transfer f F h

theorem pull_transfer (h : tap a ≤ P) :
    (F.transfer f P).pull a f = P ⊓ F.pull a f :=
  Internal.Probe.pull_transfer f F h

theorem le_transfer_iff (h : tap a ≤ P) :
    G ≤ F.transfer f P ↔ G ≤ F ∧ G.pull a f ≤ P :=
  Internal.Probe.le_transfer_iff f F G h

theorem exists_pull_interval (h : F ≤ G)
    (hp : F.pull a f ≤ P) (hq : P ≤ G.pull a f) :
    ∃ H : Probe L I Y, F ≤ H ∧ H ≤ G ∧ H.pull a f = P :=
  Internal.Probe.exists_pull_interval f F G h hp hq

theorem defect_pull_interval
    (h : (G.pull a f).len - (F.pull a f).len = G.len - F.len)
    {U V : Probe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U.pull a f).defect (V.pull a f) = U.defect V :=
  Internal.Probe.defect_pull_interval f F G h hu₀ hu₁ hv₀ hv₁

end

@[simp] theorem res_self (P : Probe L I X) : P.res I = P :=
  Internal.Probe.res_self P

theorem res_res (P : Probe L I X) (h : J ≤ I) (k : K ≤ J) :
    (P.res J).res K = P.res K :=
  Internal.Probe.res_res P h k

theorem defect_res_le (P Q : Probe L I X) (h : J ≤ I) :
    (P.res J).defect (Q.res J) ≤ P.defect Q :=
  Internal.Probe.defect_res_le P Q h

theorem res_mono (h : J ≤ I) (hle : P ≤ Q) : P.res J ≤ Q.res J :=
  Internal.Probe.res_mono h hle

theorem res_sup (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊔ Q).res J = P.res J ⊔ Q.res J :=
  Internal.Probe.res_sup P Q h

theorem res_inf (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊓ Q).res J = P.res J ⊓ Q.res J :=
  Internal.Probe.res_inf P Q h

theorem res_shiftSeq (P : Probe L I X) (s : ι → Plane) (h : J ≤ I) :
    (P.shiftSeq s).res J = (P.res J).shiftSeq s :=
  Internal.Probe.res_shiftSeq P s h

theorem res_shift (P : Probe L I X) (a : Plane) (h : J ≤ I) :
    (P.shift a).res J = (P.res J).shift a := res_shiftSeq P _ h

theorem res_tapSeq (s : ι → Plane) (h : J ≤ I) :
    (tapSeq s : Probe L I X).res J = tapSeq s :=
  Internal.Probe.res_tapSeq s h

theorem res_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L I X).res J = tap a := res_tapSeq _ h

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f :=
  Internal.Probe.res_pull Q a f h

theorem len_split (P : Probe L I X) (h : I.Split J K) :
    P.len = (P.res J).len + (P.res K).len :=
  Internal.Probe.len_split P h

theorem le_split (h : I.Split J K) :
    P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K :=
  Internal.Probe.le_split h

theorem len_partition (P : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.len = ∑ J ∈ p, (P.res J).len :=
  Internal.Probe.len_partition P h

theorem le_partition {p : Finset Sector} (h : I.Partition p) :
    P ≤ Q ↔ ∀ J ∈ p, P.res J ≤ Q.res J :=
  Internal.Probe.le_partition h

theorem le_of_res (h : J ≤ I) (h₁ : P.res J ≤ Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P ≤ Q :=
  Internal.Probe.le_of_res h h₁ h₂

theorem eq_of_res (h : J ≤ I) (h₁ : P.res J = Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K = Q.res K) :
    P = Q :=
  Internal.Probe.eq_of_res h h₁ h₂

@[simp] theorem focus_self (P : Probe L I X) (a : Plane) :
    P.focus I a = P :=
  Internal.Probe.focus_self P a

theorem res_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).res J = P :=
  Internal.Probe.res_focus P a h

theorem res_focus_apart (P : Probe L J X) (a : Plane) (h : J ≤ I)
    (k : K ≤ I) (hk : J.Apart K) :
    (P.focus I a).res K = tap a :=
  Internal.Probe.res_focus_apart P a h k hk

theorem res_focus_mid (P : Probe L J X) (a : Plane) (k : K ≤ I)
    (h : J ≤ K) :
    (P.focus I a).res K = P.focus K a :=
  Internal.Probe.res_focus_mid P a k h

theorem focus_focus (P : Probe L K X) (a : Plane) (k : K ≤ J)
    (h : J ≤ I) :
    (P.focus J a).focus I a = P.focus I a :=
  Internal.Probe.focus_focus P a k h

theorem cap_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).cap a = P.cap a :=
  Internal.Probe.cap_focus P a h

theorem defect_focus (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).defect (Q.focus I a) = P.defect Q :=
  Internal.Probe.defect_focus P Q a h

theorem focus_mono {P Q : Probe L J X} (h : J ≤ I) (hle : P ≤ Q) :
    P.focus I a ≤ Q.focus I a :=
  Internal.Probe.focus_mono h hle

theorem focus_le_iff {P : Probe L J X} (h : J ≤ I) (hq : tap a ≤ Q) :
    P.focus I a ≤ Q ↔ P ≤ Q.res J :=
  Internal.Probe.focus_le_iff h hq

theorem focus_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L J X).focus I a = tap a :=
  Internal.Probe.focus_tap a h

theorem focus_sup (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊔ Q).focus I a = P.focus I a ⊔ Q.focus I a :=
  Internal.Probe.focus_sup P Q a h

theorem focus_inf (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊓ Q).focus I a = P.focus I a ⊓ Q.focus I a :=
  Internal.Probe.focus_inf P Q a h

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) :=
  Internal.Probe.shift_focus P a b h

theorem pull_focus (Q : Probe L J Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.focus I a).pull a f = (Q.pull a f).focus I a :=
  Internal.Probe.pull_focus Q a f h

theorem focus_raise (P : Probe L J X) (h : J ≤ I)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.focus I a ⊔ tap b = (P ⊔ tap b).focus I b :=
  Internal.Probe.focus_raise P h hab

@[simp] theorem mask_self (a b : Plane) : (mask I a b : Probe L I X) = tap b :=
  focus_self _ _

theorem res_mask (a b : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).res J = tap b := res_focus _ _ h

theorem res_mask_apart (a b : Plane) (h : J ≤ I)
    (k : K ≤ I) (hk : J.Apart K) :
    (mask J a b : Probe L I X).res K = tap a :=
  res_focus_apart _ _ h k hk

theorem mask_mono (h : J ≤ I) (hbc : ∀ r ∈ J, temp r b ≤ temp r c) :
    (mask J a b : Probe L I X) ≤ mask J a c :=
  Internal.Probe.mask_mono h hbc

theorem tap_le_mask (h : J ≤ I) (hab : ∀ r ∈ J, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ mask J a b :=
  Internal.Probe.tap_le_mask h hab

theorem mask_le_tap (h : J ≤ I) (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    (mask J a b : Probe L I X) ≤ tap b :=
  Internal.Probe.mask_le_tap h hab

theorem shift_mask (a b c : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).shift c = mask J (a+c) (b+c) :=
  Internal.Probe.shift_mask a b c h

end Probe

namespace World

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem Has.mask_map
    (hx : W.Has (Probe.mask J a b : Probe L I X) x)
    (h : J ≤ I) (f : ∀ i, X i →+ Y i) :
    W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w)) :=
  Internal.World.Has.mask_map hx h f

theorem has_mask_of_injective (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    (hf : ∀ᶠ i in u, Function.Injective (f i))
    (hx : W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w))) :
    W.Has (Probe.mask J a b : Probe L I X) x :=
  Internal.World.has_mask_of_injective h f hf hx

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) :=
  Internal.World.has_mask_pi h x

theorem split (h : I.Split J K) (hx : W.Has (Probe.tap a : Probe L I X) x)
    (b : Plane) :
    ∃ y z, W.Has (Probe.tap a : Probe L J X) y ∧
      W.Has (Probe.tap a : Probe L K X) z ∧ W.At b (x - (y + z)) :=
  Internal.World.split h hx b

theorem fragment (h : J ≤ I) (hx : W.Has (Probe.tap a : Probe L I X) x)
    (b : Plane) :
    ∃ y, W.Has (Probe.tap a : Probe L J X) y ∧
      W.Has (Probe.mask J a b : Probe L I X) (x-y) :=
  Internal.World.fragment h hx b

theorem has_focus_iff {P : Probe L J X} (h : J ≤ I)
    (hp : P ≤ Probe.tap b) (ht : W.Typed J x')
    (hd : W.Has (Probe.mask J a b : Probe L I X) (x-x')) :
    W.Has (P.focus I a) x ↔ W.Has P x' :=
  Internal.World.has_focus_iff h hp ht hd

end World

section ReadLogic

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A}

theorem Read.le_iff :
    R ≤ S ↔ ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x :=
  Internal.Read.le_iff

theorem Read.ext (h : ∀ (W : World L) (x : W.Val X), W.Assigns A x →
    (W.Sees R x ↔ W.Sees S x)) : R = S :=
  Internal.Read.ext h

namespace World

theorem Sees.assigns (hx : W.Sees R x) : W.Assigns A x :=
  Internal.World.Sees.assigns hx

theorem Sees.mono (hx : W.Sees S x) (h : R ≤ S) : W.Sees R x :=
  Read.le_iff.mp h W x hx

theorem Sees.congr (hx : W.Sees R x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Sees R x' :=
  Internal.World.Sees.congr hx h

theorem sees_const (W : World L) (R : Read L A) (f : ∀ i, X i) :
    W.Sees R (fun i _ => f i) :=
  Internal.World.sees_const W R f

@[simp] theorem sees_bot : W.Sees (⊥ : Read L A) x ↔ W.Assigns A x :=
  Internal.World.sees_bot

@[simp] theorem sees_sup : W.Sees (R ⊔ S) x ↔ W.Sees R x ∧ W.Sees S x :=
  Internal.World.sees_sup

theorem sees_finset_sup {κ : Type*} {d : Finset κ} {R : κ → Read L A} :
    W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x :=
  Internal.World.sees_finset_sup

theorem sees_tapSeq {f : ∀ i, X i → Y i} :
    W.Sees (Read.tapSeq s f : Read L A) x ↔
      W.Assigns A x ∧ W.AtSeq s (fun i w => f i (x i w)) :=
  Internal.World.sees_tapSeq

theorem sees_tap {f : ∀ i, X i → Y i} :
    W.Sees (Read.tap a f : Read L A) x ↔
      W.Assigns A x ∧ W.At a (fun i w => f i (x i w)) :=
  sees_tapSeq

theorem sees_read [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    {P : Probe L I Y} :
    W.Sees (P.read f : Read L A) x ↔
      W.Assigns A x ∧ W.Has P (fun i w => f i (x i w)) :=
  Internal.World.sees_read hf

theorem sees_comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i))
    {T : Read L B} :
    W.Sees (T.comap f : Read L A) x ↔
      W.Assigns A x ∧ W.Sees T (fun i w => f i (x i w)) :=
  Internal.World.sees_comap hf

theorem sees_raise {t : ℝ} (ht : 0 ≤ t) :
    W.Sees (R.raise t) x ↔ (W.shift (-up t)).Sees R x :=
  Internal.World.sees_raise ht

end World
end ReadLogic

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem le_iff_ub_zero : R ≤ S ↔ R.UB S 0 :=
  Internal.Read.le_iff_ub_zero

theorem UB.bound (h : R.UB S d) : R.Bound S d :=
  Internal.Read.UB.bound h

theorem Bound.cost (h : R.Bound S d) : R.cost ≤ S.cost + d :=
  Internal.Read.Bound.cost h

theorem bound_zero (h : R ≤ S) : R.Bound S 0 :=
  Internal.Read.bound_zero h

theorem bound_refl (R : Read L A) : R.Bound R 0 := bound_zero le_rfl

theorem Bound.nonneg (h : R.Bound S d) : 0 ≤ d :=
  Internal.Read.Bound.nonneg h

theorem Bound.trans (h : R.Bound S d) (k : S.Bound T e) : R.Bound T (d+e) :=
  Internal.Read.Bound.trans h k

theorem Bound.mono (h : R.Bound S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.Bound S' d :=
  Internal.Read.Bound.mono h hr hs

theorem Bound.weaken (h : R.Bound S d) (hd : d ≤ e) : R.Bound S e :=
  Internal.Read.Bound.weaken h hd

theorem Bound.sup_right (h : R.Bound S d) (T : Read L A) :
    (R ⊔ T).Bound (S ⊔ T) d :=
  Internal.Read.Bound.sup_right h T

theorem Bound.sup_left (h : R.Bound S d) (T : Read L A) :
    (T ⊔ R).Bound (T ⊔ S) d :=
  Internal.Read.Bound.sup_left h T

theorem Bound.sup (h : R.Bound S d) (k : R'.Bound S' e) :
    (R ⊔ R').Bound (S ⊔ S') (d+e) :=
  Internal.Read.Bound.sup h k

theorem bound_of_approx (h : ∀ ε : ℝ, 0 < ε → R.Bound S (d + Asymptotic.const u ε)) :
    R.Bound S d :=
  Internal.Read.bound_of_approx h

theorem bound_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).Bound (S j) (e j)) :
    (d.sup R).Bound (d.sup S) (d.sum e) :=
  Internal.Read.bound_finset_sup h

theorem UB.cost (h : R.UB S d) : R.cost ≤ S.cost + d :=
  Internal.Read.UB.cost h

theorem ub_zero (h : R ≤ S) : R.UB S 0 :=
  Internal.Read.ub_zero h

theorem ub_refl (R : Read L A) : R.UB R 0 := ub_zero le_rfl

theorem UB.nonneg (h : R.UB S d) : 0 ≤ d :=
  Internal.Read.UB.nonneg h

theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) :=
  Internal.Read.UB.trans h k

theorem UB.mono (h : R.UB S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.UB S' d :=
  Internal.Read.UB.mono h hr hs

theorem UB.weaken (h : R.UB S d) (hd : d ≤ e) : R.UB S e :=
  Internal.Read.UB.weaken h hd

theorem UB.sup_right (h : R.UB S d) (T : Read L A) :
    (R ⊔ T).UB (S ⊔ T) d :=
  Internal.Read.UB.sup_right h T

theorem UB.sup_left (h : R.UB S d) (T : Read L A) :
    (T ⊔ R).UB (T ⊔ S) d :=
  Internal.Read.UB.sup_left h T

theorem UB.sup (h : R.UB S d) (k : R'.UB S' e) :
    (R ⊔ R').UB (S ⊔ S') (d+e) :=
  Internal.Read.UB.sup h k

theorem ub_of_approx (h : ∀ ε : ℝ, 0 < ε → R.UB S (d + Asymptotic.const u ε)) :
    R.UB S d :=
  Internal.Read.ub_of_approx h

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) :=
  Internal.Read.ub_finset_sup h

@[simp] theorem cost_bot : (⊥ : Read L A).cost = 0 :=
  Internal.Read.cost_bot

theorem cost_mono (h : R ≤ S) : R.cost ≤ S.cost :=
  Internal.Read.cost_mono h

theorem cost_nonneg (R : Read L A) : 0 ≤ R.cost :=
  Internal.Read.cost_nonneg R

theorem cost_raise (R : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost = R.cost + (tap (up t) (fun _ => id) : Read L A).cost :=
  Internal.Read.cost_raise R ht

theorem cost_raise_sub (R S : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost - (S.raise t).cost = R.cost - S.cost := by
  rw [cost_raise R ht, cost_raise S ht, add_sub_add_right_eq_sub]

@[simp] theorem tap_zero (f : ∀ i, X i → Y i) : (tap 0 f : Read L A) = ⊥ :=
  Internal.Read.tap_zero f

theorem cost_tapSeq_atom (a : ι → Plane) :
    (tapSeq a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r (a i)) 0) *
        Real.log (Nat.card (X i))) :=
  Internal.Read.cost_tapSeq_atom a

theorem tapSeq_ub (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tapSeq a f : Read L A).UB (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          Real.log (Set.range (f i)).ncard)) :=
  Internal.Read.tapSeq_ub a b hf

theorem tapSeq_bound (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tapSeq a f : Read L A).Bound (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) :=
  Internal.Read.tapSeq_bound a b hf c hc

theorem cost_tap_atom (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r a) 0) *
        Real.log (Nat.card (X i))) :=
  Internal.Read.cost_tap_atom a

theorem tap_ub (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tap a f : Read L A).UB (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          Real.log (Set.range (f i)).ncard)) :=
  Internal.Read.tap_ub a b hf

theorem tap_bound (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) :=
  Internal.Read.tap_bound a b hf c hc

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

theorem comap_id (R : Read L A) : R.comap (fun _ => id) = R :=
  Internal.Read.comap_id R

section

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_bot : ((⊥ : Read L A).comap f : Read L B) = ⊥ :=
  Internal.Read.comap_bot hf

theorem comap_sup (R S : Read L A) :
    ((R ⊔ S).comap f : Read L B) = R.comap f ⊔ S.comap f :=
  Internal.Read.comap_sup hf R S

theorem comap_finset_sup {κ : Type*} (d : Finset κ) (R : κ → Read L A) :
    ((d.sup R).comap f : Read L B) = d.sup (fun j => (R j).comap f) :=
  Internal.Read.comap_finset_sup hf d R

theorem comap_comap [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in u, (C i).Local (B i) (g i))
    (R : Read L A) :
    ((R.comap f : Read L B).comap g : Read L C) = R.comap (fun i z => f i (g i z)) :=
  Internal.Read.comap_comap hf hg R

theorem comap_mono (h : R ≤ S) : (R.comap f : Read L B) ≤ S.comap f :=
  Internal.Read.comap_mono hf h

theorem comap_congr {g : ∀ i, Y i → X i} (h : ∀ᶠ i in u, f i = g i)
    (R : Read L A) :
    (R.comap f : Read L B) = R.comap g :=
  Internal.Read.comap_congr hf h R

theorem UB.comap (h : R.UB S d) :
    (R.comap f : Read L B).UB (S.comap f) d :=
  Internal.Read.UB.comap hf h

theorem comap_tapSeq (s : ι → Plane) (g : ∀ i, X i → Z i) :
    ((tapSeq s g : Read L A).comap f : Read L B) =
      tapSeq s (fun i y => g i (f i y)) :=
  Internal.Read.comap_tapSeq hf s g

theorem comap_tap (a : Plane) (g : ∀ i, X i → Z i) :
    ((tap a g : Read L A).comap f : Read L B) =
      tap a (fun i y => g i (f i y)) :=
  comap_tapSeq hf _ _

theorem comap_read [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {g : ∀ i, X i → Z i} (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Z) :
    ((P.read g : Read L A).comap f : Read L B) =
      P.read (fun i y => g i (f i y)) :=
  Internal.Read.comap_read hf hg P

end

theorem cost_comap {f : ∀ i, Y i ≃ X i}
    (hf : ∀ᶠ i in u, (B i).IsIso (A i) (f i))
    (R : Read L A) :
    (R.comap (fun i => f i) : Read L B).cost = R.cost :=
  Internal.Read.cost_comap hf R

abbrev left (B : ∀ i, Env (Y i)) (R : Read L A) :
    Read L (fun i => (A i).prod (B i)) :=
  R.comap fun _ => Prod.fst

abbrev right (A : ∀ i, Env (X i)) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  S.comap fun _ => Prod.snd

theorem cost_prod (R : Read L A) (S : Read L B) :
    (R.left B ⊔ S.right A).cost = R.cost + S.cost :=
  Internal.Read.cost_prod R S

theorem cost_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
    {A : ∀ j i, Env (X j i)}
    (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))).cost =
        ∑ j, (R j).cost :=
  Internal.Read.cost_pi R

theorem cost_left (B : ∀ i, Env (Y i)) (R : Read L A) : (R.left B).cost = R.cost :=
  Internal.Read.cost_left B R

theorem cost_right (A : ∀ i, Env (X i)) (S : Read L B) : (S.right A).cost = S.cost :=
  Internal.Read.cost_right A S

theorem cost_decouple {S : Read L A} {T : Read L B}
    {R : Read L (fun i => (A i).prod (B i))}
    (ht : T.right A ≤ R) (D : Read L B) (hs : S.left B ≤ R ⊔ D.right A) :
    S.cost + T.cost ≤ R.cost :=
  Internal.Read.cost_decouple ht D hs

theorem cost_decouple' {S : Read L A} {T : Read L B}
    {R : Read L (fun i => (A i).prod (B i))}
    (hs : S.left B ≤ R) (D : Read L A) (ht : T.right A ≤ R ⊔ D.left B) :
    S.cost + T.cost ≤ R.cost :=
  Internal.Read.cost_decouple' hs D ht

theorem ub_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.UB ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).UB (S.left B ⊔ E) d) :
    R.UB S (d + (e - T.cost)) :=
  Internal.Read.ub_fresh he ht h

theorem bound_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.Bound ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).Bound (S.left B ⊔ E) d) :
    R.Bound S (d + (e - T.cost)) :=
  Internal.Read.bound_fresh he ht h

end Read

namespace Probe

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem cost_read_id (P : Probe L I Y) :
    (P.read (fun _ => id) : Read L (fun i => Env.atom I (Y i))).cost =
      P.defect (tap 0) :=
  Internal.Probe.cost_read_id P

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

theorem read_ub (P Q : Probe L I Y) :
    (P.read f : Read L A).UB (Q.read f) (P.defect Q) :=
  Internal.Probe.read_ub hf P Q

theorem read_ub_bot (P : Probe L I Y) :
    (P.read f : Read L A).UB ⊥ (P.defect (tap 0)) :=
  Internal.Probe.read_ub_bot hf P

theorem read_mono {P Q : Probe L I Y} (h : P ≤ Q) :
    (P.read f : Read L A) ≤ Q.read f :=
  Internal.Probe.read_mono hf h

theorem read_sup (P Q : Probe L I Y) :
    ((P ⊔ Q).read f : Read L A) = P.read f ⊔ Q.read f :=
  Internal.Probe.read_sup hf P Q

theorem read_tapSeq (s : ι → Plane) :
    ((tapSeq s : Probe L I Y).read f : Read L A) = Read.tapSeq s f :=
  Internal.Probe.read_tapSeq hf s

theorem read_tap (a : Plane) :
    ((tap a : Probe L I Y).read f : Read L A) = Read.tap a f :=
  read_tapSeq hf _

theorem read_congr {g : ∀ i, X i → Y i} (h : ∀ᶠ i in u, f i = g i)
    (P : Probe L I Y) :
    (P.read f : Read L A) = P.read g :=
  Internal.Probe.read_congr hf h P

end Probe

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

theorem Interp.cost (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm.cost ≤ (1 - t) • R₀.cost + t • R₁.cost :=
  Internal.Read.Interp.cost h ht

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm :=
  Internal.Read.Interp.mono h h₀ h₁ hm

theorem Interp.le_sup (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm ≤ R₀ ⊔ R₁ :=
  Internal.Read.Interp.le_sup h ht

theorem interp_refl (t : ℝ) (R : Read L A) : Interp t R R R :=
  Internal.Read.interp_refl t R

theorem Interp.sup (h : Interp t R₀ R₁ Rm) (k : Interp t S₀ S₁ Sm) :
    Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm) :=
  Internal.Read.Interp.sup h k

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) :=
  Internal.Read.interp_finset_sup h

theorem Interp.comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Interp t R₀ R₁ Rm)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Local (A i) (f i)) :
    Interp t (R₀.comap f : Read L B) (R₁.comap f) (Rm.comap f) :=
  Internal.Read.Interp.comap h hf

theorem interp_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)) :
    Interp t R₀ R₁ Rm :=
  Internal.Read.interp_of_approx h

theorem interp_tap (f : ∀ i, X i → Y i) (h : c = (1 - t) • a + t • b) :
    Interp t (tap a f : Read L A) (tap b f) (tap c f) :=
  Internal.Read.interp_tap f h

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) :=
  Internal.Read.interp_read_shift hf P h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Shift.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World
open OAI.NumberTheory.Beal.Cone Filter
local instance instNumberTheoryBealProbeCalculusShiftConecosts : OAI.fieldType (@Cone.costs) := @Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : ι → Type} {A : ∀ i, Env (X i)} {x : W.Val X} {s : ι → Plane} {a : Plane}

theorem assigns_shiftSeq_iff (hx : W.Assigns A x) :
    (W.shiftSeq s).Assigns A x ↔ W.AtSeq (-s) x :=
  Internal.World.assigns_shiftSeq_iff hx

theorem assigns_shift_iff (hx : W.Assigns A x) :
    (W.shift a).Assigns A x ↔ W.At (-a) x :=
  assigns_shiftSeq_iff hx

end OAI.NumberTheory.Beal.ProbeCalculus.World

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Push.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {I : Sector} {a : Plane}
variable {P P' : Probe L I X} {Q : Probe L I Y}
variable {x : W.Val X} {y : W.Val Y} {f : ∀ i, X i →+ Y i}

lemma World.Has.post_tapSeq {s} (hx : W.Has (Probe.tapSeq s : Probe L I X) x)
    (g : ∀ i, X i → Y i) :
    W.Has (Probe.tapSeq s : Probe L I Y) (fun i ω => g i (x i ω)) := by
  rw [World.has_tapSeq] at hx ⊢
  exact ⟨hx.1.map _, hx.2.map _⟩

lemma World.Has.post_tap (hx : W.Has (Probe.tap a : Probe L I X) x)
    (g : ∀ i, X i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) (fun i ω => g i (x i ω)) :=
  hx.post_tapSeq g

def Probe.push (P : Probe L I X) (f : ∀ i, X i →+ Y i) : Probe L I Y :=
  (Probe.tapSeq (fun i => up (P.exists_le_tapSeq.choose i))).transfer f P

lemma World.Has.post_push (hx : W.Has P x) (f : ∀ i, X i →+ Y i) :
    W.Has (P.push f) (fun i ω => f i (x i ω)) := by
  rw [Probe.push, World.has_transfer]
  exact ⟨x,hx, by simp only [sub_self]; exact World.has_zero⟩

lemma World.has_push (hf : ∀ i, Function.Surjective (f i)) :
    W.Has (P.push f) y ↔ ∃ x, W.Has P x ∧ (fun i ω => f i (x i ω)) = y := by
  refine ⟨?_, by rintro ⟨x,hx,rfl⟩; exact hx.post_push f⟩
  rw [Probe.push, World.has_transfer]
  rintro ⟨x,hx,ht⟩
  refine ⟨_, ((ht.post_tapSeq (fun i => Function.surjInv (hf i))).mono
    P.exists_le_tapSeq.choose_spec).add hx, ?_⟩
  funext i ω
  simp [Function.surjInv_eq]

namespace Probe

lemma le_push_iff (hf : ∀ i, Function.Surjective (f i)) :
    Q ≤ P.push f ↔ ∀ (W : World L) (x : W.Val X), W.Has P x → W.Has Q (fun i ω => f i (x i ω)) := by
  refine ⟨fun h W x hx => (hx.post_push f).mono h, fun h => le_iff.mpr fun W y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (World.has_push hf).mp hy
  exact h W x hx

lemma pull_le_iff_le_push (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    Q.pull a f ≤ P ↔ Q ≤ P.push f := by
  rw [le_push_iff hf, le_iff]
  exact ⟨fun h W x hx => (World.has_pull.mp (h W x hx)).2,
    fun h W x hx => World.has_pull.mpr ⟨hx.mono hp, h W x hx⟩⟩

lemma tap_le_push (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    tap a ≤ P.push f := by
  rw [← pull_le_iff_le_push hf hp, pull_tap]
  exact hp

lemma pull_push_le (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    (P.push f).pull a f ≤ P :=
  (pull_le_iff_le_push hf hp).mpr le_rfl

lemma push_mono (hf : ∀ i, Function.Surjective (f i)) (h : P ≤ P') :
    P.push f ≤ P'.push f :=
  (le_push_iff hf).mpr fun _ _ hx => (hx.mono h).post_push f

lemma push_pull (hf : ∀ i, Function.Surjective (f i)) (hq : tap a ≤ Q) :
    (Q.pull a f).push f = Q := by
  refine le_antisymm (le_iff.mpr fun W y hy => ?_)
    ((pull_le_iff_le_push hf (tap_le_pull _ _ _)).mp le_rfl)
  let x : W.Val X := fun i ω => Function.surjInv (hf i) (y i ω)
  have e : (fun i ω => f i (x i ω)) = y := by funext i ω; exact Function.surjInv_eq _ _
  rw [World.has_push hf]
  refine ⟨x, World.has_pull.mpr ⟨(hy.mono hq).post_tap _, by rwa [e]⟩, e⟩

lemma pull_push_exact (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) :
    (P.push f).pull a f = P.transfer g (tap a) := by
  apply le_antisymm <;> refine le_iff.mpr ?_ <;> intro W x <;>
    rw [World.has_transfer, World.has_pull, World.has_push hf]
  · rintro ⟨z,hz,hx⟩
    refine ⟨?_, _, hx, ?_⟩
    · apply ((hx.mono hp).add (hz.post_tap (fun i => g i))).congr
      exact Eventually.of_forall fun i => funext fun _ => sub_add_cancel ..
    · funext i ω
      rw [map_sub, (h i _).mpr ⟨_, rfl⟩, sub_zero]
  · rintro ⟨hx,b,hb,hbe⟩
    refine ⟨_, (hx.sub (hb.mono hp)).post_tap (fun i => Function.invFun (g i)), ?_⟩
    apply hb.congr
    refine Eventually.of_forall fun i => funext fun ω => ?_
    have hr : x i ω - b i ω ∈ Set.range (g i) :=
      (h i _).mp (by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun hbe.symm i) ω)
    rw [Pi.sub_apply, Pi.sub_apply, Function.invFun_eq hr, sub_sub_cancel]

lemma cap_push (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) :
    (P.push f).cap a = P.cap a - (P.pull a g).cap a := by
  rw [← cap_pull_of_surjective _ _ (tap_le_push hf hp) (Eventually.of_forall hf),
    pull_push_exact g hf h hp,
    cap, len_transfer _ _ le_rfl, defect_tap_right (tap_le_pull _ _ _), sub_right_comm]
  rfl

lemma push_eq_of_exact (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) (hq : Q.pull a f ≤ P)
    (hc : P.cap a = Q.cap a + (P.pull a g).cap a) :
    P.push f = Q := by
  have : (P.push f).cap a = Q.cap a := by rw [cap_push g hf h hp, hc, add_sub_cancel_right]
  exact (eq_of_len ((pull_le_iff_le_push hf hp).mp hq) (sub_left_inj.mp this.symm)).symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Tuples.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

section Prod

variable {X Y : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {z : W.Val (fun i => X i × Y i)}

theorem World.sees_left {R : Read L A} :
    W.Sees (R.left B) z ↔
      W.Assigns (fun i => (A i).prod (B i)) z ∧ W.Sees R (fun i w => (z i w).1) :=
  sees_comap (.of_forall fun _ => Env.local_fst)

theorem World.sees_right {S : Read L B} :
    W.Sees (S.right A) z ↔
      W.Assigns (fun i => (A i).prod (B i)) z ∧ W.Sees S (fun i w => (z i w).2) :=
  sees_comap (.of_forall fun _ => Env.local_snd)

def Read.prod (R : Read L A) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  R.left B ⊔ S.right A

theorem World.sees_prod {R : Read L A} {S : Read L B} :
    W.Sees (R.prod S) z ↔ W.Sees R (fun i w => (z i w).1) ∧ W.Sees S (fun i w => (z i w).2) := by
  rw [Read.prod, sees_sup, sees_left, sees_right]
  constructor
  · exact fun h => ⟨h.1.2, h.2.2⟩
  · rintro ⟨h, k⟩
    have hz := assigns_prod (z := z) |>.mpr ⟨h.assigns, k.assigns⟩
    exact ⟨⟨hz, h⟩, ⟨hz, k⟩⟩

theorem Read.prod_cost (R : Read L A) (S : Read L B) :
    (R.prod S).cost = R.cost + S.cost :=
  cost_prod R S

theorem Read.prod_tap_id (a : Plane) :
    (tap a (fun _ => id) : Read L A).prod (tap a (fun _ => id) : Read L B) =
      tap a (fun _ => id) := by
  refine Read.ext fun W z hz => ?_
  rw [World.sees_prod, World.sees_tap, World.sees_tap, World.sees_tap]
  constructor
  · exact fun h => ⟨hz, h.1.2.pair h.2.2⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := World.assigns_prod.mp hz
    exact ⟨⟨h₁, h.2.map (fun _ => Prod.fst)⟩, ⟨h₂, h.2.map (fun _ => Prod.snd)⟩⟩

theorem Read.cost_tap_id_prod (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => (A i).prod (B i))).cost =
      (tap a (fun _ => id) : Read L A).cost + (tap a (fun _ => id) : Read L B).cost := by
  rw [← prod_tap_id, prod_cost]

end Prod
section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

def Read.pi (R : ∀ j, Read L (A j)) :
    Read L (fun i => Env.pi (fun j => A j i)) :=
  Finset.univ.sup (fun j => (R j).comap (fun _ x => x j))

theorem World.sees_pi {R : ∀ j, Read L (A j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Sees (Read.pi R) x ↔ ∀ j, W.Sees (R j) (fun i w => x i w j) := by
  have hloc (j) : ∀ᶠ i in u, (Env.pi (fun j => A j i)).Local (A j i) (fun x => x j) :=
    .of_forall fun _ _ _ _ h => h j
  rw [Read.pi, sees_finset_sup]
  constructor
  · exact fun h j => ((sees_comap (hloc j)).mp (h.2 j (Finset.mem_univ j))).2
  · intro h
    have hx := assigns_pi (x := x) |>.mpr fun j => (h j).assigns
    exact ⟨hx, fun j _ => (sees_comap (hloc j)).mpr ⟨hx, h j⟩⟩

theorem Read.pi_cost (R : ∀ j, Read L (A j)) :
    (pi R).cost = ∑ j, (R j).cost :=
  cost_pi R

theorem Read.pi_tap_id (a : Plane) :
    pi (fun j => (tap a (fun _ => id) : Read L (A j))) = tap a (fun _ => id) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_pi, World.sees_tap, World.at_pi]
  constructor
  · exact fun h => ⟨hx, fun j => (World.sees_tap.mp (h j)).2⟩
  · exact fun h j => World.sees_tap.mpr ⟨World.assigns_pi.mp hx j, h.2 j⟩

theorem Read.cost_tap_id_pi (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.pi (fun j => A j i))).cost =
      ∑ j, (tap a (fun _ => id) : Read L (A j)).cost := by
  rw [← pi_tap_id, pi_cost]

end Pi

theorem Read.cost_tap_id_atom_up {I : Sector} {X : Type} [Finite X] [Nonempty X]
    {h : ℝ} (hh : 0 ≤ h) :
    (tap (up h) (fun _ => id) : Read L (fun _ => Env.atom I X)).cost =
      Asymptotic.const u (I.mass * h * Real.log (Nat.card X)) := by
  simp [cost_tap_atom, Asymptotic.mk_const, hh]

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Raise.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)} {t : ℝ}

theorem raise_bot (ht : 0 ≤ t) :
    (⊥ : Read L A).raise t = tap (up t) (fun _ => id) := by
  refine Read.ext fun W x ha => ?_
  rw [World.sees_raise ht, World.sees_bot, World.assigns_shift_iff ha,
    neg_neg, World.sees_tap, and_iff_right ha]
  rfl

theorem raise_mono {R S : Read L A} (ht : 0 ≤ t) (h : R ≤ S) :
    R.raise t ≤ S.raise t := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_raise ht, World.sees_raise ht]
  exact fun hx => hx.mono h

theorem raise_sup (R S : Read L A) (ht : 0 ≤ t) :
    (R ⊔ S).raise t = R.raise t ⊔ S.raise t := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_raise ht, World.sees_sup, World.sees_sup, World.sees_raise ht, World.sees_raise ht]

theorem raise_finset_sup {κ : Type*} (s : Finset κ) (R : κ → Read L A) (ht : 0 ≤ t) :
    (s.sup R).raise t = raise ⊥ t ⊔ s.sup (fun i => (R i).raise t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, raise_sup _ _ ht, ih, Finset.sup_insert, sup_left_comm]

theorem raise_tap {Y : ι → Type} (a : Plane) (f : ∀ i, X i → Y i) (ht : 0 ≤ t) :
    (tap a f : Read L A).raise t = raise ⊥ t ⊔ tap (a+up t) f := by
  refine Read.ext fun W x ha => ?_
  rw [World.sees_raise ht, World.sees_tap, World.shift_at, World.sees_sup, World.sees_raise ht,
    World.sees_bot, World.sees_tap, sub_neg_eq_add, and_iff_right ha]

end OAI.NumberTheory.Beal.ProbeCalculus.Read

end
end
end
