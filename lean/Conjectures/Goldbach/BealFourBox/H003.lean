import Mathlib
import Conjectures.Goldbach.BealFourBox.B007
import Conjectures.Goldbach.BealFourBox.H000
import Conjectures.Goldbach.BealFourBox.H001
import Conjectures.Goldbach.BealFourBox.H002

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.JetBounds.Separation
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]
variable {α β : Type*} {S : Finset α} {I : Sector}
namespace ProbeCalculus.BProbe
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
theorem additive_down {A B : α → BProbe L I X}
    (h : (S.sup B).cap = ∑ i ∈ S, (B i).cap) (hle : ∀ i ∈ S, A i ≤ B i) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  apply (cap_finset_sup_le ..).antisymm
  rw [← sub_le_sub_iff_left (S.sup B).cap]
  calc
    _ ≤ (S.sup B).defect (S.sup A) := cap_sub_le_defect ..
    _ ≤ _ := defect_finset_sup ..
    _ = _ := by
      rw [h, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => defect_of_ge (hle i hi)
theorem additive_fiberwise [Fintype β] [DecidableEq β]
    (A : α → BProbe L I X) (f : α → β) (B : β → BProbe L I X)
    (hle : ∀ i ∈ S, A i ≤ B (f i))
    (h : (Finset.univ.sup B).cap = ∑ j, (B j).cap)
    (hf : ∀ j, ((S.filter (fun i => f i = j)).sup A).cap =
      ∑ i ∈ S with f i = j, (A i).cap) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  let F j := S.filter (fun i => f i = j)
  have he : Finset.univ.sup (fun j => (F j).sup A) = S.sup A := by
    refine le_antisymm (Finset.sup_le fun _ _ =>
      Finset.sup_mono (Finset.filter_subset ..)) (Finset.sup_le fun i hi => ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ (f i))
      (Finset.le_sup (Finset.mem_filter.mpr ⟨hi, rfl⟩))
  rw [← he, additive_down h, ← Finset.sum_fiberwise S f]
  · exact Finset.sum_congr rfl fun j _ => hf j
  · refine fun j _ => Finset.sup_le fun i hi => ?_
    obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp hi
    exact hle i hm
end ProbeCalculus.BProbe
namespace Jets
variable {b : Budget p}
namespace Strip
instance : DistribLattice (Strip b) where
  le_sup_inf _ _ _ _ := le_sup_inf
end Strip
namespace Frame
variable [NumberField K] {P : Prism p K} (T : Frame L P b)
variable {m j : ℕ}
theorem le_F_sup (g : α → Strip b) (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.F I (g i)) :
    S.sup A ≤ T.F I (S.sup g) :=
  Finset.sup_le fun i hi => (hle i hi).trans (T.F_mono I (Finset.le_sup hi))
theorem additive_split (g : α → Strip b) (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.F I (g i))
    (hd : (S : Set α).Pairwise fun i k => Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hd
    have h₀ := fun k hk => hle k (Finset.mem_insert_of_mem hk)
    have disj : Disjoint (g i) (S.sup g) :=
      Finset.disjoint_sup_right.mpr fun _ hk =>
        (hd.2 _ hk (by rintro rfl; exact hi hk)).1
    rw [Finset.sum_insert hi, Finset.sup_insert,
      T.cap_split I disj (hle i (Finset.mem_insert_self ..)) (T.le_F_sup g A h₀), ih h₀ hd.1]
variable (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
include hu hm hj₀ hj
theorem additive_unram (I : Sector) (g : Strip b) :
    (T.joint I j Finset.univ (fun σ => (m,σ)) g).cap =
      ∑ σ, (T.jet I (m,σ) j g).cap := by
  let : LinearOrder (K →+* ℂ_[p]) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨D, hd⟩ := g.exists_on
  have hc : P.contacts Finset.univ (fun σ => (m,σ)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ hτ => ?_
    rw [Prism.w, P.contact_unram hu m (Finset.mem_filter.mp hτ).2.ne',
      Real.log_one, neg_zero, zero_div]
  rw [T.cap_joint I (fun _ _ => hm)
    (show Function.Injective (fun σ : K →+* ℂ_[p] => (m,σ)) from
      fun _ _ he => congrArg Prod.snd he).injOn hj₀ hj (D := D),
    hc, mul_zero, mul_zero, sub_zero, mul_left_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  · exact Finset.sum_congr rfl fun σ _ => (T.cap_jet I hm hj g).symm
  · rw [hc, mul_zero]
    exact ⟨hd, fun r hr => mul_nonneg (D.mem_pos hr).le (g.nonneg _)⟩
theorem joint_unram (I : Sector) (g : Strip b) :
    T.joint I j Finset.univ (fun σ => (m,σ)) g = T.block I m j g := by
  refine eq_of_cap_le ?_ ?_
  · exact Finset.sup_le fun σ _ => T.jet_le_block I (m,σ) j g
  rw [T.additive_unram hu hm hj₀ hj, T.cap_block I hm hj]
  simp_rw [T.cap_jet I (s := (m,_)) hm hj]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, mul_left_comm]
theorem additive_slots (σ : α → (K →+* ℂ_[p])) (g : α → Strip b)
    (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.jet I (m,σ i) j (g i))
    (hd : (S : Set α).Pairwise fun i k => σ i = σ k → Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  classical
  refine additive_fiberwise A σ (fun i => T.jet I (m,i) j (S.sup g))
    (fun i hi => (hle i hi).trans (T.jet_mono I _ _ (Finset.le_sup hi)))
    (T.additive_unram hu hm hj₀ hj I _) ?_
  refine fun _ => T.additive_split g A ?_ ?_
  · exact fun i hi => (hle i (Finset.mem_filter.mp hi).1).trans (T.jet_le _ _ _ _)
  · intro i hi k hk hik
    obtain ⟨him, hie⟩ := Finset.mem_filter.mp hi
    obtain ⟨hkm, hke⟩ := Finset.mem_filter.mp hk
    exact hd him hkm hik (hie.trans hke.symm)
end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Sweep
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
section
variable {p : Nat.Primes}
variable {κ : ℝ} {D B : Band} {t u H : ℝ}
variable {b : Budget p} {g : Strip b}
theorem Strip.Flat.cool (hf : g.Flat D t) {d : ℝ} (hd : 0 ≤ d) :
    (g.cool d).Flat D (max (t-d) 0) := by
  refine ⟨le_max_right .., fun r _ => ?_⟩
  rw [g.cool_apply hd]
  by_cases hr : r ∈ D
  · rw [hf.of_mem hr, D.up_of_mem _ _ hr, max_eq_right (le_max_right ..), max_comm]
  · rw [hf.onBand hr, D.up_of_notMem _ _ hr, max_eq_left (sub_nonpos.mpr hd)]
theorem Strip.cool_le (g : Strip b) {d : ℝ} (hd : 0 ≤ d) : g.cool d ≤ g := by
  intro r
  rw [g.cool_apply hd]
  exact max_le (g.nonneg r) (sub_le_self _ hd)
theorem Strip.cool_mono {f g : Strip b} (h : f ≤ g) {d : ℝ} (hd : 0 ≤ d) :
    f.cool d ≤ g.cool d := by
  intro r
  rw [f.cool_apply hd, g.cool_apply hd]
  exact max_le_max le_rfl (sub_le_sub_right (h r) _)
def need (κ : ℝ) (B : Band) (H : ℝ) := κ⁻¹ * B.hi * H
structure Chart (b : Budget p) (κ : ℝ) (B : Band) (H : ℝ) : Prop where
  pos : 0 < κ
  short : B.hi ≤ p.val * B.lo
  height : 0 ≤ H
  room : need κ B H ≤ b.energy
namespace Chart
variable (C : Chart b κ B H)
def rel (C : Chart b κ B H) (D : Band) : Band := D.scale _ (inv_pos.mpr C.pos)
theorem mem {r : ℝ} : r ∈ C.rel D ↔ κ*r ∈ D := by
  rw [rel, Band.mem_scale, div_inv_eq_mul, mul_comm]
theorem rel_mono : Monotone C.rel :=
  fun _ _ h _ hr => C.mem.mpr (h (C.mem.mp hr))
theorem simple (h : g.On (C.rel B)) : g.Simple :=
  h.simple (by
    rw [rel, Band.hi_scale, Band.lo_scale, mul_left_comm (p.val:ℝ)]
    exact mul_le_mul_of_nonneg_left C.short (inv_pos.mpr C.pos).le)
@[simp] theorem len : (C.rel D).len = D.len := Band.len_scale ..
def rect (C : Chart b κ B H) (D : Band) (t : ℝ) : Strip b :=
  Strip.rect b (C.rel D) t
theorem flat (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).Flat (C.rel D) t :=
  Strip.rect_flat ht ((mul_le_mul (Band.le_iff.mp (C.rel_mono hd)).2 ht' ht
    (C.rel B).hi_pos.le).trans C.room)
theorem full : (C.rect B H).Simple :=
  C.simple (C.flat le_rfl C.height le_rfl).onBand
theorem mono {D' : Band} (h : D ≤ D') (ht : 0 ≤ t) (hle : t ≤ u) :
    C.rect D t ≤ C.rect D' u :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  (Strip.le_rect (ht.trans hle)).mpr ⟨ho.mono (C.rel_mono h), hc.mono hle⟩
theorem wants (ht : 0 ≤ t) : (C.rect D t).Wants κ D t :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  ⟨hc, fun _ _ hn => ho (mt C.mem.mp hn)⟩
theorem area (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).area = D.len * t := by rw [(C.flat hd ht ht').area, C.len]
theorem area_cool (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H)
    {d : ℝ} (hd' : 0 ≤ d) :
    ((C.rect D t).cool d).area = D.len * max (t-d) 0 := by
  rw [((C.flat hd ht ht').cool hd').area, C.len]
end Chart
end
open OAI.NumberTheory.Transcendence.Arith
namespace Sweep
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable (T : Frame L.series P b) {x y : W.Val (fun _ => 𝓞 K)}
variable {B : Band} {H : ℝ} (C : Chart b κ B H) (c : Cut)
variable {i : OAI.NumberTheory.Beal.Slot K} {t d : ℝ}
def jet (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : BProbe L.series c.J T.X :=
  T.jet c.J (0,emb v i.σ) 2 (C.rect i.band t)
def probe (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) := (jet T C c i t).pull T.lit
theorem cap (hi : i.band ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).cap = 2 * (i.band.len * t) := by
  rw [probe, T.cap_lit C.full, jet, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
    C.area hi ht ht']
  exact (T.jet_le _ _ _ _).trans (T.F_mono _ (C.mono hi ht ht'))
theorem defect (hi : i.band ≤ B) (hd : 0 ≤ d) (ht : d ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).defect (probe T C c i d) = 2 * (i.band.len * (t-d)) := by
  rw [defect_of_ge, cap T C c hi (hd.trans ht) ht', cap T C c hi hd (ht.trans ht'),
    mul_sub, mul_sub]
  exact pull_mono _ (T.jet_mono _ _ _ (C.mono le_rfl hd ht))
variable {s : Finset (OAI.NumberTheory.Beal.Slot K)}
def cooled (s : Finset (OAI.NumberTheory.Beal.Slot K)) (d : ℝ) : BProbe L.series c.J T.X :=
  s.sup fun i => (jet T C c i H).cool d
theorem cooled_le (inB : ∀ i ∈ s, i.band ≤ B) (d : ℝ) :
    cooled T C c s d ≤ T.block c.J 0 2 (C.rect B H) :=
  Finset.sup_le fun i hi => (cool_le _ _).trans <|
    (T.jet_le_block _ _ _ _).trans (T.block_mono _ _ _ (C.mono (inB i hi) C.height le_rfl))
section
variable (hu : v.abv (discr K) = 1)
variable (inB : ∀ i ∈ s, i.band ≤ B)
variable (apart : (s : Set (OAI.NumberTheory.Beal.Slot K)).Pairwise fun i j => i.σ = j.σ →
  Disjoint (i.band : Set ℝ) (j.band : Set ℝ))
variable (hd : 0 ≤ d) (hd' : d ≤ H)
include hu inB apart hd hd'
theorem cap_cooled :
    (cooled T C c s d).cap = 2 * ((∑ i ∈ s, i.band.len) * (H-d)) := by
  rw [cooled, T.additive_slots ((discr_norm v).trans hu) (Nat.zero_le _)
    (by decide : 1 ≤ 2) le_rfl (fun i => emb v i.σ) (fun i => C.rect i.band H)]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [jet, T.jet_cool _ _ _ _ hd, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
      C.area_cool (inB i hi) C.height le_rfl hd, max_eq_left (sub_nonneg.mpr hd')]
  · exact fun _ _ => cool_le _ _
  · intro i hi j hj h eq
    exact (C.flat (inB i hi) C.height le_rfl).onBand.disjoint
      (C.flat (inB j hj) C.height le_rfl).onBand
      (Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp (apart hi hj h (emb_inj v eq))
          (C.mem.mp h₁) (C.mem.mp h₂))
theorem joint (y : ScaledModel.sweepTile v → 𝓞 K) (hy : ∀ z, modO _ (y z) = z) :
    let tap : Read L.series (fun _ => Env.atom c.J (ScaledModel.sweepTile v)) :=
      Read.tap (up d) (fun _ => id)
    (tap ⊔ s.sup (fun i => (probe T C c i H).read (fun _ z => modO _ (y z)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-d)) := by
  have he : ((s.sup (fun i => probe T C c i H)).cool d) =
      (cooled T C c s d).pull T.lit := by
    simp only [probe, cooled, cool_finset_sup, cool_pull, pull_finset_sup]
  dsimp only
  rw [← read_finset_sup, ← raise_cool _ _ hd, Read.cost_raise _ hd, he,
    T.cost_tile (Nat.zero_le _) le_rfl y hy C.full (cooled_le T C c inB d),
    cap_cooled T C c hu inB apart hd hd', add_comm, scale_apply]
  simp only [mul_assoc]
end
theorem stable (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : (probe T C c i t).Stable :=
  (T.stable_jet _ _ _ _).pull T.literal
def pack [Profiles] (C : Chart b κ B H) (c : Cut) (h : Ready T)
    (hu : v.abv (discr K) = 1) : L.SweepPack c B H where
  N := v.resPrime.val ^ b.n
  jet i t := (probe T C c i t).raw
  floor _ _ _ _ _ := floor _
  ceil _ _ _ ht _ := (T.ceil_jet _ _ _ (C.wants ht).1).pull ht _
  stable i _ a _ _ _ := stable T C c i _ (fun _ => a)
  supply _ _ _ hx _ ht _ :=
    Frame.supply_lit (c := c) hx.typed hx.floor
      (h.feeds (Nat.zero_le _) hx (by rw [freq_zero]; exact C.wants ht))
  defect i _ _ hi hd ht ht' := by
    rw [defect_raw, defect T C c hi hd ht ht']
    simp only [mul_assoc]
  joint y hy inB apart hd hd' := joint T C c hu inB apart hd hd' y hy
end Sweep
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
theorem sweep [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (c : Cut) (B : Band) (simple : B.hi ≤ v.resPrime.val * B.lo)
    (H : ℝ) (pos : 0 < H) :
    Nonempty (L.SweepPack c B H) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ B H) 0 0
  exact ⟨Sweep.pack T ⟨hk, simple, pos.le, room⟩ c h hu⟩
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Lowering
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]
variable {I : Sector} {t : ℝ}
namespace ProbeCalculus.BProbe
variable {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
theorem exists_descend (ht : 0 ≤ t) {P : BProbe L I X} (hp : P.Ceil t)
    (f : ∀ i, X i →+ Y i) (hf : ∀ᶠ i in u, Function.Surjective (f i))
    (d : ∀ i, X i →+ X i) (kill : P.pull d = ⊥)
    (hk : ∀ i x, f i x = 0 → ∃ z, d i z = x) :
    ∃ Q : BProbe L I Y, Q.pull f = P ∧ Q.Ceil t := by
  obtain ⟨F, hF, hc, he⟩ := Probe.exists_descend f P.floor hp
    (by intro r _; simpa) (by
      intro W x hx hz
      let g := fun i => Function.invFun (d i)
      have hy : W.Has (P.pull d).raw (fun i w => g i (x i w)) := by
        rw [kill]
        exact tap_map hx g
      exact (has_pull.mp hy).2.congr (Eventually.of_forall fun i => funext fun w =>
        Function.invFun_eq (hk i _ (hz i w))))
  have eq := Probe.cap_pull_of_surjective f F hF hf
  rw [Probe.cap_zero, Probe.cap_zero, he] at eq
  obtain ⟨r, hr⟩ := P.bd
  exact ⟨⟨F, hF, r, eq.symm.trans_le hr⟩, raw_injective he, hc⟩
end ProbeCalculus.BProbe
namespace Jets
def mulBy (a : 𝓞 K) {n : ℕ} (_ : ι) : ModO K n →+ ModO K n :=
  .mulLeft (modO n a)
theorem down_ker {m n : ℕ} (h : m ∣ n) (i : ι) (x : ModO K n) (hx : down h i x = 0) :
    ∃ z, mulBy (m : 𝓞 K) i z = x := by
  obtain ⟨x, rfl⟩ := modO_surjective x
  rw [down_modO, modO_eq_zero] at hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨modO n y, (map_mul (modO n) _ y).symm⟩
variable [NumberField K]
namespace Frame
variable {b : Budget p} {P : Prism p K} {T : Frame L P b} {A : BProbe L I T.X}
theorem lit_mulBy (A : BProbe L I T.X) (a : 𝓞 K) :
    (A.pull T.lit).pull (mulBy a) = (T.C.star (P.of a) A).pull T.lit :=
  (T.lit_star a A).symm
theorem lower {m : ℕ} [NeZero m] (hd : m ∣ p.val ^ b.n)
    (ha : A.Ceil t) (ht : 0 ≤ t)
    (kill : T.C.star m A = ⊥) :
    ∃ Q : BProbe L I (fun _ => ModO K m), Q.pull (down hd) = A.pull T.lit ∧ Q.Ceil t :=
  exists_descend ht (ha.pull ht _) _ (surj_down hd) (mulBy _)
    (by rw [lit_mulBy, map_natCast, kill, pull_bot])
    (down_ker hd)
end Frame
theorem down_mulBy {m n : ℕ} [NeZero m] [NeZero n] (hd : m ∣ n)
    (Q : BProbe L I (fun _ => ModO K m)) (a : 𝓞 K) :
    (Q.pull (down hd)).pull (mulBy a) = (Q.pull (mulBy a)).pull (down hd) := by
  rw [pull_pull, pull_pull]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  change reduce hd (modO n a * x) = modO m a * reduce hd x
  rw [map_mul, reduce_modO]
end Jets
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Taper
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith Profile
private theorem Coeff.star_merge {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
    {I : Sector} (C : Coeff u R X) {m x y z : BProbe L I X} {a : R}
    (hm : m = x ⊔ y) (hx : C.star a x = ⊥) (hy : C.star a y = z) :
    C.star a m ≤ z := by apply le_of_eq; rw [hm, C.star_sup, hx, hy, bot_sup_eq]
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}
structure Taper (T : Frame L.series P b) (a : Angle) (D : Band) (H : ℝ) (N : ℕ) : Prop where
  ready : Ready T
  C : Chart b κ D H
  low : H * D.hi ≤ κ * Real.log v.resPrime.val
  dvd : v.resPrime.val ^ 2 ∣ N
  good : v.abv (discr K) = 1
namespace Taper
variable {a : Angle} {D : Band} {H : ℝ} {N : ℕ}
variable (S : Taper T a D H N)
variable (τ : Gal(K/ℚ)) {t u : ℝ}
abbrev Fits (H t u : ℝ) := 0 ≤ u ∧ u ≤ t ∧ t ≤ H
def layer (j : ℕ) (t : ℝ) :=
  T.jet a.mid (0,emb v τ) j (S.C.rect D t)
def mixed (t u : ℝ) : BProbe L.series a.mid T.X :=
  S.layer τ 1 t ⊔ S.layer τ 2 u
theorem stable (t u : ℝ) : (S.mixed τ t u).Stable :=
  (T.stable_jet _ _ _ _).sup (T.stable_jet _ _ _ _)
theorem mixed_le (fit : Fits H t u) : S.mixed τ t u ≤ S.layer τ 2 H :=
  sup_le
    ((T.one_le_two _ _ _).trans (T.jet_mono _ _ _
      (S.C.mono le_rfl (fit.1.trans fit.2.1) fit.2.2)))
    (T.jet_mono _ _ _ (S.C.mono le_rfl fit.1 (fit.2.1.trans fit.2.2)))
theorem ceiling (fit : Fits H t u) : (S.mixed τ t u).Ceil t :=
  (T.ceil_jet _ _ _ (S.C.wants (fit.1.trans fit.2.1)).1).sup
    (T.ceil_jet _ _ _ ((S.C.wants fit.1).1.mono fit.2.1))
theorem full_low : (S.C.rect D H).Low (threshold v.resPrime 0) := by
  have hf := S.C.flat le_rfl S.C.height le_rfl
  refine (hf.onBand.low hf.ceil).mono ?_
  rw [Chart.rel, Band.hi_scale, threshold_zero, mul_assoc, inv_mul_le_iff₀ S.C.pos, mul_comm]
  exact S.low
theorem wrap (fit : Fits H t u) :
    T.C.star v.resPrime.val (S.mixed τ t u) ≤ S.layer τ 1 u := by
  rw [T.star_p _ S.full_low ((S.mixed_le τ fit).trans (T.jet_le _ _ _ _))]
  refine (T.C.star_anti (S.stable τ _ _) (P.eta_dvd_xi (0,emb v τ))).trans ?_
  exact T.C.star_merge rfl (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (T.cancel ..)
theorem killed (fit : Fits H t u) :
    T.C.star ((v.resPrime.val : P.R)^2) (S.mixed τ t u) = ⊥ := by
  rw [sq, Coeff.star_mul]
  refine T.C.kill_down (S.wrap τ fit) ?_
  have h : S.layer τ 1 u ≤ S.layer τ 2 H :=
    (T.one_le_two _ _ _).trans (le_sup_right.trans (S.mixed_le τ fit))
  rw [T.star_p _ S.full_low (h.trans (T.jet_le _ _ _ _))]
  exact T.C.kill_dvd (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (P.eta_dvd_xi (0,emb v τ))
theorem unit (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) (t u : ℝ) :
    T.C.star (P.of c) (S.mixed τ t u) = S.mixed τ t u := by
  have he : ‖P.ev (0,emb v τ) (P.of c)‖ = 1 := by
    rw [P.ev_of]
    exact (emb_norm v τ _).trans hc
  rw [mixed, layer, layer, Coeff.star_sup, T.jet_unit _ _ _ he, T.jet_unit _ _ _ he]
  all_goals first | exact Nat.zero_le _ | decide
theorem two_dvd (v : FinPlace K) (b : Budget v.resPrime) :
    v.resPrime.val ^ 2 ∣ v.resPrime.val ^ b.n :=
  pow_dvd_pow _ (le_trans (by decide) b.big)
def lowProbe (t u : ℝ) : BProbe L.series a.mid (fun _ => ModO K (v.resPrime.val^2)) :=
  Classical.epsilon fun Q =>
    Q.pull (down (two_dvd v b)) = (S.mixed τ t u).pull T.lit ∧ Q.Ceil t
theorem low_spec (fit : Fits H t u) :
    (S.lowProbe τ t u).pull (down (two_dvd v b)) = (S.mixed τ t u).pull T.lit ∧
      (S.lowProbe τ t u).Ceil t :=
  Classical.epsilon_spec <| Frame.lower (two_dvd v b) (S.ceiling τ fit) (fit.1.trans fit.2.1)
    (by rw [Nat.cast_pow]; exact S.killed τ fit)
variable [NeZero N]
def probe (t u : ℝ) := (S.lowProbe τ t u).pull (down S.dvd)
theorem ceil_probe (fit : Fits H t u) : (S.probe τ t u).Ceil t :=
  (S.low_spec τ fit).2.pull (fit.1.trans fit.2.1) _
theorem stable_probe (fit : Fits H t u) (c : 𝓞 K) :
    (S.probe τ t u).pull (mulBy c) ≤ S.probe τ t u := by
  rw [probe, down_mulBy]
  apply pull_mono
  rw [← pull_le_iff _ (surj_down (two_dvd v b)), ← down_mulBy, (S.low_spec τ fit).1,
    Frame.lit_mulBy]
  exact pull_mono _ (T.C.star_le (S.stable τ _ _) _)
theorem unit_probe (fit : Fits H t u) (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) :
    (S.probe τ t u).pull (mulBy c) = S.probe τ t u := by
  rw [probe, down_mulBy, pull_inj _ (surj_down S.dvd),
    ← pull_inj _ (surj_down (two_dvd v b)), ← down_mulBy,
    (S.low_spec τ fit).1, Frame.lit_mulBy, S.unit τ c hc]
theorem supply_probe (fit : Fits H t u) (ht : W.Typed a.all x) (hf : W.At 0 x)
    (hx : W.Supplies a.cut (S.mixed τ t u) (T.push W x)) :
    W.Supplies a.cut (S.probe τ t u) (fun i w => modO N (x i w)) := by
  have hi : W.Supplies a.cut ((S.lowProbe τ t u).pull (down (two_dvd v b)))
      (fun i w => modO _ (x i w)) := by
    rw [(S.low_spec τ fit).1]
    exact Frame.supply_lit ht hf hx
  have lo := hi.image
  refine World.supplies_pull.mpr ?_
  rw [World.supplies_bot]
  simp only [down_modO] at lo ⊢
  exact ⟨World.has_tap.mpr ⟨ht.map _, hf.map _⟩, lo⟩
theorem supply [Profiles] {l r : ℝ} (c : 𝓞 K)
    (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
    (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 r) (τ⁻¹ • y))
    (fit : Fits H t u) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (gate : (t ≤ (1-a.η)/2 * (l+r) ∧ u ≤ (1-a.η)/2 * min l r) ∨
      ((v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1-a.η)/2 * (l+r))) :
    W.Supplies a.cut (S.probe τ t u) (fun i w => modO N ((c • (x*y)) i w)) := by
  refine S.supply_probe τ fit ?_ ?_ ?_
  · exact (((Ready.typed hx).mono a.left_le).mul
      ((Ready.typed hy).mono a.right_le)).map (fun _ z => c*z)
  · exact ((Ready.floor hx).mul (Ready.floor hy)).map (fun _ z => c*z)
  have hw (s : ℝ) (hs : 0 ≤ s) :
      (S.C.rect D s).Wants (freq v κ 0) D s := by rw [freq_zero]; exact S.C.wants hs
  rcases gate with gate | gate
  · refine Frame.supply_smul (S.stable τ t u) ?_ c
    exact World.supplies_sup.mpr
      ⟨S.ready.mul_one (Nat.zero_le _) hx hy hl hr (hw t (fit.1.trans fit.2.1)) gate.1,
       S.ready.mul_two (Nat.zero_le _) hx hy hl hr (hw u fit.1) gate.2⟩
  · refine Frame.supply_star ((S.ready.mul_one (Nat.zero_le _) hx hy hl hr
      (hw u fit.1) gate.2).mono ?_)
    exact (T.C.star_anti (S.stable τ t u) (by
      simpa using map_dvd P.of gate.1)).trans (S.wrap τ fit)
variable {s : Finset Gal(K/ℚ)} {d : ℝ}
omit [NeZero N] in
theorem cap_cool (fit : Fits H t u) (hd : 0 ≤ d) :
    ((S.mixed τ t u).cool d).cap = D.len * (max (t-d) 0 + max (u-d) 0) := by
  rw [mixed, cool_sup, layer, layer, T.jet_cool _ _ _ _ hd, T.jet_cool _ _ _ _ hd,
    T.cap_mixed _ (s := (0,_)) (Nat.zero_le _),
    S.C.area_cool le_rfl (fit.1.trans fit.2.1) fit.2.2 hd,
    S.C.area_cool le_rfl fit.1 (fit.2.1.trans fit.2.2) hd, mul_add]
  exact Strip.cool_mono (S.C.mono le_rfl fit.1 fit.2.1) hd
theorem cap_joint (t u : Gal(K/ℚ) → ℝ) (fit : ∀ τ ∈ s, Fits H (t τ) (u τ))
    (hd : 0 ≤ d) :
    ((s.sup (fun τ => S.probe τ (t τ) (u τ))).cool d).cap =
      D.len * ∑ τ ∈ s, (max (t τ - d) 0 + max (u τ - d) 0) := by
  have he : (s.sup fun τ => S.lowProbe τ (t τ) (u τ)).pull (down (two_dvd v b)) =
      (s.sup fun τ => S.mixed τ (t τ) (u τ)).pull T.lit := by
    rw [pull_finset_sup, pull_finset_sup]
    exact Finset.sup_congr rfl fun τ h => (S.low_spec τ (fit τ h)).1
  unfold probe
  rw [← pull_finset_sup, cool_pull, cap_pull _ _ (surj_down S.dvd),
    ← cap_pull _ _ (surj_down (two_dvd v b)),
    ← cool_pull, he, cool_pull, cool_finset_sup, T.cap_lit S.C.full,
    T.additive_slots ((discr_norm v).trans S.good) (Nat.zero_le _) (by decide : 1 ≤ 2)
      le_rfl (emb v) (fun _ => S.C.rect D H),
    Finset.mul_sum]
  · exact Finset.sum_congr rfl fun τ h => S.cap_cool τ (fit τ h) hd
  · exact fun τ h => (cool_le _ _).trans (S.mixed_le τ (fit τ h))
  · exact fun _ _ _ _ h eq => False.elim (h (emb_inj v eq))
  · exact Finset.sup_le fun τ h => (cool_le _ _).trans
      ((S.mixed_le τ (fit τ h)).trans (T.jet_le _ _ _ _))
def pack [Profiles] (S : Taper T a D H N) : L.TaperPack a D H N where
  jet τ t u := (S.probe τ t u).raw
  floor _ _ _ _ _ _ := floor _
  ceil τ _ _ hu h ht := S.ceil_probe τ ⟨hu, h, ht⟩
  stable τ _ _ c hu h ht := by
    obtain ⟨c, rfl⟩ := modO_surjective c
    exact S.stable_probe τ ⟨hu, h, ht⟩ c
  unit τ _ _ c hc hu h ht := congrArg raw (S.unit_probe τ ⟨hu, h, ht⟩ c hc)
  supply τ _ _ _ _ c _ _ hx hy hu h ht hl hr gate :=
    S.supply τ c hx hy ⟨hu, h, ht⟩ hl hr gate
  joint hne t u _ fit hd := by
    rw [← raw_finset_sup hne, defect_up _ hd, S.cap_joint t u fit hd, scale_apply,
      Angle.mass_mid, mul_assoc]
end Taper
theorem taper [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (a : Angle) (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
    (H : ℝ) (pos : 0 < H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
    (N : ℕ) [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack a D H N) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ D H) 0 0
  exact ⟨Taper.pack (T := T) ⟨h, ⟨hk, simple, pos.le, room⟩, low, dvd, hu⟩⟩
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Folding
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Filter MeasureTheory Spectral Profile
variable {p : Nat.Primes} {I D : Band} {m : ℕ} {r : ℝ}
def factor (p : Nat.Primes) (m : ℕ) : ℝ := p.val ^ m
theorem factor_pos (p : Nat.Primes) (m : ℕ) : 0 < factor p m := by
  exact pow_pos (zero_lt_one.trans (prime_gt p)) _
def tile (p : Nat.Primes) (D : Band) (m : ℕ) : Band := D.scale (factor p m) (factor_pos p m)
def base (p : Nat.Primes) (I : Band) : Band := Strip.period p I.lo I.pos
structure Fold (p : Nat.Primes) (I : Band) where
  parts : Finset Band
  sub : ∀ D ∈ parts, D ≤ base p I
  cover : ∀ r ∈ base p I, ∃ D ∈ parts, r ∈ D
  disjoint : (parts : Set Band).PairwiseDisjoint (fun D => (D : Set ℝ))
  shifts : Band → Finset ℕ
  iff_mem : ∀ D ∈ parts, ∀ r ∈ D, ∀ m, factor p m * r ∈ I ↔ m ∈ shifts D
namespace Fold
private theorem small (h : I.hi ≤ p.val * I.lo) : Nonempty (Fold p I) := by
  have le : I ≤ base p I := Band.le_iff.mpr ⟨le_rfl, h⟩
  have iff {r} (hr : r ∈ base p I) (m) : factor p m * r ∈ I ↔ m = 0 ∧ r ∈ I := by
    cases m with
    | zero => simp [factor]
    | succ m =>
      simp
      have low : (p.val : ℝ) ≤ factor p (m+1) :=
        le_self_pow₀ (prime_gt _).le (by simp)
      exact fun he => he.2.not_ge (h.trans (mul_le_mul low hr.1 I.pos.le (factor_pos ..).le))
  rcases h.eq_or_lt with h' | h'
  · have ge : base p I ≤ I := Band.le_iff.mpr ⟨le_rfl, h'.ge⟩
    exact ⟨⟨{I}, by simpa, fun _ hr => ⟨I, by simp, ge hr⟩, by simp, fun _ => {0}, by
      simp only [Finset.mem_singleton, forall_eq]
      intro r hr m
      rw [iff (le hr), and_iff_left hr]⟩⟩
  classical
  let J : Band := ⟨I.hi, _, I.hi_pos, h'⟩
  have sub : J ≤ base p I := Band.le_iff.mpr ⟨I.lt.le, le_rfl⟩
  have dis : Disjoint (I : Set ℝ) (J : Set ℝ) :=
    Set.disjoint_left.mpr fun _ hi hj => hi.2.not_ge hj.1
  have ne : J ≠ I := fun he => I.lt.ne' (congrArg Band.lo he)
  refine ⟨⟨{I, J}, by simp [le, sub], ?_, ?_, (fun D => if D = I then {0} else ∅), ?_⟩⟩
  · intro r hr
    rcases lt_or_ge r I.hi with hl | hl
    · exact ⟨I, by simp, hr.1, hl⟩
    · exact ⟨J, by simp, hl, hr.2⟩
  · simp [Set.pairwiseDisjoint_insert, dis]
  · simp
    exact ⟨fun r hr m => by rw [iff (le hr), and_iff_left hr],
      fun r hr m => by
        simp [iff (sub hr), show r ∉ I from Set.disjoint_right.mp dis hr, ne]⟩
theorem exists_fold (p : Nat.Primes) (I : Band) : Nonempty (Fold p I) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (I.hi / I.lo) (prime_gt p)
  rw [div_lt_iff₀ I.pos] at hn
  induction n generalizing I with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (lt_asymm I.lt hn).elim
  | succ n ih =>
    rcases le_or_gt I.hi (p.val * I.lo) with h | h
    · exact small h
    have hp := zero_lt_one.trans (prime_gt p)
    let J : Band := ⟨I.lo, I.hi / p.val, I.pos, (lt_div_iff₀' hp).mpr h⟩
    obtain ⟨F⟩ := ih J ((div_lt_iff₀' hp).mpr (by rwa [pow_succ', mul_assoc] at hn))
    refine ⟨⟨_, F.sub, F.cover, F.disjoint, fun D => insert 0 ((F.shifts D).image Nat.succ), ?_⟩⟩
    intro D hd r hr m
    have he : r ∈ I := (F.sub D hd hr).imp_right (fun he => he.trans h)
    have low m : I.lo ≤ factor p m * r :=
      he.1.trans (le_mul_of_one_le_left (D.mem_pos hr).le (one_le_pow₀ (prime_gt p).le))
    cases m with
    | zero => simp [factor, he]
    | succ m =>
      simp
      rw [← F.iff_mem D hd r hr, Band.mem_iff, and_iff_right (low _), Band.mem_iff,
        and_iff_right (show J.lo ≤ _ from low _)]
      unfold factor
      rw [pow_succ', mul_assoc, ← lt_div_iff₀' hp]
variable (F : Fold p I)
theorem tile_le (hd : D ∈ F.parts) (hm : m ∈ F.shifts D) :
    tile p D m ≤ I := by
  intro r hr
  change r ∈ tile p D m at hr
  rw [tile, Band.mem_scale] at hr
  have := (F.iff_mem D hd _ hr m).mpr hm
  rwa [mul_div_cancel₀ _ (factor_pos ..).ne'] at this
theorem tile_cover (hr : r ∈ I) :
    ∃ D ∈ F.parts, ∃ m ∈ F.shifts D, r ∈ tile p D m := by
  obtain ⟨m, h, h'⟩ := exists_nat_pow_near ((one_le_div I.pos).mpr hr.1) (prime_gt p)
  have hp := factor_pos p m
  have he : r / factor p m ∈ base p I := by
    rw [le_div_iff₀ I.pos] at h
    rw [div_lt_iff₀ I.pos, pow_succ, mul_assoc] at h'
    exact ⟨(le_div_iff₀' hp).mpr h, (div_lt_iff₀' hp).mpr h'⟩
  obtain ⟨D, hd, hx⟩ := F.cover _ he
  refine ⟨D, hd, m, (F.iff_mem D hd _ hx m).mp ?_, (Band.mem_scale ..).mpr hx⟩
  rwa [mul_div_cancel₀ _ hp.ne']
theorem tile_unique {E : Band} {n : ℕ} (hd : D ∈ F.parts) (he : E ∈ F.parts)
    (h : r ∈ tile p D m) (k : r ∈ tile p E n) : D = E ∧ m = n := by
  rw [tile, Band.mem_scale] at h k
  have aux {m n} (x : r / factor p m ∈ base p I) (y : r / factor p n ∈ base p I) :
      n ≤ m := by
    by_contra! hl
    apply (div_lt_iff₀' (factor_pos ..)).mp x.2 |>.not_ge
    refine le_trans ?_ ((le_div_iff₀' (factor_pos ..)).mp y.1)
    change p.val ^ m * ((p.val : ℝ) * I.lo) ≤ p.val ^ n * I.lo
    rw [← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hl) I.pos.le
  have x := F.sub D hd h
  have y := F.sub E he k
  obtain rfl := (aux y x).antisymm (aux x y)
  exact ⟨by_contra fun hn => Set.disjoint_left.mp (F.disjoint hd he hn) h k, rfl⟩
theorem sum_integral {f : ℝ → ℝ} (h : ∀ D : Band, IntegrableOn f D logHaar) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, ∫ r in tile p D m, f r ∂logHaar =
      ∫ r in I, f r ∂logHaar := by
  have e : (I : Set ℝ) = ⋃ i ∈ F.parts.sigma F.shifts, (tile p i.1 i.2 : Set ℝ) := by
    ext r
    rw [Set.mem_iUnion₂]
    constructor
    · intro hr
      obtain ⟨D, hd, m, hm, hx⟩ := F.tile_cover hr
      exact ⟨⟨D, m⟩, Finset.mem_sigma.mpr ⟨hd, hm⟩, hx⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hi
      exact F.tile_le hd hm hx
  rw [Finset.sum_sigma', e, integral_biUnion_finset _ (fun _ _ => Band.measurableSet _) ?_
      (fun _ _ => h _)]
  rintro ⟨D, m⟩ hi ⟨E, n⟩ hj hn
  refine Set.disjoint_left.mpr fun r x y => hn ?_
  have he : D = E ∧ m = n :=
    F.tile_unique (Finset.mem_sigma.mp hi).1 (Finset.mem_sigma.mp hj).1 x y
  rw [he.1, he.2]
theorem sum_len :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, (tile p D m).len = I.len := by
  simpa only [setIntegral_const, Band.logHaar_real, smul_eq_mul, mul_one] using
    F.sum_integral (f := fun _ => 1) (fun D => integrableOn_const D.logHaar_lt_top.ne)
theorem sum_len' :
    ∑ D ∈ F.parts, (F.shifts D).card * D.len = I.len := by
  simpa [tile] using F.sum_len
theorem sum_width :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, (tile p D m).width = I.width := by
  simpa only [Band.integral_inv] using F.sum_integral Band.integrable_inv
end Fold
def density (f : Flag) (u : ℝ) : ℝ :=
  min f.w (min (2 * f.c / u - f.w) (f.d / u))
theorem density_integrable (f : Flag) (D : Band) : IntegrableOn (density f) D logHaar := by
  have c (x : ℝ) : IntegrableOn (fun _ => x) D logHaar :=
    integrableOn_const D.logHaar_lt_top.ne
  unfold density
  simp only [div_eq_mul_inv]
  exact (c _).inf (((D.integrable_inv.const_mul _).sub (c _)).inf (D.integrable_inv.const_mul _))
theorem Fold.sum_psi (F : Fold p I) (f : Flag) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, f.psi (tile p D m) = f.psi I :=
  F.sum_integral (density_integrable f)
theorem psi_scale (f : Flag) (D : Band) {q : ℝ} (hq : 0 < q) :
    f.psi (D.scale q hq) = ∫ r in D, density f (q*r) ∂logHaar := by
  change (∫ r in D.scale q hq, density f r ∂logHaar) = _
  conv_lhs => rw [← (logHaar_mul hq).map_eq, (mul_me hq).setIntegral_map]
  rw [show (fun r => q * r) ⁻¹' (D.scale q hq : Set ℝ) = D
    from Set.ext fun _ => D.mul_mem_scale ..]
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Optimization
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Filter MeasureTheory Spectral Profile
variable {p : Nat.Primes} {D : Band}
structure Design (b : Budget p) (D : Band) (m : ℕ) (f : Flag) (A U Z H B : ℝ) where
  g : Strip b
  h₁ : Strip b
  h₂ : Strip b
  extra : Strip b
  free : Strip b
  high : g.High D H
  target : Strip.rect b D U ≤ g.tilt (2*Z / factor p m)
  order : h₂ ≤ h₁
  shorter : h₁ ≤ g.tilt B
  free_le : free ≤ extra
  cold : free.Ceil (A - f.w/2)
  alpha : (h₁.tilt (Z / factor p m)).Ceil (A + f.w/2)
  beta₁ : h₁.tilt ((Z+f.c) / factor p m) ≤ extra
  beta₂ : (h₂.tilt ((Z+f.c) / factor p m)).Ceil (A - f.w/2)
  deriv : h₂.tilt ((Z+f.d) / factor p m) ≤ extra
  net : 2*g.area - (h₁.area+h₂.area) + (extra.area-free.area) =
    2*(U-A)*D.len + 2*Z / factor p m * D.width - f.psi (tile p D m)
namespace Strip
open scoped Classical
variable {b : Budget p} {g h : Strip b} {t : ℝ}
theorem On.le (hg : g.On D) (hle : ∀ r ∈ D, g r ≤ h r) : g ≤ h :=
  fun r => if hr : r ∈ D then hle r hr else (hg hr).trans_le (h.nonneg _)
theorem On.ceil' (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ t) : g.Ceil t :=
  fun r _ => if hr : r ∈ D then hle r hr else (hg hr).trans_le ht
theorem On.tilt_le (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ h r + t/r) :
    g.tilt t ≤ h :=
  (hg.of_le (g.tilt_le t)).le fun r hr => by
    rw [tilt_apply g ht (D.mem_pos hr)]
    exact max_le (h.nonneg _) (sub_le_iff_le_add.mpr (hle r hr))
theorem On.le_tilt (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ h r - t/r) :
    g ≤ h.tilt t :=
  hg.le fun r hr => by
    rw [tilt_apply h ht (D.mem_pos hr)]
    exact le_max_of_le_right (hle r hr)
theorem On.ceil_tilt (hg : g.On D) (ht : 0 ≤ t) {v} (hv : 0 ≤ v)
    (hle : ∀ r ∈ D, g r ≤ v + t/r) : (g.tilt t).Ceil v := by
  apply (hg.of_le (g.tilt_le t)).ceil' hv
  intro r hr
  rw [tilt_apply g ht (D.mem_pos hr)]
  exact max_le hv (sub_le_iff_le_add.mpr (hle r hr))
theorem exists_band (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ r ∈ D, 0 ≤ φ r)
    (he : ∀ r ∈ D, r * φ r ≤ b.energy) :
    ∃ g : Strip b, g.On D ∧ ∀ r ∈ D, g r = φ r := by
  let x := (D : Set ℝ).indicator φ
  have inD {r} (hr : r ∈ D) : x r = φ r := Set.indicator_of_mem hr _
  have outD {r} (hr : r ∉ D) : x r = 0 := Set.indicator_of_notMem hr _
  refine ⟨⟨x, ?_, ?_, fun hr => outD (fun hd => (D.mem_pos hd).not_ge hr)⟩,
    (fun _ => outD), fun _ => inD⟩
  · refine D.isBand.window (hm.indicator D.measurableSet) (fun _ _ => outD)
      (fun r hr => (hn r hr).trans_eq (inD hr).symm) (b.energy / D.lo) ?_
    intro r hr
    rw [inD hr, le_div_iff₀' D.pos]
    exact (mul_le_mul_of_nonneg_right hr.1 (hn r hr)).trans (he r hr)
  · intro r _
    by_cases hr : r ∈ D
    · rw [inD hr]; exact he _ hr
    · rw [outD hr, mul_zero]; exact b.pos.le
end Strip
def ample (p : Nat.Primes) : Filter (Budget p) :=
  .comap (fun b => (b.energy, b.shifts, b.n)) atTop
theorem ample_ge (p : Nat.Primes) (E : ℝ) (m n : ℕ) :
    ∀ᶠ b in ample p, E ≤ b.energy ∧ m ≤ b.shifts ∧ n ≤ b.n :=
  ⟨_, eventually_ge_atTop (E,m,n), le_rfl⟩
theorem ample_energy (p : Nat.Primes) (E : ℝ) :
    ∀ᶠ b in ample p, E ≤ b.energy := (ample_ge p E 0 0).mono fun _ h => h.1
theorem ample_shifts (p : Nat.Primes) (m : ℕ) :
    ∀ᶠ b in ample p, m ≤ b.shifts := (ample_ge p 0 m 0).mono fun _ h => h.2.1
theorem ample_rect (p : Nat.Primes) (D : Band) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ b in ample p, (Strip.rect b D t).Flat D t :=
  (ample_energy p _).mono (fun _ => Strip.rect_flat ht)
namespace Design
private theorem optimum {a w c d z : ℝ} (hw : 0 ≤ w) (ha : w/2 ≤ a)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hd : 0 ≤ z+d) :
    let l := a - w/2
    let h := a + w/2
    let u := max l (h-c)
    let v := u + z + min w (min (2*c-w) d)
    0 ≤ v ∧ v ≤ h + z ∧ v ≤ l + (z+c) ∧ v ≤ u + (z+d) := by
  intro l h u v
  have : l = a-w/2 := rfl
  have : h = a+w/2 := rfl
  have hw' := min_le_left w (min (2*c-w) d)
  have hd' := (min_le_right w _).trans (min_le_right (2*c-w) d)
  have hc' := (min_le_right w _).trans (min_le_left (2*c-w) d)
  refine ⟨?_, ?_, ?_, by unfold v; linarith only [hd']⟩
  · have hl : l ≤ u := le_max_left ..
    have hh : h-c ≤ u := le_max_right ..
    unfold v
    rw [← sub_le_iff_le_add', le_min_iff, le_min_iff]
    constructor
    · linarith
    constructor <;> linarith
  · unfold v u
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith
  · unfold v u
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith
private theorem integrate {b : Budget p} {g h k u w : Strip b}
    (og : g.On D) (oh : h.On D) (ok : k.On D) (ou : u.On D) (ow : w.On D)
    (f : Flag) {q : ℝ} (hq : 0 < q) {a c : ℝ}
    (eq : ∀ r ∈ D, a + c*r⁻¹ - (2*g r - (h r + k r) + (u r-w r)) =
      density f (q*r)) :
    2*g.area - (h.area+k.area) + (u.area-w.area) =
      a*D.len + c*D.width - f.psi (D.scale q hq) := by
  let F : ℝ → ℝ := fun r => 2*g r - (h r + k r) + (u r-w r)
  have h₂ := (g.integral.const_mul 2).sub (h.integral.add k.integral)
  have h₃ := u.integral.sub w.integral
  have hF : IntegrableOn F D logHaar := (h₂.add h₃).integrableOn
  have he : 2*g.area - (h.area+k.area) + (u.area-w.area) = ∫ r in D, F r ∂logHaar := by
    erw [og.area_eq, oh.area_eq, ok.area_eq, ou.area_eq, ow.area_eq,
      ← integral_const_mul,
      ← integral_add h.integral.integrableOn k.integral.integrableOn,
      ← integral_sub (g.integral.const_mul 2).integrableOn
        (h.integral.add k.integral).integrableOn,
      ← integral_sub u.integral.integrableOn w.integral.integrableOn,
      ← integral_add h₂.integrableOn h₃.integrableOn]
    rfl
  have ha : IntegrableOn (fun _ => a) D logHaar := integrableOn_const D.logHaar_lt_top.ne
  have hc := D.integrable_inv.const_mul c
  have hnet : (∫ r in D, a + c*r⁻¹ - F r ∂logHaar) = f.psi (D.scale q hq) :=
    (setIntegral_congr_fun D.measurableSet eq).trans (psi_scale ..).symm
  rw [he, ← hnet]
  have hi : IntegrableOn (fun r => a + c*r⁻¹) D logHaar := ha.add hc
  rw [integral_sub hi hF, integral_add ha hc, setIntegral_const, D.logHaar_real, smul_eq_mul,
    integral_const_mul, D.integral_inv, mul_comm D.len, sub_sub_cancel]
theorem eventually (p : Nat.Primes) (D : Band) (m : ℕ) (f : Flag)
    {A Z : ℝ} (hA : f.w/2 ≤ A) (hz : 0 ≤ Z) (hd : 0 ≤ Z+f.d) (H : ℝ) {B} (hB : 0 ≤ B) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample p, Nonempty (Design b D m f A U Z H B) := by
  let lo := A-f.w/2
  let hi := A+f.w/2
  have hlo : 0 ≤ lo := sub_nonneg.mpr hA
  have hlh : lo ≤ hi := by unfold lo hi; linarith only [f.w_nonneg]
  have hhi := hlo.trans hlh
  let q := factor p m
  have hq : 0 < q := factor_pos ..
  filter_upwards [eventually_ge_atTop (H / D.lo), eventually_ge_atTop (hi + B/D.lo)]
    with U hU hgap
  have le : hi ≤ U :=
    (le_add_of_nonneg_right (div_nonneg hB D.pos.le)).trans hgap
  have pos := hhi.trans le
  let c := 2*Z/q
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [ample_energy p (D.hi*U+c), ample_rect p D pos, ample_rect p D hlo]
    with b he ht hfree
  let hot (r : ℝ) := U + c/r
  have peak {r} (hr : r ∈ D) : U ≤ hot r :=
    le_add_of_nonneg_right (div_nonneg hc (D.mem_pos hr).le)
  have create (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ r ∈ D, 0 ≤ φ r)
      (hle : ∀ r ∈ D, φ r ≤ hot r) :=
    Strip.exists_band (b := b) φ hm hn fun r hr => by
      have hp := D.mem_pos hr
      refine (mul_le_mul_of_nonneg_left (hle r hr) hp.le).trans (le_trans ?_ he)
      unfold hot; rw [mul_add, mul_div_cancel₀ _ hp.ne']
      exact add_le_add (mul_le_mul_of_nonneg_right hr.2.le pos) le_rfl
  obtain ⟨g, og, vg⟩ := create hot (by unfold hot; fun_prop)
    (fun _ hr => pos.trans (peak hr)) (fun _ _ => le_rfl)
  let first r := hi + Z/q/r
  have gap {r} (hr : r ∈ D) : first r ≤ hot r - B/r := by
    have h₁ : hi ≤ U - B/r :=
      le_sub_iff_add_le.mpr ((add_le_add le_rfl
        (div_le_div_of_nonneg_left hB D.pos hr.1)).trans hgap)
    unfold hot; rw [add_sub_right_comm]
    refine add_le_add h₁ ?_
    have hr' := D.mem_pos hr
    unfold c
    gcongr
    linarith only [hz]
  have first_le {r} (hr : r ∈ D) : first r ≤ hot r :=
    (gap hr).trans (sub_le_self _ (div_nonneg hB (D.mem_pos hr).le))
  obtain ⟨h, oh, vh⟩ := create first (by unfold first; fun_prop)
    (fun _ hr => by unfold first; have := D.mem_pos hr; positivity)
    (fun _ => first_le)
  let ask r := max lo (hi - f.c/q/r)
  have mq : Measurable ask := by unfold ask; fun_prop
  have fc {r} (hr : r ∈ D) : 0 ≤ f.c/q/r :=
    div_nonneg (div_nonneg f.c_nonneg hq.le) (D.mem_pos hr).le
  obtain ⟨u, ou, vu⟩ := create ask mq (fun _ _ => le_max_of_le_left hlo)
    (fun _ hr => (max_le hlh (sub_le_self _ (fc hr))).trans (le.trans (peak hr)))
  let last r := ask r + Z/q/r + density f (q*r)
  have ok {r} (hr : r ∈ D) :
      0 ≤ last r ∧ last r ≤ first r ∧ last r ≤ lo + ((Z+f.c)/q/r) ∧
        last r ≤ ask r + ((Z+f.d)/q/r) := by
    simp only [last, density, div_mul_eq_div_div, mul_div_assoc, add_div]
    have hp := D.mem_pos hr
    exact optimum f.w_nonneg hA (fc hr) (z := Z/q/r) (d := f.d/q/r) (by positivity)
      (by rw [← add_div, ← add_div]; positivity)
  obtain ⟨k, ok', vk⟩ := create last (by unfold last density; fun_prop)
    (fun _ hr => (ok hr).1) (fun _ hr => (ok hr).2.1.trans (first_le hr))
  have cz := div_nonneg (add_nonneg hz f.c_nonneg) hq.le
  refine ⟨⟨g, h, k, u, _, ⟨og, ?_⟩, ?_, ?_, ?_, ?_, hfree.ceil, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    rw [vg _ hr]
    exact ((div_le_iff₀' D.pos).mp hU).trans (mul_le_mul hr.1 (peak hr) pos (D.mem_pos hr).le)
  · apply ht.onBand.le_tilt hc
    intro r hr
    rw [ht.of_mem hr, vg _ hr]; exact (add_sub_cancel_right ..).ge
  · apply ok'.le; intro r hr
    rw [vk _ hr, vh _ hr]; exact (ok hr).2.1
  · apply oh.le_tilt hB; intro r hr
    rw [vh _ hr, vg _ hr]; exact gap hr
  · apply hfree.onBand.le; intro r hr
    rw [hfree.of_mem hr, vu _ hr]; exact le_max_left ..
  · exact oh.ceil_tilt (div_nonneg hz hq.le) hhi (fun _ hr => (vh _ hr).le)
  · apply oh.tilt_le cz; intro r hr
    rw [vh _ hr, vu _ hr]
    change hi + Z/q/r ≤ ask r + (Z+f.c)/q/r
    rw [add_div Z, add_div, add_comm (Z/q/r), ← add_assoc, add_le_add_iff_right]
    exact sub_le_iff_le_add.mp (le_max_right ..)
  · exact ok'.ceil_tilt cz hlo (fun _ hr => (vk _ hr).trans_le (ok hr).2.2.1)
  · apply ok'.tilt_le (div_nonneg hd hq.le); intro r hr
    rw [vk _ hr, vu _ hr]; exact (ok hr).2.2.2
  · apply integrate og oh ok' ou hfree.onBand f hq
    intro r hr
    rw [vg _ hr, vh _ hr, vk _ hr, vu _ hr, hfree.of_mem hr]
    unfold hot first last hi lo c q
    ring
end Design
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Clear
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}
def hot (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ)) : 𝓞 K :=
  (s.flag v).pivot (s.L (s.slot τ))
def cold (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ)) : 𝓞 K :=
  (s.flag v).cross (s.L (s.slot τ))
def branch (v : FinPlace K) (m : ℕ) (τ : Gal(K/ℚ)) : Slot v.resPrime K :=
  (m, emb v τ)
def Prism.AtLeast {p : Nat.Primes} (P : Prism p K) (x : P.R) (c : ℝ) : Prop :=
  P.isTeich x ∧ (x ≠ 0 → ∀ i, c ≤ P.w i x)
structure Clearing (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ) where
  Z : ℝ
  nonneg : 0 ≤ Z
  shift : 0 ≤ Z + (s.flag v).d
  a : P.R
  a_ne σ : P.ev (m,σ) a ≠ 0
  a_w σ : P.w (m,σ) a = (Z + s.δ v) / factor v.resPrime m
  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  w i : P.w i z = Z / factor v.resPrime m
  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ ((Z + (s.flag v).c) / factor v.resPrime m)
  deriv : P.AtLeast t₁ ((Z + (s.flag v).d) / factor v.resPrime m)
  alpha τ : P.eta (branch v m τ) ^ 2 ∣ z^2 * P.of (hot s v τ) - a*z
  beta τ : P.eta (branch v m τ) ^ 2 ∣
    z^2 * P.of (cold s v τ) - a*(t₀ + P.xi m * t₁)
namespace Clearing
open Real
private def derivation {p : Nat.Primes} (P : Prism p K) : Jet p.val where
  D x := P.D x
  add x y := by
    rw [show ((x+y:PadicAlgCl p):ℂ_[p]) = _ from map_add (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_add x y
  mul x y := by
    rw [show ((x*y:PadicAlgCl p):ℂ_[p]) = _ from map_mul (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_mul x y
private theorem row (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) :
    ∃ r x : ℂ_[v.resPrime], r ≠ 0 ∧ ‖r‖ ≤ 1 ∧ -log ‖r‖ = s.δ v ∧
      ‖x‖ ≤ exp (-(s.flag v).c) ∧ ‖P.D x‖ ≤ exp (-(s.flag v).d) ∧
      (∀ τ, emb v τ (hot s v τ) = r) ∧
      ∀ τ, emb v τ (cold s v τ) = r*x := by
  let y : Fin 2 → K := fun i => s.x i
  let f := s.flag v
  let e := emb v 1
  have norm_e (x : K) : ‖e x‖ = v.abv x := by simp [e, emb_apply]
  have ne : f.pivot y ≠ 0 := (s.fits v).1
  have k (τ) (i) : emb v τ (s.L (s.slot τ) i) = e (y i) := by
    rw [s.slot_eq]
    simp [emb_apply, e, y]
  refine ⟨e (f.pivot y), e (f.slope y), (map_ne_zero e).mpr ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_e]; exact (f.abv_pivot_le ..).trans
      (max_le (v.abv_le_one _) (v.abv_le_one _))
  · rw [norm_e]; exact (s.fits v).delta_eq.symm
  · rw [norm_e]; exact (s.fits v).abv_slope
  · exact (s.fits v).der_slope (derivation P)
  · intro τ
    simp [hot, Flag.pivot, k, f]
  · intro τ
    rw [← map_mul, Flag.slope, mul_div_cancel₀ _ ne]
    simp [cold, Flag.cross, k, f]
private theorem atLeast {p : Nat.Primes} (P : Prism p K) {t : P.R} (ht : P.isTeich t)
    (m : ℕ) (σ : K →+* ℂ_[p]) {c : ℝ} (h : ‖P.ev (m,σ) t‖ ≤ exp (-c)) :
    P.AtLeast t (c / factor p m) := by
  refine ⟨ht, fun hn i => ?_⟩
  rw [P.teich_w ht i (m,σ)]
  have he := Real.log_le_log (norm_pos_iff.mpr (P.teich_ne ht hn _)) h
  rw [log_exp, ← neg_le_neg_iff, neg_neg] at he
  exact div_le_div_of_nonneg_right he (factor_pos ..).le
theorem exists_clearing (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ) :
    Nonempty (Clearing s v P m) := by
  obtain ⟨r, x, nr, hr, wr, hx, hdx, er, ex⟩ := row s v P
  have hx' : ‖x‖ ≤ 1 := hx.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (s.flag v).c_nonneg))
  obtain ⟨y, hp, hy⟩ := NormedField.exists_norm_lt ℂ_[v.resPrime]
    (lt_min (exp_pos (s.flag v).d) (one_div_pos.mpr (show 0 < 1 + ‖P.D r‖ from by positivity)))
  have ⟨hys, hyr⟩ := le_min_iff.mp hy.le
  let Z := -log ‖y‖
  have hy' : ‖y‖ ≤ 1 := hyr.trans (div_le_self zero_le_one (by simp))
  have ey : ‖y‖ = exp (-Z) := by rw [show -Z = log ‖y‖ from neg_neg _, exp_log hp]
  rw [ey, exp_le_exp] at hys
  have shift : 0 ≤ Z + (s.flag v).d := by linarith only [hys]
  have sm {a : ℂ_[v.resPrime]} {c : ℝ} (ha : ‖a‖ ≤ exp (-c)) :
      ‖y*a‖ ≤ exp (-(Z+c)) := by
    rw [norm_mul, neg_add, exp_add, ← ey]
    exact mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 :=
    (sm hdx).trans (exp_le_one_iff.mpr (neg_nonpos.mpr shift))
  have hry : ‖y * P.D r‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hp.le).trans
      ((le_div_iff₀ (by positivity)).mp hyr)
  let z := P.teich m y
  have ez σ : P.ev (m,σ) z = y := P.ev_teich _ _ _ hy'
  let a := z * P.teich m r + P.xi m * P.teich m (y * P.D r)
  have ea σ : P.ev (m,σ) a = y*r := by
    have e : P.ev (m,σ) (P.xi m) = 0 := (P.ker ..).mpr (P.eta_dvd_xi _)
    unfold a
    rw [map_add, map_mul, map_mul, ez, P.ev_teich _ _ _ hr, e, zero_mul, add_zero]
  have dv τ : P.eta (branch v m τ)^2 ∣ z * P.of (hot s v τ) - a := by
    have he : emb v τ (hot s v τ) = emb v τ (1 : 𝓞 K) * r := by simp [er]
    have := P.clear (branch v m τ) 1 _ r y hr hy' hry he
    rw [map_one, one_mul] at this
    exact this
  let t₀ := z * P.teich m x
  let t₁ := P.teich m (y * P.D x)
  let σ := emb v 1
  have ny := norm_pos_iff.mp hp
  have tz := P.isTeich_teich m y
  refine ⟨⟨Z, neg_nonneg.mpr (log_nonpos hp.le hy'), shift, a,
    fun ρ => by rw [ea]; exact mul_ne_zero ny nr, ?_, z, tz, ?_, ?_, t₀, t₁, ?_, ?_, ?_, ?_⟩⟩
  · intro ρ
    rw [Prism.w, ea, norm_mul, log_mul hp.ne' (norm_ne_zero_iff.mpr nr), neg_add, wr]
    rfl
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i
    rw [P.teich_w tz i (m,σ), Prism.w, ez]
    rfl
  · refine atLeast _ (P.teich_mul tz (P.isTeich_teich ..)) m σ ?_
    rw [map_mul, ez, P.ev_teich _ _ _ hx']
    exact sm hx
  · refine atLeast _ (P.isTeich_teich ..) m σ ?_
    rw [P.ev_teich _ _ _ hxy]
    exact sm hdx
  · intro τ
    rw [sq z, mul_assoc, mul_comm a, ← mul_sub]
    exact dvd_mul_of_dvd_right (dv τ) _
  · intro τ
    let t := t₀ + P.xi m * t₁
    have h : P.eta (branch v m τ)^2 ∣ z * P.of (cold s v τ) - P.of (hot s v τ) * t :=
      P.clear _ _ _ x y hx' hy' hxy ((ex τ).trans (by rw [← er τ]; rfl))
    have := dvd_add (dvd_mul_of_dvd_right h z) (dvd_mul_of_dvd_left (dv τ) t)
    rw [mul_sub, sub_mul, mul_assoc z (P.of (hot s v τ)), sub_add_sub_cancel,
      ← mul_assoc, ← sq] at this
    exact this
end Clearing
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Mark
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}
instance ample_neBot (p : Nat.Primes) : (ample p).NeBot :=
  comap_neBot fun _ h => by
    obtain ⟨⟨E, m, n⟩, h⟩ := mem_atTop_sets.mp h
    obtain ⟨b, hb⟩ := exists_budget p E m n
    exact ⟨b, h _ hb⟩
theorem double_finset {α β γ : Type*} {l : Filter α} {l' : Filter β} {d : Finset γ}
    {R : α → β → γ → Prop}
    (h : ∀ i ∈ d, ∀ᶠ a in l, ∀ᶠ b in l', R a b i) :
    ∀ᶠ a in l, ∀ᶠ b in l', ∀ i ∈ d, R a b i := by
  simpa only [eventually_all_finset]
variable {I : Sector}
theorem cap_tuple {α X : Type} [Fintype α] [AddCommGroup X] [Finite X]
    (Q : α → BProbe L I (fun _ => X)) :
    (Finset.univ.sup (fun i => (Q i).pull
      (fun _ => Pi.evalAddMonoidHom (fun _ => X) i))).cap =
      ∑ i, (Q i).cap := by
  apply le_antisymm ((cap_finset_sup_le ..).trans (Finset.sum_le_sum fun _ _ => cap_pull_le ..))
  rw [← scale_le u I, map_sum, scale_cap]
  simp_rw [scale_cap]
  rw [← Probe.len_pi (X := fun (_ : α) _ => X)]
  apply Probe.len_mono
  refine Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun i => ?_
  exact (has_pull.mp (hx.mono (raw_mono (Finset.le_sup
    (f := fun i => (Q i).pull (fun _ => Pi.evalAddMonoidHom (fun _ => X) i))
    (Finset.mem_univ i))))).2
abbrev Budget.alphabet {p : Nat.Primes} (b : Budget p) (K : Type) [Field K] :=
  ModO K (p.val ^ b.n)
variable (F : Fold v.resPrime s.band)
namespace Frame
variable (T : Frame L P b)
def entry (i : s.Rows) (k) : (s.Rows → b.alphabet K) →+ T.X k :=
  (T.lit k).comp (Pi.evalAddMonoidHom _ i)
def mark (I : Sector) (j : ℕ) (g : Band → Strip b) :
    BProbe L I (fun _ => s.Rows → b.alphabet K) :=
  F.parts.sup fun D =>
    (F.shifts D).sup fun m =>
      Finset.univ.sup fun τ =>
        (T.jet I (branch v m τ) j (g D)).pull (T.entry (s.slot τ))
theorem mark_le {j : ℕ} {g : Band → Strip b} {Q} :
    T.mark F I j g ≤ Q ↔
      ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, ∀ τ,
        (T.jet I (branch v m τ) j (g D)).pull (T.entry (s.slot τ)) ≤ Q := by
  simp [mark, Finset.sup_le_iff]
end Frame
namespace Fold
def group (D : Band) (i : s.Rows) : Finset (ℕ × Gal(K/ℚ)) :=
  ((F.shifts D) ×ˢ Finset.univ).filter fun k => s.slot k.2 = i
theorem group_mem {D : Band} {i : s.Rows} {k} :
    k ∈ F.group D i ↔ k.1 ∈ F.shifts D ∧ s.slot k.2 = i := by simp [group]
theorem group_card [IsGalois ℚ K] (D : Band) :
    ∑ i, ((F.group D i).card : ℝ) =
      (F.shifts D).card * (Module.finrank ℚ K : ℝ) := by
  simpa [group, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using
    Finset.sum_fiberwise ((F.shifts D) ×ˢ Finset.univ)
      (fun k => s.slot k.2) (fun _ => (1:ℝ))
def channel (v : FinPlace K) (k : ℕ × Gal(K/ℚ)) : Slot v.resPrime K :=
  branch v k.1 k.2
theorem channel_inj (v : FinPlace K) : Function.Injective (channel v) :=
  fun _ _ he =>
    let h := congrArg Prod.fst he
    Prod.ext h (emb_inj v (congrArg Prod.snd he))
def collisions (P : Prism v.resPrime K) (D : Band) (i : s.Rows) : ℝ :=
  letI : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  P.contacts (F.group D i) (channel v)
def loss (P : Prism v.resPrime K) : ℝ :=
  ∑ D ∈ F.parts, D.width * ∑ i, F.collisions P D i
theorem loss_nonneg (P : Prism v.resPrime K) : 0 ≤ F.loss P := by
  let : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  exact Finset.sum_nonneg fun D _ => mul_nonneg D.width_pos.le
    (Finset.sum_nonneg fun i _ => P.contacts_nonneg (F.group D i) (channel v))
end Fold
namespace Frame
variable (T : Frame L P b)
def batch (I : Sector) (j : ℕ) (g : Band → Strip b) (D : Band) (i : s.Rows) :
    BProbe L I T.X :=
  T.joint I j (F.group D i) (Fold.channel v) (g D)
theorem regroup (I : Sector) (j : ℕ) (g : Band → Strip b) :
    T.mark F I j g =
      Finset.univ.sup fun i =>
        ((F.parts.sup (fun D => T.batch F I j g D i)).pull T.lit).pull
          (fun _ => Pi.evalAddMonoidHom _ i) := by
  apply eq_of_forall_ge_iff
  intro Q
  simp only [mark_le, pull_pull, batch, joint, pull_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, F.group_mem]
  constructor
  · rintro h _ D hd ⟨m,τ⟩ ⟨hm, rfl⟩
    exact h D hd m hm τ
  · exact fun h D hd m hm τ => h _ D hd (m, τ) ⟨hm, rfl⟩
end Frame
namespace Fold
structure Active (P : Prism v.resPrime K) (j : ℕ) (g : Band → Strip b)
    (t x : ℝ) (hx : 0 < x) : Prop where
  pos : 0 ≤ t
  shifts_ok D : D ∈ F.parts → ∀ m ∈ F.shifts D, m ≤ b.shifts
  flat D : D ∈ F.parts → (g D).Flat (D.scale x hx) t
  high D : D ∈ F.parts → ∀ i, (g D).High (D.scale x hx) ((j:ℝ)^2 * F.collisions P D i)
theorem eventually_active (P : Prism v.resPrime K) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ t in atTop, ∀ᶠ b in ample v.resPrime,
      F.Active P j (fun D => Strip.rect b (D.scale x hx) t) t x hx := by
  have h : ∀ᶠ t in atTop, ∀ D ∈ F.parts, ∀ i,
      (j:ℝ)^2 * F.collisions P D i / (D.scale x hx).lo ≤ t := by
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
namespace Fold.Active
variable (a : F.Active P j g t x hx)
include a
theorem separated : (F.parts : Set Band).Pairwise fun D E => Disjoint (g D) (g E) :=
  fun D hd E he ne =>
    (a.flat D hd).onBand.disjoint (a.flat E he).onBand
      (Set.disjoint_left.mpr fun _ hr hr' =>
        Set.disjoint_left.mp (F.disjoint hd he ne)
          ((D.mem_scale _ _).mp hr) ((E.mem_scale _ _).mp hr'))
theorem bound (D) (hd : D ∈ F.parts) :
    g D ≤ Strip.rect b ((base v.resPrime s.band).scale x hx) t := by
  refine (Strip.le_rect a.pos).mpr ⟨(a.flat D hd).onBand.mono ?_, (a.flat D hd).ceil⟩
  exact fun _ hr => (Band.mem_scale ..).mpr (F.sub D hd ((D.mem_scale ..).mp hr))
theorem simple : (F.parts.sup g).Simple := by
  refine ⟨(base v.resPrime s.band).scale x hx, ?_,
    ((Strip.le_rect a.pos).mp (Finset.sup_le a.bound)).1⟩
  exact mul_left_comm ..
end Fold.Active
namespace Frame
variable (T : Frame L P b)
variable (a : F.Active P j g t x hx)
include a
theorem sum_batch (I : Sector) :
    (T.mark F I j g).cap = ∑ D ∈ F.parts, ∑ i, (T.batch F I j g D i).cap := by
  rw [regroup, cap_tuple, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have le (D) (_ : D ∈ F.parts) : T.batch F I j g D i ≤ T.F I (g D) :=
    T.joint_le _ _ _ _ _
  rw [T.cap_lit a.simple (T.le_F_sup _ _ le)]
  exact T.additive_split _ _ le a.separated
theorem cap_batch (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (D) (hd : D ∈ F.parts) (i : s.Rows) :
    (T.batch F I j g D i).cap =
      (j:ℝ) * (F.group D i).card * (D.len * t : ℝ)
      - ((j:ℝ)^2 / x) * (D.width * F.collisions P D i) := by
  let : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  have high : (g D).High (D.scale x hx)
      ((j:ℝ)^2 * P.contacts (F.group D i) (Fold.channel v)) :=
    a.high D hd i
  rw [batch, T.cap_joint I
      (fun k hk => a.shifts_ok D hd _ ((F.group_mem).mp hk).1)
      (Fold.channel_inj v).injOn hj₀ hj high,
    (a.flat D hd).area, Band.len_scale, Band.width_scale, Fold.collisions]
  ring
theorem cap_mark [IsGalois ℚ K] (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2) :
    (T.mark F I j g).cap =
      (j:ℝ) * Module.finrank ℚ K * s.band.len * t - ((j:ℝ)^2 / x) * F.loss P := by
  rw [T.sum_batch a, ← F.sum_len', Finset.mul_sum, Finset.sum_mul, Fold.loss,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D hd => ?_
  simp_rw [T.cap_batch a I hj₀ hj D hd]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, F.group_card,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring
end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Envelope
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}
variable {m : ℕ} (c : Clearing s v P m)
variable (T : Frame L P b) (I : Sector)
namespace Frame
def envelope (g : Strip b) : BProbe L I T.X :=
  T.C.star c.a (T.joint I 2 Finset.univ (fun σ => (m,σ)) g)
theorem le_envelope (g : Strip b) (σ) :
    T.C.star c.a (T.jet I (m,σ) 2 g) ≤ T.envelope c I g :=
  T.C.star_mono _ (Finset.le_sup (f := fun σ => T.jet I (m,σ) 2 g) (Finset.mem_univ _))
end Frame
namespace Clearing
theorem contains :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ {b : Budget v.resPrime} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L P b) (I : Sector) (g : Strip b),
      T.block I m 2 (g.tilt B) ≤ T.envelope c I g := by
  obtain ⟨z, x, hz, hn, hd⟩ := P.bezout m c.a c.a_ne 2 (by decide)
  let i := branch v m 1
  refine ⟨P.w i z, P.w_nonneg .., ?_⟩
  intro b hm ι u L T I g
  rw [← T.block_teich I _ _ _ hz hn, T.C.star_congr
    (T.C.kill_dvd (T.kill_block I hm le_rfl g) hd)]
  refine (T.C.star_sum _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine le_trans ?_ (T.le_envelope c I g σ)
  rw [Frame.jet, ← Coeff.star_mul]
  exact T.C.star_anti (T.stable_block I m 2 g) (dvd_mul_right ..)
private theorem contacts (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ)
    [LinearOrder (K →+* ℂ_[v.resPrime])] :
    -Real.log (v.abv (discr K)) / factor v.resPrime m ≤
      2 * P.contacts Finset.univ (fun σ => (m,σ)) := by
  rw [← discr_norm v, Prism.contacts]
  simp only [Prism.w, ← Finset.sum_div, Finset.sum_neg_distrib, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by rw [mul_neg]; exact neg_le_neg (P.contact_discr m)) (factor_pos ..).le
theorem discount :
    ∃ H : ℝ,
    ∀ {b : Budget v.resPrime} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L P b) (I : Sector) {g : Strip b} {D : Band},
      g.High D H →
      (T.envelope c I g).cap ≤
        Module.finrank ℚ K * (2*g.area - 2*((c.Z + s.δ v) / factor v.resPrime m) * D.width)
          + 2 * (Real.log (v.abv (discr K)) / factor v.resPrime m) * D.width := by
  let : LinearOrder (K →+* ℂ_[v.resPrime]) := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨((2:ℕ):ℝ)^2 * P.contacts Finset.univ (fun σ => (m,σ)) +
    P.charge 2 Finset.univ (fun σ => (m,σ)) c.a, ?_⟩
  intro b hm ι u L T I g D hg
  rw [Frame.envelope, T.cap_star_joint I (fun _ _ => hm)
    (fun _ _ _ _ he => congrArg Prod.snd he) (by decide) le_rfl (fun _ _ => c.a_ne _) hg]
  simp only [Prism.charge, c.a_w, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul, Nat.cast_ofNat]
  have he := contacts v P m
  rw [neg_div] at he
  have := D.width_pos
  linear_combination (2*D.width) * he
end Clearing
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Savings
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}
variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable {I : Sector}
namespace Coeff
variable {X : ι → Type} [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable (f g : ∀ i, Y i →+ X i)
def row (x y : R) (i) : Y i →+ X i :=
  (C.act x i).comp (f i) + (C.act y i).comp (g i)
omit [∀ i, Finite (Y i)] in
theorem row_apply (x y : R) (i) (a) :
    C.row f g x y i a = C.rep x i * f i a + C.rep y i * g i a := rfl
variable [∀ i, Finite (X i)] (Q : BProbe L I X)
theorem row_le (x y : R) :
    Q.pull (C.row f g x y) ≤ (C.star x Q).pull f ⊔ (C.star y Q).pull g := by
  simp only [star, pull_pull]
  exact pull_add_le _ _ _
theorem row_star (x y a : R) :
    (C.star a Q).pull (C.row f g x y) = Q.pull (C.row f g (a*x) (a*y)) := by
  rw [star, pull_pull]
  apply pull_congr
  filter_upwards [C.mul a x, C.mul a y] with i h k z
  simp [act_apply, row_apply, mul_add, h, k, mul_assoc]
theorem row_add (x y x' y' : R) :
    Q.pull (C.row f g (x+x') (y+y')) ≤
      Q.pull (C.row f g x y) ⊔ Q.pull (C.row f g x' y') := by
  refine (pull_congr _ ?_).trans_le (pull_add_le _ _ _)
  filter_upwards [C.add x x', C.add y y'] with i h k z
  simp only [Pi.add_apply, AddMonoidHom.add_apply, row_apply, h, k, add_mul]
  exact add_add_add_comm ..
theorem row_mod {x y x' y' a : R} (h : C.star a Q = ⊥)
    (hx : a ∣ x-x') (hy : a ∣ y-y') :
    Q.pull (C.row f g x y) ≤ Q.pull (C.row f g x' y') := by
  have hb := C.row_le f g Q (x-x') (y-y')
  rw [C.kill_dvd h hx, C.kill_dvd h hy, pull_bot, pull_bot, sup_idem, le_bot_iff] at hb
  simpa only [sub_add_cancel, hb, bot_sup_eq] using C.row_add f g Q (x-x') (y-y') x' y'
end Coeff
namespace Frame
variable (T : Frame L P b)
section Blocks
variable (I) {m : ℕ} {g h : Strip b}
theorem kill_first (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 1 g) = ⊥ := by
  simpa using T.kill_block I hm (by decide : 1 ≤ 2) g
theorem cap_blocks (hm : m ≤ b.shifts) (hle : h ≤ g) :
    (T.block I m 1 g ⊔ T.block I m 2 h).cap = Module.finrank ℚ K * (g.area + h.area) := by
  have hj : 1 ≤ 2 := by decide
  have he := T.block_eq_ker I hm hj g
  rw [pow_one] at he
  rw [← T.C.cap_add (P.xi m), T.C.ker_interval (he.symm.trans_le le_sup_left) ?_,
    ← he, Coeff.star_sup, T.kill_first I hm, cancel_block, bot_sup_eq,
    T.cap_block I hm hj, T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, add_comm, mul_add]
  exact sup_le (T.block_le _ _ _ _) ((T.block_le _ _ _ _).trans (T.F_mono I hle))
theorem tilt_block (m j : ℕ) (g : Strip b) {x : P.R} {t : ℝ} (h : P.AtLeast x t) :
    T.C.star x (T.block I m j g) ≤ T.block I m j (g.tilt t) := by
  by_cases hx : x = 0
  · rw [hx, Coeff.star_zero]; exact bot_le
  let i := branch v m 1
  rw [T.block_teich I _ _ i h.1 hx]
  apply T.block_mono
  refine Strip.le_of_pos fun r hr => ?_
  simp only [Strip.tilt, Strip.lower]
  gcongr
  exact h.2 hx _
theorem ceil_block (m j : ℕ) {t : ℝ} (h : g.Ceil t) :
    (T.block I m j g).Ceil t :=
  (T.ceil_F I g h).of_le (T.block_le _ _ _ _)
end Blocks
variable (α β : ∀ i, Y i →+ T.X i)
def requests (I : Sector) (s : Input K) (D : Band) (m : ℕ) (U : ℝ) : BProbe L I Y :=
  Finset.univ.sup fun τ =>
    (T.jet I (branch v m τ) 2 (Strip.rect b D U)).pull
      (T.C.row α β (P.of (hot s v τ)) (P.of (cold s v τ)))
variable {m : ℕ} {D : Band} {A U H B : ℝ} (c : Clearing s v P m)
def common := T.C.row α β c.z (c.t₀ + P.xi m * c.t₁)
theorem cleared (hm : m ≤ b.shifts) (R : Design b D m (s.flag v) A U c.Z H B) :
    T.requests α β I s D m U ≤
      (T.envelope c I R.g).pull (T.common α β c) := by
  apply Finset.sup_le
  intro τ _
  let i := branch v m τ
  have ene : c.z ^ 2 ≠ 0 := by
    intro he
    have := congrArg (P.ev i) he
    rw [map_pow, map_zero] at this
    exact pow_ne_zero _ (P.teich_ne c.teich c.ne _) this
  have ht : T.jet I i 2 (Strip.rect b D U) ≤ T.C.star (c.z^2) (T.jet I i 2 R.g) := by
    rw [T.jet_teich I _ _ (P.teich_pow c.teich _) ene, Prism.w_pow, c.w, Nat.cast_ofNat,
        ← mul_div_assoc]
    exact T.jet_mono I _ _ R.target
  refine (pull_mono _ ht).trans (le_trans ?_ (pull_mono _ (T.le_envelope c I _ (emb v τ))))
  rw [common, Coeff.row_star, Coeff.row_star]
  exact T.C.row_mod α β _ (T.kill_jet I (s := i) hm le_rfl _) (c.alpha τ) (c.beta τ)
def Covers (G : BProbe L I Y) (t : ℝ) : Prop :=
  ∀ Q : BProbe L I T.X, Q.Ceil t → Q.pull α ≤ G
variable {α β} {G : BProbe L I Y}
variable (R : Design b D m (s.flag v) A U c.Z H B)
def extra (β : ∀ i, Y i →+ T.X i) : BProbe L I Y :=
  (T.block I m 1 R.extra).pull β
def shorter : BProbe L I T.X :=
  T.block I m 1 R.h₁ ⊔ T.block I m 2 R.h₂
theorem shorter_pull (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2)) :
    (T.shorter c R).pull (T.common α β c) ≤ T.extra c R β ⊔ G := by
  unfold shorter common extra
  refine (T.C.row_le _ _ _ _ _).trans (sup_le ?_ ?_)
  · apply le_sup_of_le_right
    have hz : T.C.star c.z (T.block I m 2 R.h₁) ≤
        T.block I m 2 (R.h₁.tilt (c.Z / factor v.resPrime m)) :=
      T.tilt_block I _ _ _ ⟨c.teich, fun _ i => (c.w i).ge⟩
    apply ha
    refine ((T.ceil_block I m 2 R.alpha).of_le hz).of_le (T.C.star_mono _ ?_)
    exact sup_le (T.block_one_le_two _ _ _) (T.block_mono I _ _ R.order)
  refine (pull_mono _ (T.C.star_add _ _ _)).trans ?_
  rw [pull_sup, Coeff.star_mul, Coeff.star_sup _ (P.xi m), T.kill_first I hm, bot_sup_eq,
    T.cancel_block]
  refine sup_le ?_ (le_sup_of_le_left (pull_mono _
    ((T.tilt_block I _ _ _ c.deriv).trans (T.block_mono I _ _ R.deriv))))
  rw [Coeff.star_sup, pull_sup]
  refine sup_le_sup ?_ ?_
  · exact pull_mono _ ((T.tilt_block I _ _ _ c.value).trans (T.block_mono I _ _ R.beta₁))
  · exact hb _ ((T.ceil_block I _ _ R.beta₂).of_le (T.tilt_block I _ _ _ c.value))
theorem savings (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2))
    (h : T.block I m 2 (R.g.tilt B) ≤ T.envelope c I R.g) :
    (T.requests α β I s D m U).defect G ≤
      ((T.envelope c I R.g).cap - Module.finrank ℚ K * (R.h₁.area + R.h₂.area))
       + Module.finrank ℚ K * (R.extra.area - R.free.area) := by
  refine (defect_triangle _ (T.extra c R β ⊔ G) _).trans (add_le_add ?_ ?_)
  · refine (defect_mono (T.cleared α β c hm R)
      (T.shorter_pull c R hm ha hb)).trans ((defect_pull_le ..).trans ?_)
    rw [shorter, defect_of_ge, T.cap_blocks I hm R.order]
    refine (sup_le ?_ ?_).trans h
    · exact (T.block_one_le_two _ _ _).trans (T.block_mono I _ _ R.shorter)
    · exact T.block_mono I _ _ (R.order.trans R.shorter)
  · have hj : 1 ≤ 2 := by decide
    have free := hb _ (T.ceil_block I m 1 R.cold)
    rw [defect, sup_right_idem, ← defect]
    refine (defect_mono le_rfl free).trans ((defect_pull_le ..).trans ?_)
    rw [defect_of_ge (T.block_mono I _ _ R.free_le), T.cap_block I hm hj,
      T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, mul_sub]
end Frame
def remainder (s : Input K) (v : FinPlace K) (A U : ℝ) (D : Band) : ℝ :=
  Module.finrank ℚ K * (2*(U-A)*D.len - (s.flag v).psi D - 2 * s.δ v * D.width)
    + 2 * Real.log (v.abv (discr K)) * D.width
theorem sum_remainder (s : Input K) (v : FinPlace K) {I : Band}
    (F : Fold v.resPrime I) (A U : ℝ) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, remainder s v A U (tile v.resPrime D m) =
      remainder s v A U I := by
  simp only [remainder, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    F.sum_len, F.sum_width, F.sum_psi]
def Priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    (b : Budget v.resPrime) (A U : ℝ) (D : Band) (m : ℕ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b)
    {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y},
    T.Covers α G (A+(s.flag v).w/2) →
    T.Covers β G (A-(s.flag v).w/2) →
    (T.requests α β I s D m U).defect G ≤ remainder s v A U (tile v.resPrime D m)
theorem eventually_priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    {A : ℝ} (hA : (s.flag v).w/2 ≤ A) (D : Band) (m : ℕ) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, Priced s v P b A U D m := by
  obtain ⟨c⟩ := Clearing.exists_clearing s v P m
  obtain ⟨H, discount⟩ := c.discount
  obtain ⟨B, hB, contains⟩ := c.contains
  filter_upwards [Design.eventually v.resPrime D m _ hA c.nonneg c.shift H hB] with U h
  filter_upwards [h, ample_shifts v.resPrime m] with b hd hm
  obtain ⟨R⟩ := hd
  intro ι u L T I Y _ _ α β G ha hb
  refine (T.savings c R hm ha hb (contains hm T I R.g)).trans ?_
  refine (add_le_add (sub_le_sub_right (discount hm T I R.high) _) le_rfl).trans_eq ?_
  have net := R.net
  rw [remainder, tile, Band.len_scale, Band.width_scale]
  unfold tile at net
  linear_combination (Module.finrank ℚ K : ℝ) * net
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.OverlapMeet
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}
namespace FlagOverlap
open ScaledModel (overlapCoords)
variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}
abbrev Coord (s : Input K) (b : Budget v.resPrime) :=
  overlapCoords s → b.alphabet K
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
def flag (f : Fin 2 → ℤ) : Coord s b →+ b.alphabet K where
  toFun x := ∑ i, (f i : b.alphabet K) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
abbrev alpha (s : Input K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).α
abbrev beta (s : Input K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).β
theorem slot_eq (τ : Gal(K/ℚ)) (x : Coord s b) :
    entry (s.slot τ) x = cipher (s.slot τ) x +
      (modO _ (hot s v τ) * alpha s b x + modO _ (cold s v τ) * beta s b x) := by
  have he (i) : s.L (s.slot τ) i =
      hot s v τ * (s.flag v).α i + cold s v τ * (s.flag v).β i :=
    Flag.coords ..
  change x _ = x _ - (∑ i, modO _ (s.L (s.slot τ) i) * x (.inr i)) +
    (_ * (∑ i, ((s.flag v).α i : b.alphabet K) * x (.inr i)) +
     _ * (∑ i, ((s.flag v).β i : b.alphabet K) * x (.inr i)))
  simp only [he, map_add, map_mul, map_intCast, add_mul, mul_assoc, Finset.sum_add_distrib,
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
def want (I : Sector) (U : ℝ) (D : Band) (m : ℕ) (τ : Gal(K/ℚ)) :
    BProbe L I (fun _ => Coord s b) :=
  (T.jet I (branch v m τ) 2 (Strip.rect b D U)).pull (lit T (entry (s.slot τ)))
def marker (F : Fold v.resPrime s.band) (I : Sector) (U : ℝ) :=
  F.parts.sup fun D => (F.shifts D).sup fun m => Finset.univ.sup (want (s := s) T I U D m)
theorem marker_ceil (hu : 0 ≤ U) : (marker T F I U).Ceil U :=
  ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ =>
    (T.ceil_jet I _ 2 ((Strip.le_rect hu).mp le_rfl).2).pull hu _
theorem cap_marker :
    (marker T F I U).cap = (T.mark F I 2 (fun D => Strip.rect b D U)).cap := by
  rw [← cap_pull (fun _ => rows) (T.mark F I 2 _) (Eventually.of_forall fun _ => rows_surj)]
  simp only [Frame.mark, pull_finset_sup, pull_pull]
  rfl
def meet (F : Fold v.resPrime s.band) (I : Sector) (A U : ℝ) :=
  marker T F I U ⊓ taps A U
theorem supply_slot (hu : 0 ≤ U) (D : Band) (m : ℕ) :
    Finset.univ.sup (want T I U D m) ≤ taps A U ⊔
      T.requests (lit T (alpha s b)) (lit T (beta s b)) I s D m U := by
  apply Finset.sup_le
  intro τ _
  let j := s.slot τ
  let f := lit T (cipher j)
  let g := T.C.row (lit T (alpha s b)) (lit T (beta s b))
    (P.of (hot s v τ)) (P.of (cold s v τ))
  have he : ∀ᶠ i in u, ∀ x, lit T (entry j) i x = (f+g) i x := by
    filter_upwards [T.compatible (hot s v τ), T.compatible (cold s v τ)] with i h1 h2 x
    have lp (a) : lit T a i x = T.literal i (a x) := rfl
    simp only [f, g, lp, j, Pi.add_apply, AddMonoidHom.add_apply, Coeff.row_apply,
      slot_eq, map_add, map_mul, h1, h2]
  refine (pull_congr _ he).trans_le ((pull_add_le _ _ _).trans (sup_le_sup ?_ ?_))
  · apply covers T _ hu
    · exact le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
    · exact T.ceil_jet _ _ _ ((Strip.le_rect hu).mp le_rfl).2
  · unfold Frame.requests
    exact Finset.le_sup_of_le (Finset.mem_univ τ) le_rfl
private theorem defect_sum {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {α : Type} (d : Finset α) (f : α → BProbe L I X) (Q : BProbe L I X) :
    (d.sup f).defect Q ≤ ∑ i ∈ d, (f i).defect Q :=
  (defect_mono le_rfl (Finset.sup_le (f := fun _ => Q) (fun _ _ => le_rfl))).trans
    (defect_finset_sup d f (fun _ => Q))
theorem defect_marker (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U)
    (h : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, Priced s v P b A U D m) :
    (marker T F I U).defect (taps A U) ≤ remainder s v A U s.band := by
  rw [← sum_remainder s v F]
  refine (defect_sum ..).trans (Finset.sum_le_sum fun D hd =>
    (defect_sum ..).trans (Finset.sum_le_sum fun m hm => ?_))
  refine (defect_mono (supply_slot T (A := A) hu D m) le_rfl).trans ?_
  rw [sup_comm, defect, sup_right_idem, ← defect]
  apply h D hd m hm T
  · apply covers
    · linarith only [hA, (s.flag v).w_nonneg]
    · exact le_sup_of_le_right le_sup_left
  · exact covers T _ (sub_nonneg.mpr hA) (le_sup_of_le_right le_sup_right)
def gain (s : Input K) (v : FinPlace K) (A loss : ℝ) : ℝ :=
  Module.finrank ℚ K * (2 * s.band.len * A + (s.flag v).psi s.band +
    2 * s.band.width * s.δ v) -
    2 * s.band.width * Real.log (v.abv (discr K)) - 4 * loss
theorem eventually_gain [IsGalois ℚ K] (P : Prism v.resPrime K)
    (F : Fold v.resPrime s.band) (hA : (s.flag v).w/2 ≤ A) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b) (I : Sector),
        gain s v A (F.loss P) ≤ (meet T F I A U).cap := by
  have h : ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D,
      Priced s v P b A U D m := by
    apply double_finset
    intro D _
    apply double_finset
    exact fun m _ => eventually_priced s v P hA D m
  filter_upwards [h, F.eventually_active P 2 1 one_pos] with U hp ha
  filter_upwards [hp, ha] with b price active
  simp only [Band.scale_one] at active
  intro ι u L T I
  have hd := defect_marker T (I := I) hA active.pos price
  rw [defect_inf, cap_marker, T.cap_mark active I (by decide) le_rfl, remainder,
    Nat.cast_ofNat] at hd
  rw [gain, meet]
  linear_combination hd
end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.OverlapDescent
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}
namespace FlagOverlap
open ScaledModel (overlapCoords)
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
  let i := branch v m τ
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
    ∃ Q : BProbe L I (fun _ => overlapCoords s → ModO K (v.resPrime.val ^ (e*2))),
      Q.pull (lower hd) = meet T F I A U ∧ Q.Ceil U := by
  apply exists_descend hu ((marker_ceil T hu).of_le inf_le_left) (lower hd) (surj_lower _ hd)
    (mulAll (v.resPrime.val ^ (e*2)))
  · exact le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq (kill_marker T hu hs h))
  · intro i x hx
    choose y hy using fun k => down_ker hd i (x k) (congrFun hx k)
    exact ⟨y, funext hy⟩
end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end
end
