import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Erdos.Oai14Beal.SectorTapPart01
import Conjectures.Erdos.Oai14Beal.SegrePart01
import Conjectures.Erdos.Oai14Beal.WidthPart01
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Erdos.Oai14Beal.WindowPricePart02

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Width/Reduction.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width

open Real Filter NumberField Module

variable {g : Rate}

private def ρ (g : Rate) := g.r (-2000000)

private theorem loss_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {u : ℝ} (lo : g.r 10000000 ≤ u)
    (hi : u ≤ g.r 200000000) :
    H * loss a u ≤ u * ρ g := by
  have u0 := (g.r_pos _).trans_le lo
  have e : a.η ≤ g.r (-5000000) := by
    rw [ha]
    exact g.r_strictMono.monotone (by decide)
  have eu : a.η * u ≤ g.r (-5000000) :=
    (mul_le_mul_of_nonneg_left hi a.pos.le).trans (by
      rw [ha, ← g.r_add]
      exact g.r_strictMono.monotone (by decide))
  have s : √u ≤ g.r (-5000000) * u := by
    rw [g.r_neg, le_inv_mul_iff₀ (g.r_pos _)]
    have h : g.r 5000000 ≤ √u := by
      rw [le_sqrt (g.r_pos _).le u0.le, g.r_pow]
      exact lo
    exact (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans_eq (mul_self_sqrt u0.le)
  have b : loss a u ≤ 28 * g.r (-5000000) * u := by
    calc
      _ ≤ (22 * g.r (-5000000) + 4 * g.r (-5000000)) * u + 2 * (g.r (-5000000) * u) := by
        unfold loss
        gcongr
      _ = _ := by ring
  have hr500 := g.r_pos 500000
  have hr5 := g.r_pos (-5000000)
  have c : 28 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  refine (mul_le_mul_of_nonneg_left b hH).trans ?_
  rw [← mul_assoc, mul_comm u]
  apply mul_le_mul_of_nonneg_right _ u0.le
  calc
    _ ≤ g.r 500000 * (g.r 1 * g.r (-5000000)) := by gcongr
    _ ≤ ρ g := by
      rw [← g.r_add, ← g.r_add]
      exact g.r_strictMono.monotone (by decide)

private theorem gain_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 10000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) (F : Type) [Finite F] [Nonempty F] :
    a.ω * log (Nat.card F) * (2 * n * (H - ρ g)) ≤ gain a n H (log (Nat.card F)) := by
  have h := mul_nonneg a.omega_pos.le
    (log_nonneg (show (1 : ℝ) ≤ Nat.card F by exact_mod_cast Nat.card_pos))
  rw [gain_eq, mul_sub (2 * _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (loss_bound ha hH hh lo hi) _) h

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {c : Cost K}

private theorem start_eq (P : Setup K D) :
    2 * (finrank ℚ K) * (P.leaf 0).width = log (Nat.card (Res P.aux)) := by
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [P.leaf_zero, P.S.width P.pos, start, mul_div_cancel₀ _ (by positivity),
    Nat.card_eq_fintype_card]

section
variable (P : Setup K D) {ε : ℝ} (hs : P.Static g ε)
include hs

private theorem q_lo : g.r 10000000 ≤ P.q :=
  (g.cast_n 10000000).symm.le.trans (Nat.cast_le.mpr hs.q_lo)

private theorem q_hi : (P.q : ℝ) ≤ g.r 100000000 :=
  (Nat.cast_le.mpr hs.q_hi).trans_eq (g.cast_n 100000000)

private theorem N_lo (i) : g.r 10000000 ≤ 2 * P.N i := by
  refine (q_lo P hs).trans ?_
  exact_mod_cast (show P.q ≤ 2 * P.N i from
    (Nat.le_mul_of_pos_left _ (P.L.pos i)).trans (Nat.le_mul_of_pos_left _ two_pos))

private theorem N_hi (i) : 2 * P.N i ≤ g.r 200000000 := by
  rw [Setup.N, Low.len, Nat.cast_mul]
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  have hm : (P.L.m i : ℝ) ≤ g.r 1 := (Nat.cast_le.mpr (hs.m_le i)).trans_eq (g.cast_n 1)
  have hq := q_hi P hs
  calc
    _ ≤ g.r 1 * (g.r 1 * g.r 100000000) := by gcongr
    _ ≤ _ := by
      rw [← g.r_add, ← g.r_add]
      exact g.r_strictMono.monotone (by decide)

omit hs in
private theorem absorb (t w : ℝ) (hw : 2 * (finrank ℚ K) * w ≤ g.r 600000) :
    t * 2 * (finrank ℚ K) * w - g.r (-10000) ≤ 2 * (finrank ℚ K) * w * (t - ρ g) := by
  rw [mul_sub, show t * 2 * ((finrank ℚ K) : ℝ) * w = 2 * (finrank ℚ K) * w * t by ring]
  refine sub_le_sub_left ?_ _
  exact (mul_le_mul_of_nonneg_right hw (g.r_pos _).le).trans (by
    rw [← g.r_add]
    exact g.r_strictMono.monotone (by decide))

private theorem step_absorb : 2 * (finrank ℚ K) * log D ≤ g.r 2 := by
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs.step_log two_pos.le).trans <|
    (mul_le_mul_of_nonneg_right h2 (g.r_pos _).le).trans_eq (g.r_add 1 1).symm

private theorem launch_absorb (n) (hn : n ≤ g.n 510000) :
    2 * (finrank ℚ K) * (P.leaf n).width ≤ g.r 600000 := by
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  have hn' : (n : ℝ) ≤ g.r 510000 := (Nat.cast_le.mpr hn).trans_eq (g.cast_n _)
  rw [P.width, ← P.S.width P.pos, ← P.leaf_zero, mul_add, start_eq, mul_left_comm _ (n : ℝ)]
  calc
    _ ≤ g.r 1 + n * g.r 2 := add_le_add hs.launch_log
      (mul_le_mul_of_nonneg_left (step_absorb P hs) (Nat.cast_nonneg _))
    _ ≤ g.r 510002 + g.r 510000 * g.r 2 :=
      (add_le_add) (g.r_strictMono.monotone (by decide))
        (mul_le_mul_of_nonneg_right hn' (g.r_pos _).le)
    _ ≤ _ := by
      rw [← g.r_add]
      change g.r 510002 + g.r 510002 ≤ _
      rw [← two_mul]
      refine (mul_le_mul_of_nonneg_right h2 (g.r_pos _).le).trans ?_
      rw [← g.r_add]
      exact g.r_strictMono.monotone (by decide)

variable (ha : P.angle.η = g.r (-1000000000))
include ha

private theorem total {H : ℝ} (hH : 0 ≤ H) (hh : H ≤ g.r 500000) :
    P.angle.ω * P.q * (2 * (finrank ℚ K) * log D * (H - ρ g)) ≤ P.totalGain H := by
  rw [mul_assoc (2 : ℝ) ((finrank ℚ K) : ℝ), ← P.L.log_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (gain_bound ha hH hh (N_lo P hs i) (N_hi P hs i) (P.L.k i))
  rw [Setup.N, Low.len, Nat.cast_mul]
  exact le_of_eq (by ring)

end

section
variable (hp : Pricing c) (P : Setup K D)
include hp

private def solo (n : ℕ) (t : ℝ) :=
  (P.packet (fun _ : Unit => P.leaf n)).taps 1 (fun _ => t)

private theorem solo_gain (n) {t} (ht : 0 ≤ t) :
    c (solo P n t) + P.totalGain t ≤ c (solo P (n + 1) t) := by
  let r : Run P Unit :=
    ⟨t, ht, fun _ => P.leaf n, 1, isUnit_one, fun _ => t, fun _ => le_rfl,
      fun _ => 0, t, le_rfl⟩
  have hD : D ≠ 0 := (one_pos.trans P.L.gt).ne'
  have h₂ : c (r.core + r.reserve) ≤ c r.core := by
    simpa [r, Run.core, Run.reserve] using hp.reserve r.large
      (r.large.markers r.s r.top) r.B r.h r.H r.depth_le (D ^ 2) (pow_ne_zero _ hD)
  have h := (hp.step r).trans h₂
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h
  have m {q : ℕ} (p : Packet K q Unit) : p.markers r.s r.top = 0 :=
    Finset.sum_eq_zero (fun _ _ => by simp [r])
  rw [Run.base, Run.core, m, zero_add, m, zero_add] at h
  exact h

variable {ε : ℝ} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include hs ha

private theorem solo_bound (t) (ht : 0 ≤ t) (hh : t ≤ g.r 500000) (n) :
    P.angle.ω * P.q * (2 * (finrank ℚ K) * (P.leaf n).width * (t - ρ g)) ≤ c (solo P n t) := by
  induction n with
  | zero =>
    have hlog : 0 ≤ log (Nat.card (Res P.aux)) :=
      log_nonneg (by exact_mod_cast Nat.card_pos)
    refine le_trans ?_ ((gain_le_seg _ _ ht hlog).trans (hp.launch P t ht))
    have hd : (2 : ℝ) * P.S.d = P.q := by exact_mod_cast P.S.len.symm
    refine le_trans ?_ (gain_bound ha ht hh (by rw [hd]; exact q_lo P hs)
      (by rw [hd]; exact (q_hi P hs).trans (g.r_strictMono.monotone (by decide))) _)
    rw [hd, start_eq]
    exact le_of_eq (by ring)
  | succ n ih =>
    refine le_trans ?_ ((add_le_add ih (total P hs ha ht hh)).trans (solo_gain hp P n ht))
    rw [P.leaf_succ, P.width_expand, ← mul_add, ← add_mul, ← mul_add]

private theorem good : P.family.Good c g D ε := by
  have hω := mul_nonneg P.angle.omega_pos.le (Nat.cast_nonneg P.q)
  exact {
    q_lo := hs.q_lo
    q_hi := hs.q_hi
    eta_eq := ha
    dvd_pow := P.L.dvd_delta_pow
    width_zero := hs.width_zero
    width_eq := fun n => (P.width n).trans (by
      rw [Setup.family]; dsimp; rw [P.leaf_zero, P.S.width P.pos])
    shaped := hs.shaped
    tame := hs.tame
    launch := fun n hn t ht hh =>
      (mul_le_mul_of_nonneg_left (absorb t _ (launch_absorb P hs n hn)) hω).trans
        (solo_bound hp P hs ha t ht (hh.trans (g.r_strictMono.monotone (by decide))) n)
    step := by
      intro A _ _ n B hB s top htop h hh _ _ H
      let r : Run P A := ⟨H, (g.r_pos _).le, fun a => P.leaf (n a), B, hB, h, hh, s, top, htop⟩
      refine (add_le_add le_rfl ?_).trans (hp.step r)
      rw [mul_comm _ (Fintype.card A : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (absorb H _ ((step_absorb P hs).trans
            (g.r_strictMono.monotone (by decide)))) hω).trans (total P hs ha r.nonneg le_rfl)
  }

end

theorem Pricing.eventual (hp : Pricing c) (D : ℕ) (hD : 1 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∃ F : Family K, F.Good c g D ε := by
  filter_upwards [exists_setup (K := K) hD hε, Rate.small (by norm_num : (0:ℝ) < 1/10)]
    with g h hs
  obtain ⟨a, ha⟩ := Angle.exists_angle (g.r_pos (-1000000000))
    ((g.r_strictMono.monotone (by decide)).trans hs)
  obtain ⟨P, rfl, hP⟩ := h a
  exact ⟨_, good hp P hP ha⟩

end OAI.NumberTheory.Beal.Width

end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Residue.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open NumberField Cone Filter Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I J : Sector}
variable {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]

def World.HasResidue (W : World L) (P : (fun I => Probe L I (fun _ => ModO K N)) I) (x : (fun W => World.Val W (fun _ => 𝓞 K)) W) : Prop :=
  W.Has P (fun i w => modO N (x i w))

def Probe.ScalarStable (P : (fun I => Probe L I (fun _ => ModO K N)) I) : Prop :=
  ∀ c : ModO K N, P.pull 0 (fun _ => .mulLeft c) ≤ P

theorem Probe.ScalarStable.focus {P : (fun I => Probe L I (fun _ => ModO K N)) J} (h : P.ScalarStable) (hle : J ≤ I) :
    (P.focus I 0).ScalarStable := by
  intro c
  rw [pull_focus _ _ _ hle]
  exact focus_mono hle (h c)

namespace World
variable {P Q : Probe L I (fun _ => ModO K N)} {x y : W.Val (fun _ => 𝓞 K)}

theorem HasResidue.mono (hx : W.HasResidue P x) (h : Q ≤ P) : W.HasResidue Q x :=
  Has.mono hx h

@[simp] theorem hasResidue_zero : W.HasResidue P 0 := by
  change W.Has P (fun _ _ => modO N 0)
  exact has_const ..

theorem HasResidue.add (hx : W.HasResidue P x) (hy : W.HasResidue P y) :
    W.HasResidue P (x + y) := by
  simp only [HasResidue, Pi.add_apply, map_add]
  exact Has.add hx hy

theorem HasResidue.neg (hx : W.HasResidue P x) :
    W.HasResidue P (-x) := by
  simp only [HasResidue, Pi.neg_apply, map_neg]
  exact Has.neg hx

theorem HasResidue.sub (hx : W.HasResidue P x) (hy : W.HasResidue P y) :
    W.HasResidue P (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem HasResidue.smul (hx : W.HasResidue P x) (h : P.ScalarStable) (a : 𝓞 K) :
    W.HasResidue P (a • x) := by
  simp only [HasResidue, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (has_pull.mp (Has.mono hx (h (modO N a)))).2

theorem hasResidue_sum {A : Type*} {x : A → ((fun W => World.Val W (fun _ => 𝓞 K)) W)} {s : Finset A}
    (h : ∀ a ∈ s, W.HasResidue P (x a)) :
    W.HasResidue P (∑ a ∈ s, x a) := by
  simp only [HasResidue, Finset.sum_apply, map_sum]
  exact (has_sum h).congr (.of_forall fun _ => funext fun _ => by simp only [Finset.sum_apply])

theorem hasResidue_pointwise_sum {A : Type*} {x : A → ((fun W => World.Val W (fun _ => 𝓞 K)) W)} {s : Finset A}
    (h : ∀ a ∈ s, W.HasResidue P (x a)) :
    W.HasResidue P (fun i w => ∑ a ∈ s, x a i w) := by
  simpa only [← Finset.sum_apply] using hasResidue_sum h

theorem hasResidue_mulVec {A B : Type*} [Fintype B] (hp : P.ScalarStable)
    (M : Matrix A B (𝓞 K)) (z : ∀ _ : ι, W.Ω → B → 𝓞 K) (a : A)
    (hz : ∀ b, M a b ≠ 0 → W.HasResidue P (fun i w => z i w b)) :
    W.HasResidue P (fun i w => (M *ᵥ z i w) a) := by
  refine hasResidue_pointwise_sum (x := fun b i w => M a b * z i w b) fun b _ => ?_
  by_cases h : M a b = 0
  · simp only [h, zero_mul]
    exact hasResidue_zero
  · exact (hz b h).smul hp _

theorem hasResidue_focus {P : (fun I => Probe L I (fun _ => ModO K N)) J} (hle : J ≤ I)
    (ht : W.Typed J x) :
    W.HasResidue (P.focus I 0) x ↔ W.HasResidue P x := by
  have h := has_res (x := fun i w => modO N (x i w)) (P := P.focus I 0) hle
  rw [Probe.res_focus _ _ hle, and_iff_right (ht.map _)] at h
  exact h.symm

theorem HasTapMod.hasResidue {c : Cut} {d : ℝ} {m : ℕ} {P : (fun I => Probe L I (fun _ => ModO K N)) c.J}
    (hx : W.HasTapMod c d m x) (hd : N ∣ m) (hp : P ≤ Probe.tap (up d)) :
    W.HasResidue (P.focus c.I 0) x :=
  (hx.dvd hd).send_mod.mono (Probe.focus_mono c.le hp)

theorem HasTapMod.hasResidue_exact {c : Cut} {d : ℝ} {P : (fun I => Probe L I (fun _ => ModO K N)) c.J}
    (hx : W.HasTapMod c d 0 x) (hp : P ≤ Probe.tap (up d)) :
    W.HasResidue (P.focus c.I 0) x :=
  hx.hasResidue (dvd_zero _) hp

end World

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ResidueBound.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Probe Cone Real NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

section

variable {X Y : ι → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  {I J : Sector} {W : World L}
  {p a : Plane}

lemma World.has_focus_pull_of (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    {Q : Probe L J Y} {x : W.Val X}
    (hf : W.Has (tap p : Probe L I X) x)
    (hx : W.Has (mask J p a : Probe L I X) x)
    (hy : W.Has (Q.focus I p) (fun i w => f i (x i w))) :
    W.Has ((Q.pull a f).focus I p) x := by
  refine (World.has_sup.mpr ⟨hx, (World.has_pull (f := f)).mpr ⟨hf, hy⟩⟩).mono ?_
  rw [focus_le_iff h (le_sup_of_le_right (tap_le_pull _ _ _)), res_sup _ _ h,
      res_mask _ _ h, res_pull _ _ _ h, res_focus _ _ h]
  refine Probe.le_iff.mpr ?_
  intro W z hz
  obtain ⟨h₁, h₂⟩ := World.has_sup.mp hz
  exact World.has_pull.mpr ⟨h₁, (World.has_pull.mp h₂).2⟩

variable {b : Plane}
  {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}
  {g : ∀ i, Z i → X i}

open Filter

lemma Probe.mask_upgrade (h : J ≤ I) (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (hab : ∀ r ∈ J, temp r a ≤ temp r b)
    (f : ∀ i, X i →+ Y i) (hf : ∀ᶠ i in u, Function.Surjective (f i))
    {Q : Probe L J Y} (h₀ : tap a ≤ Q) (h₁ : Q ≤ tap b) :
    ((mask (I := I) J 0 b).read g : Read L A).UB
      ((mask (I := I) J 0 a).read g ⊔
       (Q.focus I 0).read (fun i z => f i (g i z)))
      ((tap b : Probe L J X).cap a - Q.cap a) := by
  have hle : Q.pull a f ≤ tap b := by
    apply (pull_mono _ h₁).trans
    exact sup_le_iff.mp (by rw [← pull_raise _ _ hab, pull_tap]) |>.1
  have hu := read_ub hg (mask J 0 b) ((Q.pull a f).focus I 0)
  rw [← cap_pull_of_surjective f Q h₀ hf, cap, cap, sub_sub_sub_cancel_right]
  rw [mask, defect_focus _ _ _ h, defect_of_ge hle] at hu
  refine hu.mono le_rfl (Read.le_iff.mpr fun W z => ?_)
  rw [World.sees_sup, World.sees_read hg, World.sees_read hg,
    World.sees_read (by exact hg.mono fun i hi => hi.post _)]
  rintro ⟨⟨ha, hx⟩, -, hy⟩
  exact ⟨ha, World.has_focus_pull_of h f
    (World.has_tap.mpr ⟨hx.typed, ha.zero.map _⟩) hx hy⟩

end

variable {K : Type} [Field K] [NumberField K]
  {c : Cut} {Z : Type} [Finite Z] [Nonempty Z] {A : Env Z}
  {g : Z → 𝓞 K} {a b : ℝ} {M m : ℕ}

open Module

lemma Probe.cap_modO (I : Sector) (M : ℕ) [NeZero M] (a b : ℝ) :
    (Probe.tap (up b) : Probe L I (fun _ => ModO K M)).cap (up a) =
      Asymptotic.const u (I.mass * (b - a) * (finrank ℚ K * log M)) := by
  rw [cap, len_tap, len_tap, Asymptotic.mk_const, Asymptotic.mk_const, ← map_sub,
      ModO.card, Nat.cast_pow, Real.log_pow, I.dot_up, I.dot_up]
  congr 1
  ring

open Read (tapMod) in

lemma Read.tapMod_upgrade_probe (hg : A.Typed c.I g) (hab : a ≤ b)
    (hM : M ≠ 0) (hm : m ∣ M) [NeZero m]
    {Q : Probe L c.J (fun _ => ModO K m)}
    (h₀ : Probe.tap (up a) ≤ Q) (h₁ : Q ≤ Probe.tap (up b)) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ (Q.focus c.I 0).read (fun _ z => modO m (g z)))
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M)) - Q.cap (up a)) := by
  let : NeZero M := ⟨hM⟩
  have hk (y : ModO K m) : M • y = 0 := by
    obtain ⟨k, ek⟩ := hm
    rw [ek, mul_smul, ModO.smul_self]
  let f := ModO.liftAdd (modO m).toAddMonoidHom hk
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := modO_surjective y
    exact ⟨modO M x, ModO.liftAdd_modO ..⟩
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simpa only [cap_modO, f, Function.comp_apply, ModO.liftAdd_modO] using!
    (mask_upgrade (A := fun _ => A) c.le
      (.of_forall fun _ => hg.post (modO M)) (by simp [hab])
      (fun _ => f) (.of_forall fun _ => hs) h₀ h₁)

namespace Read

lemma tapMod_upgrade (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) (hm : m ∣ M) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ tapMod c b m g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * (log M - log m)))) := by
  let : NeZero m := ⟨ne_zero_of_dvd_ne_zero hM hm⟩
  rw [mul_sub _ (log M), mul_sub, map_sub, tapMod_ne_zero c b m, ← cap_modO c.J m]
  exact tapMod_upgrade_probe hg hab hM hm (Probe.tap_mono (by simp [hab])) le_rfl

lemma tapMod_grow (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M))) := by
  let : NeZero M := ⟨hM⟩
  have h := tapMod_upgrade_probe (L := L) hg hab hM dvd_rfl le_rfl
    (Probe.tap_mono (by simp [hab]))
  rw [cap_modO, sub_self, mul_zero, zero_mul, map_zero, sub_zero,
      ← mask, ← tapMod_ne_zero, sup_idem] at h
  exact h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/TapMatrix.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open NumberField Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K] {c : Cut} {d : ℝ} {m : ℕ}

lemma HasTapMod.natCast_mul {x : W.Val (fun _ => 𝓞 K)}
    (h : W.HasTapMod c d m x) (n : ℕ) :
    W.HasTapMod c d (m * n) (fun i w => (n : 𝓞 K) * x i w) where
  typed := h.typed.map _
  floor := h.floor.map _
  send φ hφ := h.send (fun i => (φ i).comp (AddMonoidHom.mulLeft n)) (by
    intro i z
    change φ i ((n : 𝓞 K) * _) = 0
    rw [← nsmul_eq_mul, ← mul_smul, mul_comm n, hφ])

variable {A B : Type} [Fintype B] {x : W.Val (fun _ => B → 𝓞 K)}

lemma hasTapMod_mulVec (M : Matrix A B (𝓞 K))
    (h : ∀ j, W.HasTapMod c d m (fun i w => x i w j)) (k : A) :
    W.HasTapMod c d m (fun i w => (M *ᵥ x i w) k) := by
  unfold mulVec dotProduct
  exact hasTapMod_pointwise_sum fun j _ => (h j).mul_left _

lemma hasTapMod_mulVec_iff [DecidableEq B] {M : Matrix B B (𝓞 K)} (hM : IsUnit M) :
    (∀ j, W.HasTapMod c d m (fun i w => (M *ᵥ x i w) j)) ↔
      ∀ j, W.HasTapMod c d m (fun i w => x i w j) := by
  refine ⟨?_, hasTapMod_mulVec M⟩
  obtain ⟨M, rfl⟩ := hM
  intro h
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using hasTapMod_mulVec (A := B) ↑M⁻¹ h

end OAI.NumberTheory.Beal.ProbeCalculus.World

end
end
end

/- OAI/NumberTheory/Beal/Width/Cross.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone

private theorem weight_lb (g : Angle) {x y r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : r ∈ g.mid) :
    (1 - g.η) / 2 ≤ (y-r)/(y-x) ∧ (1 - g.η) / 2 ≤ (r-x)/(y-x) := by
  have hxy : 0 < y - x := sub_pos.mpr <| hx.2.trans_lt (g.left_lt_right.trans_le hy.1)
  have e := g.radii (r₁ := (y-r)/(y-x)) (r₂ := (r-x)/(y-x))
    hx hy hr zero_le_one (by field_simp; ring) (by field_simp; ring)
  rw [mul_one] at e
  exact ⟨e.1.1, e.2.1⟩

theorem exists_site (g : Angle) {s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : 2 * h ≤ s + t) :
    ∃ a : Plane,
      (∀ r ∈ g.left, temp r a ≤ widen g s) ∧
      (∀ r ∈ g.right, temp r a ≤ widen g t) ∧
      ∀ r ∈ g.mid, h ≤ temp r a := by
  let X := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx : 0 < X := sub_pos.mpr (g.left.lt.trans g.left_lt_right)
  have hy : 0 < Y := sub_pos.mpr (g.left_lt_right.trans g.right.lt)
  let u : Plane := WithLp.toLp 2 ![-1/X, g.right.lo/X]
  let v : Plane := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := widen g s • u + widen g t • v
  have hws := hs.trans (le_widen g hs)
  have hwt := ht.trans (le_widen g ht)
  have e (r) : temp r a =
      widen g s * ((g.right.lo - r) / X) + widen g t * ((r - g.left.hi) / Y) := by
    simp [a, temp, u, v]
    ring
  refine ⟨a, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hwt
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hy.le)
    exact (add_le_of_nonpos_right hp).trans (mul_le_of_le_one_right hws
      ((div_le_one hx).mpr (sub_le_sub_left hr.1 _)))
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hws
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1) hx.le)
    exact (add_le_of_nonpos_left hp).trans (mul_le_of_le_one_right hwt
      ((div_le_one hy).mpr (sub_le_sub_right hr.2 _)))
  · rw [e]
    have hs' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.lo_mem g.right.lo_mem hr).1 hws
    have ht' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.hi_mem g.right.hi_mem hr).2 hwt
    refine le_trans ?_ (add_le_add hs' ht')
    linarith only [hh, widen_compensates g hs, widen_compensates g ht]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X Y : Type}

structure Side (W : World L) (g : Angle) (b : Bool) (s : ℝ)
    (x : W.Val (fun _ => X)) : Prop where
  nonneg : 0 ≤ s
  typed : W.Typed (g.side b) x
  high : W.At (up (widen g s)) x

namespace Side

variable {W : World L} {g : Angle} {b : Bool} {s t h : ℝ}
  {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)}

theorem lower (hx : Side W g b s x) (ht : 0 ≤ t) (hle : t ≤ s) : Side W g b t x :=
  ⟨ht, hx.typed, hx.high.cool (by simpa using widen_mono g hle)⟩

theorem floor (hx : Side W g b s x) : W.At 0 x := by
  simpa using (hx.lower le_rfl hx.nonneg).high

theorem all (hx : Side W g b s x) : W.Typed g.all x := hx.typed.mono (g.side_le b)

theorem combine (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (f : ∀ i, X → Y → G i) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h)) (fun i w => f i (x i w) (y i w)) := by
  obtain ⟨a, ha, hb, hc⟩ := exists_site g hx.nonneg hy.nonneg hh
  have typed := hx.all.map₂ hy.all f
  have hx' := hx.high.cool_on (b := a) hx.typed (by simpa using ha)
  have hy' := hy.high.cool_on (b := a) hy.typed (by simpa using hb)
  have site := World.has_tap.mpr ⟨typed, hx'.map₂ hy' f⟩
  rw [← Probe.focus_tap _ g.mid_le] at site
  exact (site.change_focus g.mid_le (hx.floor.map₂ hy.floor f)).mono
    (Probe.mask_mono g.mid_le (by simpa using hc))

open NumberField

theorem combine_exact (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {K : Type} [Field K] (f : X → Y → 𝓞 K) :
    W.HasTapMod g.cut h 0 (fun i w => f (x i w) (y i w)) where
  typed := hx.all.map₂ hy.all (fun _ => f)
  floor := hx.floor.map₂ hy.floor (fun _ => f)
  send φ _ := hx.combine hy hh (fun i a b => φ i (f a b))

end Side

end OAI.NumberTheory.Beal.Width

end
end
end

/- OAI/NumberTheory/Beal/Width/Pure.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

theorem up_mid {a b c : ℝ} (h : a + b = 2 * c) :
    up c = (1 - (1:ℝ)/2) • up a + ((1:ℝ)/2) • up b := by
  rw [← up_mul, ← up_mul, ← up_add]
  congr 1
  linarith

namespace Pure

variable (L) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F]

abbrev Reading := Read L (fun _ => Segre.env g n F)

def digits (h : Fin n → ℝ) : Reading L g n F :=
  Finset.univ.sup fun i : Bool × Fin n =>
    Read.tap (up (h i.2)) fun _ x => x i

def pair (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) : Reading L g n F :=
  digits L g n F h ⊔
  Finset.univ.sup fun r =>
    (Probe.mask (I := g.all) g.mid 0 (up (k r))).read fun _ x => Segre.coeff x r

variable {L g n F} {x : W.Val (fun _ => Bool × Fin n → F)}
  {h : Fin n → ℝ} {k : Fin (2*n-1) → ℝ}

theorem sees_digits (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (digits L g n F h) x ↔ ∀ i : Bool × Fin n,
      W.At (up (h i.2)) (fun j w => x j w i) := by
  simp only [digits, World.sees_finset_sup, World.sees_tap, Finset.mem_univ, forall_true_left,
    hx, true_and]

theorem sees_pair (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (pair L g n F h k) x ↔
      (∀ i : Bool × Fin n, W.At (up (h i.2)) (fun j w => x j w i)) ∧
      ∀ r, W.Has (Probe.mask (I := g.all) g.mid 0 (up (k r))) (fun j w => Segre.coeff (x j w) r) := by
  simp only [pair, World.sees_sup, sees_digits hx, World.sees_finset_sup, Finset.mem_univ,
    forall_true_left, World.sees_read (Segre.typed_output _), hx, true_and]

theorem interp_digits {p q : Fin n → ℝ} (e : ∀ i, p i + q i = 2 * h i) :
    Read.Interp (1/2) (digits L g n F p) (digits L g n F q) (digits L g n F h) :=
  Read.interp_finset_sup fun i _ => Read.interp_tap _ (up_mid (e i.2))

variable (L g n F)

theorem cost_digits (hh : ∀ i, 0 ≤ h i) :
    (digits L g n F h).cost =
      Asymptotic.const u (∑ i : Bool × Fin n, h i.2 * g.ω * Real.log (Nat.card F)) := by
  let A (i : Bool × Fin n) (_ : ι) := Env.atom (g.side i.1) F
  let d (i) : Read L (A i) := Read.tap (up (h i.2)) (fun _ => id)
  have he : digits L g n F h = Read.pi d := by
    refine Read.ext fun W x hx => ?_
    have hx' := World.assigns_pi.mp hx
    simp only [sees_digits hx, World.sees_pi, d, World.sees_tap, A, hx', true_and, id_eq]
  rw [he, Read.pi_cost, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d A
  rw [Read.cost_tap_id_atom_up (hh i.2), Angle.mass_side, mul_comm g.ω]

private theorem raise_le (c H : ℝ) (hc : 0 ≤ c) :
    (Segre.taps L g n F H).raise c ≤ pair L g n F (fun _ => c) (fun _ => c + H) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hi, ho⟩ := (sees_pair hx.assigns).mp hx
  have hs : (W.shift (-up c)).Assigns (fun _ => Segre.env g n F) x := by
    rw [World.assigns_shift_iff hx.assigns, neg_neg, World.at_pi]
    exact hi
  rw [World.sees_raise hc, Segre.taps, Segre.sees_outputs]
  refine ⟨hs, fun r => ?_⟩
  have hr := (World.has_shift (a := -up c)).mpr (ho r)
  rw [Probe.shift_mask _ _ _ g.mid_le, up_add, add_comm (up c), add_neg_cancel_right] at hr
  exact hr.change_focus g.mid_le (hs.zero.map fun _ y => Segre.coeff y r)

private theorem cost_rev_le (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) :
    (pair L g n F (fun i => h i.rev) (fun r => k r.rev)).cost ≤
      (pair L g n F h k).cost := by
  let f : (Bool × Fin n → F) → (Bool × Fin n → F) := fun x i => x (i.1, i.2.rev)
  have inv : Function.Involutive f := fun x => funext fun i => by simp [f]
  let A (_ : ι) := Segre.env g n F
  have he (j) : (A j).Local (A j) f := fun _ _ _ h i => h (i.1, i.2.rev)
  have hi (j) : (A j).IsIso (A j) inv.toPerm := fun _ x y =>
    ⟨fun h => he j h, fun h => by simpa only [inv x, inv y] using (he j (x := f x) (x' := f y) h)⟩
  refine le_trans (Read.cost_mono ?_)
    (Read.cost_comap (Eventually.of_forall hi) (pair L g n F h k)).le
  refine Read.le_iff.mpr fun W x hx => (sees_pair hx.assigns).mpr ?_
  have hx' := ((World.sees_comap (Eventually.of_forall he)).mp hx).2
  obtain ⟨hi, ho⟩ := (sees_pair hx'.assigns).mp hx'
  exact ⟨fun i => by simpa [f] using hi (i.1, i.2.rev),
    fun r => by simpa only [f, coeff_rev, Fin.rev_rev] using ho r.rev⟩

def plus (H : ℝ) : Reading L g n F :=
  pair L g n F (fun i => ig n H i) (fun r => og n H H r)

theorem val_le (sat : Segre.Saturated L) {H : ℝ} (hH : 0 ≤ H) :
    Asymptotic.const u (val g n H (Real.log (Nat.card F))) ≤ (plus L g n F H).cost := by
  let p (i : Fin n) := ig n H i
  let t (r : Fin (2*n-1)) := og n H H r
  let hi := plus L g n F H
  let rev := pair L g n F (fun i => p i.rev) (fun r => t r.rev)
  let c := center n H
  let mid := pair L g n F (fun _ => c) (fun _ => c + H)
  have hc : 0 ≤ c := center_nonneg hH n
  have interp : Read.Interp (1/2) hi rev mid :=
    (interp_digits (ig_rev H)).sup <| Read.interp_finset_sup fun r _ =>
      Read.interp_read_mask (Segre.typed_output _) g.mid_le (up_mid (og_rev H H r))
  have hcost : mid.cost ≤ hi.cost := by
    calc
      _ ≤ _ := interp.cost ⟨by norm_num, by norm_num⟩
      _ ≤ (1 - (1:ℝ)/2) • hi.cost + ((1:ℝ)/2) • hi.cost := add_le_add le_rfl <|
        smul_le_smul_of_nonneg_left (cost_rev_le L g n F p t) (by norm_num)
      _ = hi.cost := by rw [← add_smul, sub_add_cancel, one_smul]
  refine le_trans ?_ ((Read.cost_mono (raise_le L g n F c H hc)).trans hcost)
  rw [Read.cost_raise _ hc, val, map_add]
  refine add_le_add (sat g n F H hH) (le_of_eq ?_)
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up hc, Angle.mass_side, ← map_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, c]
  congr 1
  ring

end Pure

end OAI.NumberTheory.Beal.Width

end
end
end

/- OAI/NumberTheory/Beal/Width/Prefixes.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

namespace Setup
variable (P)

abbrev CO (i : P.L.ι) := Fin (2 * P.N i - 1)

def inp (s : ℝ) (i : P.L.ι) (j : Fin (P.N i)) :=
  widen P.angle (ig (P.N i) s j)

def bump (H : ℝ) (i : P.L.ι) (j : Fin (P.N i)) :=
  cap P.angle (P.N i) H j

end Setup

namespace Run

def ori (z : r.large.Assign) : r.old.Assign := fun a b => (z a b).1

def digits (a : A) (i : P.L.ι) (z : r.large.Assign)
    (j : Bool × Fin (P.N i)) : P.L.k i :=
  (z a j.1).2 i j.2

def pfx (a : A) (i : P.L.ι) (k : P.CO i) (z : r.large.Assign) :=
  P.L.clip i (k.val / P.q) (r.large.out a (P.slot k) z)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

def mask {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (s : ℝ) (i : P.L.ι) (k : P.CO i) : Probe L P.angle.all G :=
  Probe.mask P.angle.mid 0 (up (og (P.N i) s r.H k))

variable (W : World L) (x : W.Val (fun _ => r.large.Assign))

def Given (h : ∀ i, Fin (P.N i) → ℝ) : Prop :=
  ∀ a i (j : Bool × Fin (P.N i)),
    W.At (up (h i j.2)) (fun z w => r.digits a i (x z w) j)

def Prefixes (s : ℝ) : Prop :=
  ∀ a i k, W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w))

structure Loaded (s : ℝ) : Prop where
  ax : W.Assigns (fun _ => r.large.env) x
  high : r.H ≤ s
  given : r.Given W x (P.inp s)

variable {r W x} {s : ℝ}

private theorem typed
    (hx : W.Assigns (fun _ => r.large.env) x)
    (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    W.Typed (P.angle.side b) (fun z w => f (x z w a b)) :=
  hx.typed (.of_forall fun _ => (r.large.typed_proj a b).post f)

private theorem has_sum {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)}
    {J : Type} [Fintype J] {f : J → W.Val (fun _ => Y)}
    (hf : ∀ j, W.Has T (f j)) :
    W.Has T (fun i w => ∑ j, f j i w) := by
  simpa only [← Finset.sum_apply] using
    World.has_sum (d := Finset.univ) fun j _ => hf j

private theorem has_iff_of_sub {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)}
    {f g : W.Val (fun _ => Y)} (h : W.Has T (f - g)) :
    W.Has T f ↔ W.Has T g :=
  ⟨fun hf => by simpa using hf.sub h, fun hg => by simpa using h.add hg⟩

namespace Loaded
variable (h : r.Loaded W x s)
include h

theorem nonneg : 0 ≤ s := r.nonneg.trans h.high

theorem bottom (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    Side W P.angle b 0 (fun z w => f (x z w a b)) where
  nonneg := le_rfl
  typed := typed h.ax a b f
  high := by rw [widen_zero, up_zero]; exact h.ax.zero.map (fun _ y => f (y a b))

theorem low (a : A) (b : Bool) {Y : Type} (f : P.L.Digits P.q → Y) :
    Side W P.angle b (2 * r.H) (fun z w => f (x z w a b).2) where
  nonneg := mul_nonneg two_pos.le r.nonneg
  typed := typed h.ax a b (fun y => f y.2)
  high := by
    have hw : W.At (up (widen P.angle (2 * r.H))) (fun z w => (x z w a b).2) := by
      refine World.at_pi.mpr fun i => World.at_pi.mpr fun j => (h.given a i (b, j)).cool ?_
      simp only [temp_up]
      exact fun _ => widen_mono _ ((by gcongr; exact h.high : 2 * r.H ≤ 2 * s).trans
        (ig_lb h.nonneg j))
    exact hw.map (fun _ => f)

private theorem part (a : A) (i : P.L.ι) (b : Bool) (d : P.Idx i) :
    Side W P.angle b (ig (P.N i) s (P.deg d)) (fun z w =>
      P.term i ((r.l a).sig (x z w a b).1) (x z w a b).2 d) := by
  cases d with
  | inr j =>
    rw [Setup.deg, ig_high (Nat.le_add_right ..)]
    exact h.bottom a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inr j))
  | inl j =>
    exact ⟨ig_nonneg h.nonneg ..,
      typed h.ax a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inl j)),
      (h.given a i (b, j)).map (fun _ p => P.L.δ ^ (j.val / P.q) * P.L.rep i p)⟩

theorem prefix_iff (a : A) (i : P.L.ι) (k : P.CO i) :
    W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w)) ↔
      W.Has (r.mask s i k) (fun z w => Segre.coeff (r.digits a i (x z w)) k) := by
  let ins := P.L.insertLast i (k.val / P.q)
  refine Iff.trans (b := W.Has (r.mask s i k)
    (fun z w => ins (Segre.coeff (r.digits a i (x z w)) k))) (has_iff_of_sub ?_)
    ⟨World.has_mask_of_injective P.angle.mid_le (fun _ => ins)
        (.of_forall fun _ => P.L.insertLast_inj ..), fun hy =>
      hy.mask_map P.angle.mid_le (fun _ => ins)⟩
  let X z w b := (r.l a).sig (x z w a b).1
  let Z z w b := (x z w a b).2
  let c (d e : P.Idx i) z w :=
    if 2 * wo (P.N i) k < wi (P.N i) (P.deg d) + wi (P.N i) (P.deg e) then
      P.L.clip i (k.val / P.q) (P.contrib i (X z w false) (X z w true)
        (Z z w false) (Z z w true) k d e)
    else 0
  suffices W.Has (r.mask s i k) (fun z w => ∑ d, ∑ e, c d e z w) by
    refine this.congr (.of_forall fun z => funext fun w => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    exact (P.carry i (X z w) (Z z w) k k.isLt).symm
  refine has_sum fun d => has_sum fun e => ?_
  unfold c
  split
  · rename_i hh
    exact (h.part a i false d).combine (h.part a i true e)
      (correction_le h.nonneg h.high hh)
      (fun _ u v => P.L.clip _ _ (twist P.stage (P.slot k) (P.slot (P.deg d))
        (P.slot (P.deg e)) * (u * v)))
  · exact World.has_zero

end Loaded

theorem of_bump (hx : W.Assigns (fun _ => r.large.env) x)
    (hb : r.Given W x (P.bump r.H)) :
    r.Loaded W x (2 * r.H) ∧ r.Prefixes W x (2 * r.H) := by
  have hl : r.Loaded W x (2 * r.H) := by
    refine ⟨hx, by linarith [r.nonneg], fun a i j => (hb a i j).cool fun _ => ?_⟩
    rw [temp_up, temp_up]
    exact le_cap _ r.nonneg ..
  refine ⟨hl, fun a i k => (hl.prefix_iff ..).mpr ?_⟩
  have side (b) (j : Fin (P.N i)) :
      Side W P.angle b (ig (P.N i) (2 * r.H) j + r.H)
        (fun z w => r.digits a i (x z w) (b, j)) :=
    ⟨add_nonneg (ig_nonneg hl.nonneg ..) r.nonneg,
      typed hx a b (fun y => y.2 i j), hb a i (b, j)⟩
  unfold Segre.coeff
  refine has_sum fun d => has_sum fun e => ?_
  split
  · rename_i he
    exact (side false d).combine (side true e)
      (by rw [← he, leading_eq]) (fun _ => (· * ·))
  · exact World.has_zero

end Run

end OAI.NumberTheory.Beal.Width

end
end
end

/- OAI/NumberTheory/Beal/Width/Core.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] {r : Run P A}
variable {v : FinPlace K} {L : ScaledModel v 0} {W : World L.series}

namespace Run

variable {x : W.Val (fun _ => r.large.Assign)}

theorem prefixes_zero (hx : W.Sees (r.reserve.read L) x) : r.Prefixes W x 0 := by
  intro a i k
  have hp := (r.large.sees_taps.mp hx).2
  have ho : W.HasTapMod P.angle.cut r.H (D ^ 2)
      (fun z w => r.large.out a (P.slot k) (x z w)) :=
    (World.hasTapMod_mulVec_iff (x := fun z w a => r.large.out a (P.slot k) (x z w))
      r.unit).mp (fun a => hp a (P.slot k)) a
  rw [mask, og_zero]
  apply ho.send (fun _ => (P.L.clip i (k.val / P.q)).toAddMonoidHom)
  intro _ _
  rw [map_nsmul, nsmul_eq_mul, P.L.prefix_char, zero_mul]
  rw [Nat.div_lt_iff_lt_mul P.pos, mul_assoc]
  exact k.isLt.trans_le (Nat.sub_le ..)

include P in
private theorem D_ne : (D : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt P.L.gt)

namespace Loaded
variable {s : ℝ} (h : r.Loaded W x s)
include h

private theorem out_sub {t : ℝ} (ht : t ≤ r.H) (a : A) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w =>
      r.large.out a j (x z w) - (D : 𝓞 K) ^ 2 * r.old.out a j (r.ori (x z w))) := by
  have first := (h.bottom a false (fun y => (r.l a).sig y.1)).combine_exact
    (h.low a true P.L.signal) (h := t) (by linarith) (fun u v => (D : 𝓞 K) * P.stage.gate u v j)
  have second := (h.low a false P.L.signal).combine_exact
    (h.bottom a true (r.large.leaf a).sig) (h := t) (by linarith)
    (fun u v => P.stage.gate u v j)
  refine (first.add second).congr (.of_forall fun z => funext fun w => ?_)
  rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
  exact (P.gate_mix ((r.l a).sig _) ((r.l a).sig _) _ _ j).symm

private theorem row_iff {t : ℝ} (ht : t ≤ r.H) (u : A → 𝓞 K) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w => r.large.row u j (x z w)) ↔
      W.HasTapMod P.angle.cut t 0 (fun z w => r.old.row u j (r.ori (x z w))) := by
  let d := (D : 𝓞 K) ^ 2
  let p := fun z w => r.large.row u j (x z w)
  let q := fun z w => d * r.old.row u j (r.ori (x z w))
  have hs : W.HasTapMod P.angle.cut t 0 (p - q) := by
    refine (World.hasTapMod_pointwise_sum (s := Finset.univ) fun a _ =>
      (h.out_sub ht a j).mul_left (u a)).congr (.of_forall fun z => funext fun w => ?_)
    simp only [Pi.sub_apply, p, q, d, Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) ?_
    ⟨fun hq => hq.of_mul (pow_ne_zero _ (D_ne (P := P))), fun hy => hy.mul_left d⟩
  change W.HasTapMod _ _ _ p ↔ _
  exact ⟨fun hp => by simpa using hp.sub hs, fun hq => by simpa using hs.add hq⟩

variable [L.WindowLaws]

private theorem realizesProfile_iff (a : A) (b : Bool) (j : Fin P.q) (σ : K ≃ₐ[ℚ] K)
    (I : Band) :
    L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.large.sig a b j (x z w)) ↔
      L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.old.sig a b j (r.ori (x z w))) := by
  let new := fun z w => σ • r.large.sig a b j (x z w)
  let old := fun z w => σ • r.old.sig a b j (r.ori (x z w))
  let y := (D : 𝓞 K) • old
  let c := Cut.full (P.angle.side b)
  let f := I.up 0 r.top
  have e : new - y = (fun z w => σ • P.L.signal (x z w a b).2 j) := by
    funext z w
    let o := r.old.sig a b j (r.ori (x z w))
    change σ • ((D : 𝓞 K) * o + _) - (D : 𝓞 K) * σ • o = _
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, smul_add, smul_comm σ D, add_sub_cancel_left]
  have hs : L.RealizesProfile W c f (new - y) := by
    rw [e]
    have hl := h.low a b (fun g => σ • P.L.signal g j)
    refine ScaledModel.RealizesProfile.up_of_exact (World.hasTapMod_of_at hl.typed hl.floor hl.high
      (fun _ _ => ?_)) I
    rw [temp_up]
    exact (r.top_le.trans (by linarith [r.nonneg])).trans
      (le_widen _ (show 0 ≤ 2 * r.H by linarith [r.nonneg]))
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  refine Iff.trans (b := L.RealizesProfile W c f y)
    ⟨fun hn => by simpa using hn.sub hs, fun hy => by simpa using hs.add hy⟩ ?_
  have nn (u) : 0 ≤ f u := by
    by_cases hu : u ∈ I
    · rw [show f u = _ from I.up_of_mem 0 r.top hu]
      exact le_max_left ..
    · exact (I.up_of_notMem 0 r.top hu).ge
  have hr : Profile.Radial 0 f := (I.window_up ..).toRadial
  unfold y
  rw [ScaledModel.RealizesProfile.smul_iff hr (D_ne (P := P))]
  simp [nn]

theorem core_iff :
    W.Sees (r.core.read L) x ↔ W.Sees (r.base.read L) (fun z w => r.ori (x z w)) := by
  have hx : W.Assigns (fun _ => r.old.env) (fun z w => r.ori (x z w)) :=
    h.ax.map (.of_forall fun _ _ _ _ e a b hr => congrArg Prod.fst (e a b hr))
  rw [base, core, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup]
  refine and_congr ?_ ?_
  · rw [Packet.sees_markers, Packet.sees_markers, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun b => forall_congr' fun j => h.realizesProfile_iff a b j _ _
  · rw [Packet.sees_taps, Packet.sees_taps, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun j => h.row_iff (r.depth_le a) _ j

end Loaded

end Run

end OAI.NumberTheory.Beal.Width

end
end
end

/- OAI/NumberTheory/Beal/Width/Step.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice Filter

namespace Run

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

variable {v : FinPlace K} (L : ScaledModel v 0) {W : World L.series}
variable {x : W.Val (fun _ => r.large.Assign)}

abbrev Request := Read L.series (fun _ => r.large.env)

def path (s : ℝ) : r.Request L :=
  r.core.read L ⊔
    ((Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun j : Bool × Fin (P.N i) =>
        Read.tap (up (P.inp s i j.2)) fun _ x => r.digits a i x j) ⊔
    (Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun k => (r.mask s i k).read (fun _ => r.pfx a i k)))

theorem pfx_typed (a i k) : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all (r.pfx a i k) :=
  .of_forall fun _ => r.large.typed _

theorem interp_path :
    Read.Interp (1/2) (r.path L 0) (r.path L (2 * r.H)) (r.path L r.H) := by
  refine (Read.interp_refl _ _).sup (.sup ?_ ?_)
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_tap _
        (up_mid (by unfold Setup.inp widen ig; ring))
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_read_mask (r.pfx_typed L ..)
        P.angle.mid_le (up_mid (by unfold og; ring))

theorem sees_path {s : ℝ} (hx : W.Assigns (fun _ => r.large.env) x) :
    W.Sees (r.path L s) x ↔ W.Sees (r.core.read L) x ∧
      r.Given W x (P.inp s) ∧ r.Prefixes W x s := by
  simp only [path, World.sees_sup, World.sees_finset_sup, Finset.mem_univ, forall_true_left,
    World.sees_tap, World.sees_read (r.pfx_typed L ..), hx, true_and]
  rfl

def separate : r.large.Assign ≃
    r.old.Assign × (A → ∀ i, Bool × Fin (P.N i) → P.L.k i) where
  toFun x := (r.ori x, fun a i => r.digits a i x)
  invFun x a b := (x.1 a b, fun i j => x.2 a i (b, j))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev sepEnv := r.old.env.prod (Env.pi fun _ : A =>
  Env.pi fun i => Segre.env P.angle (P.N i) (P.L.k i))

theorem iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  refine ⟨fun h => ⟨fun a b hr => congrArg Prod.fst (h a b hr),
    fun a i j hr => congrArg (fun z => z.2 i j.2) (h a j.1 hr)⟩, ?_⟩
  exact fun h a b hr => Prod.ext (h.1 a b hr)
    (funext fun i => funext fun j => h.2 a i (b, j) hr)

theorem assigns_digits (hx : W.Assigns (fun _ => r.large.env) x) (a i) :
    W.Assigns (fun _ => Segre.env P.angle (P.N i) (P.L.k i))
      (fun z w => r.digits a i (x z w)) :=
  hx.map (.of_forall fun _ _ _ _ h => (r.iso.local h).2 a i)

def independent (T : ∀ i, Pure.Reading L.series P.angle (P.N i) (P.L.k i)) :
    r.Request L :=
  ((r.base.read L).prod (Read.pi fun _ : A => Read.pi T)).comap (fun _ => r.separate)

theorem cost_independent (T) :
    (r.independent L T).cost =
      (r.base.read L).cost + ∑ _a : A, ∑ i, (T i).cost := by
  rw [independent, Read.cost_comap (.of_forall fun _ => r.iso),
    Read.prod_cost, Read.pi_cost]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Read.pi_cost T)

theorem sees_independent (hx : W.Assigns (fun _ => r.large.env) x) (T) :
    W.Sees (r.independent L T) x ↔
      W.Sees (r.base.read L) (fun z w => r.ori (x z w)) ∧
      ∀ a i, W.Sees (T i) (fun z w => r.digits a i (x z w)) := by
  rw [independent, World.sees_comap (.of_forall fun _ => r.iso.local),
    and_iff_right hx, World.sees_prod, World.sees_pi]
  simp only [World.sees_pi]
  rfl

theorem left : r.path L 0 ≤ (r.core + r.reserve).read L := by
  rw [Test.read_add]
  refine Read.le_iff.mpr fun W x hx => ?_
  have h := World.sees_sup.mp hx
  refine (r.sees_path L hx.assigns).mpr ⟨h.1, fun a i j => ?_, prefixes_zero h.2⟩
  rw [Setup.inp, ig_zero, widen_zero, up_zero]
  exact hx.assigns.zero.map (fun _ x => r.digits a i x j)

variable [L.WindowLaws]

theorem middle :
    r.independent L (fun _ => Pure.plus L.series _ _ _ r.H) ≤ r.path L r.H := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hc, hd, hp⟩ := (r.sees_path L hxa).mp hx
  have h : r.Loaded W x r.H := ⟨hxa, le_rfl, hd⟩
  refine (r.sees_independent L hxa _).mpr ⟨h.core_iff.mp hc,
    fun a i => (Pure.sees_pair (r.assigns_digits L hxa a i)).mpr
      ⟨fun j => ?_, fun k => (h.prefix_iff a i k).mp (hp a i k)⟩⟩
  exact (hd a i j).cool fun _ => by
    rw [temp_up, temp_up]
    exact le_widen _ (ig_nonneg r.nonneg ..)

theorem right :
    r.path L (2 * r.H) ≤
      r.independent L (fun i => Pure.digits L.series _ _ _ (P.bump r.H i)) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hb, ht⟩ := (r.sees_independent L hxa _).mp hx
  obtain ⟨h, hp⟩ := of_bump hxa
    (fun a i => (Pure.sees_digits (r.assigns_digits L hxa a i)).mp (ht a i))
  exact (r.sees_path L hxa).mpr ⟨h.core_iff.mpr hb, h.given, hp⟩

omit [L.WindowLaws] in
private theorem twice {x y z : Asymptotic L.U}
    (h : y ≤ (1 - (1:ℝ)/2) • x + ((1:ℝ)/2) • z) :
    y + y - z ≤ x := by
  rw [sub_le_iff_le_add]
  refine (add_le_add h h).trans_eq ?_
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  norm_num

theorem step (sat : Segre.Saturated L.series) :
    (r.base.read L).cost + Asymptotic.const L.U (Fintype.card A * P.totalGain r.H) ≤
      ((r.core + r.reserve).read L).cost := by
  have h := twice L (((r.interp_path L).mono (r.left L) (r.right L) (r.middle L)).cost
    ⟨by norm_num, by norm_num⟩)
  rw [cost_independent, cost_independent, add_add_add_comm, add_sub_add_comm,
    (add_sub_cancel_right)] at h
  refine le_trans (add_le_add le_rfl ?_) h
  rw [show Fintype.card A * P.totalGain r.H = ∑ _a : A, ∑ i,
    gain P.angle (P.N i) r.H (Real.log (Nat.card (P.L.k i))) by simp [Setup.totalGain]]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => ?_
  rw [gain, two_mul, map_sub, map_add]
  have hp := Pure.val_le L.series P.angle (P.N i) (P.L.k i) sat r.nonneg
  exact sub_le_sub (add_le_add hp hp) (Pure.cost_digits _ _ _ _
    (h := P.bump r.H i) (fun j => cap_nonneg _ r.nonneg _ j)).le

end Run

end OAI.NumberTheory.Beal.Width

end
end

/- OAI/NumberTheory/Beal/Width/Result.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal

theorem Angle.cut_J (g : Angle) : g.cut.J = g.mid := rfl

theorem WindowPrice.Tap.ext {K X : Type} [Field K] {A : Cone.Env X}
    {a b : WindowPrice.Tap K A} (h : a.cut = b.cut) (i : a.x = b.x) (j : a.m = b.m) : a = b := by
  cases a; cases b; simp_all

end OAI.NumberTheory.Beal
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {K : Type} [Field K] [NumberField K]

namespace Setup

variable {D : ℕ} (P : Setup K D)
variable {v : FinPlace K} (L : ScaledModel v 0)

def solo := P.packet (fun _ : Unit => P.S.leaf)

def reshape : P.solo.Assign ≃ (Bool × Fin P.S.d → Res P.aux) where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y (b,j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reshape_iso :
    P.solo.env.IsIso (Segre.env P.angle P.S.d (Res P.aux)) P.reshape :=
  fun _ _ _ => ⟨fun h i hi => congrFun (h () i.1 hi) i.2, fun h _ b hb =>
    funext fun j => h (b,j) hb⟩

theorem launch_row (k : Fin P.q) (x : P.solo.Assign) :
    Res.red P.aux (P.solo.row ((1 : Matrix Unit Unit (𝓞 K)) ()) k x) =
      Segre.coeff (P.reshape x) k := by
  simp [Packet.row]
  exact P.launch_red (P.reshape x) k

theorem launch (sat : Segre.Saturated L.series) (t : ℝ) (ht : 0 ≤ t) :
    Asymptotic.const L.U (seg P.angle P.S.d t (Real.log (Nat.card (Res P.aux)))) ≤
      ((P.solo.taps 1 (fun _ => t)).read L).cost := by
  refine (sat P.angle P.S.d (Res P.aux) t ht).trans ?_
  rw [← Read.cost_comap (.of_forall fun _ => P.reshape_iso)]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  obtain ⟨hx, hp⟩ := P.solo.sees_taps.mp hx
  rw [World.sees_comap (.of_forall fun _ => P.reshape_iso.local),
    Segre.taps, Segre.sees_outputs]
  refine ⟨hx, hx.map (.of_forall fun _ => P.reshape_iso.local), fun k => ?_⟩
  let j : Fin P.q := ⟨k, k.isLt.trans_le ((Nat.sub_le ..).trans P.S.len.ge)⟩
  exact ((hp () j).send_exact (fun _ => (Res.red P.aux).toAddMonoidHom)).congr
    (.of_forall fun _ => funext fun _ => P.launch_row j _)

end Setup

variable {q : ℕ} {A : Type} [Fintype A]

theorem reserve [Profiles] (C : WindowPrice.PriceSystem K)
    (P : Packet K q A) (base : Test K P.env)
    (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
    (m : ℕ) (hm : m ≠ 0) :
    C.C.cost (base + P.taps B h + P.taps B (fun _ => H) m) ≤ C.C.cost (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m)) := by
  refine C.C_transfer.cost_le_of_ub fun L => ?_
  let c (a : A) := P.angle.cut.J.mass * (H - h a) * (Module.finrank ℚ K * Real.log m)
  have e : P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))
      = ∑ a, ∑ _i : Fin q, c a := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      c, Angle.cut_J, Angle.mass_mid]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Test.read_add, Test.read_add, e]
  have grow : ((P.taps B (fun _ => H) m).read L).UB ((P.taps B h m).read L)
      (Asymptotic.const L.U (∑ a, ∑ _i : Fin q, c a)) := by
    simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap, map_sum]
    exact Read.ub_finset_sup fun a _ => Read.ub_finset_sup fun i _ =>
      Read.tapMod_grow (c := P.angle.cut) (P.typed_row (B a) i) (hh a) hm
  refine (grow.sup_left _).mono le_rfl (sup_le le_rfl (le_sup_of_le_right ?_))
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hx, hp⟩ := P.sees_taps.mp hx
  exact P.sees_taps.mpr ⟨hx, fun a i => (hp a i).dvd (dvd_zero _)⟩

theorem pricing [Profiles] (C : WindowPrice.PriceSystem K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    Pricing C.C.cost where
  launch P t ht := by
    refine TestPrice.transferLE C.C_transfer' (fun oracle => seg P.angle P.S.d t (Real.log ↑(Nat.card (Res P.aux)))) (fun oracle => oracle.cost ((P.packet fun x => P.S.leaf).taps 1 fun x => t)) (TestPrice.Aff.const (seg P.angle P.S.d t (Real.log ↑(Nat.card (Res P.aux))))) (TestPrice.Aff.cost ((P.packet fun x => P.S.leaf).taps 1 fun x => t)) ?_
    rintro ⟨L, hL⟩
    refine Unbill.le (Unbill.refl L.U (seg P.angle P.S.d t (Real.log ↑(Nat.card (Res P.aux))))) (ScaledModel.const_testPrice L ((P.packet fun x => P.S.leaf).taps 1 fun x => t)) ?_
    exact P.launch L (sat L hL) t ht
  step := by
    intro Dstep Pstep Astep _ _ r
    refine TestPrice.transferLE C.C_transfer' (fun oracle => oracle.cost r.base + ↑(Fintype.card Astep) * Pstep.totalGain r.H) (fun oracle => oracle.cost (r.core + r.reserve)) (TestPrice.Aff.add (id (TestPrice.Aff.cost r.base)) (id (TestPrice.Aff.const (↑(Fintype.card Astep) * Pstep.totalGain r.H)))) (TestPrice.Aff.cost (r.core + r.reserve)) ?_
    rintro ⟨L, hL⟩
    refine Unbill.le (Unbill.add (ScaledModel.const_testPrice L r.base) (Unbill.refl L.U (↑(Fintype.card Astep) * Pstep.totalGain r.H))) (ScaledModel.const_testPrice L (r.core + r.reserve)) ?_
    exact r.step L (sat L hL)
  reserve := reserve C

namespace Slices
open scoped Kronecker

variable {J : Type} [Fintype J]
variable (P : Packet K q (A × J))

def assemble : (∀ j, (P.slice j).Assign) ≃ P.Assign where
  toFun x a := x a.2 a.1
  invFun x j a := x (a,j)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField K] in
theorem iso : (Env.pi fun j => (P.slice j).env).IsIso P.env (assemble P) :=
  fun _ _ _ => ⟨fun h a => h a.2 a.1, fun h j a => h (a,j)⟩

omit [NumberField K] in
theorem proj (j) :
    (Env.pi fun j => (P.slice j).env).Local (P.slice j).env (fun x => x j) :=
  fun _ _ _ h => h j

theorem markers (s : A → Multiset (Slot K)) (top : ℝ) :
    (P.markers (fun a => s a.1) top).pull (iso P).local =
      ∑ j, ((P.slice j).markers s top).pull (proj P j) := by
  simp only [Packet.markers, Fintype.sum_prod_type_right, Packet.marker,
    map_sum, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, map_sum, Test.win, Test.pull_run]
  rfl

omit [NumberField K] in
theorem taps [DecidableEq J] (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) :
    (P.taps (B ⊗ₖ 1) (fun a => h a.1) m).pull (iso P).local =
      ∑ j, ((P.slice j).taps B h m).pull (proj P j) := by
  simp only [Packet.taps, Fintype.sum_prod_type_right, Packet.tap,
    map_sum, Test.tap, Test.pull_run, Cmd.pull]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => congrArg (fun t => Test.run (.tap t) (h a))
      (Tap.ext rfl (funext fun x => ?_) rfl)
  simp only [Tap.pull, Packet.rowTap, Function.comp_apply, Packet.row,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

theorem price [Profiles] (C : WindowPrice.PriceSystem K)
    {t : Test K P.env} {s : ∀ j, Test K (P.slice j).env}
    (e : t.pull (iso P).local = ∑ j, (s j).pull (proj P j)) :
    C.C.cost t = ∑ j, C.C.cost (s j) := by
  rw [← C.C_transfer.cost_iso (iso P) t, e]
  exact C.C_transfer.cost_pi s

end Slices

theorem of_saturated [Profiles] (C : WindowPrice.PriceSystem K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    API C.C.cost where
  slice P s top B h :=
    Slices.price P C (by simp only [map_add, Slices.markers, Slices.taps,
      Finset.sum_add_distrib])
  slice_reserve P s top B h H m := by
    apply Slices.price P C
    simp only [map_add, Slices.markers, Slices.taps, Finset.sum_add_distrib]
    rw [Slices.taps P B (fun _ => H)]
  reserve := reserve C
  eventual := (pricing C sat).eventual

end OAI.NumberTheory.Beal.Width

end
end
