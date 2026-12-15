import Conjectures.Erdos.Oai14Beal.JetBoundsPart02
import Conjectures.Erdos.Oai14Beal.JetBoundsPart03
import Conjectures.Erdos.Oai14Beal.JetsPart02
import Conjectures.Erdos.Oai14Beal.JetsPart03
import Conjectures.Erdos.Oai14Beal.ProfilePart03

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/JetBounds/Clear.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/Envelope.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/Mark.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/Savings.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/Leaf.lean -/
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

variable [Profiles] {s : Spectral.Input K} {F : Fold v.resPrime s.band}

theorem Ready.leafPack [IsGalois ℚ K] {g : Band → Strip b} {t : ℝ}
    (h : Ready T) (a : F.Active P 1 g t (1/2) (by norm_num)) (I : Sector) :
    Nonempty (L.LeafPack h.pos s I t (F.loss P)) := by
  let M := T.mark F I 1 g
  refine ⟨⟨v.resPrime.val ^ b.n, M.raw, M.floor, ?_, ?_⟩⟩
  · rw [Probe.cap_zero, M.len_raw, T.cap_mark a I le_rfl (by decide)]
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
    have sl := (T.mark_le F (Q := M)).mp le_rfl D hd m hm τ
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

theorem eventually_leaf [IsGalois ℚ K] (h : Available v P) (F : Fold v.resPrime s.band) :
    ∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t (F.loss P)) := by
  filter_upwards [F.eventually_active P 1 (1/2) (by norm_num)] with t ht
  obtain ⟨b, hb⟩ := ht.exists
  intro κ L hk I
  obtain ⟨T, hr⟩ := h L hk b
  exact Ready.leafPack (T := T) ⟨hk, hr⟩ hb I

end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/OverlapMeet.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/Cover.lean -/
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

variable {c : Cut} {I : Sector}

variable [IsGalois ℚ K] [Profiles]

theorem realizesProfile_iter (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {f : ℝ → ℝ} (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W c f (σ • x)) (n : ℕ) :
    ∀ σ : Gal(K/ℚ), L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) (σ • x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro σ
    simp_rw [pow_succ, mul_assoc]
    have h := prime_gt v.resPrime
    have hp := pow_pos (one_pos.trans h) n
    apply (realizesProfile_frob_iff lower hk hu (hf.dilate hp) ?_).mpr
    · rw [← mul_smul]
      exact ih _
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos hp hr))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))

variable {t : ℝ}

theorem period_at (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {D : Band} (hd : Period v.resPrime D) (ht : 0 ≤ t)
    (low : t * D.hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W (.full I) (D.up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, he, _, hb⟩ := available av L hk (Real.log v.resPrime.val) 0 1
  let R := D.scale _ (inv_pos.mpr hk)
  have hr : Period v.resPrime R := by
    rw [Period, Band.hi_scale, Band.lo_scale, hd, mul_left_comm]
  have rl : R.hi * t ≤ Real.log v.resPrime.val := by
    rwa [Band.hi_scale, mul_assoc, mul_comm D.hi, inv_mul_le_iff₀ hk]
  let g := Strip.rect b R t
  have hf : g.Flat R t := Strip.rect_flat ht (rl.trans he)
  have hw : g.Wants (freq v κ 0) D t := by
    rw [freq_zero]
    refine ⟨hf.ceil, fun r _ hn => hf.onBand ?_⟩
    rwa [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have one τ := h.of_realizesProfile (Nat.zero_le _) (hx τ⁻¹) (D.window_up ..) hw.le
  have joint : W.Supplies (.full I) (T.block I 0 1 g) (T.push W x) := by
    rw [← T.joint_unram ((discr_norm v).trans hu) (Nat.zero_le _) le_rfl (by decide)]
    refine (World.supplies_finset_sup ((one 1).mono bot_le)).mpr ?_
    intro σ _
    obtain ⟨τ, rfl⟩ := emb_surj v σ
    exact one τ
  have h₀ : L.RealizesProfile W (.full I) (D.up 0 t) x := by simpa using hx 1
  have lit : W.Has ((T.block I 0 1 g).pull T.lit).raw (fun i w => modO _ (x i w)) :=
    World.supplies_full.mp (Frame.supply_lit h₀.typed h₀.floor joint)
  have lowg : g.Low (threshold v.resPrime 0) :=
    (hf.onBand.low hf.ceil).mono (by rwa [threshold_zero])
  rw [T.lit_block I hr hf lowg hb, has_pull, raw_tap ht] at lit
  have tap := (World.has_tap.mp lit.2).2
  simp only [down_modO] at tap
  rwa [pow_one] at tap

theorem covers (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {ι : Type} [Finite ι] {D : ι → Band} (ht : 0 ≤ t)
    (cover : ∀ r : ℝ, 0 < r → ∃ (i : ι) (n : ℤ), (v.resPrime.val : ℝ)^n * r ∈ D i)
    (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  have : Nonempty ι := (cover 1 one_pos).nonempty
  let := Fintype.ofFinite ι
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun i => (D i).lo) Finset.univ_nonempty
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image (fun i => (D i).hi) Finset.univ_nonempty
  have hp := prime_gt v.resPrime
  have pp := one_pos.trans hp
  let R := Strip.period v.resPrime _ (div_pos (D a).pos pp)
  have hi : R.hi = (D a).lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((D z).hi / R.lo) hp
  rw [div_lt_iff₀ R.pos] at hN
  refine period_at lower hk hu (D := R) (I := I) rfl ht ?_ ?_
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (D a).lt.le ht).trans (low a)
  intro σ
  let f (j : ι × Fin (N+1)) (r : ℝ) :=
    (D j.1).up 0 t ((v.resPrime.val:ℝ)^j.2.val * r)
  have hf j : Window 0 (f j) :=
    ((D j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i, n⟩ _
    refine realizesProfile_iter lower hk hu ((D i).window_up ..) ?_ (fun τ => hx τ i) n.val σ
    intro r hr
    by_cases hd : r ∈ D i
    · rw [(D i).up_of_mem _ _ hd, max_eq_right ht, mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans (low i)
    · rw [(D i).up_of_notMem _ _ hd, mul_zero]
      exact mul_nonneg hk.le (log_prime_pos _).le
  intro r hr
  by_cases hr' : r ∈ R
  · obtain ⟨i, n, hn⟩ := cover r hr
    have hn₀ : 0 ≤ n := by
      by_contra! h
      have lt : r < (D i).lo :=
        (hr'.2.trans_eq hi).trans_le (ha i (Finset.mem_univ _))
      exact lt.not_ge (hn.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hp.le h.le)))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [zpow_natCast] at hn
    have lt : n < N := by
      by_contra! ge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le ge) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz i (Finset.mem_univ _))))
    refine ⟨⟨i, n, lt.trans (Nat.lt_succ_self _)⟩, Finset.mem_univ _, ?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D i).up_of_mem _ _ hn).ge
  · exact ⟨(a,0), Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Taper.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/OverlapDescent.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/Extraction.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

namespace FlagOverlap
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open ScaledModel (overlapCoords)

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

variable {s : Spectral.Input K} {F : Fold v.resPrime s.band}
variable {A U : ℝ} {x : overlapCoords s → W.Val (fun _ => 𝓞 K)}

theorem gets_listen (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) {t : ℝ} (ht : 0 ≤ t)
    (f : Coord s b →+ b.alphabet K) {y} (hy : W.HasTapMod c (d+t) 0 y)
    (he : ∀ i w, f (reduceTuple _ W x i w) = modO _ (y i w)) :
    Gets W c d (listen t f) (reduceTuple _ W x) := by
  rw [listen, gets_pull hd (basal hx _), Gets, raw_tap ht, Probe.shift_tap, add_comm, ← up_add]
  simp_rw [he]
  exact hy.send_exact fun _ => (modO _).toAddMonoidHom

theorem gets_flag (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) {t : ℝ} (ht : 0 ≤ t)
    {f : Fin 2 → ℤ} (hy : W.HasTapMod c (d+t) 0 (∑ j, f j • x (.inr j))) :
    Gets W c d (listen t (flag (b := b) f)) (reduceTuple _ W x) := by
  refine gets_listen hd hx ht _ hy fun i w => ?_
  simp [flag, reduceTuple, zsmul_eq_mul]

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
    (hf : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ h.pos⟩ (d+U) (x (.inl (s.slot τ)))) :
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

end FlagOverlap
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/FlagOverlap.lean -/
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

variable [Profiles] {s : Spectral.Input K}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {F : Fold v.resPrime s.band} {A U d : ℝ} {c : Cut} {N : ℕ} [NeZero N]

theorem build (h : Ready T)
    (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U) (hd : 0 ≤ d) (hs : Sized F b d U)
    {e : ℕ} (he : s.band.hi * U ≤ e * Real.log v.resPrime.val) (hb : e*2 ≤ b.n)
    (dvd : v.resPrime.val ^ (e*2) ∣ N)
    (hg : gain s v A (F.loss P) ≤ (meet T F c.J A U).cap) :
    Nonempty (L.FlagOverlap h.pos s c d A U (F.loss P) N) := by
  have bd := pow_dvd_pow v.resPrime.val hb
  obtain ⟨Q, hq, ceil⟩ := descend (A := A) (I := c.J) T hu hs.shifts he bd
  let R := Q.pull (lower dvd)
  have hc : gain s v A (F.loss P) ≤ R.cap := by
    unfold R
    rwa [cap_pull _ _ (surj_lower ..), ← cap_pull (lower bd) Q (surj_lower ..), hq]
  have via {W : World L.series} {x : overlapCoords s → W.Val (fun _ => 𝓞 K)}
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

end FlagOverlap

open FlagOverlap

theorem flagOverlap [IsGalois ℚ K] (lower : Lower K)
    (s : Spectral.Input K) (v : FinPlace K) (A : ℝ) (hA : (s.flag v).w/2 ≤ A) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (L.FlagOverlap hk s c d A U loss N)) := by
  obtain ⟨P, hp⟩ := lower v
  obtain ⟨F⟩ := Fold.exists_fold v.resPrime s.band
  refine ⟨F.loss P, F.loss_nonneg P, eventually_leaf hp F, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_gain P F hA] with U hu hg
  obtain ⟨e, he⟩ := exists_nat_gt (s.band.hi * U / Real.log v.resPrime.val)
  rw [div_lt_iff₀ (log_prime_pos _)] at he
  refine ⟨v.resPrime.val ^ (e*2), pow_pos v.resPrime.prop.pos _, ?_⟩
  intro κ L hk N _ dvd c d hd
  obtain ⟨b, price, size, _, _, big⟩ :=
    (hg.and ((eventually_sized F hd hu).and (ample_ge _ 0 0 (e*2)))).exists
  obtain ⟨T, hr⟩ := hp L hk b
  exact FlagOverlap.build ⟨hk, hr⟩ hA hu hd size he.le big dvd (price T _)

end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/LocalJets.lean -/
section
namespace OAI.NumberTheory.Beal.Jets

theorem jets [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    JetAPI K := by
  have h := lower K (prisms K)
  exact {
    taper := fun L => taper h L
    sweep := fun L => sweep h L
    flagOverlap := flagOverlap h
    realizesProfile_frob := fun hk hu _ hw hl _ _ _ hx => (realizesProfile_frob_iff h hk hu hw hl).mp hx
    feeds_frob := fun hk hu _ hw _ _ _ ha ht hl le _ _ _ hx hy =>
      feeds_frob h hk hu hw ha ht hl le hx hy
    covers := fun hk hu _ _ _ _ ht hc hl _ _ _ hx => covers h hk hu ht hc hl hx
  }

end OAI.NumberTheory.Beal.Jets

end
