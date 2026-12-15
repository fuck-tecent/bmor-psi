import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/JetBounds/Curved.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Profile Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

namespace ProbeCalculus.BProbe

variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]

def read (P : BProbe L I X) (g : ∀ i, Z i → X i) :
    Read L (fun i => Env.atom I (Z i)) :=
  P.raw.read g

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] in
theorem atom_typed {g : ∀ i, Z i → X i} :
    ∀ᶠ i in u, (Env.atom I (Z i)).Typed I (g i) :=
  Eventually.of_forall fun _ => Env.typed_atom

theorem sees_read {W : World L} {z : W.Val Z} {P : BProbe L I X} {g : ∀ i, Z i → X i} :
    W.Sees (P.read g) z ↔
      W.Assigns (fun i => Env.atom I (Z i)) z ∧ W.Has P.raw (fun i w => g i (z i w)) :=
  World.sees_read atom_typed

theorem cost_read_id (P : BProbe L I X) :
    (P.read (fun _ => id)).cost = scale u I P.cap := by
  simpa only [read, Probe.cost_read_id, raw_bot, defect_bot] using
    (scale_defect P ⊥).symm

theorem read_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (g : ∀ i, Z i → X i) :
    (P.pull f).read g = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W z hz => ?_
  obtain ⟨ht, ha⟩ := World.assigns_atom.mp hz
  rw [sees_read, sees_read, has_pull, World.has_tap, and_iff_right (ht.map g),
    and_iff_right (ha.map g)]

end ProbeCalculus.BProbe

namespace Jets

open ProbeCalculus.BProbe

variable {p : Nat.Primes} {b : Budget p}
variable {D : Band} {t E : ℝ} {f g k : Strip b}

namespace Curved

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Strip b → BProbe L I X}

theorem pull (h : Curved P) (e : ∀ i, Y i →+ X i) : Curved (fun g => (P g).pull e) := by
  intro t f g k hc Z _ _ z
  change Read.Interp t (read _ z) (read _ z) (read _ z)
  rw [read_pull, read_pull, read_pull]
  exact h hc _

theorem cap_convex (h : Curved P) (hc : Strip.Chord t f g k) :
    (P k).cap ≤ (1-t) * (P f).cap + t * (P g).cap := by
  rw [← scale_le u I, map_add, ← smul_eq_mul, map_smul, ← smul_eq_mul, map_smul,
    ← cost_read_id, ← cost_read_id, ← cost_read_id]
  exact (h hc _).cost hc.1

theorem saturation (h : Curved P) (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (P g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (P g).cap)
    (hs : g.Simple) : (P g).cap = c * g.area := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, hc, hf, hl⟩ := Strip.reflect ho hE
  apply (upper g).antisymm
  by_contra! hlt
  refine lt_irrefl (c * k.area) <| calc
    _ ≤ (P k).cap := lower _ hd hf hl
    _ ≤ _ := h.cap_convex hc
    _ < (1-t) * (c * f.area) + t * (c * g.area) :=
      (add_lt_add_of_le_of_lt)
        (mul_le_mul_of_nonneg_left (upper _) (sub_nonneg.mpr hc.1.2))
        (mul_lt_mul_of_pos_left hlt ht)
    _ = _ := by rw [hc.area]; ring

end Curved

variable {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)

theorem cap_tap_prime (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (m : ℕ) (ht : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => ModO K (p.val ^ m))).cap =
      m * (Module.finrank ℚ K * (Real.log p.val * t)) := by
  rw [cap_tap ht, ModO.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  ring

namespace Frame

variable (I)

theorem stable_F (g : Strip b) : (T.F I g).Stable := T.stable I g

@[simp] theorem F_bot : T.F I ⊥ = ⊥ := by rw [← cap_eq_zero]; simp [cap_F]

theorem F_sup (f g : Strip b) : T.F I (f ⊔ g) = T.F I f ⊔ T.F I g :=
  T.sup_F I (fun _ _ => rfl)

theorem F_mono : Monotone (T.F I) :=
  fun _ _ h => sup_eq_right.mp ((T.F_sup ..).symm.trans (congrArg _ (sup_eq_right.mpr h)))

theorem cap_split (hd : Disjoint f g) {A B : BProbe L I T.X}
    (ha : A ≤ T.F I f) (hb : B ≤ T.F I g) :
    (A ⊔ B).cap = A.cap + B.cap := by
  have hf := cap_modular (T.F I f) (T.F I g)
  rw [← F_sup, cap_F, cap_F, cap_F, Strip.area_sup hd, mul_add, mul_add,
    (add_eq_left)] at hf
  have := (cap_mono (inf_le_inf ha hb)).trans_eq hf
  rw [← cap_modular, this.antisymm (cap_nonneg _), add_zero]

theorem saturation {A : Strip b → BProbe L I T.X}
    (curved : Curved A)
    (sub : ∀ g, A g ≤ T.F I g) (sup : ∀ f g, A (f ⊔ g) = A f ⊔ A g)
    (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (A g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (A g).cap)
    (g : Strip b) : (A g).cap = c * g.area := by
  refine Strip.induction_simple (fun _ => curved.saturation c hE upper lower) ?_ g
  intro f g hd hf hg
  rw [sup, T.cap_split I hd (sub _) (sub _), hf, hg, Strip.area_sup hd, mul_add]

theorem cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.ghost s I g).cap = g.area := by
  rw [← one_mul g.area]
  exact T.saturation I (T.interp_ghost hs I) (T.ghost_le hs I)
    (fun _ _ => T.sup_ghost hs I fun _ _ => rfl) 1
    (div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) s.1))
    (fun g => (T.cap_ghost_le hs I g).trans_eq (one_mul _).symm)
    (fun g _ _ hd hf hl => (one_mul _).trans_le (T.le_cap_ghost hs I g hd hf hl)) g

theorem F_cool (g : Strip b) (ht : 0 ≤ t) :
    (T.F I g).cool t = T.F I (g.cool t) :=
  T.cool_F I ht (fun _ _ => g.cool_apply ht _)

theorem star_F {c : P.R} (s : Slot p K) (hc : P.isTeich c) (hn : c ≠ 0)
    (g : Strip b) :
    T.C.star c (T.F I g) = T.F I (g.tilt (P.w s c)) :=
  T.teich I s hc hn (fun _ hr => g.tilt_apply (P.w_nonneg ..) hr)

def lit (i : ι) : ModO K (p.val ^ b.n) →+ T.X i :=
  (T.literal i).toAddMonoidHom

theorem cap_lit_F (hs : g.Simple) :
    ((T.F I g).pull T.lit).cap = (T.F I g).cap := by
  rw [cap_F, ← mul_assoc]
  apply Curved.saturation (Curved.pull (T.interp_F I) T.lit) _ (log_prime_pos p) _ _ hs
  · intro g
    rw [mul_assoc, ← T.cap_F I]
    exact cap_pull_le ..
  · intro f D t hd hf hl
    have he : (T.F I f).pull T.lit = _ := T.saturate I f hd hf hl
    rw [he, cap_tap_prime K p b.n hf.1, hf.area, hd.len, mul_assoc]

variable {I}

theorem cap_lit {A : BProbe L I T.X} (hs : g.Simple) (ha : A ≤ T.F I g) :
    (A.pull T.lit).cap = A.cap :=
  cap_pull_sub _ ha (T.cap_lit_F I hs)

theorem lit_star (a : 𝓞 K) (A : BProbe L I T.X) :
    (T.C.star (P.of a) A).pull T.lit =
      (A.pull T.lit).pull (fun _ => .mulLeft (modO _ a)) := by
  rw [Coeff.star, pull_pull, pull_pull]
  refine pull_congr _ ?_
  filter_upwards [T.compatible a] with i h x
  change T.C.rep (P.of a) i * T.literal i x = T.literal i (modO _ a * x)
  rw [map_mul, h]

end Frame
end Jets
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Folding.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/FullRank.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable {I : Sector}
section Reduction

variable {m n : ℕ}

def reduce (h : m ∣ n) : ModO K n →+* ModO K m :=
  ModO.lift (modO m) (by obtain ⟨_, rfl⟩ := h; simp)

@[simp] theorem reduce_modO (h : m ∣ n) (x : 𝓞 K) :
    reduce h (modO n x) = modO m x := ModO.lift_modO ..

theorem surj_reduce (h : m ∣ n) :
    Function.Surjective (reduce (K := K) h) := by
  intro y
  obtain ⟨x, rfl⟩ := modO_surjective y
  exact ⟨_, reduce_modO h x⟩

def down (h : m ∣ n) (_ : ι) : ModO K n →+ ModO K m :=
  (reduce h).toAddMonoidHom

@[simp] theorem down_modO (h : m ∣ n) (i : ι) (x : 𝓞 K) :
    down h i (modO n x) = modO m x := reduce_modO h x

theorem surj_down (h : m ∣ n) :
    ∀ᶠ (i : ι) in u, Function.Surjective (down (K := K) h i) :=
  Eventually.of_forall fun _ => surj_reduce h

variable {t : ℝ}

theorem tap_pull_le {A B C : Type} [Finite A] [Finite B] [Finite C]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ht : 0 ≤ t) (f : A →+ B) (g : A →+ C)
    (h : ∀ x : A, g x = 0 → f x = 0) :
    (tap t).pull (fun _ => f) ≤
      ((tap t).pull (fun _ => g) : BProbe L I (fun _ => A)) := by
  refine le_iff.mpr fun W x hx => ?_
  rw [has_pull, raw_tap ht] at hx ⊢
  let r := Function.invFun g
  have eq (x) : f (r (g x)) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, sub_eq_zero]; exact Function.invFun_eq ⟨_, rfl⟩)
  exact ⟨hx.1, by simpa only [eq] using tap_map hx.2 (fun _ y => f (r y))⟩

variable [NumberField K]

theorem tap_mul [NeZero m] [NeZero n] (ht : 0 ≤ t) (hd : m ∣ n)
    (c : ℕ) (hc : n = c*m) :
    (tap t).pull (fun _ => .mulLeft (modO n c)) =
      ((tap t).pull (down hd) : BProbe L I (fun _ => ModO K n)) := by
  have hz : (c : 𝓞 K) ≠ 0 := by
    exact_mod_cast (left_ne_zero_of_mul (hc ▸ NeZero.ne n))
  have hk (x : ModO K n) : modO n c * x = 0 ↔ reduce hd x = 0 := by
    obtain ⟨y, rfl⟩ := modO_surjective x
    rw [← map_mul, reduce_modO, modO_eq_zero, modO_eq_zero, hc, Nat.cast_mul,
      mul_dvd_mul_iff_left hz]
  exact le_antisymm (tap_pull_le ht _ (reduce hd).toAddMonoidHom fun x => (hk x).mpr)
    (tap_pull_le ht (reduce hd).toAddMonoidHom _ fun x => (hk x).mp)

end Reduction

theorem cp_norm_p (p : Nat.Primes) : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

def threshold (p : Nat.Primes) (m : ℕ) : ℝ := Real.log p.val / p.val ^ m

theorem threshold_pos (p : Nat.Primes) (m : ℕ) : 0 < threshold p m :=
  div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) m)

@[simp] theorem threshold_zero (p : Nat.Primes) : threshold p 0 = Real.log p.val := by
  simp [threshold]

theorem threshold_le (p : Nat.Primes) (m : ℕ) : threshold p m ≤ Real.log p.val :=
  div_le_self (log_prime_pos p).le (one_le_pow₀ (prime_gt p).le)

variable [NumberField K] {b : Budget p} {P : Prism p K} {g : Strip b}

namespace Frame

variable (T : Frame L P b) (I)

theorem teich_p_pow (m d : ℕ) (g : Strip b) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) =
      T.F I (g.tilt (d * threshold p m)) := by
  let s : Slot p K := (m, Classical.ofNonempty)
  have he : P.ev s (P.teich m p.val) = p.val :=
    P.ev_teich m s.2 _ (by rw [cp_norm_p]; exact inv_le_one_of_one_le₀ (prime_gt p).le)
  have hw : P.w s (P.teich m p.val) = threshold p m := by
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]; rfl
  rw [T.star_F I s (P.teich_pow (P.isTeich_teich ..) _) ?_, P.w_pow, hw]
  intro h0
  have := congrArg (P.ev s) h0
  rw [map_zero, map_pow, he] at this
  exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero) this

theorem kill_teich_p_pow (m d : ℕ) (hl : g.Low (d * threshold p m)) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) = ⊥ := by
  rw [teich_p_pow, Strip.tilt_eq_bot hl, F_bot]

variable {m : ℕ}

theorem kill_p_sub_xi (hl : g.Low (threshold p m)) :
    T.C.star (p.val - P.xi m) (T.F I g) = ⊥ := by
  rw [P.xi_def, sub_sub_cancel]
  simpa using T.kill_teich_p_pow I m 1 (by simpa using hl)

theorem star_p (hl : g.Low (threshold p m)) {A : BProbe L I T.X} (ha : A ≤ T.F I g) :
    T.C.star p.val A = T.C.star (P.xi m) A :=
  T.C.star_congr (T.C.kill_down ha (T.kill_p_sub_xi I hl))

private theorem dvd_choose {q d n i : ℕ} (hi : i ≤ d) (hd : d ≤ n)
    (h : q^d * d.factorial ∣ n) :
    q^i ∣ n.choose i := by
  cases i with
  | zero => simp
  | succ i =>
    rcases n with _|n
    · omega
    rw [← mul_dvd_mul_iff_right (Nat.succ_ne_zero i), ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_factorial (by omega) hi)).trans h) _

theorem nilp_p (A : BProbe L I T.X) :
    T.C.star ((p.val : P.R)^b.n) A = ⊥ := by
  apply T.C.star_zero_of
  filter_upwards [T.compatible ((p.val ^ b.n : ℕ) : 𝓞 K)] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, ModO.cast_self, map_zero] at h

theorem nilp (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m ^ b.n) (T.F I g) = ⊥ := by
  obtain ⟨d, hd, he, hdvd⟩ := b.enough
  have hl : g.Low (d * threshold p m) := by
    refine fun _ hr => (g.low hr).trans ?_
    rw [threshold, ← mul_div_assoc, le_div_iff₀' (pow_pos (one_pos.trans (prime_gt p)) m)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hm) b.pos.le).trans he
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  refine T.C.kill_sum _ _ fun i _ => ?_
  rcases le_or_gt d i with hi | hi
  · refine T.C.kill_dvd (T.kill_teich_p_pow I m d hl) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd (by simp) _)) _) _
  · refine T.C.kill_dvd (T.nilp_p I _) ?_
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    have hh := Nat.cast_dvd_cast (α := P.R) (dvd_choose hi.le hd hdvd)
    rw [Nat.cast_pow] at hh
    exact dvd_trans (by rw [← pow_add, Nat.sub_add_cancel (hi.le.trans hd)])
      (mul_dvd_mul dvd_rfl hh)

variable {D : Band} {t : ℝ}

theorem lit_xi_pow (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (i j : ℕ) (h : b.n = i + j) :
    (T.C.star (P.xi m ^ i) (T.F I g)).pull T.lit =
      (tap t).pull (down (pow_dvd_pow p.val (by omega : j ≤ b.n))) := by
  have hp : T.C.star ((p.val : P.R)^i) (T.F I g) = _ :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl) (sub_dvd_pow_sub_pow ..))
  have he : (T.F I g).pull T.lit = tap t :=
    T.saturate I _ hd hf (hl.mono (threshold_le ..))
  rw [← hp, ← Nat.cast_pow, ← map_natCast P.of, T.lit_star, he]
  exact tap_mul hf.1 _ _ (by rw [h, pow_add])

theorem loss_xi_ge (hm : m ≤ b.shifts) (g : Strip b) :
    Module.finrank ℚ K * g.area ≤ T.C.loss (P.xi m) (T.F I g) := by
  have hb : 0 < b.n := Nat.lt_of_lt_of_le (by decide) b.big
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0 : ℝ) < b.n)
  rw [← T.cap_F I, ← T.C.loss_of_kill (T.nilp I hm g)]
  exact T.C.loss_pow (T.stable_F I g) _ _

theorem cap_star_xi (hm : m ≤ b.shifts) (g : Strip b) :
    (T.C.star (P.xi m) (T.F I g)).cap =
      ((b.n : ℝ)-1) * Module.finrank ℚ K * g.area := by
  refine T.saturation I (A := fun g => T.C.star (P.xi m) (T.F I g))
    (Curved.pull (T.interp_F I) _) (fun g => T.C.star_le (T.stable_F I _) _)
    (fun f g => by rw [F_sup, Coeff.star_sup]) _ (threshold_pos p m) ?_ ?_ g
  · intro g
    rw [T.C.cap_star, cap_F, mul_assoc, sub_mul, one_mul]
    exact sub_le_sub_left (T.loss_xi_ge I hm g) _
  · intro g D t hd hf hl
    have hb : 1 ≤ b.n := le_trans (by decide) b.big
    have he := T.lit_xi_pow I hd hf hl 1 (b.n-1) (by omega)
    rw [pow_one] at he
    refine le_trans ?_ (cap_pull_le T.lit _)
    rw [he, cap_pull _ _ (surj_down _), cap_tap_prime K p _ hf.1, hf.area,
      hd.len, Nat.cast_sub hb, Nat.cast_one, mul_assoc]

theorem loss_xi (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.xi m) (T.F I g) = Module.finrank ℚ K * g.area := by
  rw [Coeff.loss, cap_F, T.cap_star_xi I hm, mul_assoc, sub_mul, one_mul, sub_sub_cancel]

theorem full (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.Full (P.xi m) b.n (T.F I g) :=
  ⟨T.stable_F I g, T.nilp I hm g, by rw [T.loss_xi I hm, cap_F]⟩

variable {s : Slot p K}

theorem ghost_le_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g ≤ T.C.ker (P.eta s) (T.F I g) :=
  T.C.le_ker.mpr ⟨T.ghost_le hs I g, T.ghost_killed hs I g⟩

theorem loss_eta_ge (hs : s.1 ≤ b.shifts) (g : Strip b) :
    g.area ≤ T.C.loss (P.eta s) (T.F I g) := by
  rw [← T.cap_ghost I hs, ← Coeff.cap_ker]
  exact cap_mono (T.ghost_le_ker I hs g)

theorem loss_eta (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.eta s) (T.F I g) = g.area := by
  obtain ⟨m, σ⟩ := s
  have hi : 2*1 ≤ b.n := le_trans (by decide) b.big
  have he : ∑ _ : (K →+* ℂ_[p]), g.area =
      ∑ τ, T.C.loss (P.eta (m,τ)) (T.F I g) := by
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
      ← (T.full I (m := m) hs g).loss_prod_eq_of_dvd hi _ _ (by rw [pow_one, P.xi_eq_prod]),
      ← P.xi_eq_prod, T.loss_xi I hs]
  exact ((Finset.sum_eq_sum_iff_of_le (fun τ _ => T.loss_eta_ge I (s := (m,τ)) hs g)).mp
    he σ (Finset.mem_univ _)).symm

theorem ghost_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g = T.C.ker (P.eta s) (T.F I g) :=
  eq_of_cap_le (T.ghost_le_ker I hs g)
    (by rw [Coeff.cap_ker, T.loss_eta I hs, T.cap_ghost I hs])

end Frame

end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Jet.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}

def block (m j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.xi m ^ (b.n-j)) (T.F I g)

theorem stable_block (m j : ℕ) (g : Strip b) : (T.block I m j g).Stable :=
  T.C.stable_star (T.stable_F I g) _

theorem block_le (m j : ℕ) (g : Strip b) : T.block I m j g ≤ T.F I g :=
  T.C.star_le (T.stable_F I g) _

@[simp] theorem block_bot (m j : ℕ) : T.block I m j ⊥ = ⊥ := by simp [block]

theorem block_mono (m j : ℕ) : Monotone (T.block I m j) :=
  fun _ _ h => T.C.star_mono _ (T.F_mono I h)

theorem block_one_le_two (m : ℕ) (g : Strip b) : T.block I m 1 g ≤ T.block I m 2 g :=
  T.C.star_anti (T.stable_F I g) (pow_dvd_pow _ (by omega))

theorem cancel_block (m : ℕ) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 2 g) = T.block I m 1 g := by
  rw [block, ← Coeff.star_mul, ← pow_succ,
    show b.n-2+1 = b.n-1 by have := b.big; omega, block]

theorem block_teich (m j : ℕ) (s : Slot p K) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    T.C.star z (T.block I m j g) = T.block I m j (g.tilt (P.w s z)) := by
  rw [block, Coeff.star_swap, T.star_F I s hz hn, block]

theorem block_eq_ker (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) :=
  ((T.full I hm g).ker_pow (by have := b.big; omega)).symm

theorem kill_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  rw [T.block_eq_ker I hm hj, Coeff.kill_ker]

theorem cap_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  rw [T.block_eq_ker I hm hj, Coeff.cap_ker,
    (T.full I hm g).loss_pow_eq (by have := b.big; omega), T.loss_xi I hm]

theorem lit_block {D : Band} (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (hj : j ≤ b.n) :
    (T.block I m j g).pull T.lit = (tap t).pull (down (pow_dvd_pow p.val hj)) :=
  T.lit_xi_pow I hd hf hl _ _ (Nat.sub_add_cancel hj).symm

def jet (s : Slot p K) (j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.coeta s ^ j) (T.block I s.1 j g)

theorem stable_jet (s : Slot p K) (j : ℕ) (g : Strip b) : (T.jet I s j g).Stable :=
  T.C.stable_star (T.stable_block I _ _ _) _

theorem jet_le_block (s : Slot p K) (j : ℕ) (g : Strip b) :
    T.jet I s j g ≤ T.block I s.1 j g :=
  T.C.star_le (T.stable_block I _ _ _) _

theorem jet_le (s : Slot p K) (j : ℕ) (g : Strip b) :
    T.jet I s j g ≤ T.F I g :=
  (T.jet_le_block _ _ _ _).trans (T.block_le _ _ _ _)

@[simp] theorem jet_bot (s : Slot p K) (j : ℕ) : T.jet I s j ⊥ = ⊥ := by simp [jet]

theorem jet_mono (s : Slot p K) (j : ℕ) : Monotone (T.jet I s j) :=
  fun _ _ h => T.C.star_mono _ (T.block_mono I _ _ h)

theorem ceil_jet (s : Slot p K) (j : ℕ) (hc : g.Ceil t) :
    (T.jet I s j g).Ceil t :=
  (T.ceil_F I g hc).of_le (T.jet_le _ _ _ _)

theorem jet_sup (s : Slot p K) (j : ℕ) (f g : Strip b) :
    T.jet I s j (f ⊔ g) = T.jet I s j f ⊔ T.jet I s j g := by
  simp only [jet, block, F_sup, Coeff.star_sup]

theorem jet_cool (s : Slot p K) (j : ℕ) (g : Strip b) (ht : 0 ≤ t) :
    (T.jet I s j g).cool t = T.jet I s j (g.cool t) := by
  simp only [jet, block, Coeff.cool_star, T.F_cool I _ ht]

theorem curved_jet (s : Slot p K) (j : ℕ) : Curved (T.jet I s j) :=
  Curved.pull (Curved.pull (T.interp_F I) _) _

theorem cancel (s : Slot p K) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 2 g) = T.jet I s 1 g := by
  rw [jet, ← Coeff.star_mul, sq, mul_assoc, P.coeta_mul, mul_comm, Coeff.star_mul,
    cancel_block, jet, pow_one]

theorem one_le_two (s : Slot p K) (g : Strip b) : T.jet I s 1 g ≤ T.jet I s 2 g := by
  rw [← cancel]
  exact T.C.star_le (T.stable_jet I _ _ _) _

theorem jet_teich (s : Slot p K) (j : ℕ) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    T.C.star z (T.jet I s j g) = T.jet I s j (g.tilt (P.w s z)) := by
  rw [jet, Coeff.star_swap, T.block_teich I _ _ s hz hn, jet]

theorem jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [jet, block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor (by have := b.big; omega : 2*j ≤ b.n)
    (by rw [← mul_pow, P.coeta_mul])).symm

theorem kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [T.jet_eq_ker I hs hj, Coeff.kill_ker]

theorem star_congr (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a c : P.R}
    (hd : P.eta s ^ j ∣ a - c) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.C.star c (T.jet I s j g) :=
  T.C.star_congr (T.C.kill_dvd (T.kill_jet I hs hj g) hd)

theorem one_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.C.ker (P.eta s) (T.F I g) := by
  rw [T.jet_eq_ker I hs (by decide), pow_one]

theorem one_eq_ghost (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.ghost s I g := by
  rw [T.one_eq_ker I hs, T.ghost_eq_ker I hs]

theorem kill_one (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 1 g) = ⊥ := by
  rw [T.one_eq_ker I hs, Coeff.kill_ker]

theorem cap_one (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.jet I s 1 g).cap = g.area := by
  rw [T.one_eq_ghost I hs, T.cap_ghost I hs]

theorem cap_mixed (hs : s.1 ≤ b.shifts) (hg : g ≤ f) :
    (T.jet I s 1 f ⊔ T.jet I s 2 g).cap = f.area + g.area := by
  have hf := T.one_eq_ker I hs f
  rw [← T.C.cap_add (P.eta s), T.C.ker_interval (hf.symm.trans_le le_sup_left) ?_,
    ← hf, Coeff.star_sup, T.kill_one I hs, cancel, bot_sup_eq,
    T.cap_one I hs, T.cap_one I hs, add_comm]
  exact sup_le (T.jet_le _ _ _ _) ((T.jet_le _ _ _ _).trans (T.F_mono I hg))

theorem cap_two (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.jet I s 2 g).cap = 2 * g.area := by
  rw [two_mul, ← T.cap_mixed I hs le_rfl, sup_eq_right.mpr (T.one_le_two _ _ _)]

theorem jet_zero (hs : s.1 ≤ b.shifts) (g : Strip b) : T.jet I s 0 g = ⊥ := by
  simpa using T.kill_jet I hs (by decide : 0 ≤ 2) g

theorem cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  interval_cases j
  · simp [T.jet_zero I hs]
  · rw [T.cap_one I hs, Nat.cast_one, one_mul]
  · rw [T.cap_two I hs, Nat.cast_ofNat]

theorem one_scalar (hs : s.1 ≤ b.shifts) {a : P.R} (ha : P.ev s a ≠ 0)
    (g : Strip b) :
    T.C.star a (T.jet I s 1 g) = T.jet I s 1 (g.tilt (P.w s a)) := by
  let z := P.teich s.1 (P.ev s a)
  have he : P.ev s z = P.ev s a :=
    P.ev_teich _ s.2 _ (P.norm_ev_le_one ..)
  have hw : P.w s z = P.w s a := by rw [Prism.w, he, Prism.w]
  have hn : z ≠ 0 := fun h => ha (by rw [← he, h, map_zero])
  have hd : P.eta s ^ 1 ∣ a - z := by
    rw [pow_one, ← P.ker, map_sub, he, sub_self]
  rw [T.star_congr I hs (by decide) hd, T.jet_teich I _ _ (P.isTeich_teich ..) hn, hw]

theorem cap_star_two (hs : s.1 ≤ b.shifts) (a : P.R) (g : Strip b) :
    2 * (T.C.star a (T.jet I s 1 g)).cap ≤ (T.C.star a (T.jet I s 2 g)).cap := by
  conv_rhs => rw [← T.C.cap_add (P.eta s), Coeff.star_swap, cancel]
  rw [two_mul]
  refine add_le_add le_rfl (cap_mono (T.C.le_ker.mpr
    ⟨T.C.star_mono _ (T.one_le_two _ _ _), ?_⟩))
  rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]

theorem le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  · simpa only [Nat.cast_zero, zero_mul] using cap_nonneg _
  · rw [Nat.cast_one, one_mul]
  · rw [Nat.cast_ofNat]; exact T.cap_star_two I hs ..

theorem jet_unit (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : ‖P.ev s a‖ = 1) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  have hn : P.ev s a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  refine eq_of_cap_le (T.C.star_le (T.stable_jet I _ _ _) _) ?_
  refine le_trans ?_ (T.le_cap_star_jet I hs hj hn g)
  simp [T.cap_jet I hs hj, Prism.w, ha]

end Frame
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Lowering.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/Aligned.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}
variable {D : Band} {α : Type*}

namespace Strip
open Profile MeasureTheory

def High (g : Strip b) (D : Band) (t : ℝ) : Prop :=
  g.On D ∧ ∀ r ∈ D, t ≤ r * g r

theorem High.mono (h : g.High D t) {v : ℝ} (hle : v ≤ t) : g.High D v :=
  ⟨h.1, fun r hr => hle.trans (h.2 r hr)⟩

theorem tilt_energy (g : Strip b) (ht : 0 ≤ t) {r : ℝ} (hr : 0 < r) :
    r * g.tilt t r = max 0 (r * g r - t) := by
  rw [tilt_apply g ht hr, mul_max_of_nonneg _ _ hr.le, mul_zero,
    mul_sub, mul_div_cancel₀ _ hr.ne']

theorem High.tilt {v : ℝ} (h : g.High D (v+t)) (ht : 0 ≤ t) :
    (g.tilt t).High D v := by
  refine ⟨h.1.of_le (g.tilt_le t), fun r hr => ?_⟩
  rw [tilt_energy g ht (D.mem_pos hr)]
  exact le_max_of_le_right (le_sub_iff_add_le.mpr (h.2 r hr))

theorem On.area_eq (h : g.On D) :
    g.area = ∫ r in D, g r ∂logHaar :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

theorem On.area_sub (h : g.On D) (hf : f.On D) :
    g.area - f.area = ∫ r in D, g r - f r ∂logHaar := by
  rw [h.area_eq, hf.area_eq,
    integral_sub g.integral.integrableOn f.integral.integrableOn]

theorem area_sub_tilt_le (h : g.On D) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area ≤ t * D.width := by
  rw [h.area_sub (h.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_mono_on (g.integral.sub (g.tilt t).integral).integrableOn
    (D.integrable_inv.const_mul _) D.measurableSet ?_
  intro r hr
  change g r - g.tilt t r ≤ _
  rw [tilt_apply g ht (D.mem_pos hr), ← div_eq_mul_inv, sub_le_comm]
  exact le_max_right ..

theorem area_sub_tilt_eq (h : g.High D t) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area = t * D.width := by
  rw [h.1.area_sub (h.1.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_congr_fun D.measurableSet fun r hr => ?_
  rw [tilt_apply g ht (D.mem_pos hr), max_eq_right (sub_nonneg.mpr
    ((div_le_iff₀' (D.mem_pos hr)).mpr (h.2 r hr))), sub_sub_cancel, div_eq_mul_inv]

end Strip

variable {S : Finset α} {σ : α → Slot p K} {a : P.R}

namespace Prism

variable (P)

def charge (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) : ℝ :=
  j * ∑ i ∈ S, P.w (σ i) a

theorem charge_nonneg (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) :
    0 ≤ P.charge j S σ a :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => P.w_nonneg ..)

variable [LinearOrder α]

def contacts (S : Finset α) (σ : α → Slot p K) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), P.w (σ i) (P.eta (σ k))

theorem contacts_nonneg (S : Finset α) (σ : α → Slot p K) :
    0 ≤ P.contacts S σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.w_nonneg ..

@[simp] theorem contacts_empty (σ : α → Slot p K) :
    P.contacts ∅ σ = 0 := by simp [contacts]

theorem contacts_insert (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) :
    P.contacts (insert x S) σ =
      P.contacts S σ + ∑ i ∈ S, P.w (σ i) (P.eta (σ x)) := by
  have hx : x ∉ S := fun hx => lt_irrefl _ (h x hx)
  have he : (insert x S).filter (· < x) = ∅ := by
    ext k
    simp
    exact fun hk => hk.elim (by rintro rfl; exact le_rfl) (fun hk => (h _ hk).le)
  rw [contacts, Finset.sum_insert hx, he, Finset.sum_empty, zero_add, contacts,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_insert, ite_eq_left (h i hi), Finset.sum_insert
    (fun hm => hx (Finset.mem_filter.mp hm).1), add_comm]

theorem contacts_charge (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) (j : ℕ) :
    (j:ℝ)^2 * P.contacts (insert x S) σ =
      (j:ℝ)^2 * P.contacts S σ + P.charge j S σ (P.eta (σ x)^j) := by
  rw [P.contacts_insert σ h, charge]
  simp_rw [w_pow, ← Finset.mul_sum]
  rw [mul_add, sq, mul_assoc (j:ℝ) _ (∑ i ∈ S, _)]

end Prism

namespace Frame

def joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) : BProbe L I T.X :=
  S.sup fun i => T.jet I (σ i) j g

theorem joint_le (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    T.joint I j S σ g ≤ T.F I g :=
  Finset.sup_le fun _ _ => T.jet_le _ _ _ _

theorem stable_joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    (T.joint I j S σ g).Stable :=
  stable_finset_sup fun _ _ => T.stable_jet I _ _ _

theorem loss_jet_le (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (ha : P.ev s a ≠ 0)
    (hg : g.On D) : T.C.loss a (T.jet I s j g) ≤ D.width * (j * P.w s a) := by
  rw [Coeff.loss, T.cap_jet I hs hj]
  refine (sub_le_sub_left (T.le_cap_star_jet I hs hj ha g) _).trans ?_
  rw [← mul_sub, mul_comm D.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Strip.area_sub_tilt_le hg (P.w_nonneg ..))
    (Nat.cast_nonneg _)

theorem loss_joint_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.joint I j S σ g) ≤ D.width * P.charge j S σ a := by
  rw [Prism.charge, Finset.mul_sum, Finset.mul_sum]
  exact (T.C.loss_finset_sup S _ (fun _ _ => T.stable_jet I _ _ _) a).trans
    (Finset.sum_le_sum fun i hi => T.loss_jet_le I (hs i hi) hj (ha i hi) hg)

theorem exists_complement (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ c : P.R, (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      P.charge j S σ a + P.charge j S σ c = j * (S.card * P.charge j S σ a) ∧
      ∀ g, T.C.star (a*c) (T.joint I j S σ g) =
        T.joint I j S σ (g.tilt (P.charge j S σ a)) := by
  obtain ⟨z, c, hz, hn, hw, hd⟩ := P.common_teich S σ j a ha
  have dvd i (hi : i ∈ S) : P.eta (σ i) ^ j ∣ z - a*c :=
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => P.eta (σ i)) hi) j).trans hd
  have eq i (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a*c) := by
    rw [← sub_eq_zero, ← map_sub, P.ker]
    exact (dvd_pow_self _ (by omega : j ≠ 0)).trans (dvd i hi)
  have hc i (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have := P.teich_ne hz hn (σ i)
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  refine ⟨c, hc, ?_, ?_⟩
  · rw [Prism.charge, Prism.charge, ← mul_add, ← Finset.sum_add_distrib,
      ← nsmul_eq_mul S.card, ← Finset.sum_const]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← P.w_mul (ha i hi) (hc i hi), Prism.w, ← eq i hi]
    exact hw _
  · intro g
    rw [joint, Coeff.star_finset_sup, joint]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← T.star_congr I (hs i hi) hj (dvd i hi), T.jet_teich I _ _ hz hn, hw, Prism.charge]

theorem loss_joint_of (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ht : 0 ≤ t)
    (cap : ∀ g : Strip b, g.High D t →
      (T.joint I j S σ g).cap = j * (S.card * g.area) - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (t + P.charge j S σ a)) :
    T.C.loss a (T.joint I j S σ g) = D.width * P.charge j S σ a := by
  obtain ⟨c, hc, eq, star⟩ := T.exists_complement I hs hj₀ hj ha
  have hn := P.charge_nonneg j S σ a
  apply (T.loss_joint_le I hs hj ha hg.1).antisymm
  apply le_of_add_le_add_right (a := D.width * P.charge j S σ c)
  calc
    _ = T.C.loss (a*c) (T.joint I j S σ g) := by
      rw [← mul_add, eq, Coeff.loss, star,
        cap _ (hg.mono (le_add_of_nonneg_right hn)), cap _ (hg.tilt hn),
        sub_sub_sub_cancel_right, ← mul_sub, ← mul_sub,
        Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left ht)) hn]
      ring
    _ ≤ _ := (T.C.loss_mul (T.stable_joint I _ _ _ _) ..).trans
      (add_le_add le_rfl (T.loss_joint_le I hs hj hc hg.1))

theorem peel [DecidableEq α] {x : α}
    (hx : (σ x).1 ≤ b.shifts) (hj : j ≤ 2) (S : Finset α) (g : Strip b) :
    (T.joint I j (insert x S) σ g).cap =
      (T.C.star (P.eta (σ x)^j) (T.joint I j S σ g)).cap + j * g.area := by
  have he : T.joint I j (insert x S) σ g =
      T.jet I (σ x) j g ⊔ T.joint I j S σ g := Finset.sup_insert
  rw [← T.C.cap_add (P.eta (σ x)^j), T.C.ker_interval ?_ (T.joint_le _ _ _ _ _),
    ← T.jet_eq_ker I hx hj, T.cap_jet I hx hj, he,
    Coeff.star_sup, T.kill_jet I hx hj, bot_sup_eq]
  rw [he, ← T.jet_eq_ker I hx hj]
  exact le_sup_left

variable [LinearOrder α]

theorem cap_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ)) :
    (T.joint I j S σ g).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ) := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [joint]
  | insert x S hx ih =>
    have sub := Finset.subset_insert x S
    have mx := Finset.mem_insert_self x S
    have nx : x ∉ S := fun h => lt_irrefl _ (hx x h)
    have shifts := fun i hi => hs i (sub hi)
    have ih' g := @ih g shifts (inj.mono sub)
    have nz i (hi : i ∈ S) : P.ev (σ i) (P.eta (σ x)^j) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (fun he => (hx i hi).ne (inj mx (sub hi) he.symm)))
    rw [P.contacts_charge σ hx j] at hg ⊢
    have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
    rw [T.peel I (hs x mx) hj, Coeff.cap_star,
      T.loss_joint_of I shifts hj₀ hj pos ih' nz hg,
      ih' _ (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
      Finset.card_insert_of_notMem nx, Nat.cast_add, Nat.cast_one]
    ring

theorem cap_star_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2) (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a)) :
    (T.C.star a (T.joint I j S σ g)).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a) := by
  have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
  rw [Coeff.cap_star, T.loss_joint_of I hs hj₀ hj pos
    (fun _ => T.cap_joint I hs inj hj₀ hj) ha hg, T.cap_joint I hs inj hj₀ hj
      (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
    mul_add, sub_add_eq_sub_sub]

end Frame
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Tile.lean -/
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
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable (g : ∀ i, Y i → X i)

theorem read_bot : (⊥ : BProbe L I X).read g = ⊥ := by
  rw [read, raw_bot, Probe.read_tap atom_typed, Read.tap_zero]

theorem read_sup (P Q : BProbe L I X) : (P ⊔ Q).read g = P.read g ⊔ Q.read g :=
  Probe.read_sup atom_typed ..

theorem read_finset_sup {α : Type*} (S : Finset α) (p : α → BProbe L I X) :
    (S.sup p).read g = S.sup (fun i => (p i).read g) :=
  through_sup (fun p => read p g) (read_sup g) (read_bot g) ..

theorem cost_read_sub (P Q : BProbe L I X) :
    (P.read g).cost - (Q.read g).cost ≤ scale u I (P.defect Q) := by
  rw [sub_le_iff_le_add', scale_defect]
  exact (Probe.read_ub atom_typed ..).cost

theorem cost_read_le (P : BProbe L I X) : (P.read g).cost ≤ scale u I P.cap := by
  simpa only [read_bot, Read.cost_bot, sub_zero, defect_bot] using cost_read_sub g P ⊥

theorem cost_read_eq_of_le {P Q : BProbe L I X} (h : P ≤ Q)
    (he : (Q.read g).cost = scale u I Q.cap) :
    (P.read g).cost = scale u I P.cap :=
  (cost_read_le _ _).antisymm (by
    simpa only [he, defect_of_ge h, map_sub, sub_le_sub_iff_left] using cost_read_sub g Q P)

theorem raise_cool (P : BProbe L I X) (ht : 0 ≤ t) :
    ((P.cool t).read g).raise t =
      (Read.tap (up t) (fun _ => id)) ⊔ P.read g := by
  refine Read.ext fun W y hy => ?_
  have yt := (World.assigns_atom.mp hy).1
  rw [World.sees_sup, World.sees_tap, sees_read, and_iff_right hy, and_iff_right hy,
    World.sees_raise ht, sees_read, World.assigns_atom, World.shift_typed,
    and_iff_right yt, World.shift_at, zero_sub, neg_neg, raw_cool P ht, World.has_sup,
    World.has_shift, World.has_tap, World.shift_typed, World.shift_at, zero_sub, neg_neg]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, yt.map g, h.1.map g⟩⟩

end ProbeCalculus.BProbe

namespace Jets

variable {b : Budget p}

theorem Curved.cost_sat {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] {A : Strip b → BProbe L I X}
    (h : Curved A) (c : ℝ) (hc : ∀ g, (A g).cap = c * g.area)
    (y : ∀ i, Y i → X i)
    {E : ℝ} (hE : 0 < E)
    (tiny : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      ((A g).read y).cost = scale u I (A g).cap)
    {g : Strip b} (hs : g.Simple) : ((A g).read y).cost = scale u I (A g).cap := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, chord, hf, hl⟩ := Strip.reflect ho hE
  have eq : ((A k).read y).cost =
      (1-t) • scale u I (A f).cap + t • scale u I (A g).cap := by
    rw [tiny k hd hf hl, hc, hc, hc, ← map_smul, ← map_smul, ← map_add,
      chord.area, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  apply (cost_read_le _ _).antisymm
  by_contra! lt
  exact lt_irrefl _ <| calc
    ((A k).read y).cost ≤
        (1-t) • ((A f).read y).cost + t • ((A g).read y).cost :=
      (h chord y).cost chord.1
    _ < ((A k).read y).cost := by
      rw [eq]
      exact add_lt_add_of_le_of_lt
        (smul_le_smul_of_nonneg_left (cost_read_le _ _) (sub_nonneg.mpr chord.1.2))
        (smul_lt_smul_of_pos_left lt ht)

namespace Frame

variable [NumberField K] {P : Prism p K} (T : Frame L P b)
variable {m j : ℕ} {g : Strip b}

theorem cost_tile (hm : m ≤ b.shifts) (hj : j ≤ 2)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  refine Curved.cost_sat curved (j * Module.finrank ℚ K)
    (fun f => (T.cap_block I hm hj f).trans (mul_assoc ..).symm)
    _ (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have jb : j ≤ b.n := by have := b.big; omega
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val jb) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull, T.lit_block I hd hf hl jb, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, T.cap_block I hm hj,
    hf.area, hd.len]

end Frame
end Jets
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Optimization.lean -/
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

/- OAI/NumberTheory/Beal/JetBounds/Separation.lean -/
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
