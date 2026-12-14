import Conjectures.Goldbach.Ogp12SmallPrimes.DivisorRows

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset

abbrev Point := ℤ × ℤ

def wedge (w z : Point) := w.1 * z.2 - w.2 * z.1

structure Form where
  first : ℤ
  cross : ℤ
  last : ℤ
  deriving DecidableEq

namespace Form

def det (F : Form) := F.first * F.last - F.cross ^ 2

def pair (F : Form) (z w : Point) := F.first * z.1 * w.1 +
  F.cross * (z.1 * w.2 + z.2 * w.1) + F.last * z.2 * w.2

def quad (F : Form) (z : Point) := F.pair z z

def Reduced (F : Form) (b : ℕ) : Prop := F.det = b ∧ 0 < F.first ∧
  |2 * F.cross| ≤ F.first ∧ F.first ≤ F.last

def Equivalent (F G : Form) : Prop := ∃ f : Point ≃ Point,
  ∀ z w : Point, G.pair (f z) (f w) = F.pair z w ∧ wedge (f z) (f w) = wedge z w

lemma Equivalent.trans {F G H : Form} (hf : F.Equivalent G) (hg : G.Equivalent H) :
    F.Equivalent H := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨g, hg⟩ := hg
  exact ⟨f.trans g, fun z w => ⟨(hg _ _).1.trans (hf z w).1, (hg _ _).2.trans (hf z w).2⟩⟩

def shear (F : Form) (k : ℤ) : Form :=
  ⟨F.first, F.cross + k * F.first, F.last + 2 * k * F.cross + k ^ 2 * F.first⟩

def turn (F : Form) : Form := ⟨F.last, -F.cross, F.first⟩

lemma shear_equiv (F : Form) (k : ℤ) : F.Equivalent (F.shear k) := by
  let f : Point ≃ Point := {
    toFun := fun z => (z.1 - k * z.2, z.2)
    invFun := fun z => (z.1 + k * z.2, z.2)
    left_inv := by intro z; simp
    right_inv := by intro z; simp }
  refine ⟨f, fun z w => ?_⟩
  dsimp [f, pair, wedge, shear]
  constructor <;> ring

lemma turn_equiv (F : Form) : F.Equivalent F.turn := by
  let f : Point ≃ Point := {
    toFun := fun z => (z.2, -z.1)
    invFun := fun z => (-z.2, z.1)
    left_inv := by intro z; simp
    right_inv := by intro z; simp }
  refine ⟨f, fun z w => ?_⟩
  dsimp [f, pair, wedge, turn]
  constructor <;> ring

lemma center (F : Form) (ha : 0 < F.first) :
    ∃ k : ℤ, |2 * (F.shear k).cross| ≤ F.first := by
  let u := 2 * F.cross + F.first
  let v := 2 * F.first
  have hv : 0 < v := by unfold v; omega
  refine ⟨-(u / v), ?_⟩
  have he : 2 * (F.shear (-(u / v))).cross = u % v - F.first := by
    rw [Int.emod_def]
    dsimp [shear, u, v]; ring
  rw [he, abs_le]
  have hlo := Int.emod_nonneg u hv.ne'
  have hhi := Int.emod_lt_of_pos u hv
  unfold v at *
  omega

theorem reduce (F : Form) {b : ℕ} (hb : 0 < b) (ha : 0 < F.first) (hd : F.det = b) :
    ∃ G : Form, G.Reduced b ∧ F.Equivalent G := by
  classical
  let P := fun n : ℕ => ∃ G : Form,
    G.first = n ∧ 0 < G.first ∧ G.det = b ∧ F.Equivalent G
  have hp : ∃ n, P n := ⟨F.first.toNat, F, (Int.toNat_of_nonneg ha.le).symm,
    ha, hd, Equiv.refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨G, hg, hg0, hgd, he⟩ := Nat.find_spec hp
  obtain ⟨k, hk⟩ := G.center hg0
  let H := G.shear k
  have hdet : H.det = b := by
    rw [← hgd]; dsimp [H, det, shear]; ring
  have hpos : 0 < H.first := hg0
  have hlast : 0 < H.last := by
    unfold det at hdet
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hn, sq_nonneg H.cross,
      (Nat.cast_pos.mpr hb : (0 : ℤ) < b)]
  have heq := he.trans (G.shear_equiv k)
  have hturn : H.turn.det = b := by rw [← hdet]; dsimp [turn, det]; ring
  have hmin : Nat.find hp ≤ H.last.toNat := Nat.find_min' hp
    ⟨H.turn, (Int.toNat_of_nonneg hlast.le).symm, hlast, hturn, heq.trans H.turn_equiv⟩
  exact ⟨H, ⟨hdet, hpos, hk, by change G.first ≤ H.last; omega⟩, heq⟩

lemma Reduced.coefficients {F : Form} {b : ℕ} (hf : F.Reduced b) :
    F.first ^ 2 * 3 ≤ 4 * (b : ℤ) ∧ F.last ≤ 2 * (b : ℤ) := by
  obtain ⟨hd, ha, hh, hc⟩ := hf
  unfold det at hd
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hsq
  have ha' : 1 ≤ F.first := by omega
  have hc' := ha'.trans hc
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc ha.le,
    mul_le_mul_of_nonneg_right ha' (by omega : 0 ≤ F.last)]

theorem reduced_count {b : ℕ} (S : Finset Form) (hs : ∀ F ∈ S, F.Reduced b) :
    S.card ≤ 12 * b := by
  let M := Nat.sqrt (4 * b)
  let A := Icc 1 M
  let H := Icc (-(M : ℤ)) (M : ℤ)
  have hc : S.card ≤ (A ×ˢ H).card := by
    refine card_le_card_of_injOn (fun F => (F.first.toNat, F.cross)) ?_ ?_
    · intro F hF
      have hf := hs F hF
      have ha := hf.2.1
      have hh := abs_le.mp hf.2.2.1
      have hA : F.first.toNat ≤ M := by
        rw [show M = Nat.sqrt (4 * b) from rfl, Nat.le_sqrt']
        have hs' : F.first ^ 2 ≤ 4 * (b : ℤ) := by nlinarith [hf.coefficients.1]
        have hcast : (F.first.toNat : ℤ) ^ 2 ≤ 4 * (b : ℤ) := by
          rwa [Int.toNat_of_nonneg ha.le]
        exact_mod_cast hcast
      change (F.first.toNat, F.cross) ∈ A ×ˢ H
      simp only [mem_product, A, H, mem_Icc]
      omega
    · rintro ⟨a, h, c⟩ hf ⟨a', h', c'⟩ hg he
      obtain ⟨hd, ha, _⟩ := hs _ hf
      obtain ⟨hd', ha', _⟩ := hs _ hg
      simp only [Prod.mk.injEq, det] at he hd hd' ha ha'
      obtain ⟨he, rfl⟩ := he
      have : a = a' := by omega
      subst a'
      have : c = c' := mul_left_cancel₀ ha.ne' (by omega)
      subst c'
      rfl
  have hh : H.card = 2 * M + 1 := by unfold H; rw [Int.card_Icc]; omega
  rw [card_product, hh, show A.card = M by simp [A]] at hc
  have hsq : M ^ 2 ≤ 4 * b := Nat.le_sqrt'.mp le_rfl
  nlinarith

end Form
open Finset ArithmeticFunction Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (largeCut smallCut beta unitModuli log_large)
noncomputable section

def Represents (F : Form) (w : Point) (x y : ℤ) : Prop :=
  ∃ z : Point, F.pair z w = x ∧ wedge w z = y

structure Chart (b d r : ℕ) (F : Form) (w : Point) : Prop where
  reduced : F.Reduced b
  norm : F.quad w = d
  primitive : ∃ z : Point, wedge w z = 1
  represents : ∀ x y : ℤ, Represents F w x y ↔ (d : ℤ) ∣ y - x * r

theorem chart_exists {b d r : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (hr : r ∈ roots b d) :
    ∃ p : Form × Point, Chart b d r p.1 p.2 := by
  have hd' : (0 : ℤ) < d := Nat.cast_pos.mpr hd
  have hdiv : d ∣ 1 + b * r ^ 2 := by
    simpa only [Nat.dvd_iff_mod_eq_zero, form, one_pow, one_mul] using (mem_filter.mp hr).2
  obtain ⟨a, ha⟩ := id hdiv
  have ha' : 0 < a := Nat.pos_of_ne_zero (by intro hz; rw [hz, mul_zero] at ha; omega)
  have he : (1 : ℤ) + b * (r : ℤ) ^ 2 = d * (a : ℤ) := by exact_mod_cast ha
  let G : Form := ⟨a, (b : ℤ) * r, (b : ℤ) * d⟩
  let v : Point := (d, -(r : ℤ))
  have hdet : G.det = b := by
    dsimp [G, Form.det]
    linear_combination -(b : ℤ) * he
  have hpair (z : Point) : G.pair z v = z.1 := by
    dsimp [G, v, Form.pair]
    linear_combination -z.1 * he
  obtain ⟨F, hf, f, hmap⟩ := G.reduce hb (Nat.cast_pos.mpr ha') hdet
  refine ⟨(F, f v), hf, (hmap v v).1.trans (hpair v), ?_, ?_⟩
  · let u : Point := (Nat.gcdA r d, Nat.gcdB r d)
    refine ⟨f u, (hmap v u).2.trans ?_⟩
    have hg := Nat.gcd_eq_gcd_ab r d
    rw [(show r.Coprime d by
      apply Nat.Coprime.of_dvd_right hdiv
      rw [add_comm, sq, mul_left_comm, Nat.coprime_mul_left_add_right]; simp).gcd_eq_one, Nat.cast_one] at hg
    dsimp [u, v, wedge]
    linear_combination -hg
  · intro x y
    constructor
    · rintro ⟨z, hx, hy⟩
      obtain ⟨t, rfl⟩ := f.surjective z
      rw [(hmap t v).1, hpair] at hx
      rw [(hmap v t).2] at hy
      refine ⟨t.2, ?_⟩
      rw [← hy, ← hx]
      dsimp [wedge, v]; ring
    · rintro ⟨m, hm⟩
      refine ⟨f (x, m), (hmap _ _).1.trans (hpair _), (hmap _ _).2.trans ?_⟩
      dsimp [wedge, v]; linarith

lemma Chart.unique_label {b d r e s : ℕ} {F : Form} {w : Point}
    (hd : Chart b d r F w) (he : Chart b e s F w) (hr : r < d) (hs : s < e) :
    d = e ∧ r = s := by
  have hde : d = e := Int.ofNat_inj.mp (hd.norm.symm.trans he.norm)
  subst e
  have hv := (he.represents 1 r).mp ((hd.represents 1 r).mpr (by simp))
  rw [one_mul] at hv
  exact ⟨rfl, ((Nat.modEq_iff_dvd.mpr hv).eq_of_lt_of_lt hs hr).symm⟩

def project (F : Form) (w z : Point) : ℕ × ℤ := ((F.pair z w).toNat, wedge w z)

lemma project_inj {F : Form} {w z t : Point} (hw : F.quad w ≠ 0)
    (hz : 0 < (project F w z).1)
    (he : project F w z = project F w t) : z = t := by
  simp only [project, Prod.mk.injEq] at hz he
  have hp : F.pair z w = F.pair t w := by omega
  have hv := he.2
  unfold Form.pair at hp
  unfold wedge at hv
  apply Prod.ext <;> apply mul_left_cancel₀ hw <;> unfold Form.quad Form.pair
  · linear_combination w.1 * hp - (F.cross * w.1 + F.last * w.2) * hv
  · linear_combination w.2 * hp + (F.first * w.1 + F.cross * w.2) * hv

lemma norm_identity {b d r : ℕ} {F : Form} {w : Point} (h : Chart b d r F w) (hd : 1 ≤ d)
    {z : Point} (hz : 0 < (project F w z).1) : value b (project F w z) / d = (F.quad z).toNat := by
  have hpos : 0 ≤ F.pair z w := by simp only [project] at hz; omega
  have hmul : (value b (project F w z) : ℤ) = (d : ℤ) * F.quad z := by
    rw [value_eq]
    simp only [project, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Int.toNat_of_nonneg hpos,
      Int.natAbs_sq, ← h.norm, ← h.reduced.1]
    unfold Form.quad Form.pair Form.det wedge
    ring
  have he : value b (project F w z) = d * (F.quad z).toNat := by
    have hq : 0 ≤ F.quad z := nonneg_of_mul_nonneg_right
      (hmul ▸ (Nat.cast_nonneg _ : (0 : ℤ) ≤ value b (project F w z))) (Nat.cast_pos.mpr hd)
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul, Int.toNat_of_nonneg hq, hmul]
  rw [he, Nat.mul_div_cancel_left _ hd]

def latticeWeight (F : Form) (w : Point) (X θ : ℝ) (z : Point) :=
  if largeCut X < (F.quad z).toNat then
    ((moebius (F.quad z).toNat : ℝ) *
      beta (smallCut X θ) (F.quad w).toNat) else 0

def latticeRow (b : ℕ) (F : Form) (w : Point) (X θ : ℝ) (q c : ℕ) :=
  ∑' z : Point, if project F w z ∈ primitive b X q c then latticeWeight F w X θ z else 0

lemma row_transport {b d r : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) {F : Form} {w : Point}
    (h : Chart b d r F w) (X θ : ℝ) (q c : ℕ) : row b X θ q c d r = latticeRow b F w X θ q c := by
  let S := primitive b X q c
  have hpos {t : ℕ × ℤ} (ht : t ∈ S) : 0 < t.1 :=
    ((mem_box hb).mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  have hw : F.quad w ≠ 0 := by rw [h.norm]; exact Nat.cast_ne_zero.mpr (by omega)
  have hi : Set.InjOn (project F w) (project F w ⁻¹' (S : Set (ℕ × ℤ))) :=
    fun _ hz _ _ => project_inj hw (hpos hz)
  let L := S.preimage (project F w) hi
  have hres (t : ℕ × ℤ) : Ogp12DiagonalWeighted_aux.residual d r t = 0 ↔ Represents F w t.1 t.2 := by
    rw [h.represents, ← CharP.intCast_eq_zero_iff (ZMod d) d]
    simp only [Ogp12DiagonalWeighted_aux.residual, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have himage : L.image (project F w) = S.filter fun t => Ogp12DiagonalWeighted_aux.residual d r t = 0 := by
    ext t
    rw [mem_filter, hres]
    constructor
    · intro ht
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
      have hs : project F w z ∈ S := mem_preimage.mp hz
      have hp := hpos hs
      refine ⟨hs, z, ?_, rfl⟩
      simp only [project] at hp ⊢
      omega
    · rintro ⟨ht, z, hx, hy⟩
      have he : project F w z = t := by simp only [project, hx, hy, Int.toNat_natCast, Prod.mk.eta]
      exact mem_image.mpr ⟨z, mem_preimage.mpr (he.symm ▸ ht), he⟩
  have hinj : Set.InjOn (project F w) L := fun _ hz _ ht => hi (mem_preimage.mp hz) (mem_preimage.mp ht)
  rw [latticeRow, tsum_eq_sum (s := L) (fun z hz => ite_eq_right fun hh => hz (mem_preimage.mpr hh))]
  unfold row
  have hsub : L.image (project F w) ⊆ primitive b X q c := by rw [himage]; exact filter_subset _ _
  rw [← sum_subset hsub (by
    intro t ht hnot
    have hn : Ogp12DiagonalWeighted_aux.residual d r t ≠ 0 := fun he =>
      hnot (himage.symm ▸ mem_filter.mpr ⟨ht, he⟩)
    simp only [entry, hn, and_false, ite_false]), sum_image hinj]
  refine sum_congr rfl fun z hz => ?_
  have ht : project F w z ∈ S := mem_preimage.mp hz
  have hr : Ogp12DiagonalWeighted_aux.residual d r (project F w z) = 0 := by
    have hm := mem_image_of_mem (project F w) hz
    rw [himage, mem_filter] at hm
    exact hm.2
  rw [ite_eq_left ht, entry, norm_identity h hd (hpos ht), latticeWeight, h.norm,
    Int.toNat_natCast]
  simp only [hr, and_true]

def shell (F : Form) (T : ℕ) (w : Point) : Prop :=
  (T : ℤ) ≤ F.quad w ∧ F.quad w ≤ 2 * (T : ℤ) ∧ ∃ z : Point, wedge w z = 1

def classCost (b : ℕ) (X θ : ℝ) (c : ℕ → ℕ) (F : Form) (w : Point) : ℝ :=
  (∑ q ∈ unitModuli X θ c, |latticeRow b F w X θ q (c q)|) ^ 2

def ClassSaving (θ E : ℝ) (S : ℕ → Prop) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
  ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ c : ℕ → ℕ, ∀ T : ℕ, 1 ≤ T → T ≤ ⌊X⌋₊ →
  ∀ F : Form, F.Reduced b → ∀ W : Finset Point, (∀ w ∈ W, shell F T w) →
    (T : ℝ) * (∑ w ∈ W, classCost b X θ c F w) ≤ (X / Real.log X ^ j) ^ 2

theorem class_decomposition {b T : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ T) :
    ∃ S : Finset (Form × Point), (∀ p ∈ S, p.1.Reduced b ∧ shell p.1 T p.2) ∧
    ∀ (X θ : ℝ) (c : ℕ → ℕ), rowEnergy b X θ c T = ∑ p ∈ S, classCost b X θ c p.1 p.2 := by
  classical
  let L := (Icc T (2 * T)).sigma (roots b)
  have hmem (p : Σ _ : ℕ, ℕ) (hp : p ∈ L) : p.1 ∈ Icc T (2 * T) ∧ p.2 ∈ roots b p.1 :=
    mem_sigma.mp hp
  have hex : ∀ p : Σ _ : ℕ, ℕ, ∃ v : Form × Point, p ∈ L → Chart b p.1 p.2 v.1 v.2 := by
    intro p
    by_cases hp : p ∈ L
    · obtain ⟨v, hv⟩ := chart_exists hb (ht.trans (mem_Icc.mp (hmem p hp).1).1) (hmem p hp).2
      exact ⟨v, fun _ => hv⟩
    · exact ⟨(⟨1, 0, b⟩, 0), fun h => (hp h).elim⟩
  choose f hf using hex
  have hi : Set.InjOn f L := by
    rintro ⟨d, r⟩ hp ⟨e, s⟩ hu he
    have h₁ := hf ⟨d, r⟩ hp
    have h₂ := hf ⟨e, s⟩ hu
    rw [he] at h₁
    obtain ⟨hd, hr⟩ := h₁.unique_label h₂ ((root_iff _ _).mp (hmem _ hp).2).1
      ((root_iff _ _).mp (hmem _ hu).2).1
    change d = e at hd
    change r = s at hr
    subst e; subst s; rfl
  refine ⟨L.image f, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    have h := hf v hv
    obtain ⟨hd, hd'⟩ := mem_Icc.mp (hmem v hv).1
    exact ⟨h.reduced, by rw [h.norm]; exact_mod_cast hd,
      by rw [h.norm]; exact_mod_cast hd', h.primitive⟩
  · intro X θ c
    rw [sum_image hi, rowEnergy, show L = (Icc T (2 * T)).sigma (roots b) from rfl, sum_sigma]
    refine sum_congr rfl fun d hd => sum_congr rfl fun r hr => ?_
    have hh := hf ⟨d, r⟩ (mem_sigma.mpr ⟨hd, hr⟩)
    unfold rowCost classCost
    simp only [row_transport hb (ht.trans (mem_Icc.mp hd).1) hh]

theorem class_energy {b T : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ T) {X θ : ℝ} {c : ℕ → ℕ} {B : ℝ}
    (hB : 0 ≤ B) (he : ∀ F : Form, F.Reduced b → ∀ W : Finset Point, (∀ w ∈ W, shell F T w) →
      (T : ℝ) * (∑ w ∈ W, classCost b X θ c F w) ≤ B) :
    (T : ℝ) * rowEnergy b X θ c T ≤ 12 * b * B := by
  obtain ⟨S, hs, hrow⟩ := class_decomposition hb ht
  let R := S.image Prod.fst
  have hm : ∀ p ∈ S, p.1 ∈ R := fun p hp => mem_image_of_mem _ hp
  have hr : ∀ F ∈ R, F.Reduced b := by
    intro F hF
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hF
    exact (hs p hp).1
  have hc : (R.card : ℝ) ≤ 12 * b := by exact_mod_cast Form.reduced_count R hr
  rw [hrow, ← sum_fiberwise_of_maps_to hm (fun p => classCost b X θ c p.1 p.2), mul_sum]
  refine le_trans (b := ∑ _F ∈ R, B) (sum_le_sum ?_) ?_
  · intro F hF
    let P := S.filter fun p => p.1 = F
    have hw : ∀ w ∈ P.image Prod.snd, shell F T w := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
      obtain ⟨hp, heq⟩ := mem_filter.mp hp
      rw [← heq]; exact (hs p hp).2
    have hi : Set.InjOn Prod.snd (↑P : Set (Form × Point)) := by
      intro p hp t ht heq
      have hpf : p.1 = F := (mem_filter.mp hp).2
      have htf : t.1 = F := (mem_filter.mp ht).2
      exact Prod.ext (hpf.trans htf.symm) heq
    have hh := he F (hr F hF) _ hw
    rw [sum_image hi] at hh
    refine le_trans (le_of_eq ?_) hh
    exact congrArg (fun t : ℝ => (T : ℝ) * t) (sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2])
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hB

theorem row_saving {θ E : ℝ} {S : ℕ → Prop} (h : ClassSaving θ E S) : RowSaving θ E S := by
  intro j
  let k := ⌈E⌉₊ + 1
  filter_upwards [eventually_gt_atTop 1, log_large 12, h (k + j)] with X hx hl he
  intro b hb hbx hS c T ht htX
  have hl1 : 1 ≤ Real.log X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hb' : (b : ℝ) ≤ Real.log X ^ ⌈E⌉₊ := hbx.trans (by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hl1 (Nat.le_ceil E))
  have hcost : 12 * (b : ℝ) ≤ (Real.log X ^ k) ^ 2 := by
    refine le_trans ?_ (le_self_pow₀ (one_le_pow₀ hl1) (by decide : 2 ≠ 0))
    rw [show k = ⌈E⌉₊ + 1 from rfl, pow_succ']
    exact mul_le_mul hl hb' (by positivity) hl0.le
  refine (class_energy (by omega : 1 ≤ b) ht (sq_nonneg _) (he b hb hbx hS c T ht htX)).trans ?_
  refine (mul_le_mul_of_nonneg_right hcost (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow, pow_add (Real.log X) k j]; field_simp

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
