import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior024
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior025
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior029
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior032
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior033
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior034
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

structure Reso where
  X : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  L : Layout Plane X
  T : X → ℂ

instance (a : Reso) : Fintype a.X := a.fin
instance (a : Reso) : Nonempty a.X := a.ne

namespace Reso

variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]

def mul (A B : Reso) : Reso where
  X := A.X × B.X
  L := A.L.prod B.L
  T := tmul A.T B.T

def pi (f : J → Reso) : Reso where
  X := ∀ i, (f i).X
  L := Layout.pi (fun i => (f i).L)
  T := tpi (fun i => (f i).T)

abbrev pow (A : Reso) (n : ℕ) := pi fun _ : Fin n => A
def price (v : Profile) (A : Reso) := v.ρ A.L A.T

abbrev ints := (Int.castRingHom ℂ).range

structure Relay (A B : Reso) (p b : ℝ) where
  k : A.X × B.X → ℂ
  int (z) : k z ∈ ints
  budget : TP (A.L.prod B.L) k p
  amp (x) : ∑ y, ‖k (x, y)‖ ≤ 2 ^ b
  send (y) : ∑ x, A.T x * k (x, y) = B.T y

abbrev Gives (A B : Reso) (p b : ℝ) := Nonempty (Relay A B p b)

namespace Gives

lemma mono (h : A.Gives B p b) (hp : p ≤ q) (hb : b ≤ c) : A.Gives B q c :=
  ⟨⟨_, h.some.int, h.some.budget.mono hp, fun x => (h.some.amp x).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb), h.some.send⟩⟩

lemma push (h : Push A.L A.T B.L B.T) : A.Gives B 0 0 := by
  obtain ⟨f, hf, e⟩ := h.formula
  refine ⟨⟨_, ?_, (Layout.pure_eq (hf.comp (A.L.local_fst B.L)) (A.L.local_snd B.L)).tp,
    ?_, fun y => (e y).symm⟩⟩
  · intro z; split <;> simp
  · intro x; simp [apply_ite norm]

lemma equiv (e : A.X ≃ B.X) (he : A.L.Local B.L e) (eq : ∀ x, A.T x = B.T (e x)) :
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  ⟨push ⟨e, he, fun g => Fintype.sum_equiv e _ _ (fun x => by rw [eq])⟩,
   push ⟨e.symm, he.symm, fun g => Fintype.sum_equiv e.symm _ _ (fun y => by rw [eq (e.symm y), e.apply_symm_apply])⟩⟩

lemma refl (A : Reso) : A.Gives A 0 0 := push ⟨id, A.L.local_id, fun _ => rfl⟩

lemma price_le (h : A.Gives B p b) {v : Profile} (hv : v.Good) :
    B.price v ≤ A.price v * 2 ^ p := by
  obtain ⟨r⟩ := h
  unfold price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
  rw [← v.mul]
  apply v.mono
  have hs : (B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
      (fun z => (z.2, z.2, z.1)) := fun _ _ _ e => ⟨e.2, e.2, e.1⟩
  simpa only [mul_one, tmul_apply, r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
    ((B.L.prod A.L).pure_const 1)

lemma sum_amp (r : Relay A B p b) (f : A.X → ℂ) :
    ∑ y, ‖∑ x, f x * r.k (x, y)‖ ≤ (∑ x, ‖f x‖) * 2 ^ b := by
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ => ?_)
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (r.amp x) (norm_nonneg _)

lemma trans (h : A.Gives B p b) (g : B.Gives C q c) :
    A.Gives C (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  refine ⟨⟨fun z => ∑ y, r.k (z.1, y) * s.k (y, z.2), fun z => sum_mem fun _ _ =>
    mul_mem (r.int _) (s.int _), ?_, fun x => ?_, fun z => ?_⟩⟩
  · have he : ((A.L.prod C.L).prod B.L).Local ((A.L.prod B.L).prod (B.L.prod C.L))
        (fun x => ((x.1.1, x.2), x.2, x.1.2)) :=
      fun _ _ _ e => ⟨⟨e.1.1, e.2⟩, e.2, e.1.2⟩
    exact ((r.budget.tmul s.budget).pull he).contract
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact (sum_amp s (fun y => r.k (x, y))).trans
      (mul_le_mul_of_nonneg_right (r.amp x) (by positivity))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, r.send, s.send]

lemma pre (h : B.Gives C p b) (g : A.Gives B 0 0) : A.Gives C p b := by
  simpa using g.trans h
lemma post (h : A.Gives B p b) (g : B.Gives C 0 0) : A.Gives C p b := by
  simpa using h.trans g

lemma mul {D : Reso} (h : A.Gives B p b) (g : C.Gives D q c) :
    (A.mul C).Gives (B.mul D) (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  have he : ((A.L.prod C.L).prod (B.L.prod D.L)).Local ((A.L.prod B.L).prod (C.L.prod D.L))
      (fun x => ((x.1.1, x.2.1), x.1.2, x.2.2)) :=
    fun _ _ _ e => ⟨⟨e.1.1, e.2.1⟩, e.1.2, e.2.2⟩
  unfold Reso.mul
  refine ⟨⟨_, fun _ => mul_mem (r.int _) (s.int _), (r.budget.tmul s.budget).pull he,
    fun x => ?_, fun z => ?_⟩⟩
  · simp only [Fintype.sum_prod_type, norm_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (r.amp _) (s.amp _) (by positivity) (by positivity)
  · simp only [Fintype.sum_prod_type, tmul_apply, ← r.send, ← s.send]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma carry (h : A.Gives B p b) (C : Reso) : (A.mul C).Gives (B.mul C) p b := by
  simpa using h.mul (refl C)

lemma pi {f g : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Gives (g i) (P i) (S i)) :
    (Reso.pi f).Gives (Reso.pi g) (∑ i, P i) (∑ i, S i) := by
  let r i := (h i).some
  have he : ((Reso.pi f).L.prod (Reso.pi g).L).Local
      (Layout.pi (fun i => (f i).L.prod (g i).L)) (fun x i => (x.1 i, x.2 i)) :=
    fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
  unfold Reso.pi at *
  refine ⟨⟨_, ?_, (TP.tpi (fun i => (r i).budget)).pull he, fun x => ?_, fun z => ?_⟩⟩
  · exact fun _ => prod_mem fun i _ => (r i).int _
  · simp only [tpi_apply, norm_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← Fintype.prod_sum (fun i y => ‖(r i).k (x i, y)‖)]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (r i).amp _
  · simp only [tpi_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (f i).T x * (r i).k (x, z i))]
    exact Finset.prod_congr rfl fun i _ => (r i).send _

lemma pow0 (h : A.Gives B 0 0) (n : ℕ) : (A.pow n).Gives (B.pow n) 0 0 := by
  simpa using pi (fun _ : Fin n => h)

lemma fold_mul (A B : Reso) (n : ℕ) :
    ((A.pow n).mul (B.pow n)).Gives ((A.mul B).pow n) 0 0 := by
  refine (equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩) ?_).2
  exact fun x => Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2)

lemma fold_pi (f : J → Reso) (n : ℕ) :
    let A := (Reso.pi f).pow n
    let B := Reso.pi (fun i => (f i).pow n)
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  equiv (Equiv.piComm _) (fun _ _ _ e i j => e j i) (fun x =>
    Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => (f i).T (x j i)))

end Gives

def Done (A : Reso) (p : ℝ) : Prop :=
  IsTarget A.L A.T p ∧ ∀ v : Profile, v.Tight → A.price v = 2 ^ p

def Ready (A : Reso) (p b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B q, Done B q ∧
    ∀ᶠ n : ℕ in atTop, (A.pow n).Gives (B.pow n) ((q - p + ε) * n) (b * n)

lemma price_mul (A B : Reso) (v : Profile) : (A.mul B).price v = A.price v * B.price v :=
  v.mul A.L B.L A.T B.T

lemma price_pow (A : Reso) (v : Profile) (n : ℕ) : (A.pow n).price v = A.price v ^ n :=
  v.pow A.L A.T n

lemma Done.mul (h : A.Done p) (g : B.Done q) : (A.mul B).Done (p + q) :=
  ⟨h.1.prod g.1, fun v hv => by rw [price_mul, h.2 v hv, g.2 v hv,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]⟩

lemma Done.pi {f : J → Reso} {P : J → ℝ} (h : ∀ i, (f i).Done (P i)) :
    (Reso.pi f).Done (∑ i, P i) := by
  refine ⟨IsTarget.pi (fun i => (h i).1), fun v hv => ?_⟩
  rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (f i).L) (fun i => (f i).T)).trans
    (Finset.prod_congr rfl (fun i _ => (h i).2 v hv))

namespace Ready

lemma mono (h : A.Ready p b) (hp : q ≤ p) (hb : b ≤ c) : A.Ready q c := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h ε he
  exact ⟨B, r, hr, g.mono (fun _ hn => hn.mono (by gcongr) (by gcongr))⟩

lemma closed (h : ∀ ε : ℝ, 0 < ε → A.Ready (p-ε) b) : A.Ready p b := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h _ (half_pos he) _ (half_pos he)
  rw [show r - (p - ε/2) + ε/2 = r-p+ε by ring] at g
  exact ⟨B, r, hr, g⟩

lemma of_done (h : A.Gives B 0 0) (g : B.Done p) : A.Ready p 0 :=
  fun _ he => ⟨B, p, g, .of_forall fun n => (h.pow0 n).mono (by rw [sub_self]; positivity)
    (by simp)⟩

lemma step {r : ℝ} (hc : C.Done r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (A.pow n).Gives ((B.pow n).mul (C.pow n)) ((q-p + r+ε) * n) (b * n))
    (g : B.Ready q c) : A.Ready p (b + c) := by
  intro ε he
  obtain ⟨D, d, hd, gd⟩ := g _ (half_pos he)
  refine ⟨_, _, hd.mul hc, ?_⟩
  filter_upwards [h _ (half_pos he), gd] with n s f
  exact ((s.trans (f.carry _)).post (Gives.fold_mul D C n)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

lemma pi {f : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Ready (P i) (S i)) :
    (Reso.pi f).Ready (∑ i, P i) (∑ i, S i) := by
  intro ε he
  let δ := ε / (Fintype.card J + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose g Q hg e using fun i => h i δ hd
  refine ⟨_, _, Done.pi hg, ?_⟩
  filter_upwards [eventually_all.mpr e] with n hn
  refine (((Gives.pi hn).pre (Gives.fold_pi f n).1).post (Gives.fold_pi g n).2).mono ?_
    (by rw [Finset.sum_mul])
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hm : δ * (Fintype.card J + 1) = ε := div_mul_cancel₀ _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [hd, hm]) (Nat.cast_nonneg _)

end Ready

lemma log_le {v : Profile} (hv : v.Good) {r x y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : A.Gives B (r * n) b) (hx : A.price v = 2 ^ (x * n)) (hy : B.price v = 2 ^ (y * n)) :
    y ≤ x + r := by
  have ht := h.price_le hv
  rwa [hy, hx, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), ← add_mul,
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)] at ht

lemma price_pow_eq {v : Profile} (hp : A.price v = 2 ^ p) (n : ℕ) :
    (A.pow n).price v = 2 ^ (p * n) := by
  rw [price_pow, hp, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]

lemma Ready.lower (h : A.Ready p b) {v : Profile} (hv : v.Tight) (hq : A.price v = 2 ^ q) :
    p ≤ q := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨B, r, hr, g⟩ := h ε he
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and g).exists
  have hb := log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
  linarith only [hb]

end Reso

open Reso
namespace Cap

def label (s : Finset Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := s → I
  L := sh s I
  T := shared _ _ _

def edge (a b : Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := I × I
  L := Layout.wire a b I
  T := wire I ℂ

lemma edge_done (a b : Plane) (I : Type) [Fintype I] [Nonempty I] :
    (edge a b I).Done (dist a b * bits I) :=
  ⟨.wire .., fun v hv => by rw [← hv]; exact v.wire_eq ..⟩

variable {s t : Finset Plane} {a b c : Plane} (I : Type) [Fintype I] [Nonempty I]

lemma label_fold (s : Finset Plane) (n : ℕ) :
    let A := label s (Fin n → I)
    let B := (label s I).pow n
    A.Gives B 0 0 ∧ B.Gives A 0 0 := by
  refine Gives.equiv (Equiv.piComm _)
    (fun _ _ _ h i j t => congrFun (h j t) i) ?_
  intro x
  simp [label, pow, Reso.pi, shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl

lemma edge_fold (a b : Plane) (n : ℕ) :
    (edge a b (Fin n → I)).Gives ((edge a b I).pow n) 0 0 := by
  refine (Gives.equiv (B := edge a b (Fin n → I)) (A := (edge a b I).pow n)
    (Equiv.arrowProdEquivProdArrow ..)
    (fun _ _ _ h => ⟨fun e => funext fun i => (h i).1 e, fun e => funext fun i => (h i).2 e⟩) ?_).2
  simp [edge, pow, Reso.pi, wire, Finset.prod_boole, funext_iff]
  exact fun _ => if_congr Iff.rfl rfl rfl

variable {I}

lemma graft {A B : Reso} {p : ℝ} (d : B.X → A.X) (hd : B.L.Local A.L d)
    (g : B.X → I) (hin : ∀ y z, d y = d z → g y = g z → y = z) (m : B.X → Prop)
    (hm : TP B.L (fun y => if m y then 1 else 0) p)
    (h : ∀ y, A.T (d y) * (if m y then 1 else 0) = B.T y) : A.Gives B p (bits I) := by
  refine ⟨⟨fun z => (if d z.2 = z.1 then 1 else 0) * if m z.2 then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro z; split <;> split <;> simp
  · rw [← zero_add p]
    exact (Layout.pure_eq (hd.comp (A.L.local_snd B.L)) (A.L.local_fst B.L)).tp.mul
      (hm.pull (A.L.local_snd B.L))
  · intro x
    simp only [apply_ite norm, norm_one, norm_zero, ite_mul, one_mul, zero_mul,
      rpow_bits]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_le, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _)
      (fun y hy z hz => hin y z (((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).symm))
  · intro y
    simpa using h y

lemma insert_gives (ha : a ∈ s) (hb : b ∈ s) {p : ℝ}
    (m : Mask a b c I p) :
    (label s I).Gives ((label (insert c s) I).mul (edge a b I)) p (3 * bits I) := by
  let t := insert c s
  let j (x : s) : t := ⟨_, Finset.mem_insert_of_mem x.property⟩
  let ia : s := ⟨a, ha⟩
  let ib : s := ⟨b, hb⟩
  let ic : t := ⟨c, Finset.mem_insert_self ..⟩
  have sites (w : t) : w = ic ∨ ∃ x, w = j x :=
    (Finset.mem_insert.mp w.property).imp Subtype.ext (fun h => ⟨⟨_, h⟩, rfl⟩)
  rw [show 3 * bits I = bits (I × I × I) by rw [bits_prod, bits_prod]; ring]
  refine graft (fun z i => z.1 (j i)) (fun _ _ _ h i => h.1 (j i))
    (fun z => (z.1 ic, z.2)) ?_
    (fun z => m.test (z.1 (j ia)) z.2.1 (z.1 (j ib)) z.2.2 (z.1 ic))
    (m.tp (fun _ _ h => h.1 (j ia) rfl) (fun _ _ h => h.2.1 rfl)
      (fun _ _ h => h.1 (j ib) rfl) (fun _ _ h => h.2.2 rfl)
      (fun _ _ h => h.1 ic rfl)) ?_
  · intro y z hd hg
    refine Prod.ext (funext fun w => ?_) ((Prod.mk.inj hg).2)
    rcases sites w with rfl|⟨x, rfl⟩
    · exact (Prod.mk.inj hg).1
    · exact congrFun hd x
  rintro ⟨y, u, v⟩

  simp only [label, Reso.mul, edge, shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hy, hm⟩
    rw [hy ib ia, m.diag] at hm
    have e (w) : y w = y (j ia) := by
      rcases sites w with rfl|⟨x, rfl⟩
      · exact hm.1
      · exact hy x ia
    exact ⟨fun x z => (e x).trans (e z).symm, hm.2⟩
  · rintro ⟨hy, h⟩
    refine ⟨fun _ _ => hy _ _, ?_⟩
    rw [hy (j ib) (j ia), m.diag]
    exact ⟨hy _ _, h⟩

variable (I)

lemma Step.relay (h : Step s t a b c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((label s I).pow n).Gives (((label t I).pow n).mul ((edge a b I).pow n))
        ((perim3 a b c * bits I + ε) * n) (3 * bits I * n) := by
  filter_upwards [eventually_mask a b c I he] with n hm
  have drop : (label (insert c s) (Fin n → I)).Gives (label t (Fin n → I)) 0 0 :=
    Gives.push (Push.sh_drop h.sub h.ne)
  have post := ((label_fold I t n).1.pre drop).mul (edge_fold I a b n)
  rw [add_zero] at post
  have g := ((insert_gives h.left h.right hm.some).pre (label_fold I s n).2).post post
  exact g.mono le_rfl (by simp [bits_fun]; exact le_of_eq (by ring))

variable {k : ℕ}

lemma Chain.ready (h : Chain s t k) {δ r : ℝ}
    (g : (label t I).Ready (width t * bits I - δ) r) :
    (label s I).Ready (width s * bits I - δ) (3 * bits I * k + r) := by
  induction h with
  | refl =>
    have := bits_nonneg I
    exact g.mono le_rfl (le_add_of_nonneg_left (by positivity))
  | @cons s t u a b c n step _ ih =>
    rw [Nat.cast_add, Nat.cast_one, show 3 * bits I * (n + 1) + r =
      3 * bits I + (3 * bits I * n + r) by ring]
    refine Ready.step (edge_done a b I) ?_ (ih g)
    intro ε he
    rw [show (width t * bits I - δ) - (width s * bits I - δ) + dist a b * bits I =
      perim3 a b c * bits I by linear_combination bits I * step.exact_gain]
    exact step.relay I he

lemma ready (hs : s.Nonempty) :
    (label s I).Ready (width s * bits I) (10 * bits (s → I)) := by
  refine Ready.closed (fun δ hd => ?_)
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hw⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  have c1 : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c2 : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    simp [t]
    exact fun x hx => (hz x hx).le

  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have last : (label u I).Ready (width u * bits I - δ) 0 :=
    (Ready.of_done drop (edge_done ..)).mono (by
      change width u ≤ _ at hw
      linarith only [he, hm, mul_le_mul_of_nonneg_right hw hb]) le_rfl
  refine (c1.ready I (c2.ready I last)).mono le_rfl ?_
  have ht : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast Finset.card_insert_le ..
  have hs1 : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  simp [bits_fun]
  linarith only [mul_le_mul_of_nonneg_right ht hb, mul_le_mul_of_nonneg_right hs1 hb, hb]

variable {v : Profile}

lemma bool_price (v : Profile) (s : Finset Plane) :
    (label s Bool).price v = 2 ^ v.overhead s :=
  (v.rpow_log _ (Profile.shared_ne _ _)).symm

lemma Step.upper (h : Step s t a b c) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and (h.relay Bool he)).exists
  rw [bits_bool, mul_one] at f
  have e : (edge a b Bool).price v = 2 ^ dist a b := by
    rw [(edge_done a b Bool).2 v hv, bits_bool, mul_one]

  have hb := log_le hv.good hn f (y := v.overhead t + dist a b)
    (price_pow_eq (bool_price ..) _) (by
      rw [price_mul, price_pow_eq (bool_price ..), price_pow_eq e, add_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2)])
  linarith only [hb, h.exact_gain]

lemma Chain.upper (h : Chain s t k) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  induction h with
  | refl => exact le_rfl
  | cons step _ ih => exact ih.trans (step.upper hv)

end Cap

theorem Profile.Tight.overhead {v : Profile} (hv : v.Tight) (s : Finset Plane) :
    v.overhead s = width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    simp [width]
  have lo := (Cap.ready Bool hs).lower hv (Cap.bool_price v s)
  rw [bits_bool, mul_one] at lo
  refine le_antisymm ?_ lo
  clear lo
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using Cap.width_pair z z
      rw [he, v.overhead_subsingleton (by simp)]
      simp [eq]
    have hu := (Cap.chain hne (fun x hx => hm x (Finset.mem_of_mem_erase hx))).upper hv
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))

namespace Label

variable (l : Label)

lemma cost_eq : l.cost = width l.S * bits (Fin l.size) := by simp [cost, bits_eq]

abbrev resource := Cap.label l.S (Fin l.size)

lemma coeff (x : l.Index) : l.resource.T x = ↑(l.tensor x) := by
  change shared _ _ ℂ x = ↑(shared _ _ ℤ x)
  unfold shared
  split <;> simp

lemma price {v : Profile} (hv : v.Tight) : l.resource.price v = 2 ^ l.cost := by
  rw [l.cost_eq, ← hv.overhead]
  exact v.sh_eq_exp ..

lemma ready : l.resource.Ready l.cost (10 * bits l.Index) := by
  rw [l.cost_eq]
  exact Cap.ready _ l.nonempty

end Label

namespace Target

variable (t : Target)

def val : t.Index → ℂ := fun x => ↑(t.Y x)

def resource : Reso where
  X := t.Index
  L := t.layout
  T := t.val

lemma resource_eq : t.resource = Reso.pi (fun i => (t.label i).resource) := by
  have eq : t.val = tpi (fun i => (t.label i).resource.T) := by
    funext x
    erw [val, Y, tpi_apply, Int.cast_prod, tpi_apply]
    exact Finset.prod_congr rfl fun i _ => ((t.label i).coeff (x i)).symm
  unfold resource
  rw [eq]
  rfl

theorem ready : t.resource.Ready t.cost (10 * bits t.Index) := by
  rw [resource_eq, bits_pi, Finset.mul_sum]
  exact Ready.pi (fun i => (t.label i).ready)

lemma supp : t.layout.supp ⊆ t.support :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (sh_supp ..).trans (fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))

theorem price {v : Profile} (hv : v.Tight) :
    v.ρ t.layout t.val = 2 ^ t.cost := by
  change t.resource.price v = _
  rw [resource_eq, cost, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (t.label i).resource.L) (fun i => (t.label i).resource.T)).trans
    (Finset.prod_congr rfl (fun i _ => (t.label i).price hv))

lemma cost_nn {v : Profile} (hv : v.Tight) : 0 ≤ t.cost := by
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [Label.cost_eq, ← hv.overhead]
  exact mul_nonneg (v.overhead_nn _) (bits_nonneg _)

end Target

namespace Profile

variable (v : Profile) {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
  {s : Finset Plane} {T U : X → ℂ} {p q : ℝ}

lemma bound_add (hL : L.supp ⊆ s) (ht : v.ρ L T ≤ 2 ^ p) (hu : v.ρ L U ≤ 2 ^ p) :
    v.ρ L (T + U) ≤ 2 ^ (p + v.overhead s) := by
  simpa [Fintype.sum_bool] using v.bound_sum hL (T := fun i => cond i T U)
    (fun | true => ht | false => hu)

lemma bound_any (hL : L.supp ⊆ s) (T : X → ℂ) :
    v.ρ L T ≤ 2 ^ (v.overhead s * bits X) := by
  let := Fintype.ofFinite X
  let d (x y : X) := (if x = y then 1 else 0) * T x
  have eq : T = ∑ x, d x := by funext; simp [d]

  rw [eq, ← zero_add (v.overhead s * bits X)]
  refine v.bound_sum hL (fun x => ?_)
  rw [Real.rpow_zero]
  exact v.le_one ((Layout.pure_eq (L.local_const _ x) L.local_id).mul (L.pure_const _))

lemma ftp_add (hw : width s ≤ 3) (hL : L.supp ⊆ s) (ht : FTP L T p) (hu : FTP L U q) :
    FTP L (T + U) (max p q + 3) := by
  refine ftp_iff.mpr fun w h => (w.bound_add hL
    (ht.mono (le_max_left p q) h.test) (hu.mono (le_max_right p q) h.test)).trans ?_
  rw [h.overhead]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)

end Profile

lemma Target.ftp_any (t : Target) (hw : width t.support ≤ 3) {B : ℝ}
    (hB : bits t.Index ≤ B) (T : t.Index → ℂ) :
    FTP t.layout T (t.cost + 3 * B) := by
  refine Profile.ftp_iff.mpr fun v h => (v.bound_any t.supp T).trans ?_
  rw [h.overhead]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_add_of_nonneg_of_le (t.cost_nn h) (mul_le_mul hw hB (bits_nonneg _) (by norm_num)))

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}

def Price.restrict (P : Price W v) (i : K →+* A)
    (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _,
      P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _,
      P.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (hf.hom i) (fun a => (h _).le.trans (hi a)) (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)

def ColdPrice.restrict (P : ColdPrice A) (i : K →+* A) : ColdPrice K where
  toPrice := P.toPrice.restrict i (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [trivAV_eq_one ((map_ne_zero_iff i i.injective).mpr hx), trivAV_eq_one hx])
  hom L T _ ha := P.hom L (i ∘ T) ha

variable [Finite X]

lemma Price.restrict_val (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).val L T = P.val L (i ∘ T) := rfl

lemma Price.restrict_real (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).real L T = P.real L (i ∘ T) := rfl

lemma ColdPrice.restrict_val (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).val L T = P.val L (i ∘ T) := rfl

lemma ColdPrice.restrict_real (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).real L T = P.real L (i ∘ T) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : Profile) {X I : Type} [Fintype I]

open scoped Classical in

private def fee (L : Layout Plane X) (T : X → ℂ) : WithBot ℝ :=
  if Nonempty X then logBot (v.ρ L T) else ⊥

private lemma fee_empty [IsEmpty X] (L : Layout Plane X) (T) :
    fee v L T = ⊥ := ite_eq_right (not_nonempty_iff.mpr inferInstance)

variable [Finite X]

private lemma fee_zero (L : Layout Plane X) : fee v L 0 = ⊥ := by
  rcases isEmpty_or_nonempty X with h | h
  · exact fee_empty ..
  · rw [fee, ite_eq_left h, v.zero, logBot_zero]

private lemma exp_fee [Nonempty X] (L : Layout Plane X) (T) :
    expBot (fee v L T) = v.ρ L T := by
  rw [fee, ite_eq_left (by infer_instance), expBot_logBot (v.nonneg ..)]

private lemma fee_eq_log (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    fee v L T = Real.log (v.ρ L T) := by
  have : Nonempty X := (Function.ne_iff.mp h).nonempty
  have hpos := zero_lt_one.trans_le (v.one_le L h)
  rw [fee, ite_eq_left this, logBot_of_ne_zero hpos.ne']

private def flex : FlexPrice Plane (trivAV ℂ) where
  val := fee v
  ultra := trivAV_ultra _
  val_eq_bot := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · simp [fee_eq_log _ _ h, h]
  val_tmul := by
    intro X Y _ _ L M T U
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_eq_expBot, expBot_add, exp_fee, exp_fee, exp_fee, v.mul]
  val_smul := by
    intro X _ L c T
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases eq_or_ne c 0 with rfl | h
    · simp [fee_zero]
    rw [trivAV_eq_one h, logBot_one, zero_add, ← expBot_eq_expBot, exp_fee, exp_fee]
    refine (v.smul_le ..).antisymm ?_
    simpa [inv_smul_smul₀ h] using v.smul_le L (c • T) c⁻¹
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    rcases isEmpty_or_nonempty X with hX | hX
    · have hU : U = 0 := funext (by simp [h])
      simp [hU, fee_zero]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    exact v.mono ((L.res_iff M ..).mpr ⟨f, hf, h⟩)

private lemma exp_scaleBot {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]

private lemma direct_fee {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    fee v L (∑ i, T i) = soft (v.overhead s) (fun i => fee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fee_empty]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot (inv_pos.mpr hw), exp_fee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [fee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => fee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    simpa [← hw] using hi
  · 
    refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm

private def cold (ht : v.Tight) (hv : Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := flex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_fee _ hs hL h
  hom := by
    intro X _ L T a ha
    change fee v _ T = scaleBot a (fee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty

      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [fee_eq_log _ _ h, fee_eq_log _ _ h, scaleBot_coe,
        Score.logρ_eq, Score.logρ_eq, he, mul_assoc]

variable (ht : v.Tight) (hv : Score.Conic v) {K : Subfield ℂ}

private lemma tpUpper : ((cold v ht hv).restrict K.subtype).tpUpper := by
  intro X _ L T p hp
  rw [ColdPrice.restrict_val]
  change fee v _ _ ≤ _
  rcases isEmpty_or_nonempty X with h | h
  · simp [fee_empty]
  rw [← expBot_le_expBot, exp_fee, expBot_coe, mul_comm,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ht.good.tp hp

private lemma archOnly [NumberField K] (hf : ThermalPrice.Height K v) :
    ArchOnly ((cold v ht hv).restrict K.subtype) := by
  intro X _ L T hT hi hall
  let := Fintype.ofFinite X
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  let H := (cold v ht hv).restrict K.subtype
  have hice : ThermalPrice.ice v L (K.subtype ∘ T) = H.real L T := by
    have h : K.subtype ∘ T ≠ 0 := by simpa [funext_iff] using hT
    apply WithBot.coe_eq_coe.mp
    rw [← H.val_eq_real L hT]
    exact (fee_eq_log _ _ h).symm
  have hmean : ∑ _σ : K →+* ℂ, (-1 + 0 : ℝ) < 0 :=
    Finset.sum_neg (by simp) Finset.univ_nonempty
  apply hf L T hT hi (fun _ => -1) 0 1 zero_lt_one hmean
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨E, Z, heq, he, hz⟩ := hall n
  dsimp only
  constructor
  · 
    intro σ
    refine ⟨E, ?_, ?_⟩
    · rw [heq, add_sub_cancel_left, hice, ← exp_fee]
      exact expBot_strictMono.monotone hz
    · simpa only [ThermalPrice.eu, archEu_mk, mul_neg_one] using he (.mk σ)
  · 
    refine ⟨tpow T n, ?_, 0, 1, odd_one, by simp, fun x => ?_⟩
    · rw [sub_self, show K.subtype ∘ (0 : (Fin n → X) → K) = 0 from funext (by simp), v.zero]
      positivity
    · simp only [neg_zero, zpow_zero, mul_one, Nat.cast_one]
      exact IsIntegral.prod _ (fun i _ => hi (x i))

theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnly H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := hp K h
  exact ⟨_, archOnly v' ht' hv' hf, tpUpper v' ht' hv'⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real NumberField Filter Topology
open OAI.NumberTheory.Transcendence Tensor Arith Gauge

variable {K X : Type} [Field K] [Finite X]
  {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
  {T Z : X → K} {r : Place K → ℝ} {h g θ μ : ℝ}

private lemma val_smul_eq (H : ColdPrice K) (L : Layout Plane X)
    {c : K} (hc : c ≠ 0) (T) : H.val L (c • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hc, logBot_one, zero_add]

private lemma val_smul_le (H : ColdPrice K) (L : Layout Plane X)
    (c : K) (T) : H.val L (c • T) ≤ H.val L T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (val_smul_eq _ _ hc _).le

private lemma val_tpow_eq (n : ℕ) (hp : H.val L T = ↑h) :
    H.val (L.pow n) (tpow T n) = ↑(n * h) := by
  rw [H.val_tpow, hp, ← WithBot.coe_nsmul, nsmul_eq_mul]

private lemma arch_tpow_le (n : ℕ) {w : InfinitePlace K} {a : ℝ} (ha : archEu w T ≤ exp a) :
    archEu w (tpow T n) ≤ exp (n * a) := by
  rw [archEu_tpow, exp_nat_mul]
  exact pow_le_pow_left₀ (archEu_nonneg ..) ha _

private lemma gap_gt (hθ : θ ∈ Set.Ioo 0 1) {b : ℝ} (hb : 0 ≤ b)
    (hg : 2 * b + 1 ≤ θ * g) : b < g :=
  lt_of_mul_lt_mul_left (by
    linarith only [hg, hb, mul_le_mul_of_nonneg_right hθ.2.le hb]) hθ.1.le

private lemma stability (hs : S.Nonempty) (hL : L.supp ⊆ S) (hb : 0 ≤ toll S)
    (hp : H.val L T = ↑h) (hz : H.val L Z ≤ ↑(h - g)) (hg : toll S < g) :
    ↑(h - toll S) ≤ H.val L (T - Z) ∧ H.val L (T - Z) ≤ ↑(h + toll S) := by
  constructor
  · have hbound : ↑(h - toll S) ≤ max (H.val L (T - Z)) (H.val L Z) := by
      have h' := H.val_add_le hs hL (T - Z) Z
      rw [sub_add_cancel, hp] at h'
      apply WithBot.le_of_add_le_add_right (z := ↑(toll S)) (by simp)
      rw [← WithBot.coe_add, sub_add_cancel]
      exact h'
    have hlt : H.val L Z < ↑(h - toll S) :=
      hz.trans_lt (WithBot.coe_lt_coe.mpr (by linarith only [hg]))
    exact (le_max_iff.mp hbound).resolve_right hlt.not_ge
  · rw [sub_eq_add_neg, ← neg_one_smul K Z, WithBot.coe_add]
    refine (H.val_add_le hs hL ..).trans (add_le_add (max_le hp.le ?_) le_rfl)
    exact (val_smul_le ..).trans (hz.trans (WithBot.coe_le_coe.mpr (by linarith only [hg, hb])))

variable [NumberField K]

private structure Pair (H : ColdPrice K) (L : Layout Plane X)
    (T Z : X → K) (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap : H.val L Z ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Z) x) ≤ exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w T ≤ exp (r (.inf w))

private lemma Pair.amplify (p : Pair H L T Z r h g)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    (hi : ∀ x, IsIntegral ℤ (T x)) (n : ℕ) :
    Pair H (L.pow n) (tpow T n) (high (T - Z) Z n θ)
      (fun v => n * (r v + θ * |r v|)) (n * h) n where
  price := val_tpow_eq n p.price
  arch w := arch_tpow_le n ((p.arch w).trans (exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg hθ.1.le (abs_nonneg _)))))
  fin v x := by

    have he := tpow_split (T - Z) Z n θ
    rw [sub_add_cancel] at he
    rw [he, add_sub_cancel_right]
    refine fin_low _ _ _ (abs_nonneg _) (p.fin v) (fun y => ?_) _
    rw [show Z y = T y + -((T - Z) y) by simp]
    refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
    · exact ((FinPlace.isIntegral_iff _).mp (hi y) v).trans
        (one_le_exp_iff.mpr (by linarith only [neg_le_abs (r (.fin v))]))
    · rw [map_neg_eq_map]
      exact (p.fin v y).trans (exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg _)))
  cheap := by
    have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
    have hg := gap_gt hθ hb hgap
    have hu := (stability hs hL hb p.price p.cheap hg).2
    have hz : H.val L Z ≤ ↑(h + toll S - g) :=
      p.cheap.trans (WithBot.coe_le_coe.mpr (by linarith only [hb]))
    refine (val_high n θ hs hL (hb.trans hg.le) hu hz).trans (WithBot.coe_le_coe.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)]

private lemma Pair.endgame (p : Pair H L T Z r h g) (ho : ArchOnly H)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    {D : ℝ} (hD : 0 ≤ D) (hz : ∀ w, archEu w Z ≤ exp (r (.inf w) + D))
    (hr : HasMean r μ) (hμ : μ + (θ * D + log 2 + 1) < -cost K) : False := by
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
  have hg := gap_gt hθ hb hgap
  have hexpensive := (stability hs hL hb p.price p.cheap hg).1
  have hnz : T - Z ≠ 0 := fun e => by simp [e] at hexpensive

  let extra := θ * D + log 2 + 1
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (hr.add (hasMean_arch extra)) hμ (by
    simpa [Gauge.arch] using p.fin)
  let Y := c • (T - Z)
  have hy : h - toll S ≤ H.real L Y := by
    refine WithBot.coe_le_coe.mp (le_trans ?_ (H.val_le_real L Y))
    rwa [val_smul_eq H L hc]

  apply ho L (T := Y) (smul_ne_zero hc hnz) hi
  intro n
  refine ⟨_, _, (show Y = c • T + (-c) • Z by simp [Y, smul_sub, sub_eq_add_neg]) ▸
    tpow_split (c • T) ((-c) • Z) n θ, ?_, ?_⟩
  · intro w
    have hc' : w c ≤ exp (-(r (.inf w) + extra)) := by simpa [Gauge.arch] using hw w
    have he : archEu w (c • T) ≤ exp (-extra) := by
      rw [archEu_smul]
      refine (mul_le_mul hc' (p.arch w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    have he' : archEu w ((-c) • Z) ≤ exp (-extra + D) := by
      rw [neg_smul, archEu_neg, archEu_smul]
      refine (mul_le_mul hc' (hz w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    exact (arch_low n θ w hD he he').trans_eq (congrArg exp (by dsimp [extra]; ring))
  · refine (val_high n θ hs hL (hb.trans hg.le)
      ((val_smul_le ..).trans p.price.le) ((val_smul_le ..).trans p.cheap)).trans ?_
    exact WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hy, hgap]) (Nat.cast_nonneg n))

private lemma small (hμ : μ < 0) (x : ℝ) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, μ + t * x < 0 := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have ht : Tendsto (fun t => μ + t * x) (𝓝[>] 0) (𝓝 (μ + 0 * x)) :=
    (continuous_const.add (continuous_id'.mul continuous_const)).continuousAt.continuousWithinAt
  rw [zero_mul, add_zero] at ht
  exact (h₁.and (ht.eventually (gt_mem_nhds hμ))).exists

private lemma large {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b < n * a :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop b

omit [Finite X] in
private lemma arch_bound (r : Place K → ℝ) (E Z : X → K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w,
      max (archEu w E) (archEu w Z) ≤ exp (r (.inf w) + D) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun w =>
    max (archEu w E) (archEu w Z) - r (.inf w)).bddAbove
  refine ⟨max d 0, le_max_right .., fun w => le_trans ?_ (add_one_le_exp _)⟩
  linarith only [hd (Set.mem_range_self w), le_max_left d 0]

private lemma Pair.obstruction (p : Pair H L T Z r h g) (ho : ArchOnly H)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hr : HasMean (fun v => r v + θ * |r v|) μ) (hμ : μ < 0) : False := by

  obtain ⟨D, hD, hw⟩ := arch_bound r (T - Z) Z
  obtain ⟨θ', hθ', hμ'⟩ := small hμ (D + log 2)
  obtain ⟨n, hgap', hn⟩ := ((large hθ'.1 (2 * toll S + 1)).and
    (large (neg_pos.mpr hμ') (cost K + log 2 + 1))).exists
  rw [mul_comm _ θ'] at hgap'
  have hD' : 0 ≤ n * (D + log 2) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hD (log_nonneg (by norm_num)))
  refine (p.amplify hs hL hθ hgap hi n).endgame ho hs ((L.supp_pow n).trans hL)
    hθ' hgap'.le hD' ?_ (hr.const_mul n) (by linarith only [hn])
  intro w
  obtain ⟨he, hz⟩ := max_le_iff.mp (hw w)
  refine (arch_high n θ w he hz).trans (exp_le_exp.mpr ?_)
  linarith only [mul_nonneg (Nat.cast_nonneg n)
    (mul_nonneg hθ.1.le (abs_nonneg (r (.inf w))))]

theorem archOnly_height (ho : ArchOnly H) : H.height := by
  classical
  intro X _ L T hT hi s a δ hδ hfreq
  let r : Place K → ℝ
    | .inf w => log (archEu w T)
    | .fin v => if hv : v ∈ s then a ⟨v, hv⟩ else 0
  have rin (v : s) : r (.fin v) = a v := dite_eq_left v.property
  have rout (v : FinPlace K) (hv : v ∉ s) : r (.fin v) = 0 := dite_eq_right hv
  have hr := hasMean_of_support s rout
  simp_rw [rin] at hr

  apply le_of_not_gt
  intro hneg
  obtain ⟨θ, hθ, hsmall⟩ := small hneg (mean fun v => |r v|)

  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ S := by simp [S]
  let C := Flat.width S * log (Fintype.card s)
  have he : ∀ᶠ n : ℕ in atTop, 2 * toll S + 1 ≤ θ * (n * δ - C) := by
    filter_upwards [large (mul_pos hθ.1 hδ) (2 * toll S + 1 + θ * C)] with n hn
    linarith only [hn]
  obtain ⟨n, ha, hgap, hn⟩ := (hfreq.and_eventually (he.and (eventually_gt_atTop 0))).exists
  have hL' := (L.supp_pow n).trans hL
  have hi' (x) : IsIntegral ℤ (tpow T n x) :=
    IsIntegral.prod _ (fun i _ => hi (x i))

  choose Z hz hf using ha
  obtain ⟨d, hd⟩ := glue (Z := Z) (r := fun v => n * r (.fin v))
    (fun v hv => by rw [rout v hv, mul_zero]) hi' (by simpa only [rin])
  have p : Pair H (L.pow n) (tpow T n) (∑ v, d v • Z v)
      (fun v => n * r v) (n * H.real L T) (n * δ - C) := by
    refine ⟨val_tpow_eq n (H.val_eq_real L hT), ?_, hd, ?_⟩
    · refine (H.val_sum_le hs hL' (fun v => (val_smul_le ..).trans (hz v))).trans_eq ?_
      rw [← WithBot.coe_add, WithBot.coe_eq_coe]
      dsimp only [C]
      ring
    · exact fun w => arch_tpow_le n (exp_log (archEu_pos w hT)).symm.le

  have hr' := hr.add (hr.light.abs.hasMean.const_mul θ)
  refine p.obstruction ho hs hL' hθ hgap hi' ?_
    (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) hsmall)
  have heq : (fun v => n * r v + θ * |n * r v|) = (fun v => n * (r v + θ * |r v|)) := by
    funext v
    rw [abs_mul, Nat.abs_cast]
    ring
  rw [heq]
  exact hr'.const_mul n

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module Matrix
open scoped InnerProductSpace

def gaussian : Subring ℂ := GaussianInt.toComplex.range

theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩

theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩

class TransferLaws : Prop where

  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H

  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H

  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε

end OAI.NumberTheory.Transcendence.Arith
end
end
end
