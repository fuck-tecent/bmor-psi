import Conjectures.Cuts.Refute70885568e017a18fede9321f.Ranks
import Conjectures.Cuts.Refute70885568e017a18fede9321f.Assembly
import Conjectures.Cuts.Refute70885568e017a18fede9321f.Arcs

-- The two unbounded blocks and the construction at every width.

noncomputable section
namespace Kup.Cap
open Finset
open scoped Classical

variable {k : ℕ} {a b d e h m s t u : ℝ} {p q : Pt}

def arc (h m d t : ℝ) := (1-t)*h+t*m-d*t^2
def Piece (h m d e t z : ℝ) :=
  0 ≤ t ∧ ((t < 1/100 ∧ z = arc h m d t) ∨ (t = 1 ∧ z = e))

lemma Piece.le {z : ℝ} (r : Piece h m d e t z) : t ≤ 1 := by
  rcases r.2 with ⟨r,_⟩|⟨r,_⟩ <;> linarith

lemma Piece.finite {z : ℝ} (r : Piece h m d e t z) (ht : t < 1) :
    t < 1/100 ∧ z = arc h m d t := r.2.resolve_right (fun eq => ht.ne eq.1)

lemma Piece.tip {z : ℝ} (r : Piece h m d e t z) (ht : t = 1) : z = e :=
  (r.2.resolve_left (fun hs => by linarith [hs.1])).2

lemma piece_zero (h m d e : ℝ) : Piece h m d e 0 h :=
  ⟨le_rfl, Or.inl ⟨by norm_num, by simp [arc]⟩⟩
lemma piece_one (h m d e : ℝ) : Piece h m d e 1 e :=
  ⟨zero_le_one,Or.inr ⟨rfl,rfl⟩⟩

lemma sec_arc {s t : ℝ} (hst : s < t) :
    (arc h m d t - arc h m d s)/(t-s) = m-h-d*(s+t) := by
  rw [div_eq_iff (sub_ne_zero.mpr hst.ne')]
  unfold arc; ring

lemma piece_concave {z w y : ℝ} (hd : 0 < d) (he : e+d < m)
    (hs : Piece h m d e s z) (ht : Piece h m d e t w) (hu : Piece h m d e u y)
    (hst : s < t) (htu : t < u) : (y-w)/(u-t) < (w-z)/(t-s) := by
  have ht' := htu.trans_le hu.le
  rw [(hs.finite (hst.trans ht')).2,(ht.finite ht').2,sec_arc hst]
  rcases hu.2 with ⟨_,rfl⟩|⟨rfl,rfl⟩
  · rw [sec_arc htu]
    linarith [mul_pos hd (sub_pos.mpr (hst.trans htu))]
  · have h₁ : y < arc h m d 1 := by unfold arc; linarith
    apply lt_trans (div_lt_div_of_pos_right
      (show y-arc h m d t < arc h m d 1 - arc h m d t by linarith) (sub_pos.mpr htu))
    rw [sec_arc htu]
    linarith [mul_pos hd (sub_pos.mpr (hst.trans htu))]

lemma dense_tree (P : Pt → Prop)
    (hs : ∀ p q, P p → P q → p.1 < q.1 → ∃ z, P z ∧ p.1 < z.1 ∧ z.1 < q.1)
    (hk : 0 < k) (hp : P p) (hq : P q) (hlt : p.1 < q.1) :
    ∃ V E, Tree k p q V E ∧ ∀ z ∈ V, P z := by
  induction k, hk using Nat.le_induction generalizing p q with
  | base =>
    refine ⟨_,_,Tree.leaf hlt,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hp
    · rw [mem_singleton.mp hz]; exact hq
  | succ k _ ih =>
    obtain ⟨z,hz,h₁,h₂⟩ := hs p q hp hq hlt
    obtain ⟨V,A,hl,hv⟩ := ih hp hz h₁
    obtain ⟨U,B,hr,hu⟩ := ih hz hq h₂
    refine ⟨_,_,hl.split hr,?_⟩
    intro x hx
    exact (mem_union.mp hx).elim (hv x) (hu x)

lemma between {z w : ℝ} (hs : Piece h m d e s z) (ht : Piece h m d e t w)
    (hl : s < t) : ∃ u, s < u ∧ u < t ∧ Piece h m d e u (arc h m d u) := by
  obtain ⟨u,h₁,h₂⟩ := exists_between (lt_min hl (hs.finite (hl.trans_le ht.le)).1)
  exact ⟨u,h₁,lt_of_lt_of_le h₂ (min_le_left ..),hs.1.trans h₁.le,
    Or.inl ⟨lt_of_lt_of_le h₂ (min_le_right ..),rfl⟩⟩

lemma right_tree (hk : 0 < k) (hd : 0 < d) (he : e+d < m) (h : ℝ) :
    ∃ V E, Tree k (0,h) (1,e) V E ∧ Upper V ∧ ∀ z ∈ V, Piece h m d e z.1 z.2 := by
  let P := fun z : Pt => Piece h m d e z.1 z.2
  have hs (p q : Pt) (hp : P p) (hq : P q) (hl : p.1 < q.1) :
      ∃ z : Pt, P z ∧ p.1 < z.1 ∧ z.1 < q.1 := by
    obtain ⟨u,h₁,h₂,hu⟩ := between hp hq hl
    exact ⟨(u,arc h m d u),hu,h₁,h₂⟩
  obtain ⟨V,E,T,hv⟩ := dense_tree (p := (0,h)) (q := (1,e)) P hs hk
    (piece_zero ..) (piece_one ..) zero_lt_one
  exact ⟨V,E,T,fun p hp q hq r hr => piece_concave hd he (hv p hp) (hv q hq) (hv r hr),hv⟩

lemma left_tree (hk : 0 < k) (hd : 0 < d) (he : e+d < m) (h : ℝ) :
    ∃ V E, Tree k (0,e) (1,h) V E ∧ Upper V ∧ ∀ z ∈ V, Piece h m d e (1-z.1) z.2 := by
  let P := fun z : Pt => Piece h m d e (1-z.1) z.2
  have hs (p q : Pt) (hp : P p) (hq : P q) (hl : p.1 < q.1) :
      ∃ z : Pt, P z ∧ p.1 < z.1 ∧ z.1 < q.1 := by
    obtain ⟨u,h₁,h₂,hu⟩ := between hq hp (by linarith)
    refine ⟨(1-u,arc h m d u), ?_,by dsimp; linarith,by dsimp; linarith⟩
    simpa [P] using hu
  obtain ⟨V,E,T,hv⟩ := dense_tree (p := (0,e)) (q := (1,h)) P hs hk
    (by simpa [P] using piece_one h m d e) (by simpa [P] using piece_zero h m d e) zero_lt_one
  refine ⟨V,E,T,?_,hv⟩
  intro p hp q hq r hr hl hu
  have h₁ := piece_concave hd he (hv r hr) (hv q hq) (hv p hp)
    (by linarith) (by linarith)
  rw [show 1-p.1-(1-q.1) = q.1-p.1 by ring, show 1-q.1-(1-r.1) = r.1-q.1 by ring,
    ← neg_sub q.2 p.2, ← neg_sub r.2 q.2, neg_div, neg_div, neg_lt_neg_iff] at h₁
  exact h₁

lemma both {g n : ℝ} (hne : s ≠ t)
    (hs : (1-s)*g+s*n = arc h m d s) (ht : (1-t)*g+t*n = arc h m d t) :
    g = h+d*s*t ∧ n = m-d*(s+t-s*t) := by
  unfold arc at hs ht
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (g-(h+d*s*t))*(t-s) = 0 by linear_combination t*hs-s*ht)).resolve_right
    exact sub_ne_zero.mpr hne.symm
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (n-(m-d*(s+t-s*t)))*(t-s) = 0 by
      linear_combination (1-s)*ht - (1-t)*hs)).resolve_right
    exact sub_ne_zero.mpr hne.symm

lemma small {s t : ℝ} (hs : 0 ≤ s) (hl : s < 1/100) (ht : 0 ≤ t) (hr : t < 1/100) :
    0 ≤ s*t ∧ s*t ≤ 1 ∧ 0 ≤ s+t-s*t ∧ s+t-s*t ≤ 1 := by
  have hp := mul_nonneg hs ht
  have hb := mul_nonneg hs (sub_nonneg.mpr (show t ≤ 1 by linarith))
  exact ⟨hp,by linarith,by linarith,by linarith⟩

end Kup.Cap
end

noncomputable section
namespace Kup.Cap
open Finset
open scoped Classical
open Rank

variable {p q u v : Pt} {l : Wire} {k : ℕ} {V : Finset Pt} {E : Finset Chord}

lemma ontoL (u : Pt) : Function.Surjective (projL u) := by
  intro l
  refine ⟨(-l.2,l.1+l.2+l.2*u.1), Prod.ext ?_ ?_⟩
  · dsimp [projL,atX]; ring
  · simp [projL]

lemma ontoR (v : Pt) : Function.Surjective (projR v) := by
  intro l
  refine ⟨(l.1+l.2,l.2-(l.1+l.2)*v.1), Prod.ext ?_ ?_⟩
  · dsimp [projR,atX]; ring
  · simp [projR,atX]

lemma pull {f : Wire → Wire} (hf : Function.Injective f) (ho : Function.Surjective f)
    (T : Tree k p q V E) (hu : Upper V) (A : Wire → Prop)
    (hc : ∀ l, A l → Clear (f l) p q V)
    (hz : (∀ l, gap (f l) p = 0 ↔ l.1 = common) ∨
      (∀ l, gap (f l) q = 0 ↔ l.1 = common)) :
    ∃ U : Finset Wire,
      (∀ W : Finset Wire, U ⊆ W → (∀ l ∈ W, l ∉ U → A l) →
        Panel k (W.image f) p q V E) ∧
      (∀ l, f l ∈ E.image wire ↔ l ∈ U) ∧ U.card ≤ weight k ∧
      (U.filter (fun l => l.1 = common)).card = k ∧
      (∀ l ∈ U, 0 ≤ gap (f l) p ∧ 0 ≤ gap (f l) q) := by
  let U := (E.image wire).preimage f hf.injOn
  have eq (l : Wire) : f l ∈ E.image wire ↔ l ∈ U := by simp [U]
  have hw : U.image f = E.image wire := by
    ext l
    obtain ⟨m,rfl⟩ := ho l
    rw [eq]
    constructor
    · intro he
      obtain ⟨z,hz,e⟩ := mem_image.mp he
      exact hf e ▸ hz
    exact mem_image_of_mem _
  have hh : ∀ W : Finset Wire, U ⊆ W → (∀ l ∈ W, l ∉ U → A l) →
      Panel k (W.image f) p q V E := by
    intro W hs he
    refine ⟨T,Or.inl hu,?_,?_⟩
    · intro e hem
      have hl := mem_image_of_mem wire hem
      rw [← hw] at hl
      exact image_mono f hs hl
    · intro m hm hn
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hm
      exact hc l (he l hl (fun h => hn ((eq l).mpr h)))
  refine ⟨U,hh,eq,?_,?_,?_⟩
  · rw [← card_image_of_injective U hf,hw,← T.size]
    exact card_image_le
  · have hm := rays_cards (hh U (Subset.rfl) (fun _ h ne => (ne h).elim))
    rw [← hw] at hm
    have hc (r : Pt) (he : ∀ l, gap (f l) r = 0 ↔ l.1 = common) :
        (rays (U.image f) r).card = (U.filter (fun l => l.1 = common)).card := by
      unfold rays
      rw [filter_image,card_image_of_injective _ hf]
      exact congrArg card (filter_congr fun l _ => he l)
    rcases hz with h|h
    · exact (hc p h).symm.trans hm.1
    · exact (hc q h).symm.trans hm.2
  intro l hl
  obtain ⟨e,he,hg⟩ := mem_image.mp ((eq l).mpr hl)
  have hb : Curved 1 V := fun x hx y hy z hz h₁ h₂ => by
    simpa using sub_pos.mpr (hu x hx y hy z hz h₁ h₂)
  have ht := endpoint T hb he
  rw [← hg]
  simpa [d] using And.intro ht.1.1 ht.2.1

lemma left_eval (l : Wire) (z : Pt) :
    atX (projL startA l) z.1 = (1-(1-z.1))*atX l startA.1 + (1-z.1)*(-l.1) := by
  dsimp only [atX,projL]; ring
lemma right_eval (v : Pt) (l : Wire) (z : Pt) :
    atX (projR v l) z.1 = (1-z.1)*atX l v.1 + z.1*l.1 := by
  dsimp only [atX,projR]; ring

lemma left_at (l : Wire) : gap (projL startA l) (1,startA.2) = gap l startA := by
  simp [gap,atX,projL]
lemma right_at (v : Pt) (l : Wire) : gap (projR v l) (0,v.2) = gap l v := by
  simp [gap,atX,projR]
lemma left_tip (l : Wire) : gap (projL startA l) (0,-common) = 0 ↔ l.1 = common := by
  simp [gap,atX,projL]; constructor <;> intro h <;> linarith
lemma right_tip (v : Pt) (l : Wire) : gap (projR v l) (1,common) = 0 ↔ l.1 = common := by
  simp [gap,atX,projR,sub_eq_zero]

lemma short_parallel {s h m d e g : ℝ} (hs : 0 ≤ s) (ht : s < 1/100)
    (hd : 0 ≤ d) (he : e + d < m) (hm : m ≤ e + 2)
    (hg : (1-s)*g+s*e = arc h m d s) : 0 ≤ g-h ∧ g-h < 1/20 := by
  have eq : (1-s)*(g-h) = s*(m-e-d*s) := by unfold arc at hg; linarith
  have h₀ : d*s ≤ d := by nlinarith
  have h₁ : 0 ≤ m-e-d*s := by linarith
  have h₂ : m-e-d*s ≤ 2 := by linarith [mul_nonneg hd hs]
  have h₃ : 0 < 1-s := by linarith
  constructor
  · exact nonneg_of_mul_nonneg_right (eq.symm ▸ mul_nonneg hs h₁) h₃
  · apply (mul_lt_mul_iff_right₀ h₃).mp
    rw [eq]
    linarith [mul_le_mul_of_nonneg_left h₂ hs]

lemma wire_shape {s t z w h m d e g n : ℝ}
    (hd : 0 < d) (he : e + d < m) (hm : m ≤ e + 2)
    (hs : Piece h m d e s z) (ht : Piece h m d e t w) (hl : s < t)
    (hz : (1-s)*g+s*n = z) (hw : (1-t)*g+t*n = w) :
    (n = e ∧ 0 ≤ g-h ∧ g-h < 1/20) ∨
    (0 ≤ g-h ∧ g-h ≤ d ∧ m-d ≤ n ∧ n ≤ m) := by
  obtain ⟨hs', ez⟩ := hs.finite (hl.trans_le ht.le)
  rw [ez] at hz
  rcases ht.le.eq_or_lt with e₁|e₁
  · rw [ht.tip e₁,e₁] at hw
    have en : n = e := by simpa using hw
    rw [en] at hz
    exact Or.inl ⟨en,short_parallel hs.1 hs' hd.le he hm hz⟩
  obtain ⟨ht',ew⟩ := ht.finite e₁
  rw [ew] at hw
  obtain ⟨eg,en⟩ := both hl.ne hz hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := small hs.1 hs' ht.1 ht'
  right
  rw [eg,en]
  have h₅ := mul_nonneg hd.le h₁
  have h₆ := mul_le_mul_of_nonneg_left h₂ hd.le
  have h₇ := mul_nonneg hd.le h₃
  have h₈ := mul_le_mul_of_nonneg_left h₄ hd.le
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

end Kup.Cap
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

namespace Cap
variable {k : ℕ} {V : Finset Pt} {E : Finset Chord} {l : Wire}

def leftPiece (z : Pt) := Piece (-1) (-11/10) (1/1000) (-common) (1-z.1) z.2

lemma left_finite {z : Pt} (hz : leftPiece z) (hp : 0 < z.1) (l : Wire) :
    gap (projL startA l) z = z.1 * gap l startA +
      (1-z.1)*(11/10-l.1 + (1/1000)*(1-z.1)) := by
  have he := (hz.finite (by linarith)).2
  unfold gap
  rw [left_eval,he]
  dsimp only [startA,arc]
  ring

lemma left_zero {z : Pt} (hz : leftPiece z) (hp : z.1 = 0) (l : Wire) :
    gap (projL startA l) z = common-l.1 := by
  have he := hz.tip (by linarith)
  simp only [gap,atX,projL,he,hp]
  ring

lemma left_clear (hv : ∀ z ∈ V, leftPiece z) (l : Wire) (hl : AllowedL l) :
    Clear (projL startA l) (0,-common) (1,startA.2) V := by
  rcases hl with ⟨hm,hg⟩|⟨hm,hg⟩|⟨hm,hn⟩
  · left
    intro z hz
    have ht := hv z hz
    rcases (show 0 ≤ z.1 by linarith [ht.le]).eq_or_lt with eq|hp
    · have hh : 0 < gap (projL startA l) z := by
        rw [left_zero ht eq.symm]
        unfold common; linarith
      exact ⟨hh.le,fun _ _ => hh⟩
    rw [left_finite ht hp]
    have hh : 0 < 11/10-l.1 + (1/1000)*(1-z.1) := by linarith [ht.1]
    have h₁ := mul_nonneg hp.le hg
    exact ⟨add_nonneg h₁ (mul_nonneg ht.1 hh.le),
      fun _ h₂ => add_pos_of_nonneg_of_pos h₁ (mul_pos (sub_pos.mpr h₂) hh)⟩
  · right
    intro z hz
    have ht := hv z hz
    suffices h : gap (projL startA l) z < 0 from ⟨h.le,fun _ _ => h⟩
    rcases (show 0 ≤ z.1 by linarith [ht.le]).eq_or_lt with eq|hp
    · rw [left_zero ht eq.symm]; unfold common; linarith
    rw [left_finite ht hp]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp hg)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith [ht.le]))
  · left
    intro z hz
    have ht := hv z hz
    rcases (show 0 ≤ z.1 by linarith [ht.le]).eq_or_lt with eq|hp
    · rw [left_zero ht eq.symm,hm,sub_self]
      exact ⟨le_rfl,fun h _ => (h.ne eq).elim⟩
    have hn' : 1/2 < gap l startA := by
      dsimp only [gap,atX,startA]; rw [hm]; unfold common; linarith
    have hs := (ht.finite (by linarith)).1
    have hh : 0 < gap (projL startA l) z := by
      rw [left_finite ht hp,hm]
      unfold common
      linarith [mul_lt_mul_of_pos_left hn' hp,sq_nonneg (1-z.1)]
    exact ⟨hh.le,fun _ _ => hh⟩

lemma left_slope (T : Tree k (0,-common) (1,startA.2) V E)
    (hv : ∀ z ∈ V, leftPiece z) (hl : projL startA l ∈ E.image wire) :
    (l.1 = common ∧ |l.2-1/2| < 1/10) ∨
    (|l.1-11/10| < 1/40 ∧ |l.2-1/10| < 1/20) := by
  obtain ⟨e,he,eq⟩ := mem_image.mp hl
  obtain ⟨hp,hq,ht⟩ := T.edge he
  have hg : (1-(1-e.2.1))*atX l startA.1+(1-e.2.1)*(-l.1) = e.2.2 := by
    rw [← left_eval l e.2,← eq]
    exact sub_eq_zero.mp (Rank.edge_right ht)
  have hh : (1-(1-e.1.1))*atX l startA.1+(1-e.1.1)*(-l.1) = e.1.2 := by
    rw [← left_eval l e.1,← eq]
    exact sub_eq_zero.mp (Rank.edge_left e)
  have hw := wire_shape (m := -11/10) (e := -common) (by norm_num : (0:ℝ)<1/1000) (by unfold common; norm_num)
    (by unfold common; norm_num) (hv e.2 hq) (hv e.1 hp) (by linarith) hg hh
  dsimp only [atX,startA,common] at hw ⊢
  rcases hw with ⟨h₁,h₂,h₃⟩|⟨h₀,h₁,h₂,h₃⟩
  · exact Or.inl ⟨by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · exact Or.inr ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

end Cap

open Cap in
theorem leftCap {k : ℕ} (hk : 0 < k) : ∃ U V E, LeftCap k U V E := by
  obtain ⟨V,E,T,hu,hv⟩ := left_tree (e := -common) (m := -11/10) (d := 1/1000)
    hk (by norm_num) (by unfold common; norm_num) (-1)
  obtain ⟨U,hp,he,hc,hn,ha⟩ := pull (Rank.projL_inj startA) (ontoL _) T hu
    AllowedL (left_clear hv) (Or.inl left_tip)
  refine ⟨U,V,E,hp,he,hc,hn,fun l hl => left_slope T hv ((he l).mpr hl),?_⟩
  intro l hl
  rw [← left_at]
  exact (ha l hl).2

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

namespace Cap
variable {k : ℕ} {V : Finset Pt} {E : Finset Chord} {l : Wire} {v : Pt} {ε r : ℝ}

abbrev rp (v : Pt) (ε : ℝ) (z : Pt) := Piece v.2 (3-ε/20) (ε/100) common z.1 z.2

lemma right_finite {z : Pt} (hz : rp v ε z) (hp : z.1 < 1) (l : Wire) :
    gap (projR v l) z = (1-z.1) * gap l v +
      z.1*(l.1-(3-ε/20) + ε/100*z.1) := by
  unfold gap
  rw [right_eval,(hz.finite hp).2]
  unfold arc
  ring

lemma right_one {z : Pt} (hz : rp v ε z) (hp : z.1 = 1) (l : Wire) :
    gap (projR v l) z = l.1-common := by
  simp only [gap,atX,projR,hz.tip hp,hp]
  ring

lemma right_clear (hv : ∀ z ∈ V, rp v ε z)
    (hr : |r-3| < ε/100) (hε : 0 < ε) (he : ε ≤ 1/100) (l : Wire) (hl : AllowedR v r l) :
    Clear (projR v l) (0,v.2) (1,common) V := by
  rcases hl with ⟨hm,hg⟩|⟨hm,hg⟩|⟨hm,hg⟩
  · right
    intro z hz
    have ht := hv z hz
    rcases ht.le.eq_or_lt with eq|hp
    · rw [right_one ht eq]
      exact ⟨sub_nonpos.mpr hm,fun _ h => (h.ne eq).elim⟩
    have hh : gap (projR v l) z < 0 := by
      rw [right_finite ht hp]
      apply add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hp) hg)
      apply mul_nonpos_of_nonneg_of_nonpos ht.1
      unfold common at hm
      linarith [mul_le_mul_of_nonneg_left ht.le hε.le]
    exact ⟨hh.le,fun _ _ => hh⟩
  · left
    intro z hz
    have ht := hv z hz
    suffices h : 0 < gap (projR v l) z from ⟨h.le,fun _ _ => h⟩
    rcases ht.le.eq_or_lt with eq|hp
    · rw [right_one ht eq]; unfold common; linarith
    rw [right_finite ht hp]
    have h₀ : -1 ≤ l.1-(3-ε/20) + ε/100*z.1 := by linarith [mul_nonneg hε.le ht.1]
    linarith [(ht.finite hp).1, mul_lt_mul_of_pos_left hg (sub_pos.mpr hp),
      mul_le_mul_of_nonneg_left h₀ ht.1]
  · left
    intro z hz
    have ht := hv z hz
    rcases ht.le.eq_or_lt with eq|hp
    · rw [right_one ht eq]
      have hh : 0 < l.1-common := by unfold common; linarith [(abs_lt.mp hr).1]
      exact ⟨hh.le,fun _ _ => hh⟩
    rw [right_finite ht hp]
    have hh : 0 < l.1-(3-ε/20) + ε/100*z.1 := by
      linarith [(abs_lt.mp hr).1,mul_nonneg hε.le ht.1]
    have h₁ := mul_nonneg (sub_nonneg.mpr hp.le) hg
    exact ⟨add_nonneg h₁ (mul_nonneg ht.1 hh.le),
      fun h₂ _ => add_pos_of_nonneg_of_pos h₁ (mul_pos h₂ hh)⟩

lemma right_slope (T : Tree k (0,v.2) (1,common) V E)
    (hv : ∀ z ∈ V, rp v ε z) (hx : v.1 = 5) (hz : |v.2-9| < ε/100)
    (hr : |r-3| < ε/100) (hε : 0 < ε) (he : ε ≤ 1/100)
    (hl : projR v l ∈ E.image wire) :
    (l.1 = common ∧ |l.2-3/2| < 1/10) ∨
    (l.1 < r ∧ |l.1-3| < ε ∧ |l.2+6| < ε) := by
  obtain ⟨e,hem,eq⟩ := mem_image.mp hl
  obtain ⟨hp,hq,ht⟩ := T.edge hem
  have hg : (1-e.1.1)*atX l v.1+e.1.1*l.1 = e.1.2 := by
    rw [← right_eval v l e.1,← eq]
    exact sub_eq_zero.mp (Rank.edge_left e)
  have hh : (1-e.2.1)*atX l v.1+e.2.1*l.1 = e.2.2 := by
    rw [← right_eval v l e.2,← eq]
    exact sub_eq_zero.mp (Rank.edge_right ht)
  have hw := wire_shape (m := 3-ε/20) (e := common) (d := ε/100)
    (by linarith) (by unfold common; linarith) (by unfold common; linarith)
    (hv e.1 hp) (hv e.2 hq) ht hg hh
  simp only [atX,hx,common] at hw ⊢
  obtain ⟨hz₁,hz₂⟩ := abs_lt.mp hz
  have hr' := (abs_lt.mp hr).1
  rcases hw with ⟨h₁,h₂,h₃⟩|⟨h₀,h₁,h₂,h₃⟩
  · exact Or.inl ⟨h₁,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · exact Or.inr ⟨by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩,
      abs_lt.mpr ⟨by linarith,by linarith⟩⟩

end Cap

open Cap in
theorem rightCap {k : ℕ} {v : Pt} {r ε : ℝ} (hk : 0 < k) (hx : v.1 = 5)
    (hz : |v.2-9| < ε/100) (hr : |r-3| < ε/100) (hε : 0 < ε) (he : ε ≤ 1/100) :
    ∃ U V E, RightCap k v r ε U V E := by
  obtain ⟨V,E,T,hu,hv⟩ := right_tree (e := common) (m := 3-ε/20) (d := ε/100)
    hk (by linarith) (by unfold common; linarith) v.2
  obtain ⟨U,hp,hd,hc,hn,ha⟩ := pull (Rank.projR_inj v) (ontoR _) T hu
    (AllowedR v r) (right_clear hv hr hε he) (Or.inr (right_tip v))
  refine ⟨U,V,E,hp,hd,hc,hn,fun l hl => right_slope T hv hx hz hr hε he ((hd l).mpr hl),?_⟩
  intro l hl
  rw [← right_at]
  exact (ha l hl).1

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

def CapSpec : Prop :=
  ∀ {k m : ℕ} {δ L : ℝ} {S B VL VR : Finset Pt} {W X D Z T : Finset Wire}
    {EL ER : Finset Chord} {F O R : Row},
    3 ≤ k → Scale 1 δ L → SortedBox 1 S → Front false k 1 δ L S B W X F →
    Ascent false k 1 δ L B (X ∪ Z) R → Hollow k m 1 S W D F.b O →
    SweepDone false k 1 L X F O R →
    LeftCap k Z VL EL → RightCap k R.b (3-2*δ) (1/1000) T VR ER →
    R.b.1 = 5 → |R.b.2-9| < 40*δ → (∀ e ∈ R.E, 3-2*δ < (wire e).1) →
    (∀ p ∈ F.V, p.2 ≤ -1 + (21/20)*(p.1+1)) →
    (∀ l ∈ T, l.1 ≠ common → l ∈ D) → ∃ Y : Finset Pt, Unbalanced k Y

end Kup
end

noncomputable section
namespace Kup.UV
open Finset
open scoped Classical

variable {k m : ℕ} {δ L : ℝ} {S B VL VR : Finset Pt}
  {W X D Z T : Finset Wire} {EL ER : Finset Chord} {F O R : Row} {l : Wire}

lemma left_bounds (h : LeftCap k Z VL EL) (hl : l ∈ Z) :
    21/20 < l.1 ∧ l.1 ≤ common ∧ (l.1 = common → l.2 < 1) := by
  rcases h.slope _ hl with ⟨he,hg⟩|⟨he,_⟩
  · exact ⟨by rw [he]; unfold common;norm_num, he.le,fun _ => by linarith [(abs_lt.mp hg).2]⟩
  unfold common
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  exact ⟨by linarith,by linarith,by intro;linarith⟩

lemma right_bounds (s : Scale 1 δ L) (h : RightCap k R.b (3-2*δ) (1/1000) T VR ER)
    (hl : l ∈ T) : l.1 < 3-2*δ ∧ ((l.1 = common ∧ 1 < l.2) ∨
      (l.1 ≠ common ∧ 2 ≤ l.1 ∧ l.1 ≤ 4 ∧ l.2 < -(59/10))) := by
  rcases h.slope _ hl with ⟨he,hg⟩|⟨he,ha,hb⟩
  · refine ⟨?_,Or.inl ⟨he,by linarith [(abs_lt.mp hg).1]⟩⟩
    rw [he];unfold common;linarith [s.tiny]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  exact ⟨he,Or.inr ⟨by unfold common;linarith,by linarith,by linarith,
    by linarith [(abs_lt.mp hb).2]⟩⟩

lemma upper_parts (h : Front false k 1 δ L S B W X F)
    (g : Hollow k m 1 S W D F.b O)
    (ha : ∀ p ∈ F.V, p.2 ≤ -1 + (21/20)*(p.1+1))
    (hl : 21/20 < l.1) (hl' : 0 ≤ gap l startA) : Tracks (cat F O) l := by
  have hx : F.a.1 = -1 := by rw [h.start]; rfl
  have hp (p) (hm : p ∈ F.V) (ht : F.a.1 < p.1) : 0 < gap l p := by
    rw [hx] at ht
    dsimp only [gap,atX,startA] at hl' ⊢
    linarith [ha p hm,mul_pos (sub_pos.mpr hl) (show 0 < p.1 + 1 by linarith)]
  apply Tracks.append h.built.toShape g.row g.first.symm
  · apply Tracks.over h.built.toShape
    intro p hm
    refine ⟨?_,fun ht _ => hp p hm ht⟩
    rcases (h.built.bounds _ hm).1.eq_or_lt with eq|ht
    · rw [h.built.chain.eq hm h.built.fst eq.symm,h.start]
      exact hl'
    exact (hp _ hm ht).le
  apply Tracks.above g.row
  intro p hm
  have hh : 0 < gap l O.a := by rw [g.first]; exact hp F.b h.built.snd h.built.lt
  rcases (g.row.bounds _ hm).1.eq_or_lt with eq|ht
  · rwa [g.row.chain.eq hm g.row.fst eq.symm]
  exact hh.trans (g.row.gap_high
    (fun _ he => by linarith [(g.slopes zero_lt_one he).2]) g.row.fst hm ht)

lemma lower_parts (h : Front false k 1 δ L S B W X F)
    (g : Hollow k m 1 S W D F.b O) (hd : l ∈ D)
    (hl : 2 ≤ l.1) (hl' : l.1 ≤ 4) (hb : l.2 < -(59/10)) : Tracks (cat F O) l := by
  apply Tracks.append h.built.toShape g.row g.first.symm _ (g.cover _ (mem_union_right _ hd))
  apply Tracks.below h.built.toShape
  intro p hp
  have ht : p.1 ≤ 11/10 := by
    linarith [(h.built.bounds _ hp).2,(abs_lt.mp h.west.1).2]
  unfold gap atX
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ l.1 by linarith),(h.region p hp).1]

lemma track_left (h : Front false k 1 δ L S B W X F)
    (g : Hollow k m 1 S W D F.b O) (a : Ascent false k 1 δ L B (X ∪ Z) R)
    (hz : LeftCap k Z VL EL) (ha : ∀ p ∈ F.V, p.2 ≤ -1 + (21/20)*(p.1+1))
    (hl : l ∈ Z) : Tracks (sweep F O R) l := by
  exact Tracks.append (h.built.toShape.append g.row g.first.symm) a.built.toShape
    (g.last.trans a.start.symm) (upper_parts h g ha (left_bounds hz hl).1 (hz.above _ hl))
    (a.extra _ (mem_union_right _ hl)).1

lemma track_right (s : Scale 1 δ L) (h : Front false k 1 δ L S B W X F)
    (g : Hollow k m 1 S W D F.b O) (a : Ascent false k 1 δ L B (X ∪ Z) R)
    (ht : RightCap k R.b (3-2*δ) (1/1000) T VR ER)
    (hr : ∀ e ∈ R.E, 3-2*δ < (wire e).1)
    (ha : ∀ p ∈ F.V, p.2 ≤ -1 + (21/20)*(p.1+1))
    (hd : ∀ l ∈ T, l.1 ≠ common → l ∈ D)
    (hl : l ∈ T) : Tracks (sweep F O R) l := by
  obtain ⟨hm,ho⟩ := right_bounds s ht hl
  apply Tracks.append (h.built.toShape.append g.row g.first.symm) a.built.toShape
    (g.last.trans a.start.symm)
  · rcases ho with ⟨hp,hq⟩|⟨hp,h₁,h₂,h₃⟩
    · apply upper_parts h g ha
      · rw [hp];unfold common; norm_num
      dsimp only [gap,atX,startA]
      rw [hp];unfold common; linarith
    exact lower_parts h g (hd _ hl hp) h₁ h₂ h₃
  apply Tracks.over a.built.toShape
  intro p hp
  have hq := ht.above _ hl
  have hn (hv : p.1 < R.b.1) : 0 < gap l p :=
    hq.trans_lt (a.built.toShape.gap_low (fun e he => hm.trans (hr e he)) hp a.built.snd hv)
  refine ⟨?_,fun _ hv => hn hv⟩
  rcases (a.built.bounds _ hp).2.eq_or_lt with eq|hv
  · rw [a.built.chain.eq hp a.built.snd eq];exact hq
  exact (hn hv).le

lemma interior (b : Built false k F) {U : Finset Wire}
    (hu : Wires false F ⊆ U) (hc : ∀ l ∈ U, Tracks F l) {p q : Pt} (hn : Next F.J p q) :
    Panel k U p q (carries F.V p q) (inside F.E p q) := by
  refine ⟨b.tree _ _ hn,Arc.strict (b.tree _ _ hn).chain (b.arc _ _ hn),?_,?_⟩
  · intro e he
    apply hu
    rw [Wires.strict]
    exact mem_image_of_mem _ (mem_inside.mp he).1
  exact fun l hl hn' => (hc l hl p q hn).resolve_left hn'

end Kup.UV
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

namespace UV

variable {k : ℕ} {δ L : ℝ} {S B VL VR : Finset Pt}
  {W X Z T Y : Finset Wire} {EL ER : Finset Chord} {F O R : Row} {l : Wire}

structure Good (δ : ℝ) (v : Pt) (l : Wire) : Prop where
  left : AllowedL l
  right : AllowedR v (3-2*δ) l
  diff : l.1 ≠ common
  start : gap l startA = 0 → l.1 ≤ 21/20
  finish : gap l v = 0 → 3-2*δ < l.1

lemma good (s : Scale 1 δ L) (h : Front false k 1 δ L S B W X F)
    (b : SweepDone false k 1 L X F O R) (hr : ∀ e ∈ R.E, 3-2*δ < (wire e).1)
    (hl : l ∈ Wires false (sweep F O R)) : Good δ R.b l := by
  rcases b.outer _ hl with ⟨_,hm,ha,hb⟩|⟨hm,ha,hb,hc⟩|⟨hm,hb⟩
  · have hh : l.1 < common := by unfold common; linarith
    exact ⟨Or.inl ⟨hm.le,ha.le⟩, Or.inl ⟨hh.le,hb⟩,hh.ne,
      fun _ => hm.le,fun he => (hb.ne he).elim⟩
  · have h₂ := s.steep.trans hm
    have hh : common < l.1 := by unfold common; linarith
    have he : 1/2 < gap l R.b ∨ 3-2*δ < l.1 := by
      rcases hc with hc|hc
      · exact Or.inl hc
      obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hc
      exact Or.inr (hr e he)
    refine ⟨Or.inr (Or.inl ⟨h₂.le,ha⟩),?_,hh.ne',fun e => (ha.ne e).elim,?_⟩
    · exact Or.inr (he.imp (fun e => ⟨h₂.le,e⟩) (fun e => ⟨e,hb⟩))
    · exact fun e => he.resolve_left (by linarith)
  obtain ⟨hm',_,ha⟩ := h.extra _ hm
  have hs : l.1 < 21/20 := by linarith [(abs_lt.mp hm').2]
  have hh : l.1 < common := by unfold common; linarith
  exact ⟨Or.inl ⟨hs.le,ha⟩,Or.inl ⟨hh.le,hb⟩,hh.ne,fun _ => hs.le,
    fun e => (hb.ne e).elim⟩

lemma from_right (s : Scale 1 δ L) (h : RightCap k R.b (3-2*δ) (1/1000) T VR ER)
    (hl : l ∈ T) : AllowedL l := by
  rcases (right_bounds s h hl).2 with hp|⟨_,h₁,_,h₂⟩
  · exact Or.inr (Or.inr hp)
  exact Or.inr (Or.inl ⟨h₁,by dsimp [gap,atX,startA];linarith⟩)

lemma parallel_order (s : Scale 1 δ L) (hz : LeftCap k Z VL EL)
    (ht : RightCap k R.b (3-2*δ) (1/1000) T VR ER)
    (hg : ∀ l ∈ Y, Good δ R.b l) :
    ((Y ∪ Z ∪ T).filter (fun l => l.1 = common)).card = 2*k ∧
    (∀ l ∈ Y ∪ Z ∪ T, ∀ m ∈ Y ∪ Z ∪ T, l.1 = common → m.1 = common →
      projL startA l ∈ EL.image wire → projL startA m ∉ EL.image wire → l.2 < m.2) ∧
    (∀ l ∈ Y ∪ Z ∪ T, ∀ m ∈ Y ∪ Z ∪ T, l.1 = common → m.1 = common →
      projR R.b l ∈ ER.image wire → projR R.b m ∉ ER.image wire → m.2 < l.2) := by
  have h₁ (l) (hl : l ∈ Z) (e : l.1 = common) : l.2 < 1 :=
    (left_bounds hz hl).2.2 e
  have h₂ (l) (hl : l ∈ T) (e : l.1 = common) : 1 < l.2 :=
    ((right_bounds s ht hl).2.resolve_right (fun h => h.1 e)).2
  have hm (l) (hl : l ∈ Y ∪ Z ∪ T) (e : l.1 = common) : l ∈ Z ∨ l ∈ T := by
    rcases mem_union.mp hl with hh|hh
    · exact Or.inl ((mem_union.mp hh).resolve_left (fun hf => (hg l hf).diff e))
    exact Or.inr hh
  refine ⟨?_,?_,?_⟩
  · have hn : Y.filter (fun l => l.1 = common) = ∅ :=
      filter_eq_empty_iff.mpr (fun l hl => (hg l hl).diff)
    have he : Disjoint (Z.filter (fun l => l.1 = common)) (T.filter (fun l => l.1 = common)) := by
      apply disjoint_left.mpr
      intro l hl hh
      obtain ⟨hz',e⟩ := mem_filter.mp hl
      exact (h₁ l hz' e).not_gt (h₂ l (mem_filter.mp hh).1 e)
    rw [filter_union,filter_union,hn,empty_union,card_union_of_disjoint he,
      hz.parallel,ht.parallel,two_mul]
  · intro l _ m hml e f hl hn
    rw [hz.exact_lines] at hl hn
    exact (h₁ l hl e).trans (h₂ m ((hm m hml f).resolve_left hn) f)
  · intro l _ m hml e f hl hn
    rw [ht.exact_lines] at hl hn
    exact (h₁ m ((hm m hml f).resolve_right hn) f).trans (h₂ l hl e)

end UV

open UV in
theorem finishCaps : CapSpec := by
  intro k m δ L S B VL VR W X D Z T EL ER F O R hk s _ h a g b hz ht _ _ hr ha hd
  let P := sweep F O R
  let Y := Wires false P
  let U := Y ∪ Z ∪ T
  have hg : ∀ l ∈ Y, Good δ R.b l := fun l hl => good s h b hr hl
  have hw : Y ⊆ U := fun _ hm => mem_union_left _ (mem_union_left _ hm)
  have hc : ∀ l ∈ U, Tracks P l := by
    intro l hl
    rcases mem_union.mp hl with hl|hl
    · rcases mem_union.mp hl with hl|hl
      · exact b.built.track _ hl
      exact track_left h g a hz ha hl
    exact track_right s h g a ht hr ha hd hl
  have hstart : P.a = startA := h.start
  have hend : P.b = R.b := rfl
  obtain ⟨hp,hlp,hrp⟩ := parallel_order s hz ht hg
  have hb : Built false k P := b.built
  apply panels_unbalanced (W := U) (J := P.J) (V := P.V) (E := P.E)
    (u := startA) (v := R.b) (s := common) (VL := VL) (VR := VR) (EL := EL) (ER := ER) hk
  refine ⟨hb.toShape.ch, hstart ▸ hb.first, hb.last, ?_,?_,hp,
    fun _ _ hn => interior hb hw hc hn,fun j hj _ _ => (hb.corner j hj).strict,
    ?_,?_,hlp,hrp,?_,?_⟩
  · rw [← hstart,← hend]; exact hb.lt
  · intro j hj
    rw [← hstart,← hend]; exact hb.bounds _ (hb.sub hj)
  · apply hz.panel U (fun _ hl => mem_union_left _ (mem_union_right _ hl))
    intro l hl hn
    rcases mem_union.mp hl with hl|hl
    · exact (hg l ((mem_union.mp hl).resolve_right hn)).left
    exact from_right s ht hl
  · apply ht.panel U (fun _ hl => mem_union_right _ hl)
    intro l hl hn
    rcases mem_union.mp ((mem_union.mp hl).resolve_right hn) with hl|hl
    · exact (hg _ hl).right
    exact Or.inl ⟨(left_bounds hz hl).2.1,(a.extra _ (mem_union_right _ hl)).2⟩
  · intro l _ hm _ e he hx
    have hy : wire e ∈ Y := by rw [show Y = Wires false P from rfl,Wires.strict]; exact mem_image_of_mem _ he
    have hu := (hg _ hy).start (by rw [← hx]; exact wire_left e)
    exact hu.trans_lt (left_bounds hz ((hz.exact_lines _).mp hm)).1
  · intro l _ hm _ e he hx
    have hy : wire e ∈ Y := by rw [show Y = Wires false P from rfl,Wires.strict]; exact mem_image_of_mem _ he
    have hu := (hg _ hy).finish (by rw [← hx]; exact wire_right (hb.edges _ he).2.2)
    exact (right_bounds s ht ((ht.exact_lines _).mp hm)).1.trans hu

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k q m n T b : ℕ} {δ L : ℝ} {Q F G R : Row} {A B : Finset Pt}
    {W Z X V : Finset Wire}

def finalGroup (R : Row) (V : Finset Wire) :=
  rightGroup false 1 R ∪ V.filter (fun x => x.1 ≠ common)

theorem Round.finish_count (h : Round k q m T b 1 δ L Q A B W F)
    (hr : Ascent false k 1 δ L B (X ∪ Z) R)
    (hn : (2*q*T+q^2*(b+weight k)+10*weight k+10)*weight k ≤ n)
    (hx : X.card ≤ (deferE Q).card + 5*weight k)
    (hz : Z.card ≤ weight k) (hv : V.card ≤ weight k) :
    W.card + (finalGroup R V).card ≤ n := by
  have hu := ((card_union_le X Z).trans (Nat.add_le_add hx hz))
  have hb := h.next
  have hc := h.cost
  have hd : (finalGroup R V).card ≤ (B.card + (X ∪ Z).card + 3)*weight k + weight k :=
    (card_union_le _ _).trans (Nat.add_le_add ((rightGroup.size _ _ _).trans hr.size)
      ((card_filter_le _ _).trans hv))
  apply (Nat.add_le_add h.small hd).trans
  rw [← Nat.add_assoc,← Nat.add_mul,← Nat.succ_mul]
  apply le_trans _ hn
  exact Nat.mul_le_mul_right _ (by linarith)

theorem Round.close (h : Round k q m T b 1 δ L Q A B W F)
    (hs : Scale 1 δ L) (hk : 3 ≤ k)
    (hn : (2*q*T+q^2*(b+weight k)+10*weight k+10)*weight k ≤ n)
    (hm : (n+2)*weight k ≤ q^2*m) : ∃ Y : Finset Pt, Unbalanced k Y := by
  have hk' : 0 < k := by omega
  obtain ⟨G,X,hg,hx,hbound⟩ := h.first.finished
  obtain ⟨Z,VL,EL,hz⟩ := leftCap hk'
  have hextra : ∀ l ∈ X ∪ Z, ExtraLine l := by
    intro l hl
    rcases mem_union.mp hl with hl|hl
    · exact .inl ⟨(hg.extra _ hl).1,(hg.extra _ hl).2.1⟩
    · exact .inr (hz.slope _ hl)
  obtain ⟨R,hr,hend,hnear,hsl⟩ := finalAscent hk' hs.tol hs.tiny hs.steep hs.margin
    h.bend h.near hextra
  obtain ⟨V,VR,ER,hv⟩ := rightCap (r:=3-2*δ) (ε:=1/1000) hk' hend
    (by linarith [hs.tiny]) (abs_lt.mpr ⟨by linarith [hs.tiny],by linarith [hs.tol]⟩)
    (by norm_num) (by norm_num)
  have hD : ∀ l ∈ finalGroup R V, EastLine 1 l := by
    intro l hl
    rcases mem_union.mp hl with hd|hd
    · exact (mem_filter.mp hd).2
    · obtain ⟨hl',hne⟩ := mem_filter.mp hd
      exact ((hv.slope _ hl').resolve_left fun hh => hne hh.1).2
  obtain ⟨O,ho⟩ := hg.make_lower hk' hs h.marks hD
    (h.finish_count hr hn hx hz.count hv.count) (hm.trans h.many)
  have hd := finishSweep hs h.marks hg hr subset_union_left subset_union_left ho
  exact finishCaps hk hs h.marks hg hr ho hd hz hv hend hnear hsl hbound
    (fun _ hl he => mem_union_right _ (mem_filter.mpr ⟨hl,he⟩))

-- The parameter k is arbitrary and all coordinates are real.
theorem every_width (k : ℕ) (hk : 3 ≤ k) : ∃ Y : Finset Pt, Unbalanced k Y := by
  have hk' : 0 < k := by omega
  obtain ⟨m,T,b,q,n,h,hq,hn,hm⟩ := enough hk' (grow hk')
  have hs : Scale 1 (1/100000000) (5/2) := by constructor <;> norm_num
  obtain ⟨Q,A,B,W,F,r⟩ := expand_round hk' hq hs h
  exact r.close hs hk hn hm

end Kup
end
