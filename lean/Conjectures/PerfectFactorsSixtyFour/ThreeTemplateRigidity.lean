import Mathlib
namespace ThreeRows
open Finset
abbrev K := ZMod 31
abbrev V := Option K
abbrev Graph := K → V → V
instance : Fact (Nat.Prime 31) := ⟨by decide⟩
instance : NeZero (2:K) := ⟨by decide⟩
instance : NeZero (3:K) := ⟨by decide⟩
def S (A : Finset K) (f : K → K) (x : K) := ∑ i ∈ A, f (i+x)
def M (A : Finset K) := ∑ i ∈ A, i
def N (A : Finset K) := ∑ i ∈ A, i^2
def O (A : Finset K) := ∑ i ∈ A, i^3
lemma lin (A : Finset K) (x : K) :
    S A id x = M A + (A.card:K)*x := by
  simp [S,M,sum_add_distrib]
lemma sq (A : Finset K) (x : K) :
    S A (fun i => i^2) x = N A + 2*x*M A + (A.card:K)*x^2 := by
  simp only [S,N,M,mul_sum,← sum_add_distrib]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_congr rfl; intros;ring
lemma cu (A : Finset K) (x : K) :
    S A (fun i => i^3) x = O A + 3*x*N A + 3*x^2*M A + (A.card:K)*x^3 := by
  simp only [S,O,N,M,mul_sum,← sum_add_distrib]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_congr rfl; intros;ring

def Mix (A B U W : Finset K) := ∀ f : K → K,
    (∑ t ∈ U, S A f t) + (∑ t ∈ W, S B f t) = S A f 0 + S B f 0

lemma single {A B : Finset K} {x y : K}
    (ha : (A.card:K) ≠ 0) (hb : (B.card:K) ≠ 0)
    (h : Mix A B {x} {y}) :
    (x = 0 ∧ y = 0) ∨ ((A.card:K) + B.card)*x =
      2*(M B - (B.card:K) / A.card * M A) := by
  have e := h id
  have d := h (fun i => i^2)
  simp only [sum_singleton,lin] at e
  simp only [sum_singleton,sq] at d
  by_cases hx : x = 0
  · left; refine ⟨hx, mul_left_cancel₀ hb ?_⟩
    rw [hx] at e;linear_combination e
  right
  field_simp
  apply mul_left_cancel₀ hx
  linear_combination (B.card:K) * d + ((A.card:K)*x - (B.card:K)*y - 2*M B)*e
lemma nonsquare (x : K) : x*x ≠ -1 := by
  have : ∀ i : Fin 31, (i.val:K) * (i.val:K) ≠ -1 := by decide +kernel
  simpa using this ⟨x.val,x.val_lt⟩

set_option maxHeartbeats 1000000 in
lemma doubled {A B : Finset K} {x y u v : K}
    (ha : (A.card:K) ≠ 0) (hab : B.card = A.card) (hxy : x ≠ y) (huv : u ≠ v)
    (h : Mix A B {x,y} ∅) (g : Mix B A {u,v} ∅) :
    x = 0 ∨ y = 0 := by
  have e := h id
  have d := h (fun i => i^2)
  have l := h (fun i => i^3)
  have e' := g id
  have d' := g (fun i => i^2)
  have l' := g (fun i => i^3)
  simp only [sum_pair hxy,sum_pair huv,sum_empty,add_zero,lin,hab] at e e'
  simp only [sum_pair hxy,sum_pair huv,sum_empty,add_zero,sq,hab] at d d'
  simp only [sum_pair hxy,sum_pair huv,sum_empty,add_zero,cu,hab] at l l'
  have sv : v = -(x+y)-u := by
    apply mul_left_cancel₀ ha
    linear_combination e + e'
  subst v
  have mb : M B = M A + A.card*(x+y) := by linear_combination -e
  rw [mb] at d' l'
  have pp : x*y + u*(-(x+y)-u) = 0 := by
    apply mul_left_cancel₀ ha
    apply mul_left_cancel₀ (NeZero.ne (2:K))
    linear_combination -d - d'
  by_cases hz : x+y = 0
  · rw [hz] at pp
    have he : y = -x := by linear_combination hz
    subst y
    have hx : x ≠ 0 := by intro hh;rw [hh] at hxy;simp at hxy
    exfalso; apply nonsquare (u/x)
    field_simp
    linear_combination -pp
  apply mul_eq_zero.mp
  apply mul_left_cancel₀ ha
  apply mul_left_cancel₀ hz
  apply mul_left_cancel₀ (show (6:K) ≠ 0 by decide)
  linear_combination l + l' - 3*(x+y)*d + (6*M A + 3*(A.card:K)*(x+y))*pp
abbrev Word := K → K
def fibers (r : Word) (d : K) := univ.filter fun z => r z = d
@[simp] lemma mf {r : Word} {d z : K} : z ∈ fibers r d ↔ r z = d := by simp [fibers]
lemma total (r : Word) : ∑ d, (fibers r d).card = 31 := by
  have h := sum_fiberwise (univ : Finset K) r (fun _ => (1:ℕ))
  simpa [fibers, K, ZMod.card] using h

def Flat (r : Word) := ∀ d, (fibers r d).card = 1
lemma uneven {r : Word} (h : ¬ Flat r) :
    (∃ d, (fibers r d).card = 0) ∧ ∃ d, 2 ≤ (fibers r d).card := by
  obtain ⟨d,hd⟩ := not_forall.mp h
  have he : ∑ _ : K, (1:ℕ) = 31 := by simp [K,ZMod.card]
  constructor
  · by_contra! he'
    have := sum_lt_sum (s := univ) (f := fun _ => (1:ℕ))
      (g := fun i => (fibers r i).card) (fun i _ => Nat.one_le_iff_ne_zero.mpr (he' i))
      ⟨d,mem_univ _,by have := he' d;omega⟩
    rw [total,he] at this;omega
  · by_contra! he'
    have := sum_lt_sum (s := univ) (g := fun _ => (1:ℕ))
      (f := fun i => (fibers r i).card) (fun i _ => by have := he' i;omega)
      ⟨d,mem_univ _,by have := he' d;omega⟩
    rw [total,he] at this;omega

structure Grouping where
  s : Finset K
  r : Word
  pos : s.Nonempty
namespace Grouping
def w (a : Grouping) := a.s.card
lemma wp (a : Grouping) : 0 < a.w := card_pos.mpr a.pos
def size (a : Grouping) (d : K) := (fibers a.r d).card
end Grouping
structure Tri (f : K → Word) (A B C : Grouping) : Prop where
  part : ∀ i, (i ∈ A.s ∧ f i = A.r ∧ i ∉ B.s ∧ i ∉ C.s) ∨
    (i ∈ B.s ∧ f i = B.r ∧ i ∉ A.s ∧ i ∉ C.s) ∨
    (i ∈ C.s ∧ f i = C.r ∧ i ∉ A.s ∧ i ∉ B.s)
  mass : A.w+B.w+C.w = 31
  weigh : ∀ d, A.w*A.size d+B.w*B.size d+C.w*C.size d = 31
namespace Tri
variable {f : K → Word} {A B C : Grouping}
lemma swap (h : Tri f A B C) : Tri f B A C := by
  refine ⟨fun i => ?_,by have := h.mass;omega,fun d => ?_⟩
  · have := h.part i;tauto
  · have := h.weigh d;omega
lemma rot (h : Tri f A B C) : Tri f B C A := by
  refine ⟨fun i => ?_,by have := h.mass;omega,fun d => ?_⟩
  · have := h.part i;tauto
  · have := h.weigh d;omega
lemma heavy (h : Tri f A B C) (ha : A.w ≤ B.w) (hb : B.w ≤ C.w) (hc : ¬Flat C.r) :
    Flat A.r := by
  obtain ⟨d,hd⟩ := (uneven hc).2
  change 2 ≤ C.size d at hd
  have hm := h.mass
  have hv := h.weigh d
  have hl := Nat.mul_le_mul_left C.w hd
  have pa := A.wp
  have pb := B.wp
  have he : C.w = B.w := by
    by_contra hne
    have h0 : A.size d = 0 := by
      by_contra! hpos
      have := Nat.mul_le_mul_left A.w (Nat.one_le_iff_ne_zero.mpr hpos)
      omega
    have h1 : B.size d = 0 := by
      by_contra! hpos
      have := Nat.mul_le_mul_left B.w (Nat.one_le_iff_ne_zero.mpr hpos)
      omega
    rw [h0,h1] at hv
    have hp := (show Nat.Prime 31 by decide).eq_one_or_self_of_dvd C.w
      ⟨C.size d,by simpa using hv.symm⟩
    omega
  by_contra hn
  obtain ⟨i,hi⟩ := (uneven hn).1
  change A.size i = 0 at hi
  have hi' := h.weigh i
  rw [hi,he] at hi'
  have hp := (show Nat.Prime 31 by decide).eq_one_or_self_of_dvd B.w
    ⟨B.size i + C.size i,by simpa [mul_add] using hi'.symm⟩
  omega
lemma cases (h : Tri f A B C) {P : Prop}
    (go : ∀ a b c, Tri f a b c → Flat c.r → P) : P := by
  by_cases ha : Flat A.r
  · exact go _ _ _ h.rot ha
  by_cases hb : Flat B.r
  · exact go _ _ _ h.rot.rot hb
  by_cases hc : Flat C.r
  · exact go _ _ _ h hc
  rcases le_total A.w B.w with h1|h1
  · rcases le_total B.w C.w with h2|h2
    · exact (ha (h.heavy h1 h2 hc)).elim
    rcases le_total A.w C.w with h3|h3
    · exact (ha (h.swap.rot.heavy h3 h2 hb)).elim
    exact (hc (h.rot.rot.heavy h3 h1 hb)).elim
  rcases le_total A.w C.w with h2|h2
  · exact (hb (h.swap.heavy h1 h2 hc)).elim
  rcases le_total B.w C.w with h3|h3
  · exact (hb (h.rot.heavy h3 h2 ha)).elim
  exact (hc (h.rot.swap.heavy h3 h1 ha)).elim

lemma equal (h : Tri f A B C) (hc : Flat C.r) (ha : ¬Flat A.r) : A.w = B.w := by
  have e (i : K) : A.w*A.size i + B.w*B.size i = A.w+B.w := by
    have hv := h.weigh i
    rw [show C.size i = 1 from hc i,mul_one] at hv
    have := h.mass;omega
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := uneven ha
  change A.size i = 0 at hi
  change 2 ≤ A.size j at hj
  have he := e i
  rw [hi,mul_zero] at he
  have := A.wp
  have hu : 2 ≤ B.size i := by
    by_contra! hn
    have := Nat.mul_le_mul_left B.w (show B.size i ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_left B.w hu
  have := Nat.mul_le_mul_left A.w hj
  have := e j
  omega

lemma nz (h : Tri f A B C) : (A.s.card:K) ≠ 0 := by
  have := h.mass
  have := A.wp
  have := B.wp
  unfold Grouping.w at *
  intro e
  have := Nat.le_of_dvd (show 0 < A.s.card by omega) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  omega
lemma nzAdd (h : Tri f A B C) : (A.s.card:K) + B.s.card ≠ 0 := by
  rw [← Nat.cast_add]
  have := h.mass
  have := A.wp
  have := C.wp
  unfold Grouping.w at *
  intro e
  have := Nat.le_of_dvd (show 0 < A.s.card+B.s.card by omega) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  omega
end Tri
def Cover (f : K → Word) := ∀ d q, ∃! i, f i (q-i) = d
def Parts (f : K → Word) (A B C : Grouping) := ∀ i,
    (i ∈ A.s ∧ f i = A.r ∧ i ∉ B.s ∧ i ∉ C.s) ∨
    (i ∈ B.s ∧ f i = B.r ∧ i ∉ A.s ∧ i ∉ C.s) ∨
    (i ∈ C.s ∧ f i = C.r ∧ i ∉ A.s ∧ i ∉ B.s)
variable {f : K → Word} {A B C : Grouping}
lemma part_sum {D : Type} [AddCommMonoid D] (h : Parts f A B C)
    (g : K → Word → D) :
    (∑ i ∈ A.s, g i A.r) + (∑ i ∈ B.s, g i B.r) + (∑ i ∈ C.s, g i C.r) =
    ∑ i, g i (f i) := by
  have aux (s : Finset K) (r : Word) :
      (∑ i ∈ s, g i r) = ∑ i, if i ∈ s then g i r else 0 := by
    rw [← sum_filter];simp
  rw [aux,aux B.s,aux C.s,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h i with h|h|h <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2]

lemma cover_sum {D : Type} [AddCommMonoid D] (hf : Cover f) (d : K) (g : K → D) :
    (∑ i, ∑ z ∈ fibers (f i) d, g (i+z)) = ∑ i, g i := by
  calc
    _ = ∑ i, ∑ q, if f i (q-i) = d then g q else 0 := by
      apply sum_congr rfl
      intro i _
      rw [fibers,sum_filter]
      refine sum_bij' (fun z _ => i+z) (fun q _ => q-i) (by simp) (by simp) ?_ ?_ ?_
      all_goals intros; simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      obtain ⟨i,hi,hu⟩ := hf d q
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp [hi]
      intro x _ hx
      exact ite_eq_right fun e => hx (hu x e)

lemma buildTri (hf : Cover f) (h : Parts f A B C) : Tri f A B C := by
  refine ⟨h, ?_, fun d => ?_⟩
  · simpa [Grouping.w,K,ZMod.card] using part_sum h (fun _ _ => (1:ℕ))
  · have e := (part_sum h (fun i r => ∑ z ∈ fibers r d, (fun _ : K => (1:ℕ)) (i+z))).trans
      (cover_sum hf d (fun _ => 1))
    simpa [Grouping.w,Grouping.size,K,ZMod.card] using e

def off (r : Word) (d c : K) := (fibers r d).image (fun z => z-c)
@[simp] lemma offmem {r : Word} {d c x : K} :
    x ∈ off r d c ↔ r (x+c) = d := by
  simp only [off,mem_image,mf,sub_eq_iff_eq_add]
  simp
lemma offsize (a : Grouping) (d c : K) : (off a.r d c).card = a.size d :=
  card_image_of_injective _ sub_left_injective
lemma off_sum (a : Grouping) (d c : K) (g : K → K) :
    (∑ t ∈ off a.r d c, S a.s g t) =
      ∑ i ∈ a.s, ∑ z ∈ fibers a.r d, g (i+z-c) := by
  rw [off,sum_image (show Function.Injective (fun z : K => z-c) from sub_left_injective).injOn]
  simp only [S,add_sub_assoc]
  rw [sum_comm]

lemma mix (h : Tri f A B C) (hf : Cover f) (hc : Flat C.r) (c : K) :
    Mix A.s B.s (off A.r (C.r c) c) (off B.r (C.r c) c) := by
  intro g
  have e := (part_sum h.part (fun i r => ∑ z ∈ fibers r (C.r c), g (i+z-c))).trans
    (cover_sum hf (C.r c) (fun y => g (y-c)))
  have he : fibers C.r (C.r c) = {c} := by
    obtain ⟨t,ht⟩ := card_eq_one.mp (hc (C.r c))
    have hm : c ∈ fibers C.r (C.r c) := mf.mpr rfl
    rw [ht] at hm;rw [ht,mem_singleton.mp hm]
  rw [off_sum, off_sum]
  simp only [he,sum_singleton,add_sub_cancel_right] at e
  have hg : (∑ i, g (i-c)) = ∑ i, g i := by
    exact sum_bij' (fun i _ => i-c) (fun j _ => j+c) (by simp) (by simp)
      (by intros;simp) (by intros;simp) (by intros;rfl)
  apply add_right_cancel (b := ∑ i ∈ C.s, g i)
  rw [e,hg]
  simpa [S] using (part_sum h.part (fun i _ => g i)).symm
lemma Grouping.simple (a : Grouping) (ha : Flat a.r) (d c : K) :
    ∃ x, off a.r d c = {x} := card_eq_one.mp ((offsize a d c).trans (ha d))

lemma Tri.present (h : Tri f A B C) : ∃ i, f i = A.r := by
  obtain ⟨i,hi⟩ := A.pos
  exact ⟨i,by have := h.part i;tauto⟩

lemma agree (h : Tri f A B C) (hf : Cover f) (hz : ∀ i, f i 0 = 0)
    (ha : Flat A.r) (hb : Flat B.r) (hc : Flat C.r) : A.r = C.r := by
  let t := (2*(M B.s - (B.s.card:K) / A.s.card * M A.s)) / ((A.s.card:K) + B.s.card)
  have step (c : K) (he : A.r c ≠ C.r c) : A.r (c+t) = C.r c := by
    obtain ⟨x,hx⟩ := A.simple ha (C.r c) c
    obtain ⟨y,hy⟩ := B.simple hb (C.r c) c
    have e := mix h hf hc c
    rw [hx,hy] at e
    have hu : A.r (x+c) = C.r c := offmem.mp (by rw [hx];simp)
    rcases single h.nz h.swap.nz e with ⟨h0,-⟩|hs
    · rw [h0,zero_add] at hu;contradiction
    have ht : t = x := (div_eq_iff h.nzAdd).mpr (by rw [mul_comm x];exact hs.symm)
    rwa [ht,add_comm]
  funext c
  by_contra he
  have ht : t ≠ 0 := by
    intro e
    have hu := step c he
    rw [e,add_zero] at hu;contradiction
  have diff (i : ℕ) : A.r (c+i*t) ≠ C.r (c+i*t) := by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      let z := c+(i:K)*t
      intro e
      have hq : C.r (z+t) = C.r z := e.symm.trans (step _ ih)
      obtain ⟨v,hv⟩ := card_eq_one.mp (hc (C.r z))
      have hm : z+t ∈ fibers C.r (C.r z) := mf.mpr hq
      have hn : z ∈ fibers C.r (C.r z) := mf.mpr rfl
      rw [hv,mem_singleton] at hm hn
      exact ht (add_left_cancel ((hm.trans hn.symm).trans (add_zero z).symm))
  have hh := diff (-c/t).val
  rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht,add_neg_cancel] at hh
  obtain ⟨i,hi⟩ := h.present
  obtain ⟨j,hj⟩ := h.rot.rot.present
  exact hh (by rw [← hi,← hj,hz,hz])

lemma count2 (h : Tri f A B C) (hc : Flat C.r) (he : A.w = B.w) (d c : K) :
    (off A.r d c).card + (off B.r d c).card = 2 := by
  rw [offsize,offsize]
  have e := h.weigh d
  have m := h.mass
  rw [show C.size d = 1 from hc d,mul_one,← he,← mul_add] at e
  rw [← he] at m
  exact Nat.eq_of_mul_eq_mul_left A.wp (by omega)

lemma double_exists (h : Tri f A B C) (hc : Flat C.r) (he : A.w = B.w) (hn : ¬Flat A.r) :
    ∃ c x y, x ≠ y ∧ off A.r (C.r c) c = {x,y} ∧ off B.r (C.r c) c = ∅ := by
  obtain ⟨d,hd⟩ := (uneven hn).2
  obtain ⟨c,hh⟩ := card_eq_one.mp (hc d)
  have hcd : C.r c = d := mf.mp (by rw [hh];simp)
  have hs := count2 h hc he d c
  have ha : 2 ≤ (off A.r d c).card := by rw [offsize]; exact hd
  obtain ⟨x,y,hxy,hs'⟩ := card_eq_two.mp (show (off A.r d c).card = 2 by omega)
  refine ⟨c,x,y,hxy,?_,?_⟩
  · rwa [hcd]
  · rw [hcd,← card_eq_zero];omega
lemma hasDouble (h : Tri f A B C) (hf : Cover f) (hc : Flat C.r)
    (he : A.w = B.w) (hn : ¬Flat A.r) :
    ∃ t : K, t ≠ 0 ∧ Mix A.s B.s {0,t} ∅ := by
  obtain ⟨c,x,y,hxy,hx,hy⟩ := double_exists h hc he hn
  have hb : ¬Flat B.r := by
    intro hh
    obtain ⟨a,ha⟩ := B.simple hh (C.r c) c
    rw [hy] at ha;simp at ha
  obtain ⟨d,u,v,huv,hu,hv⟩ := double_exists h.swap hc he.symm hb
  have e := mix h hf hc c
  have g := mix h.swap hf hc d
  rw [hx,hy] at e
  rw [hu,hv] at g
  rcases doubled h.nz he.symm hxy huv e g with rfl|rfl
  · exact ⟨_,hxy.symm,e⟩
  · rw [pair_comm] at e; exact ⟨_,hxy,e⟩

lemma Mix.move {a b : Finset K} {t : K} (ht : t ≠ 0) (hm : Mix a b {0,t} ∅) (g : K → K) :
    S a g t = S b g 0 := by
  simpa only [sum_pair ht.symm,sum_empty,add_zero,add_right_inj] using hm g

lemma Mix.rev {a b u w : Finset K} (hm : Mix a b u w) : Mix b a w u := by
  intro g
  rw [add_comm,hm,add_comm]

lemma transfer {a b u w : Finset K} {t : K} (ha : (a.card:K) ≠ 0)
    (he : b.card = a.card) (ht : t ≠ 0) (hm : Mix a b {0,t} ∅)
    (h : Mix a b u w) (hs : u.card + w.card = 2) (hz : 0 ∉ u)
    (hb : ∃ v : K, v ≠ 0 ∧ Mix b a {0,v} ∅) : -t ∈ w := by
  have hn : (b.card:K) ≠ 0 := by rwa [he]
  have e := hm.move ht id
  simp only [lin,he,mul_zero,add_zero] at e
  by_cases hu : u.card = 2
  · obtain ⟨x,y,hxy,hu'⟩ := card_eq_two.mp hu
    obtain ⟨v,hv,hb'⟩ := hb
    rw [hu',card_eq_zero.mp (show w.card = 0 by omega)] at h
    rcases doubled ha he hxy hv.symm h hb' with hx|hy
    · exact (hz (by rw [hu',hx];simp)).elim
    · exact (hz (by rw [hu',hy];simp)).elim
  by_cases hw : w.card = 2
  · obtain ⟨x,y,hxy,hw'⟩ := card_eq_two.mp hw
    rw [hw',card_eq_zero.mp (show u.card = 0 by omega)] at h
    obtain ⟨v,hv,hv'⟩ : ∃ v : K, v ≠ 0 ∧ w = {0,v} := by
      rcases doubled hn he.symm hxy ht.symm h.rev hm with rfl|rfl
      · exact ⟨_,hxy.symm,hw'⟩
      · exact ⟨_,hxy,hw'.trans (pair_comm _ _)⟩
    rw [← hw',hv'] at h
    have d := h.rev.move hv id
    simp only [lin,he] at d
    have : -t = v := by apply mul_left_cancel₀ ha;linear_combination -d - e
    rw [hv',this];simp
  obtain ⟨x,hx⟩ := card_eq_one.mp (show u.card = 1 by omega)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show w.card = 1 by omega)
  rw [hx,hy] at h
  rcases single ha hn h with ⟨h0,-⟩|d
  · exact (hz (by rw [hx,h0];simp)).elim
  rw [he,div_self ha,one_mul] at d
  have l := h id
  simp only [sum_singleton,lin,he] at l
  have : -t = y := by
    apply mul_left_cancel₀ ha
    apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
    linear_combination d - 2*l - 2*e
  rw [hy,this];simp

def Consistent (f : K → Word) := ∀ i j l, i ≠ j →
    (∀ z, f i z ≠ f l z → f j (z-(j-i)) = f l z) → f i = f l

lemma noDouble (h : Tri f A B C) (hf : Cover f) (hc : Flat C.r)
    (hk : Consistent f) : Flat A.r := by
  by_contra hn
  have he := h.equal hc hn
  obtain ⟨t,ht,hm⟩ := hasDouble h hf hc he hn
  have hb : ¬Flat B.r := by
    intro hh
    obtain ⟨c,x,y,_,_,hw⟩ := double_exists h hc he hn
    obtain ⟨a,ha⟩ := B.simple hh (C.r c) c
    rw [hw] at ha;simp at ha
  obtain ⟨i,hi⟩ := A.pos
  obtain ⟨l,hl⟩ := h.rot.rot.present
  have hj : i+t ∈ B.s := by
    have e := hm.move ht (fun x => if x = i+t then 1 else 0)
    by_contra hn'
    simp [S,hi,hn'] at e
  have ei : f i = A.r := by have := h.part i;tauto
  have ej : f (i+t) = B.r := by have := h.part (i+t);tauto
  apply hn
  rw [← ei, hk i (i+t) l (by simp [ht]),hl]
  · exact hc
  intro z
  rw [ei,ej,hl,add_sub_cancel_left]
  intro hz
  have hv := transfer h.nz he.symm ht hm (mix h hf hc z) (count2 h hc he _ _)
    (by simpa using hz) (hasDouble h.swap hf hc he.symm hb)
  simpa [sub_eq_add_neg,add_comm] using offmem.mp hv

lemma rigid (h : Tri f A B C) (hf : Cover f) (hz : ∀ i, f i 0 = 0)
    (hk : Consistent f) : ∀ i j, f i = f j := by
  apply h.cases
  intro a b c h hc
  have ha := noDouble h hf hc hk
  have hb := noDouble h.swap hf hc hk
  have ea := agree h hf hz ha hb hc
  have eb := agree h.swap hf hz hb ha hc
  have eq (i : K) : f i = c.r := by
    rcases h.part i with h1|h1|h1
    · exact h1.2.1.trans ea
    · exact h1.2.1.trans eb
    · exact h1.2.1
  exact fun i j => (eq i).trans (eq j).symm

lemma third {Y : Type} [DecidableEq Y] [Fintype Y] (hc : Fintype.card Y = 31) {X : Type} [DecidableEq X] (f : Y → X) (hn : (univ.image f).card ≤ 3)
    (i j : Y) (hij : f i ≠ f j) : ∃ l, l ≠ i ∧ l ≠ j ∧ ∀ x, f x = f i ∨ f x = f j ∨ f x = f l := by
    by_cases h : ∃ l, f l ≠ f i ∧ f l ≠ f j
    · obtain ⟨l,hi,hj⟩ := h
      refine ⟨l,ne_of_apply_ne f hi,ne_of_apply_ne f hj,fun x => ?_⟩
      by_contra! e
      have sub : ({f x,f l,f i,f j} : Finset X) ⊆ univ.image f := by
        simp [insert_subset_iff,mem_image]
      have es := (card_le_card sub).trans hn
      simp [e.1,e.2.1,e.2.2,hi,hj,hij] at es
    push Not at h
    have ex : ∃ l : Y, l ≠ i ∧ l ≠ j := by
      by_contra! hh
      have hsub : (univ : Finset Y) ⊆ {i,j} := by
        intro l _;simp;exact or_iff_not_imp_left.mpr (hh l)
      have e := card_le_card hsub
      rw [card_univ,hc,card_pair (ne_of_apply_ne f hij)] at e
      omega
    obtain ⟨l,hi,hj⟩ := ex
    exact ⟨l,hi,hj,fun x => by have := h x;tauto⟩

lemma uniform (hf : Cover f) (hz : ∀ i, f i 0 = 0)
    (hk : Consistent f) (hn : (univ.image f).card ≤ 3) : ∀ i j, f i = f j := by
  classical
  intro i j
  by_contra hij
  obtain ⟨l,hli,hlj,hall⟩ := third (ZMod.card 31) f hn i j hij
  let a : Grouping := ⟨univ.filter (fun x => x ≠ l ∧ f x = f i),f i,⟨i,by simp [hli.symm]⟩⟩
  let b : Grouping := ⟨univ.filter (fun x => x ≠ l ∧ f x = f j),f j,⟨j,by simp [hlj.symm]⟩⟩
  let c : Grouping := ⟨univ.filter (fun x => x = l ∨ (f x ≠ f i ∧ f x ≠ f j)),f l,⟨l,by simp⟩⟩
  have hp : Parts f a b c := by
    intro x
    have := hall x
    simp only [a,b,c,mem_filter,mem_univ,true_and]
    by_cases hl : x = l
    · subst x;simp
    by_cases hi : f x = f i
    · left;exact ⟨⟨hl,hi⟩,hi,fun e => hij (hi.symm.trans e.2),fun e => e.elim hl (fun g => g.1 hi)⟩
    by_cases hj : f x = f j
    · right;left;exact ⟨⟨hl,hj⟩,hj,fun e => hi e.2,fun e => e.elim hl (fun g => g.2 hj)⟩
    exact Or.inr (Or.inr ⟨Or.inr ⟨hi,hj⟩,(this.resolve_left hi).resolve_left hj,
      fun e => hi e.2,fun e => hj e.2⟩)
  exact hij (rigid (buildTri hf hp) hf hz hk i j)

def Valid (m : Graph) :=
  (∀ i, Function.Involutive (m i) ∧ (∀ x, m i x ≠ x) ∧ m i none = some i) ∧
  (∀ x y, x ≠ y → ∃! i, m i x = y) ∧
  (∀ i j, i ≠ j → ∀ c : V → Bool,
    (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
def shift (d : K) (x : V) := x.map (fun y => y+d)
def row (m : Graph) (i : K) (x : V) := shift (-i) (m i (shift i x))
def diff (r : V → V) (z : K) := (r (some z)).getD z - z
def word (m : Graph) (i : K) := diff (row m i)

variable {m : Graph}
lemma back (h : Valid m) (i : K) : m i (some i) = none := by
  rw [← (h.1 i).2.2];exact (h.1 i).1 none
lemma calcWord (m : Graph) (i q : K) :
    word m i (q-i) = (m i (some q)).getD q - q := by
  simp only [word,diff,row,shift,Option.map_some,sub_add_cancel]
  cases m i (some q) <;> simp;ring
lemma zeroW (h : Valid m) (i : K) : word m i 0 = 0 := by
  simpa [back h] using calcWord m i i
lemma edge (h : Valid m) {q i : K} (hi : q ≠ i) :
    m i (some q) = some (q + word m i (q-i)) := by
  rw [calcWord]
  cases he : m i (some q) with
  | some x => simp
  | none =>
    exact (hi (Option.some.inj ((h.1 i).1.injective (he.trans (back h i).symm)))).elim
lemma zeroIff (h : Valid m) (i q : K) : word m i (q-i) = 0 ↔ q = i := by
  by_cases hi : q = i
  · simp [hi,zeroW h]
  refine iff_of_false (fun e => (h.1 i).2.1 (some q) ?_) hi
  rw [edge h hi,e,add_zero]

lemma covers (h : Valid m) : Cover (word m) := by
  intro d q
  by_cases hd : d = 0
  · subst d
    exact ⟨q,(zeroIff h q q).mpr rfl,fun i hi => ((zeroIff h i q).mp hi).symm⟩
  have hh := h.2.1 (some q) (some (q+d)) (by simp [hd])
  obtain ⟨i,hi,hu⟩ := hh
  refine ⟨i,?_,fun j hj => hu j ?_⟩
  · change word m i (q-i) = d;rw [calcWord,hi];simp
  · have hj' : q ≠ j := fun e => hd (hj.symm.trans ((zeroIff h j q).mpr e))
    change m j (some q) = some (q+d)
    change word m j (q-j) = d at hj
    rw [edge h hj',hj]

lemma closed (h : Valid m) {i j : K} (hij : i ≠ j) {g : V → V}
    (hg : Function.Involutive g) (hn : m i none = g none)
    (hb : ∀ x, m i x ≠ g x → m j x = g x) : m i = g := by
  classical
  let P := fun x => m i x ≠ g x
  have a (x) (hx : P x) : P (m i x) := by
    intro e
    rw [(h.1 i).1 x] at e
    exact hx ((hg (m i x)).symm.trans (congrArg g e.symm))
  have b (x) (hx : P x) : P (m j x) := by
    rw [hb x hx]
    intro e
    rw [hg x] at e
    exact hx ((congrArg (m i) e.symm).trans ((h.1 i).1 (g x)))
  have inv (k : K) (p : ∀ x, P x → P (m k x)) (x : V) : decide (P (m k x)) = decide (P x) := by
    apply decide_eq_decide.mpr
    exact ⟨fun e => by simpa only [(h.1 k).1 x] using p _ e,p x⟩
  funext x
  have hh := h.2.2 i j hij (fun x => decide (P x)) (inv i a) (inv j b) x none
  simpa [P,hn] using hh

lemma cancelShift (d : K) (x : V) : shift (-d) (shift d x) = x := by
  cases x <;> simp [shift]
def translated (m : Graph) (i l : K) (x : V) :=
  shift (-(l-i)) (m l (shift (l-i) x))
lemma transNone (h : Valid m) (i l : K) : translated m i l none = some i := by
  simp [translated,shift,(h.1 l).2.2]
lemma transInv (h : Valid m) (i l : K) : Function.Involutive (translated m i l) := by
  intro x
  have e (d : K) (y : V) : shift d (shift (-d) y) = y := by
    simpa using cancelShift (-d) y
  unfold translated
  rw [e,(h.1 l).1 _,cancelShift]
lemma transEdge (h : Valid m) {i q : K} (l : K) (hq : q ≠ i) :
    translated m i l (some q) = some (q + word m l (q-i)) := by
  have hq' : q+(l-i) ≠ l := by intro e;apply hq;linear_combination e
  unfold translated
  rw [show shift (l-i) (some q) = some (q+(l-i)) from rfl,edge h hq',
    show q+(l-i)-l = q-i by ring]
  simp only [shift,Option.map_some,Option.some.injEq]
  ring

lemma consistency (h : Valid m) : Consistent (word m) := by
  intro i j l hij hp
  have he : m i = translated m i l := by
    refine closed h hij (transInv h i l) ((h.1 i).2.2.trans (transNone h i l).symm) ?_
    intro x hx
    cases x with
    | none => exact (hx ((h.1 i).2.2.trans (transNone h i l).symm)).elim
    | some q =>
      have hi : q ≠ i := by
        rintro rfl
        apply hx
        rw [back h,← transNone h q l,transInv h q l none]
      rw [edge h hi,transEdge h l hi] at hx
      have hd := hp (q-i) (by intro e;rw [e] at hx;contradiction)
      rw [show q-i-(j-i) = q-j by ring] at hd
      have hj : q ≠ j := by
        rintro rfl
        rw [sub_self,zeroW h] at hd
        have hh := (zeroIff h l (q-i+l)).mp (by rw [add_sub_cancel_right,← hd])
        apply hi;linear_combination hh
      rw [edge h hj,transEdge h l hi,hd]
  funext z
  by_cases hz : z = 0
  · rw [hz,zeroW h,zeroW h]
  have hi : z+i ≠ i := by simpa using hz
  have hh := edge h hi
  rw [he,transEdge h l hi,add_sub_cancel_right] at hh
  exact (add_left_cancel (Option.some.inj hh)).symm

lemma rowFormula (h : Valid m) (i : K) (z : K) (hz : z ≠ 0) :
    row m i (some z) = some (z + word m i z) := by
  have hi : z+i ≠ i := by simpa using hz
  unfold row
  rw [show shift i (some z) = some (z+i) from rfl,edge h hi,add_sub_cancel_right]
  simp only [shift,Option.map_some,Option.some.injEq]
  ring
lemma same (h : Valid m) (i j : K) (he : word m i = word m j) : row m i = row m j := by
  funext x
  cases x with
  | none => simp [row,shift,(h.1 i).2.2,(h.1 j).2.2]
  | some z =>
    by_cases hz : z = 0
    · simp [row,shift,hz,back h]
    rw [rowFormula h i z hz,rowFormula h j z hz,he]

lemma bound {X Y : Type} [DecidableEq X] [DecidableEq Y] (r : K → X) (g : X → Y)
    (hn : (univ.image r).card ≤ 3) : (univ.image (fun i => g (r i))).card ≤ 3 := by
  have e := (card_image_le (s := univ.image r) (f := g)).trans hn
  rw [image_image] at e
  exact e
end ThreeRows
open ThreeRows

theorem Conjectures.PerfectFactorsSixtyFour.ThreeTemplateRigidity : (by
    classical
    exact let T := Option (ZMod 31)
      let shift := fun (d : ZMod 31) (x : T) => Option.map (fun y => y + d) x
      let valid := fun m : ZMod 31 → T → T =>
        (∀ i, Function.Involutive (m i) ∧ (∀ x, m i x ≠ x) ∧ m i none = some i) ∧
        (∀ x y, x ≠ y → ∃! i, m i x = y) ∧
        (∀ i j, i ≠ j → ∀ c : T → Bool,
          (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
      let row := fun (m : ZMod 31 → T → T) (i : ZMod 31) (x : T) =>
        shift (-i) (m i (shift i x))
      ∀ m, valid m → (Finset.univ.image (row m)).card ≤ 3 →
        ∀ i j, row m i = row m j) := by
  intro T sh valid r m hm hn i j
  change Valid m at hm
  change (Finset.univ.image (row m)).card ≤ 3 at hn
  exact same hm i j (uniform (covers hm) (zeroW hm) (consistency hm) (bound (row m) diff hn) i j)
