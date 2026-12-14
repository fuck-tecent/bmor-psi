import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.TraceBound

/-
Take signed steps by a product of an auxiliary base, a central prime and the shift. Restrict
the vertex set by its auxiliary prime divisors. These restrictions control the rows in the
independent model.
-/

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def signed (b : Bool) (x : Poly) := if b then -x else x

theorem signed_neg (b : Bool) (x : Poly) : signed (!b) x = -signed b x := by
  cases b <;> simp only [signed, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
    ite_false, neg_neg]

theorem signed_degree (b : Bool) (x : Poly) : (signed b x).natDegree = x.natDegree := by
  unfold signed
  split
  · exact natDegree_neg _
  · rfl

theorem signed_dvd (b : Bool) (p x : Poly) : p ∣ signed b x ↔ p ∣ x := by
  unfold signed
  split
  · exact dvd_neg
  · rfl

theorem signed_mul (b : Bool) (x y : Poly) : signed b (x * y) = x * signed b y := by
  unfold signed
  split
  · exact (mul_neg _ _).symm
  · rfl

structure Layout where
  S : Finset Poly
  L : Finset Poly
  P : Finset Poly
  J : ℕ
  B : ℕ
  w : ℕ
  H : Poly

namespace Layout

variable (A : Layout)

def aux := A.S ∪ A.L

def bases := A.S.powersetCard A.J ×ˢ ((A.L.powersetCard A.J).filter (fun b => Sparse b A.w))

def profile (s : Finset Poly) : Pair := (A.S ∩ s, A.L ∩ s)

def factors (x : Poly) : Pair := (divides A.S x, divides A.L x)

def height (p : Poly) (a : Pair) := (base a).natDegree + p.natDegree

def inc (p : Poly) (a : Move) := base a.1 * signed a.2 (p * A.H)

def span := (A.J + A.J + 4) * A.B

def network (r : ℕ) : Network where
  primes := A.P
  aux := A.aux
  choices := A.bases ×ˢ univ
  jump := A.inc
  gate p a s t := height p a.1 = r ∧ Omits (A.profile s) a.1 ∧ Omits (A.profile t) a.1

def eligible (r : ℕ) (x : Poly) : Prop :=
  let g := A.factors x
  g.1.card = A.J + 2 ∧ g.2.card = A.J + 1 ∧
    (base g).natDegree ≤ r + 3 * A.B ∧ r ≤ (base g).natDegree + A.B

def rowBound := 2 * ((A.w : ℝ) + 1) * ((A.J : ℝ) + 2) ^ 2

structure Valid : Prop where
  small : Packet A.S
  big : Packet A.L
  prime : Packet A.P
  disj : Disjoint A.S A.L
  split : Disjoint A.aux A.P
  aux_bound : ∀ q ∈ A.aux, q.natDegree ≤ A.B
  p_bound : ∀ q ∈ A.P, q.natDegree ≤ A.B
  gap : ∃ d, (∀ q ∈ A.S, q.natDegree ≤ d) ∧ ∀ p ∈ A.P, 2*d < p.natDegree
  mono : A.H.Monic
  short : A.H.natDegree ≤ A.B
  cop : ∀ q ∈ A.P, ¬ q ∣ A.H
  mass_bound : mass A.aux ≤ 4
  min_B : 2 ≤ A.B

variable {A} {a : Pair} {p : Poly} {r : ℕ}

theorem Valid.aux_packet (h : A.Valid) : Packet A.aux := by
  intro q hq
  exact (mem_union.mp hq).elim (h.small q) (h.big q)

theorem Valid.ds (h : A.Valid) (q : Poly) (hq : q ∈ A.S) : q.natDegree ≤ A.B :=
  h.aux_bound q (mem_union_left _ hq)

theorem Valid.dl (h : A.Valid) (q : Poly) (hq : q ∈ A.L) : q.natDegree ≤ A.B :=
  h.aux_bound q (mem_union_right _ hq)

theorem mem_bases (ha : a ∈ A.bases) :
    a.1 ⊆ A.S ∧ a.1.card = A.J ∧ a.2 ⊆ A.L ∧ a.2.card = A.J ∧ Sparse a.2 A.w := by
  simpa only [bases, mem_product, mem_powersetCard, mem_filter, and_assoc] using ha

theorem Valid.proper (h : A.Valid) (ha : a ∈ A.bases) : ProperPair a :=
  ⟨h.small.sub (mem_bases ha).1,h.big.sub (mem_bases ha).2.2.1⟩

theorem Valid.proper_g (h : A.Valid) (x : Poly) : ProperPair (A.factors x) :=
  ⟨h.small.sub (filter_subset _ _),h.big.sub (filter_subset _ _)⟩

theorem Valid.deg_base (h : A.Valid) (ha : a ∈ A.bases) :
    (base a).natDegree ≤ A.J * A.B + A.J * A.B := by
  obtain ⟨hs, hc, hl, hd, _⟩ := mem_bases ha
  rw [(h.proper ha).degree, show A.J * A.B + A.J * A.B = a.1.card * A.B + a.2.card * A.B by rw [hc,hd]]
  exact Nat.add_le_add ((h.proper ha).1.bound fun p hp => h.ds p (hs hp))
    ((h.proper ha).2.bound fun p hp => h.dl p (hl hp))

theorem Valid.ht_lt (h : A.Valid) (ha : a ∈ A.bases) (hp : p ∈ A.P) :
    height p a < A.span := by
  have := h.p_bound p hp
  have := h.min_B
  unfold height span
  simp only [add_mul]
  have := h.deg_base ha
  omega

theorem Valid.shift (h : A.Valid) {b : Move} (hb : b ∈ (A.network r).choices) (hp : p ∈ A.P) :
    A.inc p b ∈ ball A.span := by
  have ha : b.1 ∈ A.bases := (mem_product.mp hb).1
  rw [mem_ball]
  suffices hh : (A.inc p b).natDegree < A.span from
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hh)
  unfold inc span
  apply lt_of_le_of_lt natDegree_mul_le
  rw [signed_degree]
  have : (p * A.H).natDegree ≤ p.natDegree + A.H.natDegree := natDegree_mul_le
  have := h.p_bound p hp
  have := h.short
  have := h.min_B
  have := h.deg_base ha
  simp only [add_mul]
  omega

theorem profile_eq (A : Layout) (x : Poly) : A.profile (divides A.aux x) = A.factors x := by
  refine Prod.ext ?_ ?_
  · ext p
    simp only [profile, aux, factors, divides, mem_inter, mem_filter, mem_union]
    tauto
  · ext p
    simp only [profile, aux, factors, divides, mem_inter, mem_filter, mem_union]
    tauto

theorem edge (A : Layout) (p : Poly) (a : Move) (r : ℕ) (x : Poly) :
    (A.network r).useEdge p a A.aux x ↔ height p a.1 = r ∧
      Omits (A.factors x) a.1 ∧ Omits (A.factors (x + A.inc p a)) a.1 := by
  simp only [Network.useEdge, network, profile_eq]

theorem Valid.symm (h : A.Valid) {n : ℕ} (hn : A.span ≤ n) (r : ℕ) :
    (A.network r).Symmetry n A.span := by
  refine ⟨hn,fun _ hp _ ha => h.shift ha hp,?_,?_,?_,?_⟩
  · intro p hp a ha
    exact dvd_mul_of_dvd_right ((signed_dvd _ _ _).mpr (dvd_mul_right p A.H)) _
  · intro a ha
    exact mem_product.mpr ⟨(mem_product.mp ha).1, mem_univ _⟩
  · intro p hp a ha
    simp only [network, inc, opposite, signed_neg, mul_neg]
  · intro p hp a ha s t
    exact and_congr_right fun _ => and_comm

end Layout

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem Omits.cards {a g : Pair} {J : ℕ} (h : Omits g a) (hs : a.1.card = J)
    (hl : a.2.card = J) : g.1.card = J + 2 ∧ g.2.card = J + 1 := by
  have h₁ := h.2.1
  have h₂ := h.2.2
  rw [card_sdiff_of_subset h.1.1, hs] at h₁
  rw [card_sdiff_of_subset h.1.2, hl] at h₂
  omega

theorem Omits.deg {a g : Pair} {B : ℕ} (h : Omits g a) (hg : ProperPair g)
    (hs : ∀ p ∈ g.1, p.natDegree ≤ B) (hl : ∀ p ∈ g.2, p.natDegree ≤ B) :
    (base a).natDegree ≤ (base g).natDegree ∧
      (base g).natDegree ≤ (base a).natDegree + 3 * B := by
  have ha := hg.sub h.1
  have h₁ : Packet (g.1 \ a.1) := hg.1.sub sdiff_subset
  have h₂ : Packet (g.2 \ a.2) := hg.2.sub sdiff_subset
  have h₃ := h₁.bound fun q hq => hs q (sdiff_subset hq)
  have h₄ := h₂.bound fun q hq => hl q (sdiff_subset hq)
  rw [h.2.1] at h₃
  rw [h.2.2] at h₄
  rw [hg.degree, ha.degree, ← pack_sdiff h.1.1, ← pack_sdiff h.1.2,
    natDegree_mul h₁.monic.ne_zero ha.1.monic.ne_zero,
    natDegree_mul h₂.monic.ne_zero ha.2.monic.ne_zero]
  omega

namespace Layout

variable {A : Layout} {x z p q : Poly} {a : Pair} {r : ℕ}

theorem Valid.admissible (h : A.Valid) (ha : a ∈ A.bases) (hp : p ∈ A.P)
    (hr : height p a = r) (ho : Omits (A.factors x) a) : A.eligible r x := by
  obtain ⟨_,hs,_,hl,_⟩ := mem_bases ha
  obtain ⟨h₁,h₂⟩ := ho.cards hs hl
  have hd := ho.deg (h.proper_g x) (fun p hp => h.ds p (filter_subset _ _ hp))
    (fun p hp => h.dl p (filter_subset _ _ hp))
  have := h.p_bound p hp
  unfold height at hr
  exact ⟨h₁,h₂, by omega, by omega⟩

theorem Valid.row_omit (h : A.Valid) (p x : Poly) (r : ℕ) (t : Finset Pair)
    (ht : ∀ a ∈ t, a ∈ A.bases ∧ height p a = r ∧ Omits (A.factors x) a) :
    t.card ≤ (A.w + 1) * (A.J + 2)^2 := by
  rcases t.eq_empty_or_nonempty with ht₀|⟨a,ha⟩
  · rw [ht₀,card_empty]; exact Nat.zero_le _
  obtain ⟨ha,_,ho⟩ := ht _ ha
  obtain ⟨_,hs,_,hl,hw⟩ := mem_bases ha
  rw [← (ho.cards hs hl).1]
  refine same_degree (h.proper_g x) (hw.insert_one ho.2.2) t
    (fun a ha => (ht a ha).2.2) (r := r - p.natDegree) ?_
  intro b hb
  rw [← (ht b hb).2.1, height, Nat.add_sub_cancel]

theorem Valid.row_residue (h : A.Valid) (hp : p ∈ A.P) (hq : q ∈ A.P) (hne : q ≠ p)
    (x z : Poly) (b : Bool) (t : Finset Pair)
    (ht : ∀ a ∈ t, a ∈ A.bases ∧ Omits (A.factors x) a ∧ q ∣ z + A.inc p (a,b)) :
    t.card ≤ A.J + 1 := by
  rcases t.eq_empty_or_nonempty with ht₀|⟨a,ha⟩
  · rw [ht₀,card_empty]; exact Nat.zero_le _
  obtain ⟨ha,ho,_⟩ := ht _ ha
  obtain ⟨_,hs,_,hl,_⟩ := mem_bases ha
  rw [← (ho.cards hs hl).2]
  have hq₀ := h.prime _ hq
  have hv : ¬ q ∣ signed b (p * A.H) := by
    rw [signed_dvd]
    exact hq₀.avoid (fun hd => hne (hq₀.eq_of_dvd (h.prime _ hp) hd)) (h.cop _ hq)
  obtain ⟨d,hs₀,hd⟩ := h.gap
  have hn : q ∉ A.aux := fun he => disjoint_left.mp h.split he hq
  exact one_residue (h.proper_g x) hq₀ hv
    (fun he => hn (mem_union_left _ (filter_subset _ _ he)))
    (fun he => hn (mem_union_right _ (filter_subset _ _ he)))
    (fun p hp => hs₀ _ (filter_subset _ _ hp)) (hd q hq) t
    (fun c hc => (ht _ hc).2.1) (z := z) (fun c hc => (ht _ hc).2.2)

theorem signs (s : Finset Pair) (P : Move → Prop) [DecidablePred P] (M : ℕ)
    (h : ∀ b : Bool, (s.filter (fun a => P (a,b))).card ≤ M) :
    ((s ×ˢ (univ : Finset Bool)).filter P).card ≤ 2 * M := by
  rw [card_eq_sum_ones, sum_filter, sum_product_right]
  apply le_trans (b := ∑ _b : Bool, M)
  · refine sum_le_sum fun b _ => ?_
    simpa only [card_eq_sum_ones, sum_filter] using h b
  simp only [sum_const, card_univ, Fintype.card_bool, smul_eq_mul, le_refl]

theorem Valid.row_count (h : A.Valid) (x z p : Poly) (r : ℕ) :
    (((((A.network r).board x).row z p).card : ℝ)) ≤ A.rowBound := by
  suffices hc : (((A.network r).board x).row z p).card ≤ 2 * ((A.w+1)*(A.J+2)^2) by
    rw [rowBound, mul_assoc]
    exact_mod_cast hc
  apply signs A.bases _ _
  intro b
  apply h.row_omit p (x + z) r
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  exact ⟨ha,((A.edge _ _ _ _).mp he).1,((A.edge _ _ _ _).mp he).2.1⟩

theorem Valid.row_coll (h : A.Valid) (hp : p ∈ A.P) (hq : q ∈ A.P) (hne : q ≠ p)
    (x z v : Poly) (r : ℕ) :
    ((((A.network r).board x).row z p).filter
      (fun a => q ∣ ((A.network r).board x).dest z p a - v)).card ≤ 2 * (A.J + 1) := by
  change ((A.bases ×ˢ (univ : Finset Bool)).filter
    (fun a => (A.network r).useEdge p a A.aux (x+z)) |>.filter
      (fun a => q ∣ z + A.inc p a - v)).card ≤ _
  rw [filter_filter]
  apply signs
  intro b
  apply h.row_residue hp hq hne (x+z) (z-v) b
  intro a ha
  obtain ⟨ha,he,hd⟩ := mem_filter.mp ha
  refine ⟨ha,((A.edge _ _ _ _).mp he).2.1,?_⟩
  rwa [sub_add_eq_add_sub]

end Layout

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem subset_card (t : Finset Poly) {B : ℕ} (h : ∀ p ∈ t, p.natDegree ≤ B) :
    t.card ≤ 3^(B+1) := by
  rw [← ball_size]
  apply card_le_card
  intro p hp
  exact mem_ball.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
    (Nat.lt_succ_of_le (h p hp))))

theorem Packet.subset_count {s : Finset Poly} {B : ℕ} (hs : Packet s)
    (h : ∀ p ∈ s, p.natDegree ≤ B) (j : ℕ) :
    (s.powersetCard j).card ≤ 3^(j*B+1) := by
  apply le_trans _ (subset_card ((s.powersetCard j).image pack) (B := j*B) ?_)
  · rw [card_image_of_injOn]
    intro a ha b hb he
    exact (hs.sub (mem_powersetCard.mp ha).1).inj (hs.sub (mem_powersetCard.mp hb).1) he
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp ha
  exact ((hs.sub ha).bound (fun p hp => h p (ha hp))).trans (by rw [hc])

namespace Layout

structure Sized (A : Layout) (n m : ℕ) (R : ℝ) : Prop where
  steps : A.span ≤ m
  width : (A.J + 1) * (m + 1) ≤ (A.w + 1) * (A.J + 2)^2
  range_le : A.B ≤ n
  ample : (Network.depth m + m) * A.B ≤ n
  thin : ∀ p ∈ A.P, (m : ℝ) * rho p ≤ 1
  mass_le : mass A.P ≤ R ^ 2
  large : 1 ≤ R

variable {A : Layout} {n m : ℕ} {R : ℝ}

theorem Valid.span_pos (h : A.Valid) : 0 < A.span := by
  have hb := h.min_B
  unfold span
  positivity

theorem Valid.count (h : A.Valid) (r : ℕ) :
    (A.network r).number ≤ (3 : ℝ) ^ A.span := by
  suffices hc : (A.network r).primes.card * (A.network r).choices.card ≤ 3 ^ A.span by
    unfold Network.number
    exact_mod_cast hc
  simp only [network, bases, card_product, card_univ, Fintype.card_bool]
  apply le_trans (Nat.mul_le_mul (subset_card A.P h.p_bound) (Nat.mul_le_mul
    (Nat.mul_le_mul (h.small.subset_count h.ds A.J)
      ((card_filter_le _ _).trans (h.big.subset_count h.dl A.J))) (by decide : 2 ≤ 3^1)))
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold span
  simp only [add_mul]
  have := h.min_B
  omega

theorem Sized.span_le (h : A.Valid) (v : A.Sized n m R) : A.span ≤ n := by
  have h₀ : 1 ≤ A.B := by have := h.min_B; omega
  exact v.steps.trans ((Nat.le_add_left _ _).trans
    ((Nat.le_mul_of_pos_right _ h₀).trans v.ample))

theorem Sized.grow (v : A.Sized n m R) {n' : ℕ} (hn : n ≤ n') : A.Sized n' m R :=
  { v with range_le := v.range_le.trans hn, ample := v.ample.trans hn }

theorem Sized.separated (h : A.Valid) (v : A.Sized n m R) (r : ℕ) :
    (A.network r).Separated n m A.B := by
  exact ⟨h.aux_packet,h.prime,h.split,h.aux_bound,h.p_bound,v.range_le,v.ample,
    h.mass_bound,(h.count r).trans (pow_le_pow_right₀ (by norm_num) v.steps)⟩

theorem Sized.tight (h : A.Valid) (v : A.Sized n m R) (r : ℕ) (x : Poly) :
    Tight ((A.network r).board x) n m A.rowBound R := by
  refine ⟨by unfold rowBound; positivity, v.large,v.mass_le,h.prime,?_,?_,
    fun z p _ => h.row_count x z p r, ?_⟩
  · intro s hs hc
    by_cases he : s = ∅
    · rw [he,mass,sum_empty]
      norm_num
    obtain ⟨p,hp,hm⟩ := exists_max_image s rho (nonempty_iff_ne_empty.mpr he)
    have h₀ : (s.card : ℝ) ≤ m := by exact_mod_cast hc
    apply le_trans _ (v.thin _ (hs hp))
    apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (rho_pos p).le)
    simpa only [mass, nsmul_eq_mul] using sum_le_card_nsmul s rho (rho p) hm
  · intro s hs hc
    exact ((h.prime.sub hs).bound (fun p hp => h.p_bound p (hs hp))).trans
      ((Nat.mul_le_mul_right A.B (hc.trans (Nat.le_add_left _ _))).trans v.ample)
  · intro z p hp q hq hne b
    have h₀ := h.row_coll hp hq hne x z b r
    have h₁ := (Nat.mul_le_mul_right (m+1) h₀).trans
      ((le_of_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left 2 v.width))
    rw [rowBound, mul_assoc]
    exact_mod_cast h₁

theorem Sized.control (h : A.Valid) (v : A.Sized n m R) (r : ℕ) :
    (A.network r).Control n A.span m A.B A.rowBound R (A.eligible r) := by
  refine ⟨h.symm (v.span_le h) _, v.separated h r, v.tight h r, v.steps,?_,?_⟩
  · unfold rowBound
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le (by norm_num)
      exact le_add_of_nonneg_left (by positivity)
    · exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) A.J])
  · intro p hp a ha x he
    obtain ⟨hr,ho,_⟩ := (A.edge _ _ _ _).mp he
    exact h.admissible (mem_product.mp ha).1 hp hr ho

theorem Sized.bound (h : A.Valid) (v : A.Sized n m R) (r : ℕ) {k : ℕ} (hm : m = 2^(k+1))
    {f : Poly → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    |avg (n+r) (fun x => f x * (A.network r).act f x)| ≤
      Network.budget (n+r) m (A.eligible r) * (48 * A.rowBound * R) := by
  exact ((v.grow (Nat.le_add_right n r)).control h r).form hm hf

end Layout

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def lam (x : Poly) : ℝ := liou x

theorem lam_sq (x : Poly) : lam x ^ 2 = 1 := by
  rw [sq,lam]
  exact_mod_cast liou_sq x

theorem lam_le (x : Poly) : |lam x| ≤ 1 := by
  nlinarith [sq_abs (lam x),lam_sq x]

def pairAvg (n : ℕ) (H : Poly) : ℝ := avg n (fun x => lam x * lam (x+H))

theorem Packet.pack_dvd_iff {s : Finset Poly} (hs : Packet s) {x : Poly} :
    pack s ∣ x ↔ ∀ p ∈ s, p ∣ x := by
  constructor
  · exact fun hx p hp => dvd_trans (dvd_prod_of_mem id hp) hx
  intro h
  apply prod_dvd_of_coprime _ h
  intro p hp q hq hne
  exact (hs p hp).2.coprime_iff_not_dvd.mpr (fun hd => hne ((hs p hp).eq_of_dvd (hs q hq) hd))

def combined (a : Pair) := a.1 ∪ a.2

theorem ProperPair.packet {a : Pair} (ha : ProperPair a) : Packet (combined a) :=
  fun q hq => (mem_union.mp hq).elim (ha.1 q) (ha.2 q)

theorem pack_combined {a : Pair} (h : Disjoint a.1 a.2) : pack (combined a) = base a :=
  prod_union h

theorem divides_sdiff (s a : Finset Poly) (x : Poly) :
    divides s x \ a = divides (s \ a) x := by
  ext q
  simp only [divides, mem_sdiff, mem_filter]
  tauto

theorem divides_mul {s : Finset Poly} {D : Poly} (hs : Packet s) (h : ∀ q ∈ s, ¬q ∣ D)
    (x : Poly) : divides s (D*x) = divides s x := by
  apply filter_congr
  intro q hq
  exact ⟨fun he => ((hs q hq).2.dvd_or_dvd he).resolve_left (h q hq),
    fun he => dvd_mul_of_dvd_right he D⟩

def extra (s : Pair) (x : Poly) : Prop :=
  (divides s.1 x).card = 2 ∧ (divides s.2 x).card = 1

def cut (s : Pair) (H x : Poly) : ℝ := flag (extra s x ∧ extra s (x + H))

def weighted (s : Pair) (n : ℕ) (H : Poly) :=
  avg n (fun x => lam x * lam (x+H) * cut s H x)

def Avoids (s : Pair) (D : Poly) := ∀ q ∈ combined s, ¬ q ∣ D

theorem extra_mul {s : Pair} {D : Poly} (hs : ProperPair s) (h : Avoids s D)
    (x : Poly) : extra s (D*x) ↔ extra s x := by
  rw [extra, divides_mul hs.1 (fun q hq => h q (mem_union_left _ hq)),
    divides_mul hs.2 (fun q hq => h q (mem_union_right _ hq))]
  rfl

theorem scale_weighted {s : Pair} {D H : Poly} {n r : ℕ} (hs : ProperPair s) (h : Avoids s D)
    (hm : D.Monic) (hr : r = n + D.natDegree) (hh : H.natDegree < n) :
    avg r (fun x => flag (D ∣ x) * (lam x * lam (x + D * H) * cut s (D * H) x)) =
    rho D * weighted s n H := by
  rw [avg_dilate hm (by omega), hr, Nat.add_sub_cancel, weighted]
  congr 1
  refine avg_congr fun x hx => ?_
  have he : lam (D*x) * lam (D * (x + H)) = lam x * lam (x + H) := by
    unfold lam
    exact_mod_cast cancel_sign (mem_MD.mp hx).1.ne_zero
      (mem_MD.mp (add_mem hx hh)).1.ne_zero hm.ne_zero
  rw [← mul_add, he, cut, cut, ← mul_add, extra_mul hs h, extra_mul hs h]

namespace Layout

variable {A : Layout} {a : Pair} {p : Poly}

def rest (A : Layout) (a : Pair) : Pair := (A.S \ a.1, A.L \ a.2)

theorem Valid.rest_proper (h : A.Valid) (a : Pair) : ProperPair (A.rest a) :=
  ⟨h.small.sub sdiff_subset,h.big.sub sdiff_subset⟩

theorem Valid.apart (h : A.Valid) (ha : a ∈ A.bases) : Disjoint a.1 a.2 :=
  h.disj.mono (mem_bases ha).1 (mem_bases ha).2.2.1

theorem rest_sub (A : Layout) (a : Pair) : combined (A.rest a) ⊆ A.aux :=
  union_subset_union sdiff_subset sdiff_subset

theorem Valid.rest_free (h : A.Valid) (ha : a ∈ A.bases) : Avoids (A.rest a) (base a) := by
  intro q hq hd
  rw [← pack_combined (h.apart ha)] at hd
  have h₀ := ((h.proper ha).packet.dvd_iff ((h.rest_proper a).packet q hq)).mp hd
  obtain ⟨hs,_,hl,_,_⟩ := mem_bases ha
  rcases mem_union.mp hq with hq|hq <;> obtain ⟨hq,hnot⟩ := mem_sdiff.mp hq
  · exact (mem_union.mp h₀).elim hnot (fun hh => disjoint_left.mp h.disj hq (hl hh))
  · exact (mem_union.mp h₀).elim (fun hh => disjoint_left.mp h.disj (hs hh) hq) hnot

theorem Valid.rest_free_mul (h : A.Valid) (ha : a ∈ A.bases) (hp : p ∈ A.P) :
    Avoids (A.rest a) (base a * p) := by
  intro q hq
  have h₁ := (h.rest_proper a).packet q hq
  exact h₁.avoid (h.rest_free ha _ hq)
    (fun hd => disjoint_left.mp h.split (A.rest_sub a hq) (by rwa [h₁.eq_of_dvd (h.prime _ hp) hd]))

theorem Valid.omits (h : A.Valid) (ha : a ∈ A.bases) (x : Poly) :
    Omits (A.factors x) a ↔ base a ∣ x ∧ extra (A.rest a) x := by
  have hd : Subpair a (A.factors x) ↔ base a ∣ x := by
    rw [← pack_combined (h.apart ha), (h.proper ha).packet.pack_dvd_iff]
    refine ⟨fun hv q hq => ?_,fun hv => ⟨?_,?_⟩⟩
    · exact (mem_union.mp hq).elim (fun hq => (mem_filter.mp (hv.1 hq)).2)
        (fun hq => (mem_filter.mp (hv.2 hq)).2)
    · exact fun q hq => mem_filter.mpr ⟨(mem_bases ha).1 hq, hv q (mem_union_left _ hq)⟩
    · exact fun q hq => mem_filter.mpr ⟨(mem_bases ha).2.2.1 hq, hv q (mem_union_right _ hq)⟩
  rw [Omits, hd]
  simp only [factors, extra, rest, divides_sdiff]

end Layout

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

namespace Network

def part (G : Network) (n : ℕ) (p : Poly) (a : Move) :=
  avg n (fun x => lam x * (G.weight p a x * lam (x + G.jump p a)))

theorem Symmetry.reverse_part {G : Network} {n r : ℕ} (h : G.Symmetry n r)
    {p : Poly} (hp : p ∈ G.primes) {a : Move} (ha : a ∈ G.choices) :
    G.part n p (opposite a) = G.part n p a := by
  have hd : (G.jump p a).degree < (n : WithBot ℕ) :=
    (mem_ball.mp (h.shift _ hp _ ha)).trans_le (WithBot.coe_le_coe.mpr h.size)
  unfold part
  rw [← avg_shift hd (fun x => lam x * (G.weight p (opposite a) x * lam (x + G.jump p (opposite a))))]
  refine avg_congr fun x _ => ?_
  rw [h.invert hp ha, h.neg _ hp _ ha, add_neg_cancel_right]
  ring

theorem parts (G : Network) (n : ℕ) :
    avg n (fun x => lam x * G.act lam x) =
      ∑ p ∈ G.primes, ∑ a ∈ G.choices, G.part n p a := by
  let f := fun p a x => lam x * (G.weight p a x * lam (x + G.jump p a))
  simp only [act, mul_sum]
  rw [avg_sum n G.primes (fun p x => ∑ a ∈ G.choices, f p a x)]
  exact sum_congr rfl fun p _ => avg_sum n _ (f p)

end Network

namespace Layout

variable {A : Layout} {n r : ℕ} {p : Poly} {a : Pair}

def delta (A : Layout) (n : ℕ) (p : Poly) (a : Pair) :=
  rho (base a) * rho p * (weighted (A.rest a) n A.H -
    weighted (A.rest a) (n+p.natDegree) (p * A.H))

theorem Valid.center_weight (h : A.Valid) (ha : a ∈ A.bases) (hp : p ∈ A.P)
    (hr : height p a = r) (x : Poly) :
    (A.network r).weight p (a,false) x =
      (flag (base a * p ∣ x) - rho p * flag (base a ∣ x)) *
        cut (A.rest a) (base a * (p*A.H)) x := by
  have hf : ¬ p ∣ base a := by
    rw [← pack_combined (h.apart ha), (h.proper ha).packet.dvd_iff (h.prime _ hp)]
    intro he
    exact disjoint_left.mp h.split
      (union_subset_union (mem_bases ha).1 (mem_bases ha).2.2.1 he) hp
  have hc := (h.prime _ hp).2.coprime_iff_not_dvd.mpr hf
  have hd : base a * p ∣ x ↔ base a ∣ x ∧ p ∣ x :=
    ⟨fun he => ⟨dvd_of_mul_right_dvd he,dvd_of_mul_left_dvd he⟩,
      fun ⟨he,hp⟩ => hc.symm.mul_dvd he hp⟩
  have he : (A.network r).useEdge p (a,false) A.aux x ↔
      base a ∣ x ∧ extra (A.rest a) x ∧ extra (A.rest a) (x + base a * (p*A.H)) := by
    rw [edge, h.omits ha, h.omits ha]
    change (height p a = r ∧ _ ∧ (base a ∣ x + base a * (p*A.H) ∧ _)) ↔ _
    have hh : base a ∣ x + base a * (p*A.H) ↔ base a ∣ x :=
      dvd_add_left (dvd_mul_right (base a) (p*A.H))
    rw [hh]
    exact ⟨fun h' => ⟨h'.2.1.1,h'.2.1.2,h'.2.2.2⟩,
      fun h' => ⟨hr,⟨h'.1,h'.2.1⟩,h'.1,h'.2.2⟩⟩
  rw [Network.weight,show (A.network r).aux = A.aux from rfl,he,flag_and,fluct,hit,add_zero,
    hd,cut]
  simp only [flag_and]
  ring

theorem Valid.positive_part (h : A.Valid) (hn : A.span ≤ n) (ha : a ∈ A.bases) (hp : p ∈ A.P) :
    (A.network r).part (n+r) p (a,false) =
      if height p a = r then A.delta n p a else 0 := by
  by_cases hr : height p a = r
  · rw [ite_eq_left hr]
    have hd : A.H.natDegree < n := by
      have hb := h.min_B
      have hh := h.short
      unfold span at hn
      rw [add_mul] at hn
      omega
    have hm := (h.proper ha).monic
    have hq := (h.prime p hp).1
    have hy : (p*A.H).natDegree < n+p.natDegree := by
      rw [natDegree_mul hq.ne_zero h.mono.ne_zero]; omega
    have h₁ := scale_weighted (r := n+r) (h.rest_proper a) (h.rest_free_mul ha hp)
      (hm.mul hq) (by rw [natDegree_mul hm.ne_zero hq.ne_zero,← hr]; rfl) hd
    have h₂ := scale_weighted (r := n+r) (h.rest_proper a) (h.rest_free ha)
      hm (by unfold height at hr; omega) hy
    rw [mul_assoc _ _ A.H, rho_mul hm.ne_zero hq.ne_zero] at h₁
    let g := fun x => lam x * lam (x + base a * (p*A.H)) * cut (A.rest a) (base a * (p*A.H)) x
    calc
      _ = avg (n+r) (fun x => flag (base a * p ∣ x) * g x - rho p * (flag (base a ∣ x) * g x)) := by
        refine avg_congr fun x _ => ?_
        rw [h.center_weight ha hp hr]
        change lam x * (_ * lam (x + base a * (p*A.H))) = _
        unfold g
        ring
      _ = _ := by
        rw [avg_sub,avg_smul]
        unfold g delta
        rw [h₁,h₂]
        ring
  · rw [ite_eq_right hr, Network.part]
    refine Eq.trans (avg_congr (g := fun _ => 0) ?_) (avg_const _ _)
    intro x _
    have he : ¬ (A.network r).useEdge p (a,false) (A.network r).aux x :=
      fun he => hr ((A.edge _ _ _ _).mp he).1
    rw [Network.weight,flag_no he,zero_mul,zero_mul,mul_zero]

theorem Valid.pair_part (h : A.Valid) (hn : A.span ≤ n) (ha : a ∈ A.bases) (hp : p ∈ A.P) :
    (∑ b : Bool, (A.network r).part (n+r) p (a,b)) =
      if height p a = r then 2 * A.delta n p a else 0 := by
  have ha' : (a,false) ∈ (A.network r).choices := mem_product.mpr ⟨ha,mem_univ _⟩
  have he := (h.symm (hn.trans (Nat.le_add_right n r)) r).reverse_part hp ha'
  change (A.network r).part (n+r) p (a,true) = _ at he
  rw [Fintype.sum_bool,he,h.positive_part hn ha hp]
  split <;> ring

theorem Valid.collapse (h : A.Valid) (hn : A.span ≤ n) :
    (∑ r ∈ range A.span, avg (n+r) (fun x => lam x * (A.network r).act lam x)) =
    2 * ∑ p ∈ A.P, ∑ a ∈ A.bases, A.delta n p a := by
  simp only [Network.parts, show ∀ r, (A.network r).choices = A.bases ×ˢ univ from fun _ => rfl,
    show ∀ r, (A.network r).primes = A.P from fun _ => rfl, sum_product]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  simp_rw [h.pair_part hn ha hp]
  simp [sum_ite_eq,mem_range,h.ht_lt ha hp]

end Layout

end

end F3Chowla

end
