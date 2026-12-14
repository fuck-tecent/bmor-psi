import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Monic

/-
Finite products of distinct monic primes, their reciprocal weights and uniform averages. A
bounded degree budget gives exact independence of the residues used in each average.
-/

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def Atom (p : Poly) : Prop := p.Monic ∧ Prime p

def Packet (s : Finset Poly) : Prop := ∀ p ∈ s, Atom p

def pack (s : Finset Poly) : Poly := ∏ p ∈ s, p

theorem Atom.ne {p : Poly} (hp : Atom p) : p ≠ 0 := hp.1.ne_zero

theorem Atom.eq_of_dvd {p q : Poly} (hp : Atom p) (hq : Atom q) (hd : p ∣ q) :
    p = q := by
  have ha := (hp.2.irreducible.dvd_irreducible_iff_associated hq.2.irreducible).mp hd
  have he := le_antisymm (natDegree_le_of_dvd hd hq.ne) (natDegree_le_of_dvd ha.symm.dvd hp.ne)
  have hm : p ∈ MD q.natDegree := mem_MD.mpr ⟨hp.1, he⟩
  have hh := diff_small hm (mem_MD.mpr ⟨hq.1, rfl⟩)
  by_contra h
  exact hh.not_ge ((monic_degree hm) ▸ degree_le_of_dvd (dvd_sub (dvd_refl p) hd) (sub_ne_zero.mpr h))

theorem Packet.sub {s t : Finset Poly} (ht : Packet t) (h : s ⊆ t) : Packet s :=
  fun p hp => ht p (h hp)

theorem Packet.monic {s : Finset Poly} (hs : Packet s) : (pack s).Monic :=
  monic_prod_of_monic s id fun p hp => (hs p hp).1

theorem Packet.degree {s : Finset Poly} (hs : Packet s) :
    (pack s).natDegree = ∑ p ∈ s, p.natDegree :=
  natDegree_prod s id fun p hp => (hs p hp).ne

theorem Packet.bound {s : Finset Poly} (hs : Packet s) {k : ℕ}
    (h : ∀ p ∈ s, p.natDegree ≤ k) : (pack s).natDegree ≤ s.card * k := by
  rw [hs.degree]
  exact (sum_le_card_nsmul s _ k h).trans (le_of_eq (smul_eq_mul _ _))

theorem Packet.dvd_iff {s : Finset Poly} (hs : Packet s) {p : Poly} (hp : Atom p) :
    p ∣ pack s ↔ p ∈ s := by
  constructor
  · intro h
    obtain ⟨q,hq,hpq⟩ := (hp.2.dvd_finsetProd_iff id).mp h
    rwa [hp.eq_of_dvd (hs q hq) hpq]
  · exact fun h => dvd_prod_of_mem id h

theorem Packet.inj {s t : Finset Poly} (hs : Packet s) (ht : Packet t)
    (he : pack s = pack t) : s = t := by
  apply Subset.antisymm
  · exact fun p hp => (ht.dvd_iff (hs p hp)).mp (he ▸ (hs.dvd_iff (hs p hp)).mpr hp)
  · exact fun p hp => (hs.dvd_iff (ht p hp)).mp (he.symm ▸ (ht.dvd_iff (ht p hp)).mpr hp)

theorem pack_sdiff {s t : Finset Poly} (h : s ⊆ t) : pack (t \ s) * pack s = pack t :=
  prod_sdiff h

theorem Atom.avoid {p x y : Poly} (hp : Atom p) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) :
    ¬ p ∣ x * y := fun h => (hp.2.dvd_or_dvd h).elim hx hy

theorem Atom.small {p x : Poly} (_hp : Atom p) (hx : x ≠ 0)
    (hd : x.natDegree < p.natDegree) : ¬ p ∣ x :=
  fun h => hd.not_ge (natDegree_le_of_dvd h hx)

abbrev Pair := Finset Poly × Finset Poly

def base (a : Pair) : Poly := pack a.1 * pack a.2

def Subpair (a g : Pair) : Prop := a.1 ⊆ g.1 ∧ a.2 ⊆ g.2

def ProperPair (g : Pair) : Prop := Packet g.1 ∧ Packet g.2

theorem ProperPair.sub {a g : Pair} (hg : ProperPair g) (ha : Subpair a g) : ProperPair a :=
  ⟨hg.1.sub ha.1,hg.2.sub ha.2⟩

theorem ProperPair.monic {a : Pair} (ha : ProperPair a) : (base a).Monic :=
  ha.1.monic.mul ha.2.monic

theorem ProperPair.degree {a : Pair} (ha : ProperPair a) :
    (base a).natDegree = (pack a.1).natDegree + (pack a.2).natDegree :=
  natDegree_mul ha.1.monic.ne_zero ha.2.monic.ne_zero

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def Omits (g a : Pair) : Prop :=
  Subpair a g ∧ (g.1 \ a.1).card = 2 ∧ (g.2 \ a.2).card = 1

theorem sdiff_inj {s t u : Finset Poly} (hs : s ⊆ u) (ht : t ⊆ u)
    (he : u \ s = u \ t) : s = t := by
  rw [← Finset.sdiff_sdiff_eq_self hs, he, Finset.sdiff_sdiff_eq_self ht]

theorem omitted_eq {u v : Poly} {g a b : Pair} {d : ℕ}
    (hg : ProperPair g) (ha : Omits g a) (hb : Omits g b)
    (hu : Atom u) (hv : ¬ u ∣ v) (hs : u ∉ g.1) (hl : u ∉ g.2)
    (hgd : ∀ q ∈ g.1, q.natDegree ≤ d) (hd : 2 * d < u.natDegree)
    (he : g.2 \ a.2 = g.2 \ b.2)
    (hc : u ∣ base a * v - base b * v) : a = b := by
  have h2 := sdiff_inj ha.1.2 hb.1.2 he
  have hn₁ : ¬ u ∣ pack a.1 := fun h =>
    hs (ha.1.1 (((hg.sub ha.1).1.dvd_iff hu).mp h))
  have hn₂ : ¬ u ∣ pack a.2 := fun h =>
    hl (ha.1.2 (((hg.sub ha.1).2.dvd_iff hu).mp h))
  rw [base, base, ← h2, ← sub_mul, ← sub_mul] at hc
  have hdv := (hu.2.dvd_or_dvd ((hu.2.dvd_or_dvd hc).resolve_right hv)).resolve_right hn₂
  have heq : pack (g.1 \ a.1) = pack (g.1 \ b.1) := by
    have hdiv : u ∣ (pack (g.1 \ b.1) - pack (g.1 \ a.1)) * pack a.1 := by
      have he' : (pack (g.1 \ b.1) - pack (g.1 \ a.1)) * pack a.1 =
          pack (g.1 \ b.1) * (pack a.1 - pack b.1) := by
        rw [sub_mul, mul_sub, pack_sdiff ha.1.1, pack_sdiff hb.1.1]
      rw [he']
      exact dvd_mul_of_dvd_right hdv _
    have hsm (c : Pair) (h : Omits g c) : (pack (g.1 \ c.1)).natDegree < u.natDegree := by
      apply lt_of_le_of_lt ((hg.1.sub sdiff_subset).bound (k := d)
        (fun q hq => hgd q (sdiff_subset hq))) _
      rwa [h.2.1]
    by_contra hne
    exact hu.small (sub_ne_zero.mpr (Ne.symm hne))
      (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (hsm b hb) (hsm a ha)))
      ((hu.2.dvd_or_dvd hdiv).resolve_right hn₁)
  exact Prod.ext (sdiff_inj ha.1.1 hb.1.1
    ((hg.1.sub sdiff_subset).inj (hg.1.sub sdiff_subset) heq)) h2

theorem one_residue {u v z : Poly} {g : Pair} {d : ℕ}
    (hg : ProperPair g) (hu : Atom u) (hv : ¬ u ∣ v) (hs : u ∉ g.1) (hl : u ∉ g.2)
    (hgd : ∀ q ∈ g.1, q.natDegree ≤ d) (hd : 2 * d < u.natDegree)
    (t : Finset Pair) (ht : ∀ a ∈ t, Omits g a)
    (hz : ∀ a ∈ t, u ∣ z + base a * v) : t.card ≤ g.2.card := by
  have h := card_le_card_of_injOn (s := t) (t := g.2.powersetCard 1)
    (fun a => g.2 \ a.2) (fun a ha => mem_powersetCard.mpr
      ⟨sdiff_subset, (ht a ha).2.2⟩) (by
        intro a ha b hb he
        apply omitted_eq hg (ht _ ha) (ht _ hb) hu hv hs hl hgd hd he
        simpa only [add_sub_add_left_eq_sub] using dvd_sub (hz _ ha) (hz _ hb))
  simpa only [card_powersetCard, Nat.choose_one_right] using h

def Sparse (s : Finset Poly) (w : ℕ) : Prop :=
  ∀ r : ℕ, (s.filter fun q => q.natDegree = r).card ≤ w

theorem Sparse.insert_one {s t : Finset Poly} {w : ℕ} (h : Sparse s w)
    (he : (t \ s).card = 1) : Sparse t (w + 1) := by
  intro r
  have hs : t.filter (fun q => q.natDegree = r) ⊆
      s.filter (fun q => q.natDegree = r) ∪ (t \ s) := by
    intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    by_cases hx : q ∈ s
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hd⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hq,hx⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (h r) he.le))

theorem same_degree {g : Pair} {w r : ℕ} (hg : ProperPair g) (hs : Sparse g.2 w)
    (t : Finset Pair) (ht : ∀ a ∈ t, Omits g a)
    (hr : ∀ a ∈ t, (base a).natDegree = r) :
    t.card ≤ w * g.1.card ^ 2 := by
  apply le_trans _ (Nat.mul_le_mul_left w (Nat.choose_le_pow g.1.card 2))
  rw [← card_powersetCard]
  refine card_le_mul_card_image_of_maps_to (f := fun a => g.1 \ a.1)
    (fun a ha => mem_powersetCard.mpr ⟨sdiff_subset, (ht a ha).2.1⟩) w ?_
  intro c _
  let d := (pack g.2).natDegree + (pack (g.1 \ c)).natDegree - r
  let s := g.2.filter fun q => q.natDegree = d
  suffices (t.filter (fun a => g.1 \ a.1 = c)).card ≤ (s.powersetCard 1).card by
    rw [card_powersetCard, Nat.choose_one_right] at this
    exact this.trans (hs d)
  apply card_le_card_of_injOn (fun a => g.2 \ a.2)
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have hm := ht a ha
    obtain ⟨q,hq⟩ := card_eq_one.mp hm.2.2
    rw [mem_coe, mem_powersetCard]
    refine ⟨?_,hm.2.2⟩
    change g.2 \ a.2 ⊆ g.2.filter (fun q => q.natDegree = d)
    rw [hq, singleton_subset_iff, mem_filter]
    have hmem : q ∈ g.2 \ a.2 := by rw [hq]; exact mem_singleton_self _
    have hprod := pack_sdiff hm.1.2
    rw [hq, pack, prod_singleton] at hprod
    have hdeg := congrArg natDegree hprod
    rw [natDegree_mul (hg.2 q (sdiff_subset hmem)).ne (hg.sub hm.1).2.monic.ne_zero] at hdeg
    have h := hr a ha
    rw [(hg.sub hm.1).degree] at h
    refine ⟨sdiff_subset hmem, ?_⟩
    dsimp [d]
    rw [← he, Finset.sdiff_sdiff_eq_self hm.1.1]
    omega
  · intro a ha b hb he
    obtain ⟨ha,hca⟩ := mem_filter.mp ha
    obtain ⟨hb,hcb⟩ := mem_filter.mp hb
    exact Prod.ext (sdiff_inj (ht _ ha).1.1 (ht _ hb).1.1 (hca.trans hcb.symm))
      (sdiff_inj (ht _ ha).1.2 (ht _ hb).1.2 he)

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_yes {P : Prop} (h : P) : flag P = 1 := ite_eq_left h

theorem flag_no {P : Prop} (h : ¬P) : flag P = 0 := ite_eq_right h

theorem flag_pos (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P
  · rw [and_iff_right h, flag_yes h, one_mul]
  · rw [flag_no (fun h' : P ∧ Q => h h'.1), flag_no h, zero_mul]

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · rw [flag_yes hp, flag_yes (h hp)]
  · rw [flag_no hp]; exact flag_pos _

theorem flag_sum {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) :
    ∑ i ∈ s, flag (P i) * f i = ∑ i ∈ s.filter P, f i := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i
  · rw [flag_yes h, ite_eq_left h, one_mul]
  · rw [flag_no h, ite_eq_right h, zero_mul]

theorem flag_card {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ i ∈ s, flag (P i) = ((s.filter P).card : ℝ) := by
  simpa only [mul_one, sum_const, nsmul_eq_mul] using flag_sum s P (fun _ => 1)

def rho (p : Poly) : ℝ := ((3 : ℝ) ^ p.natDegree)⁻¹

def mass (s : Finset Poly) : ℝ := ∑ p ∈ s, rho p

theorem rho_pos (p : Poly) : 0 < rho p := by unfold rho; positivity

theorem rho_le (p : Poly) : rho p ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem mass_pos (s : Finset Poly) : 0 ≤ mass s :=
  sum_nonneg fun p _ => (rho_pos p).le

theorem rho_mul {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) :
    rho (p * q) = rho p * rho q := by
  simp only [rho, natDegree_mul hp hq, pow_add, mul_inv]

theorem Packet.rho_pack {s : Finset Poly} (hs : Packet s) :
    rho (pack s) = ∏ p ∈ s, rho p := by
  simp only [rho, hs.degree, prod_inv_distrib, prod_pow_eq_pow_sum]

def avg (n : ℕ) (f : Poly → ℝ) : ℝ := ((3 : ℝ)^n)⁻¹ * ∑ x ∈ MD n, f x

variable {n : ℕ} {f g : Poly → ℝ}

theorem avg_congr (h : ∀ x ∈ MD n, f x = g x) : avg n f = avg n g := by
  rw [avg, avg, sum_congr rfl h]

theorem avg_le (h : ∀ x ∈ MD n, f x ≤ g x) : avg n f ≤ avg n g := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem avg_abs (n : ℕ) (f : Poly → ℝ) : |avg n f| ≤ avg n (fun x => |f x|) := by
  unfold avg
  rw [abs_mul, abs_of_pos (by positivity : 0 < ((3 : ℝ) ^ n)⁻¹)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem avg_const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  rw [avg, sum_const, nsmul_eq_mul, card_MD, ZMod.card, Nat.cast_pow]
  norm_num

theorem avg_nonneg (h : ∀ x ∈ MD n, 0 ≤ f x) : 0 ≤ avg n f := by
  exact (avg_const n 0).symm.le.trans (avg_le h)

theorem avg_bound {c : ℝ} (h : ∀ x ∈ MD n, |f x| ≤ c) : |avg n f| ≤ c :=
  (avg_abs n f).trans ((avg_le (g := fun _ => c) h).trans (avg_const n c).le)

theorem avg_add (n : ℕ) (f g : Poly → ℝ) :
    avg n (fun x => f x + g x) = avg n f + avg n g := by
  rw [avg, sum_add_distrib, mul_add]; rfl

theorem avg_sub (n : ℕ) (f g : Poly → ℝ) :
    avg n (fun x => f x - g x) = avg n f - avg n g := by
  rw [avg, sum_sub_distrib, mul_sub]; rfl

theorem avg_smul (n : ℕ) (c : ℝ) (f : Poly → ℝ) :
    avg n (fun x => c * f x) = c * avg n f := by
  rw [avg, ← mul_sum, mul_left_comm]; rfl

theorem avg_mul (n : ℕ) (c : ℝ) (f : Poly → ℝ) :
    avg n (fun x => f x * c) = avg n f * c := by
  rw [avg, ← sum_mul, ← mul_assoc]; rfl

theorem avg_sum {ι : Type} (n : ℕ) (s : Finset ι) (F : ι → Poly → ℝ) :
    avg n (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, avg n (F i) := by
  unfold avg
  rw [sum_comm, mul_sum]

theorem avg_comm (n m : ℕ) (F : Poly → Poly → ℝ) :
    avg n (fun x => avg m (F x)) = avg m (fun y => avg n (fun x => F x y)) := by
  unfold avg
  rw [← mul_sum, ← mul_sum, sum_comm, mul_left_comm]

theorem avg_cs (n : ℕ) (f g : Poly → ℝ) :
    (avg n (fun x => f x * g x)) ^ 2 ≤
      avg n (fun x => f x ^ 2) * avg n (fun x => g x ^ 2) := by
  unfold avg
  rw [mul_pow, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem avg_shift {d : Poly} (hd : d.degree < (n : WithBot ℕ)) (f : Poly → ℝ) :
    avg n (fun x => f (x + d)) = avg n f := by
  unfold avg
  congr 1
  refine sum_nbij' (· + d) (· + -d) (fun x hx => add_short hx hd)
    (fun x hx => add_short hx (by rwa [degree_neg])) ?_ ?_ (fun _ _ => rfl)
  · exact fun x _ => add_neg_cancel_right _ _
  · exact fun x _ => neg_add_cancel_right _ _

theorem avg_dilate {p : Poly} (hp : p.Monic) (hd : p.natDegree ≤ n) (f : Poly → ℝ) :
    avg n (fun x => flag (p ∣ x) * f x) =
      rho p * avg (n - p.natDegree) (fun x => f (p * x)) := by
  have he : ∑ x ∈ MD (n - p.natDegree), f (p * x) =
      ∑ x ∈ (MD n).filter (fun x => p ∣ x), f x := by
    refine sum_bij (fun x _ => p * x) ?_ (fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h)
      ?_ (fun _ _ => rfl)
    · intro x hx
      obtain ⟨hm,hr⟩ := mem_MD.mp hx
      exact mem_filter.mpr ⟨mem_MD.mpr ⟨hp.mul hm, by
        rw [natDegree_mul hp.ne_zero hm.ne_zero, hr, Nat.add_sub_of_le hd]⟩,
        dvd_mul_right p x⟩
    · intro x hx
      obtain ⟨hx, y, rfl⟩ := mem_filter.mp hx
      obtain ⟨hm,hr⟩ := mem_MD.mp hx
      have h := hp.of_mul_monic_left hm
      rw [natDegree_mul hp.ne_zero h.ne_zero] at hr
      exact ⟨y,mem_MD.mpr ⟨h,by omega⟩,rfl⟩
  rw [avg, flag_sum, ← he, rho, avg, ← mul_assoc, ← mul_inv, ← pow_add,
    Nat.add_sub_of_le hd]

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def LocalAt (p : Poly) (f : Poly → ℝ) : Prop :=
  ∀ x y, p ∣ x - y → f x = f y

theorem LocalAt.of_dvd {p q : Poly} {f : Poly → ℝ} (h : LocalAt p f) (hd : p ∣ q) :
    LocalAt q f := fun x y hxy => h x y (dvd_trans hd hxy)

theorem LocalAt.prod {s : Finset Poly} {f : Poly → Poly → ℝ}
    (h : ∀ p ∈ s, LocalAt p (f p)) :
    LocalAt (pack s) (fun x => ∏ p ∈ s, f p x) := by
  intro x y hd
  exact prod_congr rfl fun p hp => h p hp x y (dvd_trans (dvd_prod_of_mem id hp) hd)

theorem Packet.coprime {s t : Finset Poly} (hs : Packet s) (ht : Packet t)
    (hd : Disjoint s t) : IsCoprime (pack s) (pack t) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [pack, prod_empty]
    exact isCoprime_one_left
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self _ _)
    rw [disjoint_insert_left] at hd
    have he : pack (insert p s) = p * pack s := prod_insert hp
    rw [he]
    exact (h.2.coprime_iff_not_dvd.mpr
      (fun h' => hd.1 ((ht.dvd_iff h).mp h'))).mul_left
        (ih (hs.sub (subset_insert _ _)) hd.2)

theorem reduce_mod {p : Poly} {n : ℕ} (hp : p.Monic) (hd : p.natDegree ≤ n)
    (a : Poly) : ∃ b : Poly, b.degree < (n : WithBot ℕ) ∧ p ∣ a - b := by
  refine ⟨a %ₘ p, lt_of_lt_of_le (degree_modByMonic_lt a hp)
    (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hd)), a /ₘ p, ?_⟩
  exact sub_eq_iff_eq_add'.mpr (modByMonic_add_div a p).symm

theorem avg_periodic {f : Poly → ℝ} {p : Poly} {n : ℕ} (hp : p.Monic)
    (hd : p.natDegree ≤ n) (h : LocalAt p f) (w : Poly) :
    avg n (fun x => f (x + w)) = avg n f := by
  obtain ⟨b,hb,he⟩ := reduce_mod hp hd w
  rw [← avg_shift hb f]
  exact avg_congr fun x _ => h _ _ (by rwa [add_sub_add_left_eq_sub])

theorem avg_independent {f g : Poly → ℝ} {p q : Poly} {n : ℕ}
    (hp : p.Monic) (hq : q.Monic) (hc : IsCoprime p q)
    (hd : p.natDegree + q.natDegree ≤ n) (hf : LocalAt p f) (hg : LocalAt q g) :
    avg n (fun x => f x * g x) = avg n f * avg n g := by
  have he (w : Poly) :
      avg n (fun x => f x * g (x + w)) = avg n (fun x => f x * g x) := by
    obtain ⟨a,b,h⟩ := hc
    have hd' : (p * q).natDegree ≤ n := by rwa [natDegree_mul hp.ne_zero hq.ne_zero]
    obtain ⟨d,hd,hdiv⟩ := reduce_mod (hp.mul hq) hd' (w * (a * p))
    have hd₁ : p ∣ d := by
      have h' := dvd_trans (dvd_mul_right p q) hdiv
      simpa only [sub_sub_cancel] using
        dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left p a) w) h'
    have hd₂ : q ∣ w - d := by
      have hw : w - d = w * (b * q) + (w * (a * p) - d) := by
        linear_combination -w * h
      rw [hw]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left q b) w)
        (dvd_trans (dvd_mul_left q p) hdiv)
    rw [← avg_shift hd (fun x => f x * g x)]
    apply avg_congr
    intro x _
    rw [hf (x + d) x (by rwa [add_sub_cancel_left]),
      hg (x + w) (x + d) (by rwa [add_sub_add_left_eq_sub])]
  calc
    _ = avg n (fun w => avg n (fun x => f x * g (x + w))) := by
      simp only [he, avg_const]
    _ = avg n (fun x => avg n (fun w => f x * g (x + w))) :=
      avg_comm n n (fun w x => f x * g (x + w))
    _ = _ := by
      rw [← avg_mul]
      refine avg_congr fun x _ => ?_
      rw [avg_smul, show (fun w => g (x + w)) = fun w => g (w + x) from
        funext fun w => congrArg g (add_comm x w),
        avg_periodic hq (by omega) hg]

theorem dvd_congr_sub {p x y : Poly} (h : p ∣ x - y) : p ∣ x ↔ p ∣ y := by
  constructor
  · intro hx
    simpa only [sub_sub_cancel] using dvd_sub hx h
  · intro hy
    simpa only [sub_add_cancel] using dvd_add h hy

def hit (p z x : Poly) : ℝ := flag (p ∣ x + z)

def fluct (p z x : Poly) : ℝ := hit p z x - rho p

theorem local_hit (p z : Poly) : LocalAt p (hit p z) := by
  intro x y hd
  exact congrArg flag (propext (dvd_congr_sub (by rwa [add_sub_add_right_eq_sub])))

theorem local_fluct (p z : Poly) : LocalAt p (fluct p z) :=
  fun x y hd => congrArg (fun a => a - rho p) (local_hit p z x y hd)

theorem avg_hit {p : Poly} {n : ℕ} (hp : p.Monic) (hd : p.natDegree ≤ n) (z : Poly) :
    avg n (hit p z) = rho p := by
  have h := avg_periodic hp hd (local_hit p 0) z
  simp only [hit, add_zero] at h
  unfold hit
  rw [h]
  unfold hit
  simpa only [mul_one,avg_const, add_zero] using avg_dilate hp hd (fun _ => 1)

theorem avg_fluct {p : Poly} {n : ℕ} (hp : p.Monic) (hd : p.natDegree ≤ n) (z : Poly) :
    avg n (fluct p z) = 0 := by
  unfold fluct
  rw [avg_sub, avg_const, avg_hit hp hd, sub_self]

theorem fluct_le (p z x : Poly) : |fluct p z x| ≤ 1 := by
  unfold fluct hit
  have := rho_pos p
  have := rho_le p
  have := flag_pos (p ∣ x + z)
  have := flag_le (p ∣ x + z)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem avg_prod {s : Finset Poly} {f : Poly → Poly → ℝ} {n : ℕ} (hs : Packet s)
    (hd : (pack s).natDegree ≤ n) (h : ∀ p ∈ s, LocalAt p (f p)) :
    avg n (fun x => ∏ p ∈ s, f p x) = ∏ p ∈ s, avg n (f p) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, avg_const]
  | @insert p s hp ih =>
    have ha := hs p (mem_insert_self _ _)
    have ht := hs.sub (subset_insert p s)
    have he : pack (insert p s) = p * pack s := prod_insert hp
    rw [he, natDegree_mul ha.ne ht.monic.ne_zero] at hd
    have hl : ∀ q ∈ s, LocalAt q (f q) := fun q hq => h q (mem_insert_of_mem hq)
    simp only [prod_insert hp]
    rw [avg_independent ha.1 ht.monic
      (ha.2.coprime_iff_not_dvd.mpr (fun he => hp ((ht.dvd_iff ha).mp he))) hd
      (h p (mem_insert_self _ _)) (LocalAt.prod hl), ih ht (by omega) hl]

end

end F3Chowla

end
