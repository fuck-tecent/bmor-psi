import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.GraphBound

/-
Compare the two parts of the centered form by multiplicativity. Averaging the auxiliary
divisors creates a common factor. Its lower bound and the variance estimate give the
transfer inequality for correlations.
-/

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

abbrev Duo := Σ _ : Pair, Pair

def menu (s : Pair) := s.1.powersetCard 2 ×ˢ s.2.powersetCard 1

def removePair (s a : Pair) : Pair := (s.1 \ a.1,s.2 \ a.2)

def book (s : Pair) : Finset Duo := (menu s).sigma fun a => menu (removePair s a)

def blocks (w : Duo) := combined w.1 ∪ combined w.2

def support (s : Pair) (x : Poly) : Pair := (divides s.1 x,divides s.2 x)

def actual (s : Pair) (H x : Poly) : Duo := ⟨support s x, support s (x+H)⟩

def covers (w : Duo) (H x : Poly) : Prop :=
  (∀ q ∈ combined w.1, q ∣ x) ∧ ∀ q ∈ combined w.2, q ∣ x+H

variable {a b s : Pair} {w : Duo} {H x : Poly}

theorem Subpair.trans (ha : Subpair a b) (hb : Subpair b s) : Subpair a s :=
  ⟨ha.1.trans hb.1,ha.2.trans hb.2⟩

theorem Subpair.join (ha : Subpair a s) : combined a ⊆ combined s :=
  union_subset_union ha.1 ha.2

theorem Subpair.apart (ha : Subpair a s) (hs : Disjoint s.1 s.2) : Disjoint a.1 a.2 :=
  hs.mono ha.1 ha.2

theorem Subpair.unique (ha : Subpair a s) (hb : Subpair b s) (hs : Disjoint s.1 s.2)
    (he : combined a = combined b) : a = b := by
  have heq {v : Pair} (hv : Subpair v s) :
      v = (s.1 ∩ combined v, s.2 ∩ combined v) := by
    refine Prod.ext (Finset.ext fun q => ?_) (Finset.ext fun q => ?_)
    · exact ⟨fun hq => mem_inter.mpr ⟨hv.1 hq, mem_union_left _ hq⟩,
        fun hq => (mem_union.mp (mem_inter.mp hq).2).resolve_right
          (fun ht => disjoint_left.mp hs (mem_inter.mp hq).1 (hv.2 ht))⟩
    · exact ⟨fun hq => mem_inter.mpr ⟨hv.2 hq, mem_union_right _ hq⟩,
        fun hq => (mem_union.mp (mem_inter.mp hq).2).resolve_left
          (fun ht => disjoint_right.mp hs (mem_inter.mp hq).1 (hv.1 ht))⟩
  exact (heq ha).trans (by rw [he]; exact (heq hb).symm)

theorem menu_sub (ha : a ∈ menu s) : Subpair a s :=
  ⟨(mem_powersetCard.mp (mem_product.mp ha).1).1,(mem_powersetCard.mp (mem_product.mp ha).2).1⟩

theorem menu_size (ha : a ∈ menu s) : (combined a).card ≤ 3 := by
  apply (card_union_le _ _).trans
  rw [(mem_powersetCard.mp (mem_product.mp ha).1).2,
    (mem_powersetCard.mp (mem_product.mp ha).2).2]

theorem book_left (hw : w ∈ book s) : Subpair w.1 s := menu_sub (mem_sigma.mp hw).1

theorem book_right (hw : w ∈ book s) : Subpair w.2 s :=
  (menu_sub (mem_sigma.mp hw).2).trans ⟨sdiff_subset,sdiff_subset⟩

theorem book_disjoint (hs : Disjoint s.1 s.2) (hw : w ∈ book s) :
    Disjoint (combined w.1) (combined w.2) := by
  have hr := menu_sub (mem_sigma.mp hw).2
  apply disjoint_left.mpr
  intro q hq hp
  rcases mem_union.mp hq with hq|hq <;> rcases mem_union.mp hp with hp|hp
  · exact (mem_sdiff.mp (hr.1 hp)).2 hq
  · exact disjoint_left.mp hs ((book_left hw).1 hq) ((book_right hw).2 hp)
  · exact disjoint_left.mp hs ((book_right hw).1 hp) ((book_left hw).2 hq)
  · exact (mem_sdiff.mp (hr.2 hp)).2 hq

theorem blocks_sub (hw : w ∈ book s) : blocks w ⊆ combined s :=
  union_subset (book_left hw).join (book_right hw).join

theorem blocks_card (hw : w ∈ book s) : (blocks w).card ≤ 6 :=
  (card_union_le _ _).trans (Nat.add_le_add (menu_size (mem_sigma.mp hw).1)
    (menu_size (mem_sigma.mp hw).2))

theorem support_sub (s : Pair) (x : Poly) : Subpair (support s x) s :=
  ⟨filter_subset _ _,filter_subset _ _⟩

theorem mem_support {q : Poly} : q ∈ combined (support s x) ↔ q ∈ combined s ∧ q ∣ x := by
  simp only [combined,support,divides,mem_union,mem_filter]
  tauto

theorem exclusive (h : Avoids s H) {q : Poly} (hq : q ∈ combined s) (hx : q ∣ x)
    (hy : q ∣ x + H) : False :=
  h q hq ((dvd_add_right hx).mp hy)

theorem actual_mem (h : Avoids s H) :
    actual s H x ∈ book s ↔ extra s x ∧ extra s (x+H) := by
  have he : Subpair (support s (x+H)) (removePair s (support s x)) := by
    constructor
    · intro q hq
      obtain ⟨hs,hd⟩ := mem_filter.mp hq
      exact mem_sdiff.mpr ⟨hs,fun ht => exclusive h (mem_union_left _ hs) (mem_filter.mp ht).2 hd⟩
    · intro q hq
      obtain ⟨hs,hd⟩ := mem_filter.mp hq
      exact mem_sdiff.mpr ⟨hs,fun ht => exclusive h (mem_union_right _ hs) (mem_filter.mp ht).2 hd⟩
  rw [book,mem_sigma]
  simp only [menu, actual, mem_product,mem_powersetCard,(support_sub s x).1,(support_sub s x).2,
    he.1,he.2,true_and]
  rfl

theorem cut_eq (h : Avoids s H) (x : Poly) :
    cut s H x = ∑ w ∈ book s, flag (actual s H x = w) := by
  rw [cut, ← actual_mem h]
  by_cases h₁ : actual s H x ∈ book s
  · rw [sum_eq_single_of_mem _ h₁ (fun _ _ he => flag_no (Ne.symm he)),flag_yes h₁,flag_yes rfl]
  rw [flag_no h₁]
  symm
  exact sum_eq_zero fun w hw => flag_no fun he => h₁ (he.symm ▸ hw)

theorem actual_covers (s : Pair) (H x : Poly) : covers (actual s H x) H x :=
  ⟨fun _ h => (mem_support.mp h).2,fun _ h => (mem_support.mp h).2⟩

theorem of_no_more (hs : Disjoint s.1 s.2) (h : Avoids s H) (hw : w ∈ book s) (hc : covers w H x)
    (hm : ∀ q ∈ combined s \ blocks w, ¬ q ∣ x ∧ ¬ q ∣ x + H) : actual s H x = w := by
  have hl : support s x = w.1 := by
    apply (support_sub s x).unique (book_left hw) hs
    ext q
    rw [mem_support]
    refine ⟨fun ⟨hq,hd⟩ => ?_,fun hq => ⟨(book_left hw).join hq,hc.1 _ hq⟩⟩
    have he : q ∈ blocks w := Classical.byContradiction fun he => (hm q (mem_sdiff.mpr ⟨hq,he⟩)).1 hd
    exact (mem_union.mp he).resolve_right fun hy => exclusive h hq hd (hc.2 q hy)
  have hr : support s (x+H) = w.2 := by
    apply (support_sub s _).unique (book_right hw) hs
    ext q
    rw [mem_support]
    refine ⟨fun ⟨hq,hd⟩ => ?_,fun hq => ⟨(book_right hw).join hq,hc.2 _ hq⟩⟩
    have he : q ∈ blocks w := Classical.byContradiction fun he => (hm q (mem_sdiff.mpr ⟨hq,he⟩)).2 hd
    exact (mem_union.mp he).resolve_left fun hy => exclusive h hq (hc.1 q hy) hd
  rw [actual,hl,hr]

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

structure Frame (s : Pair) (B : ℕ) : Prop where
  proper : ProperPair s
  apart : Disjoint s.1 s.2
  deg : ∀ q ∈ combined s, q.natDegree ≤ B

def token (w : Duo) (H x : Poly) : ℝ := flag (covers w H x)

def price (w : Duo) := rho (base w.1) * rho (base w.2)

def alpha (s : Pair) := ∑ w ∈ book s, price w

theorem price_pos (w : Duo) : 0 < price w := mul_pos (rho_pos _) (rho_pos _)

theorem alpha_pos (s : Pair) : 0 ≤ alpha s := sum_nonneg fun _ _ => (price_pos _).le

theorem token_pos (w : Duo) (H x : Poly) : 0 ≤ token w H x := flag_pos _

theorem cut_pos (s : Pair) (H x : Poly) : 0 ≤ cut s H x := flag_pos _

theorem cut_le_one (s : Pair) (H x : Poly) : cut s H x ≤ 1 := flag_le _

variable {s t : Pair} {w v : Duo} {H : Poly} {B n : ℕ}

theorem cut_upper (h : Avoids s H) (x : Poly) :
    cut s H x ≤ ∑ w ∈ book s, token w H x := by
  rw [cut_eq h]
  exact sum_le_sum fun w _ => flag_mono (fun he => he ▸ actual_covers s H x)

theorem Frame.lr (f : Frame s B) (hw : w ∈ book s) :
    (base w.1).Monic ∧ (base w.2).Monic :=
  ⟨(f.proper.sub (book_left hw)).monic,(f.proper.sub (book_right hw)).monic⟩

theorem Frame.pack_eq (f : Frame s B) (hw : w ∈ book s) :
    pack (blocks w) = base w.1 * base w.2 := by
  rw [blocks,pack,prod_union (book_disjoint f.apart hw)]
  exact congrArg₂ (·*·) (pack_combined ((book_left hw).apart f.apart))
    (pack_combined ((book_right hw).apart f.apart))

theorem Frame.block_packet (f : Frame s B) (hw : w ∈ book s) : Packet (blocks w) :=
  f.proper.packet.sub (blocks_sub hw)

theorem Frame.block_degree (f : Frame s B) (hw : w ∈ book s) :
    (pack (blocks w)).natDegree ≤ 6*B :=
  ((f.block_packet hw).bound (fun q hq => f.deg q (blocks_sub hw hq))).trans
    (Nat.mul_le_mul_right _ (blocks_card hw))

theorem Frame.token_eq (f : Frame s B) (hw : w ∈ book s) (H x : Poly) :
    token w H x = hit (base w.1) 0 x * hit (base w.2) H x := by
  rw [token,covers,flag_and,hit,hit,add_zero,
    ← pack_combined ((book_left hw).apart f.apart),← pack_combined ((book_right hw).apart f.apart),
    (f.proper.sub (book_left hw)).packet.pack_dvd_iff,(f.proper.sub (book_right hw)).packet.pack_dvd_iff]

theorem Frame.local_token (f : Frame s B) (hw : w ∈ book s) (H : Poly) :
    LocalAt (pack (blocks w)) (token w H) := by
  intro x y h
  rw [f.pack_eq hw] at h
  rw [f.token_eq hw,f.token_eq hw,local_hit _ _ x y (dvd_of_mul_right_dvd h),
    local_hit _ _ x y (dvd_of_mul_left_dvd h)]

theorem Frame.avg_token (f : Frame s B) (hn : 6*B ≤ n) (hw : w ∈ book s) (H : Poly) :
    avg n (token w H) = price w := by
  have hm := f.lr hw
  have hd := (f.block_degree hw).trans hn
  rw [f.pack_eq hw,natDegree_mul hm.1.ne_zero hm.2.ne_zero] at hd
  have hc : IsCoprime (base w.1) (base w.2) := by
    rw [← pack_combined ((book_left hw).apart f.apart),← pack_combined ((book_right hw).apart f.apart)]
    exact (f.proper.sub (book_left hw)).packet.coprime (f.proper.sub (book_right hw)).packet
      (book_disjoint f.apart hw)
  rw [show token w H = _ from funext (f.token_eq hw H)]
  rw [avg_independent hm.1 hm.2 hc hd (local_hit _ _) (local_hit _ _), avg_hit hm.1 (by omega),
    avg_hit hm.2 (by omega),price]

theorem Frame.avg_both (f : Frame s B) (g : Frame t B)
    (h : Disjoint (combined s) (combined t)) (hn : 12*B ≤ n) (hw : w ∈ book s)
    (hv : v ∈ book t) (H : Poly) :
    avg n (fun x => token w H x * token v H x) = price w * price v := by
  have hc := (f.block_packet hw).coprime (g.block_packet hv) (h.mono (blocks_sub hw) (blocks_sub hv))
  have hd := Nat.add_le_add (f.block_degree hw) (g.block_degree hv)
  rw [avg_independent (f.block_packet hw).monic (g.block_packet hv).monic hc (by omega)
    (f.local_token hw H) (g.local_token hv H), f.avg_token (by omega) hw,g.avg_token (by omega) hv]

theorem Frame.cov (f : Frame s B) (g : Frame t B)
    (h : Disjoint (combined s) (combined t)) (hn : 12*B ≤ n)
    (hs : Avoids s H) (ht : Avoids t H) :
    avg n (fun x => cut s H x * cut t H x) ≤ alpha s * alpha t := by
  refine le_trans (avg_le (fun x _ => mul_le_mul (cut_upper hs x) (cut_upper ht x) (cut_pos _ _ _)
    (sum_nonneg fun _ _ => token_pos _ _ _))) ?_
  simp only [alpha,sum_mul]
  simp only [mul_sum]
  rw [avg_sum n (book s) (fun w x => ∑ v ∈ book t, token w H x * token v H x)]
  refine sum_le_sum fun w hw => ?_
  rw [avg_sum n (book t) (fun v x => token w H x * token v H x)]
  exact sum_le_sum fun v hv => (f.avg_both g h hn hw hv H).le

theorem Frame.avg_more (f : Frame s B) (hn : 7*B ≤ n) (hw : w ∈ book s)
    {q : Poly} (hq : q ∈ combined s \ blocks w) (H z : Poly) :
    avg n (fun x => token w H x * hit q z x) = price w * rho q := by
  obtain ⟨hq,hnot⟩ := mem_sdiff.mp hq
  have h₁ := f.proper.packet q hq
  have hc := h₁.2.coprime_iff_not_dvd.mpr (fun hd => hnot (((f.block_packet hw).dvd_iff h₁).mp hd))
  have hd := Nat.add_le_add (f.block_degree hw) (f.deg q hq)
  rw [avg_independent (f.block_packet hw).monic h₁.1 hc.symm (by omega)
    (f.local_token hw H) (local_hit q z),f.avg_token (by omega) hw,avg_hit h₁.1 (by omega)]

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

variable {s t : Pair} {w : Duo} {H : Poly} {B n : ℕ} {d : ℝ}

theorem more_bound (hs : Disjoint s.1 s.2) (h : Avoids s H) (hw : w ∈ book s) (x : Poly) :
    token w H x ≤ flag (actual s H x = w) +
      ∑ q ∈ combined s \ blocks w, token w H x * (hit q 0 x + hit q H x) := by
  have hn : ∀ q : Poly, 0 ≤ token w H x * (hit q 0 x + hit q H x) :=
    fun _ => mul_nonneg (token_pos _ _ _) (add_nonneg (flag_pos _) (flag_pos _))
  by_cases hc : covers w H x
  · by_cases hm : ∀ q ∈ combined s \ blocks w, ¬ q ∣ x ∧ ¬ q ∣ x + H
    · rw [flag_yes (of_no_more hs h hw hc hm)]
      exact (flag_le _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _))
    push Not at hm
    obtain ⟨q,hq,hq'⟩ := hm
    have hh : 1 ≤ hit q 0 x + hit q H x := by
      rw [hit,hit,add_zero]
      by_cases ha : q ∣ x
      · rw [flag_yes ha]
        exact le_add_of_nonneg_right (flag_pos _)
      rw [flag_yes (hq' ha)]
      exact le_add_of_nonneg_left (flag_pos _)
    exact (le_mul_of_one_le_right (token_pos _ _ _) hh).trans
      ((single_le_sum (fun i _ => hn i) hq).trans (le_add_of_nonneg_left (flag_pos _)))
  nth_rw 1 [token,flag_no hc]
  exact add_nonneg (flag_pos _) (sum_nonneg fun _ _ => hn _)

theorem Frame.more_cost (f : Frame s B) (hn : 7*B ≤ n) (hw : w ∈ book s)
    (hd : mass (combined s) ≤ d) (H : Poly) :
    avg n (fun x => ∑ q ∈ combined s \ blocks w, token w H x * (hit q 0 x + hit q H x)) ≤
      2*d * price w := by
  rw [avg_sum n (combined s \ blocks w) (fun q x => token w H x * (hit q 0 x + hit q H x))]
  calc
    _ = ∑ q ∈ combined s \ blocks w, 2 * rho q * price w := by
      refine sum_congr rfl fun q hq => ?_
      simp only [mul_add,avg_add,f.avg_more hn hw hq]
      ring
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((mass_mono sdiff_subset).trans hd) (by norm_num)) (price_pos _).le

theorem Frame.avg_cut (f : Frame s B) (hn : 7*B ≤ n) (h : Avoids s H)
    (hd : mass (combined s) ≤ d) :
    (1-2*d) * alpha s ≤ avg n (cut s H) := by
  rw [show cut s H = _ from funext (cut_eq h),
    avg_sum n (book s) (fun w x => flag (actual s H x = w)),alpha,mul_sum]
  refine sum_le_sum fun w hw => ?_
  have ht := avg_le (n := n) (fun x _ => more_bound f.apart h hw x)
  rw [avg_add,f.avg_token (by omega) hw] at ht
  linarith only [ht,f.more_cost hn hw hd H]

variable {u : ℝ}

theorem mass_menu (hp : ProperPair s) (hu : 0 < u) (hs : Rich s.1 2 u) (hl : Rich s.2 2 u) :
    u^3/2 ≤ ∑ a ∈ menu s, rho (base a) := by
  have h₁ := hs.step (k:=0) (by decide)
  have h₂ := hs.step (k:=1) (by decide)
  have h₃ := hl.step (k:=0) (by decide)
  norm_num only [coeff_zero,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,one_add_one_eq_two] at h₁ h₂ h₃
  calc
    _ = u^2 / 2 * u := by ring
    _ ≤ coeffMass s.1 2 * coeffMass s.2 1 := by
      have he := mul_le_mul_of_nonneg_right h₁ hu.le
      exact mul_le_mul (by nlinarith) h₃ hu.le (coeff_nonneg _ _)
    _ = _ := by
      rw [coeffMass,coeffMass,menu,sum_product,sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b hb => (weightSet_base
        (hp.sub (a := (a,b)) ⟨(mem_powersetCard.mp ha).1,(mem_powersetCard.mp hb).1⟩)).symm

theorem alpha_lower (hp : ProperPair s) (hu : 0 < u) (hs : Rich s.1 6 u) (hl : Rich s.2 6 u) :
    u^6/4 ≤ alpha s := by
  have ht := mass_menu hp hu (fun a ha hc => hs a ha (by omega)) (fun a ha hc => hl a ha (by omega))
  calc
    _ = u^3/2 * (u^3/2) := by ring
    _ ≤ (∑ a ∈ menu s, rho (base a)) * (u^3/2) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ _ := by
      rw [sum_mul,alpha,book,sum_sigma]
      refine sum_le_sum fun a ha => ?_
      have h₁ := (mem_powersetCard.mp (mem_product.mp ha).1).2
      have h₂ := (mem_powersetCard.mp (mem_product.mp ha).2).2
      have h₃ := mass_menu (hp.sub (a := removePair s a) ⟨sdiff_subset,sdiff_subset⟩)
        hu (hs.drop (by omega)) (hl.drop (by omega))
      simpa only [mul_sum,price] using mul_le_mul_of_nonneg_left h₃ (rho_pos (base a)).le

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

namespace Layout

def scale (A : Layout) := ∑ a ∈ A.bases, rho (base a) * alpha (A.rest a)

def raw (A : Layout) (H x : Poly) := ∑ a ∈ A.bases, rho (base a) * cut (A.rest a) H x

def test (A : Layout) (H x : Poly) := A.scale⁻¹ * A.raw H x

def openAt (A : Layout) (H : Poly) : Prop := ∀ q ∈ A.aux, ¬ q ∣ H

variable {A T : Layout} {u d C : ℝ} {H p : Poly} {n : ℕ}

theorem Valid.frame (h : A.Valid) (a : Pair) : Frame (A.rest a) A.B :=
  ⟨h.rest_proper a,h.disj.mono sdiff_subset sdiff_subset,
    fun q hq => h.aux_bound q (A.rest_sub a hq)⟩

theorem Balanced.rest_mass (a : A.Balanced u d C) (b : Pair) :
    mass (combined (A.rest b)) ≤ d := (mass_mono (A.rest_sub b)).trans a.aux_le

theorem Balanced.large (h : A.Valid) (a : A.Balanced u d C) :
    A.total * (u^6/4) ≤ A.scale := by
  rw [total,sum_mul,scale]
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (rho_pos _).le
  obtain ⟨_,hs,_,hl,_⟩ := mem_bases hb
  exact alpha_lower (h.rest_proper b) a.u_pos (a.richS.drop (by omega)) (a.richL.drop (by omega))

theorem Balanced.scale_pos (h : A.Valid) (a : A.Balanced u d C) : 0 < A.scale := by
  have hu := a.u_pos
  exact lt_of_lt_of_le (mul_pos (a.positive h) (by positivity)) (a.large h)

theorem Balanced.shift (h : A.Valid) (a : A.Balanced u d C) (hp : p ∈ A.P) :
    A.openAt (p*A.H) := by
  intro q hq
  have he := h.aux_packet q hq
  exact he.avoid (fun hd => disjoint_left.mp h.split hq (by rwa [he.eq_of_dvd (h.prime _ hp) hd]))
    (a.cop q hq)

theorem openAt.rest (he : A.openAt H) (b : Pair) : Avoids (A.rest b) H :=
  fun q hq => he q (A.rest_sub b hq)

theorem raw_nonneg (A : Layout) (H x : Poly) : 0 ≤ A.raw H x :=
  sum_nonneg fun _ _ => mul_nonneg (rho_pos _).le (cut_pos _ _ _)

theorem test_nonneg (A : Layout) (H x : Poly) : 0 ≤ A.test H x :=
  mul_nonneg (inv_nonneg.mpr (sum_nonneg fun _ _ => mul_nonneg (rho_pos _).le (alpha_pos _)))
    (A.raw_nonneg H x)

theorem raw_le (A : Layout) (H x : Poly) : A.raw H x ≤ A.total :=
  sum_le_sum fun _ _ => mul_le_of_le_one_right (rho_pos _).le (cut_le_one _ _ _)

theorem Balanced.ratio (h : A.Valid) (a : A.Balanced u d C) : A.scale⁻¹ * A.total ≤ 4 / u^6 := by
  have hu := a.u_pos
  rw [inv_mul_le_iff₀ (a.scale_pos h),← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [a.large h]

theorem Balanced.uniform (h : A.Valid) (a : A.Balanced u d C) (H x : Poly) :
    A.test H x ≤ 4/u^6 := (mul_le_mul_of_nonneg_left (A.raw_le H x)
      (inv_nonneg.mpr (a.scale_pos h).le)).trans (a.ratio h)

theorem Balanced.test_mean (h : A.Valid) (a : A.Balanced u d C) (hn : 7*A.B ≤ n) (he : A.openAt H) :
    1 - 2*d ≤ avg n (A.test H) := by
  change _ ≤ avg n (fun x => A.scale⁻¹ * A.raw H x)
  rw [avg_smul, le_inv_mul_iff₀ (a.scale_pos h)]
  unfold raw
  rw [avg_sum n A.bases (fun b x => rho (base b) * cut (A.rest b) H x),scale,sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [avg_smul,mul_assoc,mul_comm (alpha _)]
  exact mul_le_mul_of_nonneg_left ((h.frame b).avg_cut hn (he.rest b) (a.rest_mass b)) (rho_pos _).le

theorem Valid.raw_cov (h : A.Valid) (g : T.Valid) (hs : Disjoint A.aux T.aux)
    (hb : T.B = A.B) (hn : 12*A.B ≤ n) (he : A.openAt H) (ht : T.openAt H) :
    avg n (fun x => A.raw H x * T.raw H x) ≤ A.scale * T.scale := by
  simp only [raw,scale,sum_mul]
  simp only [mul_sum]
  rw [avg_sum n A.bases (fun b x => ∑ c ∈ T.bases,
    rho (base b) * cut (A.rest b) H x * (rho (base c) * cut (T.rest c) H x))]
  refine sum_le_sum fun b hb' => ?_
  rw [avg_sum n T.bases (fun c x =>
    rho (base b) * cut (A.rest b) H x * (rho (base c) * cut (T.rest c) H x))]
  refine sum_le_sum fun c hc => ?_
  have hh := g.frame c
  rw [hb] at hh
  have ht' := (h.frame b).cov hh (hs.mono (A.rest_sub b) (T.rest_sub c)) hn (he.rest b) (ht.rest c)
  simp only [mul_mul_mul_comm (rho (base b)) _ (rho (base c))]
  rw [avg_smul]
  exact mul_le_mul_of_nonneg_left ht' (mul_pos (rho_pos _) (rho_pos _)).le

theorem Balanced.test_cov (h : A.Valid) (g : T.Valid) (a : A.Balanced u d C)
    (b : T.Balanced u d C) (hs : Disjoint A.aux T.aux)
    (hb : T.B = A.B) (hn : 12*A.B ≤ n) (he : A.openAt H) (ht : T.openAt H) :
    avg n (fun x => A.test H x * T.test H x) ≤ 1 := by
  simp only [test,mul_mul_mul_comm A.scale⁻¹ _ T.scale⁻¹]
  rw [avg_smul,← mul_inv, inv_mul_le_iff₀ (mul_pos (a.scale_pos h) (b.scale_pos g)),mul_one]
  exact h.raw_cov g hs hb hn he ht

end Layout

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem avg_center (n : ℕ) (f : Poly → ℝ) (c : ℝ) :
    avg n (fun x => (f x - c)^2) = avg n (fun x => (f x)^2) - 2*c * avg n f + c^2 := by
  simp_rw [show ∀ t : ℝ, (t-c)^2 = t^2 - 2*c*t + c^2 by intro t; ring]
  rw [avg_add,avg_sub,avg_smul,avg_const]

theorem avg_sq_bound (n : ℕ) (f : Poly → ℝ) :
    (avg n f)^2 ≤ avg n (fun x => (f x)^2) := by
  have h := avg_nonneg (n:=n) (f:=fun x => (f x - avg n f)^2) (fun x _ => sq_nonneg _)
  rw [avg_center] at h
  linarith

variable {K n : ℕ} {d b e : ℝ}

def batch (f : Fin K → Poly → ℝ) (x : Poly) := ∑ i, f i x

theorem batch_mean {f : Fin K → Poly → ℝ} (h : ∀ i, 1-2*d ≤ avg n (f i)) :
    K * (1-2*d) ≤ avg n (batch f) := by
  unfold batch
  rw [avg_sum n univ f]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun i _ => h i))

theorem batch_square {f : Fin K → Poly → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    (hb : ∀ i x, f i x ≤ b) (hc : ∀ i j, i ≠ j → avg n (fun x => f i x * f j x) ≤ 1) :
    avg n (fun x => (batch f x)^2) ≤ (K:ℝ) * (K + b^2) := by
  simp only [sq,batch,sum_mul]
  simp only [mul_sum]
  rw [avg_sum n univ (fun i x => ∑ j, f i x * f j x)]
  calc
    _ ≤ ∑ _i : Fin K, ((K:ℝ) + b*b) := by
      refine sum_le_sum fun i _ => ?_
      rw [avg_sum n univ (fun j x => f i x * f j x)]
      calc
        _ ≤ ∑ j : Fin K, ((1:ℝ) + if i = j then b*b else 0) := by
          refine sum_le_sum fun j _ => ?_
          by_cases he : i = j
          · subst j
            rw [ite_eq_left rfl]
            refine (avg_le (g:= fun _ => b*b) ?_).trans ?_
            · exact fun x _ => mul_self_le_mul_self (hf i x) (hb i x)
            rw [avg_const]
            exact le_add_of_nonneg_left zero_le_one
          rw [ite_eq_right he,add_zero]
          exact hc i j he
        _ = _ := by simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
            nsmul_eq_mul,mul_one,sum_ite_eq,mem_univ,ite_true]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem batch_error {f : Fin K → Poly → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    (hb : ∀ i x, f i x ≤ b) (hc : ∀ i j, i ≠ j → avg n (fun x => f i x * f j x) ≤ 1)
    (h : ∀ i, 1-2*d ≤ avg n (f i))
    (hk : b^2 + 4*d*K ≤ e^2*K) (he : 0 ≤ e) (H : Poly) :
    |(∑ i, avg n (fun x => lam x * lam (x+H) * f i x)) - K * pairAvg n H| ≤ K * e := by
  let g := fun x => lam x * lam (x+H) * (batch f x - K)
  have ha : avg n g = (∑ i, avg n (fun x => lam x * lam (x+H) * f i x)) - K * pairAvg n H := by
    simp only [g,batch,mul_sub,mul_sum]
    rw [avg_sub,avg_sum n univ (fun i x => lam x * lam (x+H) * f i x),avg_mul,mul_comm _ (K:ℝ)]
    rfl
  have hs : (avg n g)^2 ≤ ((K:ℝ)*e)^2 := by
    refine (avg_sq_bound n g).trans ?_
    simp only [g,mul_pow,lam_sq,one_mul]
    rw [avg_center]
    linarith only [batch_square hf hb hc,mul_le_mul_of_nonneg_left (batch_mean h)
      (Nat.cast_nonneg (α:=ℝ) K),mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) K)]
  rw [← ha]
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hs) (by positivity)

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

namespace Layout

def measure (A : Layout) (n : ℕ) (H : Poly) : ℝ :=
  avg n (fun x => lam x * lam (x+H) * A.test H x)

variable {A : Layout} {u d C R e : ℝ} {P : Finset Poly} {H : Poly} {n m : ℕ}

theorem measure_eq (A : Layout) (n : ℕ) (H : Poly) :
    A.measure n H = A.scale⁻¹ * ∑ a ∈ A.bases, rho (base a) * weighted (A.rest a) n H := by
  simp only [measure,test,raw,mul_left_comm (lam _ * lam _) A.scale⁻¹,avg_smul]
  congr 1
  simp only [mul_sum,mul_left_comm (lam _ * lam _) (rho _)]
  rw [avg_sum n A.bases (fun a x => rho (base a) * (lam x * lam (x+H) * cut (A.rest a) H x))]
  simp only [avg_smul,weighted]

theorem measure_delta (A : Layout) (n : ℕ) :
    mass A.P * A.measure n A.H -
      (∑ p ∈ A.P, rho p * A.measure (n+p.natDegree) (p*A.H)) =
        A.scale⁻¹ * ∑ p ∈ A.P, ∑ b ∈ A.bases, A.delta n p b := by
  rw [mass,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [measure_eq,measure_eq]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [delta]
  ring

theorem measure_bound (h : A.Valid) (a : A.Balanced u d C) (v : A.Sized n m R)
    (hm : 5*A.span ≤ m) {k : ℕ} (hk : m = 2^(k+1)) (hc : 0 ≤ C)
    (he : 1056 * C * R * (4/u^6) ≤ mass A.P * e) :
    |mass A.P * A.measure n A.H -
      ∑ p ∈ A.P, rho p * A.measure (n+p.natDegree) (p*A.H)| ≤ mass A.P * e := by
  rw [measure_delta, abs_mul,abs_of_pos (inv_pos.mpr (a.scale_pos h))]
  refine (mul_le_mul_of_nonneg_left (graph_estimate h a v hm hk)
    (inv_pos.mpr (a.scale_pos h)).le).trans (le_trans ?_ he)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a.ratio h) (by have := v.large; positivity)

end Layout

structure Family {K : ℕ} (A : Fin K → Layout) (n B : ℕ) (P : Finset Poly) (H : Poly)
    (u d C R e : ℝ) : Prop where
  valid : ∀ i, (A i).Valid
  balanced : ∀ i, (A i).Balanced u d C
  sizes : ∀ i, ∃ m k, (A i).Sized n m R ∧ 5*(A i).span ≤ m ∧ m = 2^(k+1)
  prime : ∀ i, (A i).P = P
  shift : ∀ i, (A i).H = H
  bound : ∀ i, (A i).B = B
  disjoint : ∀ i j, i ≠ j → Disjoint (A i).aux (A j).aux
  large : 12*B ≤ n
  variance : (4/u^6)^2 + 4*d*K ≤ e^2*K
  error : 1056 * C * R * (4/u^6) ≤ mass P * e
  many : 0 < K
  nonneg : 0 ≤ C
  tol : 0 ≤ e

namespace Family

variable {K n B : ℕ} {A : Fin K → Layout} {P : Finset Poly} {H : Poly} {u d C R e : ℝ}

theorem close (a : Family A n B P H u d C R e) {l : ℕ} (hl : n ≤ l)
    {G : Poly} (hg : ∀ i, (A i).openAt G) :
    |(∑ i, (A i).measure l G) - K * pairAvg l G| ≤ K * e := by
  have h := a.large
  refine batch_error (b:=4/u^6) (f:=fun i => (A i).test G) (fun i x => (A i).test_nonneg G x)
    (fun i => (a.balanced i).uniform (a.valid i) G) ?_ ?_ a.variance a.tol G
  · exact fun i j hij => (a.balanced i).test_cov (a.valid i) (a.valid j) (a.balanced j)
      (a.disjoint i j hij) ((a.bound j).trans (a.bound i).symm)
      (by rw [a.bound]; omega) (hg i) (hg j)
  · exact fun i => (a.balanced i).test_mean (a.valid i) (by rw [a.bound]; omega) (hg i)

theorem center (a : Family A n B P H u d C R e) :
    |mass P * (∑ i, (A i).measure n H) -
      ∑ p ∈ P, rho p * ∑ i, (A i).measure (n+p.natDegree) (p*H)| ≤ K * (mass P * e) := by
  simp only [mul_sum]
  rw [sum_comm (s:=P), ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin K, mass P * e := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨m,k,hv,hm,hk⟩ := a.sizes i
      have hi := Layout.measure_bound (a.valid i) (a.balanced i) hv hm hk a.nonneg
        (e:=e) (by rw [a.prime]; exact a.error)
      rwa [a.prime,a.shift] at hi
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem shifted (a : Family A n B P H u d C R e) :
    |(∑ p ∈ P, rho p * ∑ i, (A i).measure (n+p.natDegree) (p*H)) -
      K * (∑ p ∈ P, rho p * pairAvg (n+p.natDegree) (p*H))| ≤ mass P * (K * e) := by
  rw [mul_sum,← sum_sub_distrib,mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rw [mul_left_comm (K:ℝ),← mul_sub,abs_mul,abs_of_pos (rho_pos _)]
  refine mul_le_mul_of_nonneg_left (a.close (Nat.le_add_right _ _) ?_) (rho_pos _).le
  intro i
  rw [← a.shift i]
  exact (a.balanced i).shift (a.valid i) (by rwa [a.prime])

theorem transfer (a : Family A n B P H u d C R e) :
    |mass P * pairAvg n H -
      ∑ p ∈ P, rho p * pairAvg (n+p.natDegree) (p*H)| ≤ 3 * e * mass P := by
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr a.many
  have ho : ∀ i, (A i).openAt H := fun i => by rw [← a.shift i]; exact (a.balanced i).cop
  have hy := a.close (le_refl n) ho
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (mass_pos P)
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (mass_pos P)
  have hf := abs_le.mp a.center
  have hg := abs_le.mp a.shifted
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ hk <;> linarith

end Family

end

end F3Chowla

end
