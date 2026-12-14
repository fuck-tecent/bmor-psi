import Conjectures.Erdos.P708.Part004

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- DoublePrefix.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
noncomputable def twoLarge (p N : ℕ) :=
  (Icc 1 N).filter (fun b ↦
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ b) ∧
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ p < s ∧ r ≠ s ∧ r ∣ b ∧ s ∣ b)
noncomputable def survivors (p N : ℕ) (z : ℤ) :=
  (signedSites z N).filter (fun x ↦ ∀ q : ℕ, q.Prime → q ≤ p → ¬ (q : ℤ) ∣ x)
def RoughComparison : Prop :=
  ∀ p : ℕ, p.Prime → ∀ N : ℕ, p^2 < N →
    ∀ z : ℤ, (twoLarge p N).card ≤ (survivors p N z).card
variable {P : Problem} {a b p q W : ℕ}
theorem twoLarge_width (h : b ∈ twoLarge p W) : p^2 < W := by
  obtain ⟨hv,_,r,s,hr,hs,hl,hu,he,hd,hd'⟩ := mem_filter.mp h
  obtain ⟨hb,hw⟩ := mem_Icc.mp hv
  have hmul := (Nat.coprime_primes hr hs).mpr he
  have hlow : p * p < r * s := Nat.mul_lt_mul_of_lt_of_lt hl hu
  rw [sq]
  exact hlow.trans_le ((Nat.le_of_dvd hb (hmul.mul_dvd_of_dvd_of_dvd hd hd')).trans hw)
theorem exact_of_agrees (ha : a ∈ P.R) (hb : b ∈ P.R)
    (hp : p ∈ P.left a) (h : desc P.full a b) (hq : q.Prime) (hl : q ≤ p) :
    b.factorization q = a.factorization q := by
  have hiff : ∀ j : ℕ, j ≤ b.factorization q ↔ j ≤ a.factorization q := by
    intro j
    rw [← hq.pow_dvd_iff_le_factorization (P.pos b hb).ne',
      ← hq.pow_dvd_iff_le_factorization (P.pos a ha).ne']
    exact Int.natCast_dvd_natCast.symm.trans (h.2 q j ⟨hq,p,hp,hl⟩)
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
theorem prefix_dvd (ha : a ∈ P.R) (hb : b ∈ P.R)
    (hp : p ∈ P.left a) (h : desc P.full a b) :
    blocks a (· ≤ p) ∣ b := by
  apply blocks_dvd (P.pos _ ha) (P.pos _ hb)
  intro q hq hl
  apply (hq.pow_dvd_iff_le_factorization (P.pos b hb).ne').mpr
  exact (exact_of_agrees ha hb hp h hq hl).symm.le
theorem source_quotient (hW : ∀ b ∈ P.R, b ≤ W)
    (ha : a ∈ P.R) (hb : b ∈ P.R) (hp : p ∈ P.left a) (h : desc P.full a b) :
    b / blocks a (· ≤ p) ∈ twoLarge p (W / blocks a (· ≤ p)) := by
  let d := blocks a (· ≤ p)
  have hd : d ∣ b := prefix_dvd ha hb hp h
  have hpos : 0 < d := blocks_pos (P.pos _ ha) _
  have hb' := P.pos _ hb
  have hbase := P.base_prime hp
  obtain ⟨_,s,hs,hps⟩ := h.1 (show (p,0) ∈ P.full a from ⟨hbase,p,hp,le_rfl⟩)
  have howner (c : Bool) : p < P.own (b,c) ∧ P.own (b,c) ∣ b / d := by
    have hi : (b,c) ∈ twin P.R := mem_twin.mpr hb
    have hl : p < P.own (b,c) := lt_of_le_of_lt hps (P.small (b,c) hi s hs)
    refine ⟨hl,quotient_keeps hd (P.own_prime hi) ?_
      (Nat.mem_primeFactors.mp (P.member _ hi)).2.1 hb'⟩
    exact (blocks_eval _ _ _).trans (ite_eq_right hl.not_ge)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb' hd) hpos,
    Nat.div_le_div_right (hW b hb)⟩,?_,P.own (b,false),P.own (b,true),
    P.own_prime (mem_twin.mpr hb),P.own_prime (mem_twin.mpr hb),
    (howner false).1,(howner true).1,P.diff _ hb,(howner false).2,(howner true).2⟩
  intro q hq hl
  apply quotient_rough hb' hd hq
  intro j hj
  apply (hq.pow_dvd_iff_le_factorization hpos.ne').mpr
  rw [show d = blocks a (· ≤ p) by rfl, blocks_eval, ite_eq_left hl,
    ← exact_of_agrees ha hb hp h hq hl]
  exact (hq.pow_dvd_iff_le_factorization hb'.ne').mp hj
theorem target_quotient (z : ℤ) (W : ℕ) (ha : a ∈ P.R)
    (hmax : ∀ q ∈ P.left a, q ≤ p) :
    ∃ t : ℤ, (survivors p (W / blocks a (· ≤ p)) t).card ≤
      (P.reserve (signedSites z W) a).card := by
  let d := blocks a (· ≤ p)
  have hd : 0 < d := blocks_pos (P.pos _ ha) _
  obtain ⟨t,ht⟩ := quotient_spine z W d hd
  refine ⟨t,card_le_card_of_injOn (fun x : ℤ ↦ x*d) ?_ ?_⟩
  · intro x hx
    obtain ⟨hx',hr⟩ := mem_filter.mp (mem_coe.mp hx)
    refine mem_filter.mpr ⟨ht _ hx',?_⟩
    rintro q j ⟨hq,s,hs,hl⟩
    have hl' : q ≤ p := le_trans hl (hmax _ hs)
    rw [quotient_lift hd hq (hr q hq hl'), hq.pow_dvd_iff_le_factorization hd.ne',
      hq.pow_dvd_iff_le_factorization (P.pos _ ha).ne', show d = blocks a (· ≤ p) by rfl,
      blocks_eval, ite_eq_left hl']
  · intro x _ y _ he
    exact mul_right_cancel₀ (show (d:ℤ) ≠ 0 by omega) he
theorem fullQuota_of_rough (h : RoughComparison)
    (hW : ∀ b ∈ P.R, b ≤ W) (z : ℤ) : P.FullQuota (signedSites z W) := by
  intro a ha
  rcases (P.left a).eq_empty_or_nonempty with hn | hn
  · have hres : P.reserve (signedSites z W) a = signedSites z W := by
      apply filter_true_of_mem
      rintro x _ q j ⟨_,s,hs,_⟩
      simp [hn] at hs
    rw [hres]
    have hl : P.R.filter (desc P.full a) ⊆ Icc 1 W := by
      intro b hb
      have hb' := (mem_filter.mp hb).1
      exact mem_Icc.mpr ⟨P.pos _ hb', hW _ hb'⟩
    refine (card_le_card hl).trans ?_
    simp [signedSites,Int.card_Ico]
  let p := (P.left a).max' hn
  have hp : p ∈ P.left a := max'_mem _ _
  have hm : ∀ q ∈ P.left a, q ≤ p := fun q hq ↦ le_max' _ q hq
  let d := blocks a (· ≤ p)
  have hs : (P.R.filter (desc P.full a)).card ≤ (twoLarge p (W / d)).card := by
    apply card_le_card_of_injOn (fun b ↦ b / d)
    · intro b hb
      obtain ⟨hb',hd⟩ := mem_filter.mp (mem_coe.mp hb)
      exact source_quotient hW ha hb' hp hd
    · intro b hb c hc he
      obtain ⟨hb',hb''⟩ := mem_filter.mp (mem_coe.mp hb)
      obtain ⟨hc',hc''⟩ := mem_filter.mp (mem_coe.mp hc)
      exact quotient_inj (prefix_dvd ha hb' hp hb'') (prefix_dvd ha hc' hp hc'') he
  have hw : p^2 < W / d := twoLarge_width
    (source_quotient hW ha ha hp ⟨Set.Subset.rfl,self_agrees _ _⟩)
  obtain ⟨t,ht⟩ := target_quotient z W ha hm
  exact hs.trans ((h p (P.base_prime hp) _ hw t).trans ht)
theorem reserved_of_rough (h : RoughComparison)
    (hW : ∀ b ∈ P.R, b ≤ W) (z : ℤ) :
    ∃ f, P.Reserved (signedSites z W) f :=
  (fullQuota_of_rough h hW z).realize
end Problem
end Erdos708.Double
end

-- RoughPayment.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
noncomputable def pairProducts (p N : ℕ) :=
  (Icc 1 N).filter (fun b ↦
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ r < s ∧ r*s = b)
noncomputable def largePrimes (p N : ℕ) :=
  (Icc 1 N).filter (fun b ↦ b.Prime ∧ p < b)
variable {p N b : ℕ}
theorem short_subset (h : N ≤ p^3) : twoLarge p N ⊆ pairProducts p N := by
  intro b hb
  obtain ⟨hv,hrough,r,s,hr,hs,hl,hu,he,hd,hd'⟩ := mem_filter.mp hb
  obtain ⟨hb',hw⟩ := mem_Icc.mp hv
  have hmul := (Nat.coprime_primes hr hs).mpr he
  obtain ⟨k,hk⟩ := hmul.mul_dvd_of_dvd_of_dvd hd hd'
  have hk1 : k = 1 := by
    by_contra hk'
    obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd hk'
    have hqb : q ∣ b := hk.symm ▸ dvd_mul_of_dvd_right hdiv (r*s)
    have ht : p < q := lt_of_not_ge (fun hle ↦ hrough _ hq hle hqb)
    have hkpos : 0 < k := Nat.pos_of_ne_zero (fun he ↦ by simp [he] at hk; omega)
    have ht' := ht.trans_le (Nat.le_of_dvd hkpos hdiv)
    have hf : p^3 < b := by
      rw [hk,pow_succ,sq]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hl hu) ht'
    exact (not_lt_of_ge (hw.trans h)) hf
  rw [hk1,mul_one] at hk
  refine mem_filter.mpr ⟨hv,?_⟩
  rcases lt_or_gt_of_ne he with he|he
  · exact ⟨r,s,hr,hs,hl,he,hk.symm⟩
  · exact ⟨s,r,hs,hr,hu,he,(mul_comm _ _).trans hk.symm⟩
theorem misses_primes (p N : ℕ) : Disjoint (twoLarge p N) (largePrimes p N) := by
  apply disjoint_left.mpr
  intro b hb hq
  obtain ⟨_,_,r,s,hr,hs,_,_,he,hd,hd'⟩ := mem_filter.mp hb
  have hp := (mem_filter.mp hq).2.1
  exact he (((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).trans
    ((Nat.prime_dvd_prime_iff_eq hs hp).mp hd').symm)
theorem positive_supply (p N : ℕ) :
    (twoLarge p N).card + (largePrimes p N).card ≤ (survivors p N 1).card := by
  rw [← card_union_of_disjoint (misses_primes p N)]
  apply card_le_card_of_injOn (fun b : ℕ ↦ (b:ℤ))
  · intro b hb
    have h : b ∈ Icc 1 N ∧ ∀ q : ℕ, q.Prime → q ≤ p → ¬q ∣ b := by
      rcases mem_union.mp (mem_coe.mp hb) with h|h
      · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
      · obtain ⟨hv,hb',hl⟩ := mem_filter.mp h
        refine ⟨hv,fun q hq hu hd ↦ ?_⟩
        have := (Nat.prime_dvd_prime_iff_eq hq hb').mp hd
        omega
    obtain ⟨hl,hu⟩ := mem_Icc.mp h.1
    change (b:ℤ) ∈ survivors p N 1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
      fun q hq ht hd ↦ h.2 _ hq ht (Int.natCast_dvd_natCast.mp hd)⟩
  · intro x _ y _ he
    exact Int.ofNat_injective he
theorem two_survivors (N : ℕ) (z : ℤ) :
    (twoLarge 2 N).card ≤ (survivors 2 N z).card := by
  obtain ⟨u,hl,hu,he⟩ : ∃ u : ℤ, z-2 ≤ u ∧ u ≤ z-1 ∧ 2 ∣ u := by
    by_cases h : 2 ∣ z-1
    · exact ⟨z-1,by omega,le_rfl,h⟩
    · exact ⟨z-2,le_rfl,by omega,by omega⟩
  apply card_le_card_of_injOn (fun b : ℕ ↦ (b:ℤ)+u)
  · intro b hb
    obtain ⟨hv,hrough,r,_,hr,_,_,_,_,hd,_⟩ := mem_filter.mp (mem_coe.mp hb)
    obtain ⟨hb',hw⟩ := mem_Icc.mp hv
    have h2 := hr.two_le.trans (Nat.le_of_dvd hb' hd)
    change (b:ℤ)+u ∈ survivors 2 N z
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    intro q hq ht hd'
    have heq : q = 2 := le_antisymm ht hq.two_le
    subst q
    apply hrough _ hq ht
    change (2:ℤ) ∣ (b:ℤ)+u at hd'
    exact Int.natCast_dvd_natCast.mp (by omega)
  · intro x _ y _ heq
    exact Int.ofNat_injective (add_right_cancel heq)
theorem rough_of_payment
    (hs : ∀ p : ℕ, p.Prime → 2 < p → ∀ N : ℕ, p^2 < N → N ≤ p^3 →
      ∀ z : ℤ, (pairProducts p N).card ≤ (survivors p N z).card)
    (hl : ∀ p : ℕ, p.Prime → 2 < p → ∀ N : ℕ, p^3 ≤ N →
      ∀ z : ℤ, (survivors p N 1).card ≤ (survivors p N z).card + (largePrimes p N).card) :
    RoughComparison := by
  intro p hp N hw z
  rcases hp.two_le.eq_or_lt with he | h
  · subst p; exact two_survivors N z
  rcases le_total N (p^3) with hv | hv
  · exact (card_le_card (short_subset hv)).trans (hs p hp h N hw hv z)
  exact Nat.le_of_add_le_add_right ((positive_supply p N).trans (hl p hp h N hv z))
end Problem
end Erdos708.Double
end
