import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceMass
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumTests

open Finset
namespace BilateralAnchor.Cost

structure Bands where
  v : ℕ
  u : ℕ
  w : ℕ
  r : ℕ
  vu : v ≤ u
  uw : u ≤ w
  wr : w ≤ r

namespace Bands
variable {a b c n : ℕ} (d : Bands)

def slots (a b c : ℕ) : Slots a b c → Finset ℕ :=
  Sum.elim (fun _ => (Ioc d.v d.u).filter Nat.Prime)
    (Sum.elim (fun _ => (Ioc d.u d.w).filter Nat.Prime)
      (fun _ => (Ioc d.w d.r).filter Nat.Prime))

def tuples (a b c n : ℕ) : Finset (Slots a b c → ℕ) :=
  (Fintype.piFinset (d.slots a b c)).filter fun x => ∏ i, x i = n

def rough (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, d.v < p

theorem mem {x : Slots a b c → ℕ} :
    x ∈ d.tuples a b c n ↔ (∀ i, x i ∈ d.slots a b c i) ∧ ∏ i, x i = n := by
  simp only [tuples,mem_filter,Fintype.mem_piFinset]

theorem slot_prime {i : Slots a b c} {p : ℕ} (hi : p ∈ d.slots a b c i) :
    p.Prime ∧ d.v < p ∧ p ≤ d.r := by
  have h₁ := d.vu
  have h₂ := d.uw
  have h₃ := d.wr
  rcases i with i | i | i <;> simp only [slots,Sum.elim_inl,Sum.elim_inr,mem_filter,
    mem_Ioc] at hi <;> exact ⟨hi.2,by omega,by omega⟩

variable {d} {x : Slots a b c → ℕ}

theorem reaches (hx : x ∈ d.tuples a b c n) (i : Slots a b c) :
    x i ∈ n.primeFactors := by
  obtain ⟨h,hp⟩ := (d.mem).mp hx
  rw [Nat.mem_primeFactors,← hp]
  exact ⟨(d.slot_prime (h i)).1,dvd_prod_of_mem _ (mem_univ _),
    prod_ne_zero_iff.mpr fun j _ => (d.slot_prime (h j)).1.ne_zero⟩

theorem covered (hx : x ∈ d.tuples a b c n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    ∃ i, x i = p := by
  obtain ⟨h,hx'⟩ := d.mem.mp hx
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
  rw [← hx'] at h₂
  obtain ⟨i,_,hi⟩ := h₁.prime.exists_mem_finset_dvd h₂
  exact ⟨i,((Nat.prime_dvd_prime_iff_eq h₁ (d.slot_prime (h i)).1).mp hi).symm⟩

theorem is_rough (hx : x ∈ d.tuples a b c n) : d.rough n := by
  intro p hp
  obtain ⟨i,rfl⟩ := covered hx hp
  exact (d.slot_prime ((d.mem.mp hx).1 i)).2.1

theorem injective (hs : Squarefree n) (hx : x ∈ d.tuples a b c n) :
    Function.Injective x := by
  intro i j he
  by_contra hne
  apply Nat.squarefree_iff_prime_squarefree.mp hs (x i) (d.slot_prime ((d.mem.mp hx).1 i)).1
  rw [← (d.mem.mp hx).2,← mul_prod_erase univ x (mem_univ i)]
  exact mul_dvd_mul_left _ (he.symm ▸ dvd_prod_of_mem x (mem_erase.mpr ⟨Ne.symm hne,mem_univ j⟩))

theorem tuples_bound (d : Bands) (a b c n : ℕ) :
    (d.tuples a b c n).card ≤ n.primeFactors.card ^ (a+b+c) := by
  have h : d.tuples a b c n ⊆ Fintype.piFinset (fun _ => n.primeFactors) :=
    fun _ hx => Fintype.mem_piFinset.mpr (reaches hx)
  apply (card_le_card h).trans_eq
  rw [Fintype.card_piFinset,prod_const,card_univ,slice_slot_card]

end Bands
end BilateralAnchor.Cost

open Finset
namespace BilateralAnchor.Cost.Bands

variable {a b c n : ℕ} {d : Bands}

def band (n l r : ℕ) := n.primeFactors.filter fun p => l < p ∧ p ≤ r

def First (d : Bands) (n : ℕ) := band n d.v d.u
def Mid (d : Bands) (n : ℕ) := band n d.u d.w
def Last (d : Bands) (n : ℕ) := band n d.w d.r

theorem mem_band {p l r : ℕ} :
    p ∈ band n l r ↔ p ∈ n.primeFactors ∧ l < p ∧ p ≤ r := mem_filter

theorem partition (hr : d.rough n) (hn : n ≤ d.r) :
    n.primeFactors = d.First n ∪ (d.Mid n ∪ d.Last n) := by
  ext p
  simp only [mem_union,First,Mid,Last,mem_band]
  by_cases hp : p ∈ n.primeFactors
  · have h := hr p hp
    have h' := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.dvd_of_mem_primeFactors hp)).trans hn
    refine ⟨fun _ => ?_,fun _ => hp⟩
    by_cases h₀ : p ≤ d.u
    · exact Or.inl ⟨hp,h,h₀⟩
    right
    by_cases h₁ : p ≤ d.w
    · exact Or.inl ⟨hp,by omega,h₁⟩
    exact Or.inr ⟨hp,by omega,h'⟩
  · simp [hp]

theorem disjoint_first (d : Bands) (n : ℕ) :
    Disjoint (d.First n) (d.Mid n ∪ d.Last n) := by
  refine disjoint_left.mpr fun p h₁ h₂ => ?_
  have h := d.uw
  simp only [First,Mid,Last,mem_union,mem_band] at h₁ h₂
  omega

theorem disjoint_last (d : Bands) (n : ℕ) : Disjoint (d.Mid n) (d.Last n) := by
  refine disjoint_left.mpr fun p h₁ h₂ => ?_
  exact (mem_band.mp h₂).2.1.not_ge (mem_band.mp h₁).2.2

theorem factors_card (hr : d.rough n) (hn : n ≤ d.r) :
    n.primeFactors.card = (d.First n).card + (d.Mid n).card + (d.Last n).card := by
  rw [partition hr hn,card_union_of_disjoint (disjoint_first d n),
    card_union_of_disjoint (disjoint_last d n),add_assoc]

theorem enumerate {m : ℕ} {s : Finset ℕ} (x : Fin m → ℕ) (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ s) (hs : ∀ p ∈ s, ∃ i, x i = p) :
    ∃ e : Fin m ≃ ↥s, ∀ i, (e i).val = x i := by
  refine ⟨Equiv.ofBijective (fun i => ⟨x i,hx i⟩) ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩,
    fun _ => rfl⟩
  intro p
  obtain ⟨i,he⟩ := hs p p.property
  exact ⟨i,Subtype.ext he⟩

abbrev Lists (d : Bands) (n a b c : ℕ) :=
  (Fin a ≃ ↥(d.First n)) × (Fin b ≃ ↥(d.Mid n)) × (Fin c ≃ ↥(d.Last n))

def tuple (e : d.Lists n a b c) : Slots a b c → ℕ :=
  Sum.elim (fun i => (e.1 i).val)
    (Sum.elim (fun i => (e.2.1 i).val) (fun i => (e.2.2 i).val))

theorem lists_of_tuple {x : Slots a b c → ℕ} (hs : Squarefree n)
    (hx : x ∈ d.tuples a b c n) : ∃ e : d.Lists n a b c, tuple e = x := by
  have H := d.mem.mp hx
  have hA (i : Fin a) : x (.inl i) ∈ d.First n :=
    mem_band.mpr ⟨reaches hx _,mem_Ioc.mp (mem_filter.mp (H.1 (.inl i))).1⟩
  have hB (i : Fin b) : x (.inr (.inl i)) ∈ d.Mid n :=
    mem_band.mpr ⟨reaches hx _,mem_Ioc.mp (mem_filter.mp (H.1 (.inr (.inl i)))).1⟩
  have hC (i : Fin c) : x (.inr (.inr i)) ∈ d.Last n :=
    mem_band.mpr ⟨reaches hx _,mem_Ioc.mp (mem_filter.mp (H.1 (.inr (.inr i)))).1⟩
  have hin := injective hs hx
  obtain ⟨e₁,h₁⟩ := enumerate _ (fun _ _ h => Sum.inl.inj (hin h)) hA (by
    intro p hp
    obtain ⟨i,rfl⟩ := covered hx (mem_band.mp hp).1
    rcases i with i | i
    · exact ⟨i,rfl⟩
    · exfalso
      apply disjoint_left.mp (d.disjoint_first n) hp
      rcases i with i | i
      · exact mem_union_left _ (hB i)
      · exact mem_union_right _ (hC i))
  obtain ⟨e₂,h₂⟩ := enumerate _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (hin h))) hB (by
    intro p hp
    obtain ⟨i,rfl⟩ := covered hx (mem_band.mp hp).1
    rcases i with i | (i | i)
    · exact (disjoint_left.mp (d.disjoint_first n) (hA i) (mem_union_left _ hp)).elim
    · exact ⟨i,rfl⟩
    · exact (disjoint_left.mp (d.disjoint_last n) hp (hC i)).elim)
  obtain ⟨e₃,h₃⟩ := enumerate _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj (hin h))) hC (by
    intro p hp
    obtain ⟨i,rfl⟩ := covered hx (mem_band.mp hp).1
    rcases i with i | (i | i)
    · exact (disjoint_left.mp (d.disjoint_first n) (hA i) (mem_union_right _ hp)).elim
    · exact (disjoint_left.mp (d.disjoint_last n) (hB i) hp).elim
    · exact ⟨i,rfl⟩)
  refine ⟨⟨e₁,e₂,e₃⟩,?_⟩
  funext i
  rcases i with i | (i | i)
  · exact h₁ _
  · exact h₂ _
  · exact h₃ _

end BilateralAnchor.Cost.Bands

open Finset
namespace BilateralAnchor.Cost.Bands

variable {a b c n : ℕ} {d : Bands}

theorem listing_prod {m : ℕ} {s : Finset ℕ} (e : Fin m ≃ ↥s) :
    ∏ i, (e i).val = ∏ p ∈ s, p := by
  exact (Fintype.prod_equiv e _ (fun p => p.val) (fun _ => rfl)).trans
    (s.prod_coe_sort (fun p => p))

theorem tuple_mem (hr : d.rough n) (hn : n ≤ d.r) (hs : Squarefree n)
    (e : d.Lists n a b c) : tuple e ∈ d.tuples a b c n := by
  rw [d.mem]
  constructor
  · rintro (i | (i | i))
    · have h := mem_band.mp (e.1 i).property
      exact mem_filter.mpr ⟨mem_Ioc.mpr h.2,Nat.prime_of_mem_primeFactors h.1⟩
    · have h := mem_band.mp (e.2.1 i).property
      exact mem_filter.mpr ⟨mem_Ioc.mpr h.2,Nat.prime_of_mem_primeFactors h.1⟩
    · have h := mem_band.mp (e.2.2 i).property
      exact mem_filter.mpr ⟨mem_Ioc.mpr h.2,Nat.prime_of_mem_primeFactors h.1⟩
  · have h := Nat.prod_primeFactors_of_squarefree hs
    rw [partition hr hn,prod_union (d.disjoint_first n),prod_union (d.disjoint_last n)] at h
    simp only [Slots,Fintype.prod_sum_type,tuple,Sum.elim_inl,Sum.elim_inr,listing_prod]
    exact h

theorem tuple_injective : Function.Injective (tuple (d := d) (n := n) (a := a) (b := b)
    (c := c)) := by
  intro e f he
  exact Prod.ext (Equiv.ext fun i => Subtype.ext (congrFun he (.inl i))) (Prod.ext
    (Equiv.ext fun i => Subtype.ext (congrFun he (.inr (.inl i))))
    (Equiv.ext fun i => Subtype.ext (congrFun he (.inr (.inr i)))))

theorem fac_eq (m : ℕ) : fac m = m.factorial := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fac,Nat.factorial_succ,ih]

theorem listing_card {m : ℕ} {s : Finset ℕ} (h : m = s.card) :
    Fintype.card (Fin m ≃ ↥s) = fac m := by
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq
    (show Fintype.card ↥s = m by rw [Fintype.card_coe,h])).symm,Fintype.card_fin,fac_eq]

theorem tuples_card (d : Bands) (a b c : ℕ) (hn : n ≤ d.r) (hs : Squarefree n) :
    (d.tuples a b c n).card =
      if (∀ p ∈ n.primeFactors, d.v < p) ∧ a = (d.First n).card ∧
        b = (d.Mid n).card ∧ c = (d.Last n).card then fac a * fac b * fac c else 0 := by
  classical
  split
  · rename_i h
    obtain ⟨hr,h₁,h₂,h₃⟩ := h
    have he : Fintype.card (d.Lists n a b c) = (d.tuples a b c n).card := by
      rw [← card_univ]
      exact card_bij (fun e _ => tuple e) (fun e _ => tuple_mem hr hn hs e)
        (fun _ _ _ _ e => tuple_injective e) (fun _ hx =>
          (lists_of_tuple hs hx).imp fun e he => ⟨mem_univ e,he⟩)
    rw [← he]
    unfold Lists
    rw [Fintype.card_prod,Fintype.card_prod,listing_card h₁,
      listing_card h₂,listing_card h₃,mul_assoc]
  · rename_i h
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr fun x hx => h ?_
    obtain ⟨e,_⟩ := lists_of_tuple hs hx
    refine ⟨is_rough hx,?_,?_,?_⟩
    · simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr e.1
    · simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr e.2.1
    · simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr e.2.2

end BilateralAnchor.Cost.Bands

open Finset
namespace BilateralAnchor.Cost

theorem table_single (f : ℕ → ℕ → ℕ → ℝ) (A B C : ℕ)
    (hj : A+B+C ∈ Icc 1 10)
    (hz : ∀ a b c, a+b+c ∈ Icc 1 10 → ¬(a=A ∧ b=B ∧ c=C) → f a b c = 0) :
    table f = f A B C := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  unfold table
  rw [sum_eq_single_of_mem (A+B+C-1) (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem A (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem B (mem_range.mpr (by omega))]
      · congr 1
        omega
      · intro b hb hne
        rw [mem_range] at hb
        exact hz _ _ _ (mem_Icc.mpr (by omega)) (by omega)
    · intro a ha hne
      rw [mem_range] at ha
      refine sum_eq_zero fun b hb => ?_
      rw [mem_range] at hb
      exact hz _ _ _ (mem_Icc.mpr (by omega)) (by omega)
  · intro k hk hne
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    simp only [mem_range] at hk ha hb
    exact hz _ _ _ (mem_Icc.mpr (by omega)) (by omega)

theorem table_empty (f : ℕ → ℕ → ℕ → ℝ)
    (hz : ∀ a b c, a+b+c ∈ Icc 1 10 → f a b c = 0) : table f = 0 := by
  refine sum_eq_zero fun k hk => sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  simp only [mem_range] at hk ha hb
  exact hz _ _ _ (mem_Icc.mpr (by omega))

noncomputable def actualBands (N : ℕ) (hN : 1 ≤ N) : Bands where
  v := specV N
  u := specU N
  w := specW N
  r := N^2
  vu := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))
  uw := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))
  wr := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_pow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

theorem large_factors_bound {N n : ℕ} (hN : 1 ≤ N) (hn : 1 < n) (hnN : n ≤ N)
    (hr : ∀ p ∈ n.primeFactors, specV N < p) : n.primeFactors.card ∈ Icc 1 10 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : N < (specV N + 1)^11 := by
    have hpow : (N:ℝ) < ((specV N:ℝ) + 1)^11 := by
      calc
        _ ≤ (N:ℝ) ^ ((99/1000:ℝ)*11) := Real.self_le_rpow_of_one_le hN' (by norm_num)
        _ = ((N:ℝ) ^ (99/1000:ℝ)) ^ 11 := by
          rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
          norm_num
        _ < _ := pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by decide)
    exact_mod_cast hpow
  have h₂ : (specV N + 1)^n.primeFactors.card ≤ n := by
    rw [← prod_const]
    exact (prod_le_prod (f := fun _ => specV N + 1) (g := fun i => i) (fun i hi => hr i hi)).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  refine mem_Icc.mpr ⟨?_,?_⟩
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
    exact card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  · by_contra! hlarge
    exact h₁.not_ge ((Nat.pow_le_pow_right (by omega) hlarge).trans (h₂.trans hnN))

end BilateralAnchor.Cost

open Finset
namespace BilateralAnchor.Cost

noncomputable def primeAtom (N : ℕ) (hN : 1 ≤ N) (n a b c : ℕ) : ℝ :=
  Real.log N * ((actualBands N hN).tuples a b c n).card / ((fac a:ℝ) * fac b * fac c)

noncomputable def primeExpansion (N : ℕ) (hN : 1 ≤ N) (n : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  table fun a b c => primeAtom N hN n a b c * F a b

theorem primeAtom_posden (a b c : ℕ) : 0 < (fac a:ℝ) * fac b * fac c := by
  simp only [Bands.fac_eq]
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b))
    (Nat.factorial_pos c)

variable {N n : ℕ} (hN : 1 ≤ N)

theorem primeExpansion_clean (hn : 1 < n) (hnN : n ≤ N) (hs : Squarefree n) (F : ℕ → ℕ → ℝ) :
    primeExpansion N hN n F =
      if ∀ p ∈ n.primeFactors, specV N < p then
        Real.log N * F (specCount n (specV N) (specU N)) (specCount n (specU N) (specW N))
      else 0 := by
  let d := actualBands N hN
  have hnr : n ≤ d.r := hnN.trans (le_self_pow₀ hN (by decide : 2 ≠ (0:ℕ)))
  have hc (a b c : ℕ) : primeAtom N hN n a b c =
      if (∀ p ∈ n.primeFactors, specV N < p) ∧ a = (d.First n).card ∧
          b = (d.Mid n).card ∧ c = (d.Last n).card then Real.log N else 0 := by
    unfold primeAtom
    rw [d.tuples_card a b c hnr hs,show d.v = specV N by rfl]
    split
    · rw [Nat.cast_mul,Nat.cast_mul,mul_div_cancel_right₀ _
        (primeAtom_posden a b c).ne']
    · rw [Nat.cast_zero,mul_zero,zero_div]
  unfold primeExpansion
  split
  · rename_i hr
    have hj := large_factors_bound hN hn hnN hr
    rw [Bands.factors_card (d := d) hr hnr] at hj
    rw [table_single _ _ _ _ hj (by
      intro a b c _ h
      rw [hc,ite_eq_right (fun hh => h hh.2),zero_mul])]
    rw [hc,ite_eq_left ⟨hr,rfl,rfl,rfl⟩]
    rfl
  · rename_i hr
    exact table_empty _ fun a b c _ => by rw [hc,ite_eq_right (fun hh => hr hh.1),zero_mul]

theorem primeExpansion_signed (hn : 1 < n) (hnN : n ≤ N) (hs : Squarefree n) :
    primeExpansion N hN n signedWeight = specSigned N n :=
  primeExpansion_clean hN hn hnN hs _

theorem primeExpansion_loss (hn : 1 < n) (hnN : n ≤ N) (hs : Squarefree n) :
    primeExpansion N hN n (fun a b => max 0 (-signedWeight a b)) = specLossWeight N n := by
  have hlog := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))
  rw [primeExpansion_clean hN hn hnN hs,specLossWeight,specSigned]
  split
  · rw [mul_max_of_nonneg _ _ hlog,mul_zero,mul_neg]
    rfl
  · simp

end BilateralAnchor.Cost

open Finset
namespace BilateralAnchor.Cost

theorem table_bound {f : ℕ → ℕ → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b c, a+b+c ∈ Icc 1 10 → |f a b c| ≤ C) : |table f| ≤ 1210 * C := by
  have bound (g : ℕ → ℝ) (n : ℕ) (B : ℝ) (hb : 0 ≤ B)
      (hg : ∀ i ∈ range n, |g i| ≤ B) (l : ℕ) (hn : n ≤ l) :
      |∑ i ∈ range n, g i| ≤ l * B := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum hg).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hb
  unfold table
  rw [show (1210:ℝ) * C = (10:ℕ) * ((11:ℕ) * ((11:ℕ) * C)) by push_cast; ring]
  apply bound _ _ _ (by positivity) _ _ le_rfl
  intro k hk
  rw [mem_range] at hk
  apply bound _ _ _ (by positivity) _ _ (by omega)
  intro a ha
  rw [mem_range] at ha
  apply bound _ _ _ hC _ _ (by omega)
  intro b hb
  rw [mem_range] at hb
  exact h _ _ _ (mem_Icc.mpr (by omega))

theorem signedWeight_le {a b : ℕ} (ha : a ≤ 10) (hb : b ≤ 10) :
    |signedWeight a b| ≤ 100 := by
  have h₁ : (a:ℝ) ≤ 10 := by exact_mod_cast ha
  have h₂ : (b:ℝ) ≤ 10 := by exact_mod_cast hb
  have ha' := Nat.cast_nonneg (α := ℝ) a
  have hb' := Nat.cast_nonneg (α := ℝ) b
  unfold signedWeight
  rw [abs_le]
  constructor <;> nlinarith

theorem negativeWeight_le {a b : ℕ} (ha : a ≤ 10) (hb : b ≤ 10) :
    |max 0 (-signedWeight a b)| ≤ 100 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (by linarith [(abs_le.mp (signedWeight_le ha hb)).1])

variable {N n : ℕ} (hN : 1 ≤ N)

theorem primeAtom_bound (hn : 1 < n) (hnN : n ≤ N) {a b c : ℕ} (hj : a+b+c ∈ Icc 1 10) :
    |primeAtom N hN n a b c| ≤ Real.log N * 10^10 := by
  let d := actualBands N hN
  have hl := Real.log_natCast_nonneg N
  have hd : (1:ℝ) ≤ (fac a:ℝ) * fac b * fac c := by
    exact_mod_cast (show 1 ≤ fac a * fac b * fac c by
      simp only [Bands.fac_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b))
        (Nat.factorial_pos c))
  have ht : (d.tuples a b c n).card ≤ 10^10 := by
    rcases (d.tuples a b c n).eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    have hp := (mem_Icc.mp (large_factors_bound hN hn hnN (Bands.is_rough hx))).2
    exact (d.tuples_bound a b c n).trans
      ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hj).2))
  unfold primeAtom
  rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
  exact (div_le_self (by positivity) hd).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hl)

theorem primeExpansion_bound (hn : 1 < n) (hnN : n ≤ N) {F : ℕ → ℕ → ℝ}
    (hF : ∀ a b : ℕ, a ≤ 10 → b ≤ 10 → |F a b| ≤ 100) :
    |primeExpansion N hN n F| ≤ 1210 * (Real.log N * 10^10 * 100) := by
  have hl := Real.log_natCast_nonneg N
  apply table_bound (by positivity)
  intro a b c hj
  have hu := (mem_Icc.mp hj).2
  rw [abs_mul]
  exact mul_le_mul (primeAtom_bound hN hn hnN hj) (hF a b (by omega) (by omega))
    (abs_nonneg _) (by positivity)

end BilateralAnchor.Cost

open Finset Filter Topology
namespace BilateralAnchor.Cost

def repeated (N v : ℕ) :=
  (Ico (v+1) (N+1)).biUnion fun p => (range N.succ).filter fun k => k ≠ 0 ∧ p*p ∣ k

theorem repeated_mem {N v n : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (hr : ∀ p ∈ n.primeFactors, v < p) (hs : ¬ Squarefree n) : n ∈ repeated N v := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  have hpd := (dvd_mul_right p p).trans hd
  have ha := hr p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hn.ne'⟩)
  have hb := Nat.le_of_dvd hn hpd
  exact mem_biUnion.mpr ⟨p,mem_Ico.mpr (by omega),mem_filter.mpr
    ⟨mem_range.mpr (by omega),hn.ne',hd⟩⟩

theorem repeated_bound (N v : ℕ) (hv : 0 < v) (hvN : v ≤ N) :
    ((repeated N v).card:ℝ) ≤ (N:ℝ) / v := by
  let f := fun p : ℕ => (N:ℝ) / ((p:ℝ)-1)
  have h : (repeated N v).card ≤ ∑ p ∈ Ico (v+1) (N+1), N / (p*p) := by
    unfold repeated
    exact card_biUnion_le.trans_eq (sum_congr rfl fun p _ => Nat.card_multiples' N (p*p))
  have hf : f (N+1) = (N:ℝ) / N := by simp [f]
  have hv' : f (v+1) = (N:ℝ) / v := by simp [f]
  apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ p ∈ Ico (v+1) (N+1), (f p - f (p+1)) := by
      refine sum_le_sum fun p hp => ?_
      have hp' : (1:ℝ) < p := by exact_mod_cast (show 1 < p by have := mem_Ico.mp hp; omega)
      have h₁ : 0 < (p:ℝ) - 1 := by linarith
      have h₂ : 0 < (p:ℝ) := by linarith
      refine (Nat.cast_div_le (α := ℝ) : ((N / (p*p):ℕ):ℝ) ≤ (N:ℝ) / ((p*p:ℕ):ℝ)).trans ?_
      simp only [Nat.cast_mul,f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    _ = f (v+1) - f (N+1) := by
      rw [sum_Ico_eq_sub _ (Nat.succ_le_succ hvN),sum_range_sub',sum_range_sub']
      ring
    _ ≤ _ := by rw [hf,hv']; exact sub_le_self _ (by positivity)

theorem repeated_small (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log N)^k * ((repeated N (specV N)).card:ℝ) ≤ ε * N := by
  have hs := (isLittleO_log_rpow_rpow_atTop k (by norm_num : (0:ℝ) < 99/1000)).bound
    (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,eventually_ge_atTop 1] with N hh hn
  have hl : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hl' : 1 ≤ (N:ℝ) ^ (99/1000:ℝ) := Real.one_le_rpow hl (by norm_num)
  have hv : 1 ≤ specV N := Nat.le_floor (by simpa using hl')
  have hu : specV N ≤ N := Nat.floor_le_of_le
    (by simpa using Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (99/1000:ℝ) ≤ 1))
  have hp : (Real.log N)^k ≤ ε/2 * (N:ℝ)^(99/1000:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) k),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (99/1000:ℝ))] using hh
  have h₀ : (0:ℝ) < specV N := Nat.cast_pos.mpr hv
  have h₁ : (1:ℝ) ≤ specV N := by exact_mod_cast hv
  have h₂ : (N:ℝ)^(99/1000:ℝ) ≤ (specV N:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h₃ : (Real.log N)^k ≤ ε * specV N := by nlinarith
  refine (mul_le_mul h₃ (repeated_bound N _ hv hu) (by positivity) (by positivity)).trans_eq ?_
  field_simp

end BilateralAnchor.Cost

open Finset Filter Topology
namespace BilateralAnchor.Cost

def address (j : Bool) (N t i : ℕ) := if j then N-(t+i) else t+i

theorem mass_image {ι : Type*} (S : Finset ι) (T : Finset ℕ) (g : ι → ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (h : ∀ i ∈ S, g i ∈ T) (hg : Set.InjOn g S) :
    (∑ i ∈ S, f (g i)) ≤ ∑ n ∈ T, f n := by
  rw [← sum_image hg]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr h) (fun n _ _ => hf n)

theorem average_small {f : ℕ → ℕ → ℝ} (hf : ∀ N n, 0 ≤ f N n)
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Icc 2 N, f N n) ≤ δ * N) (j : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in specAlmost, (∑ x : ZMod d.M, f d.N (specIndex d j x)) ≤ ε * d.M := by
  classical
  intro δ hδ
  filter_upwards [hs (ε*δ/1100) (by positivity), twin_size, eventually_ge_atTop 20,
    height_tendsto.eventually_gt_atTop 0] with N hN ht hb h₀ _
  let L := 1100*H N
  let A (t : ℕ) := ∑ i ∈ range L, f N (address j N t i)
  let S := (startBand N).filter fun t => ε * H N < A t
  refine ⟨S,?_,?_⟩
  · have hH : (0:ℝ) < H N := Nat.cast_pos.mpr h₀
    apply le_of_mul_le_mul_left _ (mul_pos hε hH)
    calc
      ε * H N * S.card = ∑ _ ∈ S, ε * H N := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ t ∈ S, A t := sum_le_sum fun t ht => (mem_filter.mp ht).2.le
      _ ≤ (L:ℝ) * (δ * ε / 1100 * N) := by
        unfold A
        rw [sum_comm,show (L:ℝ) * (δ * ε / 1100 * N) =
          ∑ _ ∈ range L, δ * ε / 1100 * N by rw [sum_const,card_range,nsmul_eq_mul]]
        refine sum_le_sum fun i hi => ?_
        have hidx (t : ℕ) (h : t ∈ S) : t+i ∈ rows N ∧ N-(t+i) ∈ rows N :=
          ht.2 L le_rfl t (mem_filter.mp h).1 i hi
        have haddr (t : ℕ) (h : t ∈ S) : address j N t i ∈ Icc 2 N := by
          obtain ⟨h₁,h₂⟩ := hidx t h
          simp only [rows,mem_Icc] at h₁ h₂
          rw [address,mem_Icc]
          split <;> omega
        have hi' : Set.InjOn (fun t => address j N t i) (S : Set ℕ) := by
          intro t ht u hu he
          have h₁ := (hidx t ht).1
          have h₂ := (hidx u hu).1
          simp only [rows,mem_Icc] at h₁ h₂
          cases j <;> simp only [address,Bool.false_eq_true,ite_false,ite_true] at he <;> omega
        rw [mul_comm δ ε]
        exact (mass_image S (Icc 2 N) (fun t => address j N t i) _ (hf N) haddr hi').trans hN
      _ = _ := by unfold L; push_cast; ring
  · intro d hd hband hbad
    have hlo := le_of_not_gt (show ¬ (ε * H N < A d.t) from fun h =>
      hbad (mem_filter.mpr ⟨hband,h⟩))
    have hm := d.ready.2.1
    have hM := d.ready.2.2.1
    rw [hd] at hm hM
    have hval : ∀ x ∈ (univ : Finset (ZMod d.M)), x.val ∈ range L :=
      fun x _ => mem_range.mpr (x.val_lt.trans_le (by unfold L; omega))
    change (∑ x : ZMod d.M, f d.N (address j d.N d.t x.val)) ≤ ε * d.M
    rw [hd]
    exact (mass_image univ (range L) ZMod.val (fun i => f N (address j N d.t i))
      (fun _ => hf _ _) hval (Set.injOn_of_injective (ZMod.val_injective d.M))).trans
      (hlo.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hε.le))

end BilateralAnchor.Cost

open Finset Filter Topology
namespace BilateralAnchor.Cost

variable {N n : ℕ}

noncomputable def packet (N n : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  if ∀ p ∈ n.primeFactors, specV N < p then
    Real.log N * F (specCount n (specV N) (specU N)) (specCount n (specU N) (specW N))
  else 0

theorem packet_loss (N n : ℕ) :
    packet N n (fun a b => max 0 (-signedWeight a b)) = specLossWeight N n := by
  rw [packet,specLossWeight,specSigned]
  split
  · rw [mul_max_of_nonneg _ _ (Real.log_natCast_nonneg N),mul_zero,mul_neg]
    rfl
  · simp

theorem packet_bound (hn : 1 < n) (hnN : n ≤ N) {F : ℕ → ℕ → ℝ}
    (hF : ∀ a b : ℕ, a ≤ 10 → b ≤ 10 → |F a b| ≤ 100) :
    |packet N n F| ≤ Real.log N * 100 := by
  have hl := Real.log_natCast_nonneg N
  unfold packet
  split
  · rename_i hr
    have hcard := (mem_Icc.mp (large_factors_bound (by omega) hn hnN hr)).2
    have hb (l r : ℕ) : specCount n l r ≤ 10 := (card_filter_le ..).trans hcard
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (hF _ _ (hb _ _) (hb _ _)) hl
  · rw [abs_zero]; positivity

theorem primeExpansion_unrough (hN : 1 ≤ N) (hr : ¬ ∀ p ∈ n.primeFactors, specV N < p)
    (F : ℕ → ℕ → ℝ) : primeExpansion N hN n F = 0 := by
  apply table_empty
  intro a b c _
  have he : (actualBands N hN).tuples a b c n = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx => hr (Bands.is_rough hx)
  simp only [primeAtom,he,card_empty,Nat.cast_zero,mul_zero,zero_div,zero_mul]

noncomputable def repeatedError (N n : ℕ) :=
  if n ∈ repeated N (specV N) then 2000000000000000 * Real.log N else 0

theorem repeatedError_nonneg (N n : ℕ) : 0 ≤ repeatedError N n := by
  have := Real.log_natCast_nonneg N
  unfold repeatedError
  split <;> positivity

theorem primeExpansion_diff (hN : 1 ≤ N) (hn : 1 < n) (hnN : n ≤ N) {F : ℕ → ℕ → ℝ}
    (hF : ∀ a b : ℕ, a ≤ 10 → b ≤ 10 → |F a b| ≤ 100) :
    |packet N n F - primeExpansion N hN n F| ≤ repeatedError N n := by
  by_cases hs : Squarefree n
  · rw [show primeExpansion N hN n F = packet N n F from primeExpansion_clean hN hn hnN hs F,
      sub_self,abs_zero]
    exact repeatedError_nonneg N n
  by_cases hr : ∀ p ∈ n.primeFactors, specV N < p
  · rw [repeatedError,ite_eq_left (repeated_mem (by omega) hnN hr hs)]
    refine (abs_sub _ _).trans ((add_le_add (packet_bound hn hnN hF)
      (primeExpansion_bound hN hn hnN hF)).trans ?_)
    linarith only [Real.log_natCast_nonneg N]
  rw [primeExpansion_unrough hN hr,packet,ite_eq_right hr,sub_self,abs_zero]
  exact repeatedError_nonneg N n

theorem repeatedError_small (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 2 N, (Real.log N)^k * repeatedError N n) ≤ δ * N := by
  filter_upwards [repeated_small (k+1) (δ/2000000000000000) (by positivity)] with N hN
  have hl := Real.log_natCast_nonneg N
  simp only [repeatedError,mul_ite,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
  have hi : ((Icc 2 N).filter fun n => n ∈ repeated N (specV N)) ⊆ repeated N (specV N) :=
    fun _ hx => (mem_filter.mp hx).2
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hi))
    (by positivity)).trans
  rw [pow_succ] at hN
  linarith only [hN]

theorem repeatedError_typical (k : ℕ) (j : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in specAlmost, (Real.log d.N)^k * (∑ x : ZMod d.M,
      repeatedError d.N (specIndex d j x)) ≤ ε * d.M := by
  simp only [mul_sum]
  exact average_small (fun N n => mul_nonneg (pow_nonneg (Real.log_natCast_nonneg N) k)
    (repeatedError_nonneg N n)) (repeatedError_small k) j hε

end BilateralAnchor.Cost
