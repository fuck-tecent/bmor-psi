import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Pairing

/-! Label records for (10)--(11) of FareyMax. The third label determines
the selected divisor, which need not be constant within a row. -/

namespace Worst23.Records
open Finset

abbrev Record := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def third (r : Record) : ℕ := r.2.2.1

def divisor (r : Record) : ℕ := r.1.gcd (third r)

/-- All sextuples `(s,t,z,a,b,f)` from a row, without a gcd restriction. -/
def records (S : Finset ℕ) (C H : ℕ) : Finset Record :=
  (S ×ˢ S ×ˢ S ×ˢ Icc 1 H ×ˢ Icc 1 H ×ˢ Icc 1 (C*H)).filter
    fun ⟨s,t,z,a,b,f⟩ => a*s = b*t + f*z

def fibre (S : Finset ℕ) (C H z g : ℕ) : Finset Record :=
  (records S C H).filter fun r => third r = z ∧ divisor r = g

def selected (S : Finset ℕ) (C H : ℕ) (Z : Finset ℕ) (d : ℕ → ℕ) : Finset Record :=
  (records S C H).filter fun r => third r ∈ Z ∧ divisor r = d (third r)

def band (S : Finset ℕ) (C H j : ℕ) : Finset Record :=
  (records S C H).filter fun r => 2^j ≤ divisor r ∧ divisor r < 2*2^j

variable {S T : Finset ℕ} {A C H M z g τ : ℕ}

theorem mem_records {s t a b f : ℕ} : (s,t,z,a,b,f) ∈ records S C H ↔
    (s ∈ S ∧ t ∈ S ∧ z ∈ S ∧ a ∈ Icc 1 H ∧ b ∈ Icc 1 H ∧ f ∈ Icc 1 (C*H)) ∧
      a*s = b*t + f*z := by
  simp only [records, mem_filter, mem_product]

/-- Forgetting the labels and coefficients recovers each directed product
pair, even when a product has more than one factorization. -/
theorem pairs_le_fibre (hz : z ∈ S) (hz' : 0 < z) (hT : T ⊆ S)
    (hb : ∀ s ∈ T, s ≤ C*z) (hd : ∀ s ∈ T, s.gcd z = g) :
    (pairs z (products H T)).card ≤ (fibre S C H z g).card := by
  apply card_le_card_of_surjOn (fun ⟨s,t,_,a,b,_⟩ => (a*s,b*t))
  intro p hp
  obtain ⟨a,ha,b,hb',s,hs,t,ht,f,hf,he,he'⟩ := get_record hz' hb hp
  exact ⟨(s,t,z,a,b,f), mem_filter.mpr ⟨mem_records.mpr
    ⟨⟨hT hs,hT ht,hz,ha,hb',hf⟩,he'⟩,rfl,hd s hs⟩, he.symm⟩

private theorem shrink {X Y k u : ℕ} (h : X ≤ Y) (hy : g*Y^2 ≤ k*Y + u) :
    g*X^2 ≤ k*X + u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rcases le_total (g*X) k with hk | hk
  · nlinarith only [Nat.mul_le_mul_right X hk, Nat.zero_le u]
  · nlinarith only [hy, Nat.mul_le_mul_right t hk, Nat.zero_le (g*X*t), Nat.zero_le (g*t^2)]

/-- The finite bound at a single third mark, retaining the diagonal error.
`τ` bounds divisor counts of labels and their amplified products. -/
theorem fixed_lower (hA : 0 < A) (hs : ∀ s ∈ S, A ≤ s ∧ s ≤ C*A)
    (hM : M ≤ S.card) (ht : ∀ n ∈ S ∪ products H S, n.divisors.card ≤ τ) (hz : z ∈ S) :
    ∃ g ∈ z.divisors, g*(H*M)^2 ≤ z*τ^2*(H*M) + 2*z*τ^4*(fibre S C H z g).card := by
  have hz' := hA.trans_le (hs z hz).1
  obtain ⟨g,hg,T,hT,hcard,hd⟩ := gcd_class S hz'
  refine ⟨g,hg,?_⟩
  have hb (s : ℕ) (h : s ∈ T) : s ≤ C*z :=
    (hs s (hT h)).2.trans (Nat.mul_le_mul_left C (hs z hz).1)
  have hp (n) (hn : n ∈ products H T) : g ∣ n := by
    obtain ⟨⟨a,s⟩,ha,rfl⟩ := mem_image.mp hn
    rw [← hd s (mem_product.mp ha).2]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) a
  have hcount : H*M ≤ (products H T).card*τ^2 := by
    have hprod := products_size H T (τ := τ) (fun s h => hA.trans_le (hs s (hT h)).1) (by
      intro n hn
      obtain ⟨⟨a,s⟩,ha,rfl⟩ := mem_image.mp hn
      obtain ⟨ha,hs'⟩ := mem_product.mp ha
      exact ht _ (mem_union_right _ (mem_image.mpr ⟨(a,s),mem_product.mpr ⟨ha,hT hs'⟩,rfl⟩)))
    calc
      _ ≤ H*(τ*T.card) := Nat.mul_le_mul_left H
        ((hM.trans hcard).trans (Nat.mul_le_mul_right _ (ht z (mem_union_left _ hz))))
      _ = H*T.card*τ := by ring
      _ ≤ _ := by simpa only [sq, mul_assoc] using Nat.mul_le_mul_right τ hprod
  have hdv := (Nat.mem_divisors.mp hg).1
  have hpair := pairs_lower hz' hdv hp
  have hrec := pairs_le_fibre (H := H) hz hz' hT hb hd
  apply shrink hcount
  calc
    _ = g*(products H T).card^2*τ^4 := by ring
    _ ≤ g*((z/g)*((products H T).card + 2*(fibre S C H z g).card))*τ^4 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hpair.trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hrec) _))))
    _ = _ := by rw [← mul_assoc g, Nat.mul_div_cancel' hdv]; ring

theorem card_selected (S : Finset ℕ) (C H : ℕ) (Z : Finset ℕ) (d : ℕ → ℕ) :
    (selected S C H Z d).card = ∑ z ∈ Z, (fibre S C H z (d z)).card := by
  rw [card_eq_sum_card_fiberwise (s := selected S C H Z d) (t := Z) (f := third)
    (fun _ h => (mem_filter.mp h).2.1)]
  refine sum_congr rfl fun z hz => congrArg Finset.card ?_
  ext r
  simp only [selected, fibre, mem_filter]
  by_cases h : third r = z <;> simp [h,hz]

/-- A single choice function works for every restriction of the third
marks. In particular one may group them by divisor size *after* selection. -/
theorem row_lower (hA : 0 < A) (hs : ∀ s ∈ S, A ≤ s ∧ s ≤ C*A)
    (hM : M ≤ S.card) (ht : ∀ n ∈ S ∪ products H S, n.divisors.card ≤ τ)
    (hlarge : 2*(C*A)*τ^2 ≤ H*M) :
    ∃ d : ℕ → ℕ, (∀ z ∈ S, d z ∈ z.divisors) ∧ ∀ Z ⊆ S,
      (∑ z ∈ Z, d z)*(H*M)^2 ≤ 4*(C*A)*τ^4*(selected S C H Z d).card := by
  have hlocal (z : ℕ) (hz : z ∈ S) : ∃ g ∈ z.divisors,
      g*(H*M)^2 ≤ 4*(C*A)*τ^4*(fibre S C H z g).card := by
    obtain ⟨g,hg,h⟩ := fixed_lower hA hs hM ht hz
    refine ⟨g,hg,?_⟩
    have hdiag : 2*z*τ^2*(H*M) ≤ g*(H*M)^2 := calc
      _ ≤ 2*(C*A)*τ^2*(H*M) := by gcongr; exact (hs z hz).2
      _ ≤ H*M*(H*M) := Nat.mul_le_mul_right _ hlarge
      _ ≤ _ := by rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_divisors hg)
    calc
      _ ≤ 4*z*τ^4*(fibre S C H z g).card := by linarith only [h,hdiag]
      _ ≤ _ := by gcongr; exact (hs z hz).2
  choose! d hd hcount using hlocal
  refine ⟨d,hd,?_⟩
  intro Z hZ
  rw [card_selected, sum_mul, mul_sum]
  exact sum_le_sum fun z hz => hcount z (hZ hz)

theorem records_lower (hA : 0 < A) (hs : ∀ s ∈ S, A ≤ s ∧ s ≤ C*A)
    (ht : ∀ n ∈ S ∪ products H S, n.divisors.card ≤ τ)
    (hlarge : 2*(C*A)*τ^2 ≤ H*S.card) :
    S.card*(H*S.card)^2 ≤ 4*(C*A)*τ^4*(records S C H).card := by
  obtain ⟨d,hd,h⟩ := row_lower hA hs le_rfl ht hlarge
  have hc : S.card ≤ ∑ z ∈ S, d z := by
    rw [card_eq_sum_ones S]
    exact sum_le_sum fun z hz => Nat.pos_of_mem_divisors (hd z hz)
  exact ((Nat.mul_le_mul_right _ hc).trans (h S (by rfl))).trans
    (Nat.mul_le_mul_left _ (card_filter_le ..))

private theorem band_of_log {j : ℕ} (hg : 0 < g) (hj : Nat.log 2 g = j) :
    2^j ≤ g ∧ g < 2*2^j := by
  subst j
  refine ⟨Nat.pow_log_le_self 2 hg.ne',?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- Finite form of (11), counting a record once per realizing row. Only
the size band is shared across rows, at a loss of `log 2 (C*A) + 1`. -/
theorem dyadic_rows_lower {ι : Type*} (I : Finset ι) (S : ι → Finset ℕ)
    (hA : 0 < A) (hs : ∀ i ∈ I, ∀ s ∈ S i, A ≤ s ∧ s ≤ C*A)
    (hM : ∀ i ∈ I, M ≤ (S i).card)
    (ht : ∀ i ∈ I, ∀ n ∈ S i ∪ products H (S i), n.divisors.card ≤ τ)
    (hlarge : 2*(C*A)*τ^2 ≤ H*M) :
    ∃ j ≤ Nat.log 2 (C*A), I.card*M*2^j*(H*M)^2 ≤
      (Nat.log 2 (C*A)+1)*(4*(C*A)*τ^4)*(∑ i ∈ I, (band (S i) C H j).card) := by
  choose! d hd hcount using fun i hi => row_lower hA (hs i hi) (hM i hi) (ht i hi) hlarge
  let B (i : ι) (j : ℕ) := (S i).filter fun z => Nat.log 2 (d i z) = j
  let K := Nat.log 2 (C*A) + 1
  have hpart (i) (hi : i ∈ I) : (S i).card = ∑ j ∈ range K, (B i j).card := by
    apply card_eq_sum_card_fiberwise (f := fun z => Nat.log 2 (d i z))
    intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right ((Nat.divisor_le (hd i hi z hz)).trans (hs i hi z hz).2)))
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range K) (fun j => ∑ i ∈ I, (B i j).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
  have hsize : I.card*M ≤ K*(∑ i ∈ I, (B i j).card) := calc
    _ = ∑ _i ∈ I, M := by simp
    _ ≤ ∑ i ∈ I, (S i).card := sum_le_sum hM
    _ = ∑ i ∈ I, ∑ k ∈ range K, (B i k).card := sum_congr rfl hpart
    _ = ∑ k ∈ range K, ∑ i ∈ I, (B i k).card := sum_comm
    _ ≤ ∑ _k ∈ range K, ∑ i ∈ I, (B i j).card := sum_le_sum hmax
    _ = _ := by simp
  have hrow (i) (hi : i ∈ I) : (B i j).card*2^j*(H*M)^2 ≤
      4*(C*A)*τ^4*(band (S i) C H j).card := by
    have hb (z) (hz : z ∈ B i j) : 2^j ≤ d i z ∧ d i z < 2*2^j :=
      band_of_log (Nat.pos_of_mem_divisors (hd i hi z (mem_filter.mp hz).1)) (mem_filter.mp hz).2
    have hc : (B i j).card*2^j ≤ ∑ z ∈ B i j, d i z := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun z hz => (hb z hz).1
    refine ((Nat.mul_le_mul_right _ hc).trans (hcount i hi (B i j) (filter_subset ..))).trans
      (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro r hr
    obtain ⟨hr,hz,he⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hr,he.symm ▸ hb _ hz⟩
  calc
    _ ≤ K*(∑ i ∈ I, (B i j).card)*2^j*(H*M)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)
    _ = K*(∑ i ∈ I, (B i j).card*2^j*(H*M)^2) := by rw [← sum_mul, ← sum_mul]; ring
    _ ≤ K*(∑ i ∈ I, 4*(C*A)*τ^4*(band (S i) C H j).card) :=
      Nat.mul_le_mul_left _ (sum_le_sum hrow)
    _ = _ := by rw [← mul_sum, ← mul_assoc]


end Worst23.Records
