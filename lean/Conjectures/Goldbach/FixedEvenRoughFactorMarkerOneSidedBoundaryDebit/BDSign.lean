import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BDData
open Finset Filter
open scoped Classical
namespace Debit
noncomputable section

variable {x n p q : ℕ}

lemma forbid_triangle (h : Context x n) (h₁ : (small x n).card = 3)
    (h₂ : pairs x n = (small x n).powersetCard 2) : False := by
  let V := small x n
  have hv : V ⊆ n.primeFactors := filter_subset _ _
  have hh (p : ℕ) (hp : p ∈ V) : V.erase p ∈ pairs x n := by
    rw [h₂]
    exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hp,h₁]⟩
  have ht : ρ + ν < t x (∏ p ∈ V,p) ∧ t x (∏ p ∈ V,p) ≤ 2*β := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < V.card by rw [h₁];decide)
    obtain ⟨_,hl,hu⟩ := mem_filter.mp (hh p hp)
    have hk : t x p ≤ β := (mem_filter.mp hp).2
    have hj := h.floor p (hv hp)
    rw [t_prod x hv,← sum_erase_add _ _ hp]
    exact ⟨add_lt_add_of_lt_of_le hl hj,by linarith⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hv).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨e,he⟩ := hd
  have hnp := Nat.zero_lt_of_lt h.hn
  have he' : e ∣ n := by rw [he];exact dvd_mul_left _ _
  have hep := Nat.pos_of_dvd_of_pos he' hnp
  have he₁ : e ≠ 1 := by
    intro hi
    rw [hi,mul_one] at he
    have hm := h.hl
    rw [he] at hm
    exact (not_lt_of_ge ht.2) hm
  obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd he₁
  have hpu := t_mono h.hx hp.pos (Nat.le_of_dvd hep hpe)
  have hnu := h.hu
  rw [he,t_mul x (factor_pos hv) hep] at hnu
  have hpV : p ∈ V := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hpe.trans he',hnp.ne'⟩, by
      have hl := ht.1
      norm_num [ρ,ν,β] at hl ⊢
      linarith⟩
  have hc : (V.erase p).card = 2 := by rw [card_erase_of_mem hpV,h₁]
  obtain ⟨q,r,hqr,hqr'⟩ := card_eq_two.mp hc
  have heV : V = {p,q,r} := by rw [← insert_erase hpV,hqr']
  have hpq : p ≠ q := by
    have hq : q ∈ V.erase p := by rw [hqr']; simp
    exact (mem_erase.mp hq).1.symm
  have hpr : p ≠ r := by
    have hr : r ∈ V.erase p := by rw [hqr']; simp
    exact (mem_erase.mp hr).1.symm
  have hi (i : ℕ) (hi : i ∈ V) (hpi : p ≠ i) : ({p,i}:Finset ℕ) ∈ pairs x n := by
    rw [h₂]
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hpV,singleton_subset_iff.mpr hi⟩,
      card_eq_two.mpr ⟨p,i,hpi,rfl⟩⟩
  apply pair_prod h (hi q (by rw [heV];simp) hpq) (hi r (by rw [heV];simp) hpr)
  rw [he,heV,prod_pair hpq,prod_pair hpr,prod_insert (by simp [hpq,hpr]),prod_pair hqr]
  rw [show p*q*(p*r) = p*(q*r)*p by ring]
  exact Nat.mul_dvd_mul_left _ hpe

theorem composite_sign (h : Context x n) (hv : (small x n).Nonempty) :
    W x n ≤ 0 := by
  have he : (pairs x n).card < (small x n).card := by
    by_contra! hle
    obtain ⟨h₁,h₂⟩ := triangle (pair_subset h) hv (intersect h) hle
    exact forbid_triangle h h₁ h₂
  have he' : ((pairs x n).card:ℝ)+1 ≤ (small x n).card := by exact_mod_cast he
  rw [W,one_card]
  linarith [Nat.cast_nonneg (α:=ℝ) (triples x n).card]

lemma large_iff (h : Context x n) (hv : ¬(small x n).Nonempty)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : β < t x p :=
  lt_of_not_ge fun hh => hv ⟨p,mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,(Nat.zero_lt_of_lt h.hn).ne'⟩,hh⟩⟩

theorem classification (h : Context x n) (hw : 0 < W x n) :
    W x n ≤ 1 ∧ (n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p*q = n ∧ β < t x p) := by
  have hv : ¬(small x n).Nonempty := fun hh => not_lt_of_ge (composite_sign h hh) hw
  have he : pairs x n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp (pair_subset h ha)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    exact hv ⟨i,h₁ hi⟩
  constructor
  · rw [W,he,card_empty,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α:=ℝ) (singles x n).card,
      Nat.cast_nonneg (α:=ℝ) (triples x n).card]
  by_cases hn : n.Prime
  · exact Or.inl hn
  right
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.hn.ne'
  have hi := large_iff h hv hp hd
  obtain ⟨e,he⟩ := hd
  have he₁ : e ≠ 1 := by intro hh;rw [hh,mul_one] at he;exact hn (he.symm ▸ hp)
  obtain ⟨q,hq,hqe⟩ := Nat.exists_prime_and_dvd he₁
  have hj := large_iff h hv hq (hqe.trans (show e ∣ n by rw [he];exact dvd_mul_left _ _))
  obtain ⟨d,hd⟩ := hqe
  rw [hd,← mul_assoc] at he
  have hd' : d = 1 := by
    by_contra hne
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hne
    have hdn : d ∣ n := by rw [he];exact dvd_mul_left _ _
    have h₀ := Nat.zero_lt_of_lt h.hn
    have hk := h.floor r (Nat.mem_primeFactors.mpr ⟨hr,hrd.trans hdn,h₀.ne'⟩)
    have hdp := Nat.pos_of_dvd_of_pos hdn h₀
    have hm := t_mono h.hx hr.pos (Nat.le_of_dvd hdp hrd)
    have hl := h.hu
    rw [he,t_mul x (Nat.mul_pos hp.pos hq.pos) hdp,t_mul x hp.pos hq.pos] at hl
    norm_num [ν,β] at hi hj hk
    linarith
  rw [hd',mul_one] at he
  rcases le_total p q with hle | hle
  · exact ⟨p,q,hp,hq,hle,he.symm,hi⟩
  · exact ⟨q,p,hq,hp,hle,(mul_comm _ _).trans he.symm,hj⟩

end
end Debit
