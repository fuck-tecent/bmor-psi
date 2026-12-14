import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JCol
open Real Finset JordanPeel Filter Chebyshev
open scoped Classical
noncomputable section
namespace JT
variable {x p q r : ℕ}

lemma mn (hp : p∈P x r) : 1 ≤ m x r := by
  unfold m
  exact_mod_cast card_pos.mpr ⟨p,hp⟩
lemma qmem (hp : p∈P x r) (hq : q∈(P x r).erase p) : q∈nbr p := by
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  obtain ⟨_,ha,hb⟩ := prime_mem hp
  obtain ⟨hu,hc,hd⟩ := prime_mem hq
  exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_Icc.mpr ⟨hu.two_le,Nat.le_floor
    (by linarith)⟩,hu,by linarith⟩⟩

lemma row_cost (hr : 1≤r) (hp : p∈P x r) :
    theta (X x r) - theta (X x r/2) ≤ m x r * log (2*p) := by
  have hx : X x r ≤ x := div_le_self (by positivity) (by exact_mod_cast hr)
  have hx0 : 0≤X x r := by unfold X; positivity
  have hs : ⌊X x r/2⌋₊.primesLE ⊆ ⌊X x r⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have ht : ⌊X x r⌋₊.primesLE \ ⌊X x r/2⌋₊.primesLE ⊆ P x r := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    have h5 := (Nat.cast_le.mpr h3).trans (Nat.floor_le hx0)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h4.two_le,Nat.cast_le (α:=ℝ) |>.mp (h5.trans hx)⟩,h4,?_,h5⟩
    exact lt_of_not_ge (fun h => h2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,h4⟩))
  rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,←sum_sdiff hs,add_sub_cancel_right]
  apply le_trans (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => log_natCast_nonneg i))
  unfold m
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  have hl := (prime_mem hp).2.1
  exact log_le_log (Nat.cast_pos.mpr (prime_mem hi).1.pos)
    ((prime_mem hi).2.2.trans (by linarith))

lemma mass_large (hr : 1≤r) (hp : p∈P x r) (h0 : 16≤(p:ℝ))
    (hh : X x r/4≤theta (X x r) - theta (X x r/2)) :
    mass p ≤ (1+8*cA)*m x r := by
  have ha : (p:ℝ)/4 ≤ m x r * log (2*p) :=
    (div_le_div_of_nonneg_right (prime_mem hp).2.2 (by norm_num)).trans (hh.trans (row_cost hr hp))
  apply (dyadic (prime_mem hp).1 h0).trans
  rw [add_mul,one_mul]
  apply add_le_add (mn hp)
  rw [div_le_iff₀ (log_pos (by linarith : 1<(2:ℝ)*p))]
  linarith only [mul_le_mul_of_nonneg_left ha ca_pos.le]

lemma compare : ∃ C : ℝ, 0<C ∧ ∀ x r p : ℕ, 1≤r → p∈P x r → mass p ≤ C*m x r := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 theta_gap
  let L := ⌊max 16 a⌋₊
  let b := ∑ i∈Icc 1 L, mass i
  have hh (i : ℕ) : 0 ≤ mass i := zero_le_one.trans (one_mass i)
  have hb : 0≤b := sum_nonneg fun _ _ => hh _
  refine ⟨1+8*cA+b,by have := ca_pos; positivity,?_⟩
  intro x r p hr hp
  have hm := mn hp
  by_cases h : max 16 a≤(p:ℝ)
  · exact (mass_large hr hp ((le_max_left _ _).trans h)
      (ha _ ((le_max_right _ _).trans (h.trans (prime_mem hp).2.2)))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (zero_le_one.trans hm))
  have hv : mass p ≤ b := single_le_sum (f:=mass) (fun i _ => hh i)
    (mem_Icc.mpr ⟨(prime_mem hp).1.pos,Nat.le_floor (le_of_not_ge h)⟩)
  exact hv.trans ((le_mul_of_one_le_right hb hm).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by have := ca_pos; positivity)) (zero_le_one.trans hm)))

end JT
