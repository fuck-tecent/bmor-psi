import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Repetitions

/-! Integer parameters for the common lower and upper records. -/
namespace Worst23
open Finset WnqmGoldbach19 WnqmGoldbach19.Boxes WnqmGoldbach19.Sample
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {N A B D H j L M : ℕ} {X K V : ℝ} {Q S T I : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))}

structure Params (N : ℕ) (K : ℝ) (A D M H : ℕ) : Prop where
  hp : 0 < H
  lower : 2*(stretch*A)*⌊K⌋₊^2 ≤ H*M
  upper : (H:ℝ)*M ≤ K^5*A
  level : 2*((stretch*H)*(stretch*A)) ≤ N^4
  grid : D ≤ N^4

set_option maxRecDepth 4096 in
theorem Table.params (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) (sel : Dyad.Selection θ Q S B D L M T I) :
    ∃ H : ℕ, Params N K A D M H := by
  have hm := sel.rows.pos
  have hA := h.ap
  have hx := rd.xp
  have hk := rd.kp
  have hc : 0 < stretch := by unfold stretch; positivity
  have hk1 : 1 ≤ K := by linarith only [rd.k2]
  have h3 : 3 ≤ K := le_trans (by norm_num) rd.big
  let z := 2*((stretch:ℝ)*A)*K^2/M
  let H := ⌈z⌉₊
  have hz : 0 < z := by unfold z; positivity
  have hh : 0 < H := Nat.ceil_pos.mpr hz
  have hlo : 2*((stretch:ℝ)*A)*K^2 ≤ (H:ℝ)*M :=
    (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mp (Nat.le_ceil z)
  have hmax : (M:ℝ) ≤ (stretch:ℝ)*A := by exact_mod_cast sel.M_le.trans h.card_labels
  have hhi : (H:ℝ)*M ≤ K^5*A := by
    have ht : (H:ℝ)*M < (z+1)*M := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hz.le) (by positivity)
    rw [add_mul,one_mul,show z*(M:ℝ) = 2*((stretch:ℝ)*A)*K^2 by
      unfold z; exact div_mul_cancel₀ _ (by positivity)] at ht
    have ht' : (stretch:ℝ)*A ≤ (stretch:ℝ)*A*K^2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk1)
    calc
      _ ≤ 3*((stretch:ℝ)*A)*K^2 := by linarith only [ht,ht',hmax]
      _ ≤ K*(K*A)*K^2 := by gcongr; exact rd.const_le
      _ = K^4*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1 (by norm_num)) (by positivity)
  refine ⟨H,hh,?_,hhi,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    apply le_trans _ hlo
    simpa only [stretch,Nat.cast_pow,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le hk.le) 2) (by positivity : 0 ≤ 2*((stretch:ℝ)*A))
  · have ha : (A:ℝ) ≤ X := h.broad.short.trans (Real.rpow_le_self_of_one_le rd.base (by norm_num))
    have h5 : K^5 ≤ X := (pow_le_pow_right₀ hk1 (by norm_num : 5 ≤ 256)).trans rd.small
    have hH : (H:ℝ) ≤ X^2 := by
      rw [sq]
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hm)).trans
        (hhi.trans (mul_le_mul h5 ha (Nat.cast_nonneg _) hx.le))
    have hcx := rd.const_le.trans rd.huge
    have hx2 := rd.k2.trans rd.huge
    apply rd.up_to
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ X*((X*X^2)*(X*X)) := by gcongr
      _ = X^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ rd.base (by norm_num)
  · have hb : (B:ℝ) ≤ 4*X^2 := (le_mul_of_one_le_left (Nat.cast_nonneg _) h.broad.a).trans h.broad.rect
    have hd : (4096:ℝ) ≤ X := le_trans (by norm_num) (rd.big.trans rd.huge)
    apply rd.up_to
    rw [he]
    push_cast
    calc
      _ ≤ 4096*X^2 := by linarith only [hb]
      _ ≤ X*X^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ = X^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ rd.base (by norm_num)

theorem Params.label_bound (p : Params N K A D M H) : stretch*A ≤ N^4 := by
  have h1 : 1 ≤ stretch*H := Nat.mul_pos (by unfold stretch; positivity) p.hp
  exact (Nat.le_mul_of_pos_left _ h1).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans p.level)

theorem Params.divisor (_p : Params N K A D M H) (rd : Budget N X K) {n : ℕ}
    (hn : n ≤ N^4) : n.divisors.card ≤ ⌊K⌋₊ := Nat.le_floor (rd.divs _ hn)

theorem Params.product (p : Params N K A D M H) (rd : Budget N X K)
    (h : Table X K Q θ V A B S) (a : ℕ) (ha : a ∈ Icc 1 H) (s : ℕ) (hs : s ∈ S)
    (u : ℕ) (hu : u ≤ a*s) : u.divisors.card ≤ ⌊K⌋₊ := by
  apply p.divisor rd
  have hh : a ≤ stretch*H := (mem_Icc.mp ha).2.trans
    (Nat.le_mul_of_pos_left _ (by unfold stretch; positivity))
  exact (hu.trans (Nat.mul_le_mul hh (h.labels s hs).2)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans p.level)

private theorem union_pos (I : Finset ℕ) (U : ℕ → Finset Complete.GridRecord)
    (h : 0 < raw I U) : 0 < (I.biUnion U).card := by
  obtain ⟨i,hi,hp⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt h : (∑ i ∈ I, (U i).card) ≠ 0)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hp)
  exact card_pos.mpr ⟨x,mem_biUnion.mpr ⟨i,hi,hx⟩⟩

set_option maxRecDepth 4096 in
theorem Table.tally (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) (sel : Dyad.Selection θ Q S B D L M T I) (p : Params N K A D M H) :
    ∃ j : ℕ, let U := row θ S T D H j
      Ledger.Tally X K A B Q.card (Q.card*V^2) T.card L I.card M H (2^j)
        (I.biUnion U).card (raw I U) := by
  let W := fun i => Dyad.marks θ S D T i
  have hu := sel.rows.subset
  have hm (i) (hi : i ∈ I) : M ≤ (W i).card := (sel.rows.bounds hi).1
  have hs (i) (_ : i ∈ I) (s) (hw : s ∈ W i) : A ≤ s ∧ s ≤ stretch*A :=
    h.labels _ (mem_filter.mp hw).1
  have ht (i) (_ : i ∈ I) (n) (hn : n ∈ W i ∪ products H (W i)) : n.divisors.card ≤ ⌊K⌋₊ := by
    rcases mem_union.mp hn with hn|hn
    · exact p.divisor rd.toBudget ((h.labels _ (mem_filter.mp hn).1).2.trans p.label_bound)
    obtain ⟨⟨a,s⟩,hw,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hb⟩ := mem_product.mp hw
    exact p.product rd.toBudget h a ha s (mem_filter.mp hb).1 _ le_rfl
  obtain ⟨j,_,hl⟩ := Records.dyadic_rows_lower I W h.ap hs hm ht p.lower
  let U := row θ S T D H j
  have hraw : (∑ i ∈ I, (Records.band (W i) stretch H j).card) = raw I U := by
    exact sum_congr rfl fun i hi => (h.row_card rd he (hu hi)).symm
  rw [hraw] at hl
  have hpos : 0 < raw I U := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (by have := sel.rows.pos; have := sel.rows.nonempty; have := p.hp;
        have := card_pos.mpr sel.rows.nonempty; positivity) hl)
  refine ⟨j,h.population rd he sel,Nat.cast_pos.mpr p.hp,p.upper,
    one_le_pow₀ (by norm_num),Nat.cast_pos.mpr hpos,Nat.cast_pos.mpr (union_pos I U hpos),?_⟩
  have hk := rd.kp
  have hcost : (depth (stretch*A):ℝ) * (4*((stretch:ℝ)*A)*(⌊K⌋₊:ℝ)^4) ≤ K^7*A := by
    have h4 : 4 ≤ K := le_trans (by norm_num) rd.big
    calc
      _ ≤ K * (K*(K*A)*K^4) := by
        gcongr
        · exact rd.logs _ p.label_bound
        · exact rd.const_le
        · exact Nat.floor_le hk.le
      _ = _ := by ring
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hl
  simp only [depth,stretch,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow] at hh hcost
  exact hh.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _))


end Worst23
