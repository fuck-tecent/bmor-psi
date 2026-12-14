import Conjectures.Goldbach.WorstNumeratorQuadraticMean.ShortGroup
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Cells
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Ledger
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Packing

/-! A common set of observations throughout the box, orbit and cell estimates. -/

namespace Worst23
open AddCircle Finset WnqmGoldbach19 WnqmGoldbach19.Boxes WnqmGoldbach19.Collision WnqmGoldbach19.Sample
open Target

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxRecDepth 4096 in
structure Budget (N : ℕ) (X K : ℝ) : Prop where
  base : 1 ≤ X
  scale : X^2 = N
  big : 2^200 ≤ K
  small : K^256 ≤ X
  logs : ∀ i : ℕ, i ≤ N^4 → (depth i:ℝ) ≤ K
  divs : ∀ i : ℕ, i ≤ N^4 → (i.divisors.card:ℝ) ≤ K

set_option maxRecDepth 4096 in
structure Ready (N : ℕ) (X K : ℝ) (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ) : Prop
    extends Budget N X K, Layer N Q θ V where
  folded : Orbit.Folded Q θ X (K*X^(1/6:ℝ))
  excess : K^100 * X^(23/6:ℝ) < (Q.card:ℝ)*V^2

variable {N A B j : ℕ} {X K V : ℝ} {Q S : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))} {s : Shape (4*N) j}

set_option maxRecDepth 4096 in
theorem Budget.xp (h : Budget N X K) : 0 < X := zero_lt_one.trans_le h.base
set_option maxRecDepth 4096 in
theorem Budget.k2 (h : Budget N X K) : 2 ≤ K := le_trans (by norm_num) h.big
set_option maxRecDepth 4096 in
theorem Budget.kp (h : Budget N X K) : 0 < K := lt_of_lt_of_le (by norm_num) h.k2
set_option maxRecDepth 4096 in
theorem Budget.xeq (h : Budget N X K) : Real.sqrt N = X := by
  rw [← h.scale,Real.sqrt_sq h.xp.le]
set_option maxRecDepth 4096 in
theorem Budget.huge (h : Budget N X K) : K ≤ X :=
  le_trans (le_self_pow₀ (by linarith only [h.k2] : 1 ≤ K) (by decide)) h.small

set_option maxRecDepth 4096 in
theorem Ready.orders (h : Ready N X K Q θ V) (i : ℕ) (hi : i ∈ Q) :
    addOrderOf (θ i) = i ∧ X/2 ≤ (i:ℝ) ∧ (i:ℝ) ≤ X := by
  rw [← h.xeq]
  exact ⟨h.order hi,(h.band hi).2⟩

set_option maxRecDepth 4096 in
theorem Ready.size (h : Ready N X K Q θ V) : (Q.card:ℝ) ≤ X := by
  simpa only [← Real.sqrt_eq_rpow,h.xeq] using Target.card_le h.subset

set_option maxRecDepth 4096 in
theorem Ready.vsq (h : Ready N X K Q θ V) : X^(17/6:ℝ) ≤ V^2 := by
  have hu := pow_le_pow_left₀ (by positivity) h.threshold 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N),← h.scale,
    ← Real.rpow_natCast_mul h.xp.le] at hu
  norm_num at hu
  exact hu

set_option maxRecDepth 4096 in
structure Table (X K : ℝ) (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ)
    (A B : ℕ) (S : Finset ℕ) : Prop where
  broad : Ledger.Broad X K A B Q.card (Q.card*V^2)
  narrow : X^(25/18:ℝ) < B
  labels : ∀ i ∈ S, A ≤ i ∧ i ≤ 2^80*A
  count : ((Q.card:ℝ)*V)^2 ≤ K * (B:ℝ)^2 * closePairs (Q ×ˢ S) (fun p => p.2 • θ p.1) B

set_option maxRecDepth 4096 in
private theorem make_broad (h : Ready N X K Q θ V) (hh : HardBox.Selected N Q θ V j s)
    (T : Finset (Part j)) (hl : (length s:ℝ) ≤ (mass s T:ℝ)^4)
    (hw : (mass s T:ℝ) ≤ (N:ℝ)^(2/5:ℝ)) :
    Ledger.Broad X K (mass s T) (groupEnd N s T) Q.card (Q.card*V^2) := by
  obtain ⟨hb,hu,hp⟩ := hh.limits T
  have ha : 0 < (mass s T:ℝ) := Nat.cast_pos.mpr (mass_pos s T)
  refine ⟨h.base,h.k2,h.small,by exact_mod_cast mass_pos s T,
    by exact_mod_cast (mass_pos s Tᶜ).trans_le hb,Nat.cast_pos.mpr (card_pos.mpr h.nonempty),
    h.size,?_,?_,?_,h.excess⟩
  · rw [h.scale,mul_comm]
    exact_mod_cast hp
  · rw [← h.scale,← Real.rpow_natCast_mul h.xp.le] at hw
    norm_num at hw
    exact hw
  · have hc : (mass s Tᶜ:ℝ) ≤ (mass s T:ℝ)^3 := by
      apply le_of_mul_le_mul_left _ ha
      rw [← Nat.cast_mul,mass_split,← pow_succ']
      exact hl
    apply (Nat.cast_le.mpr hu).trans
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul (le_trans (by norm_num) h.big) hc (Nat.cast_nonneg _) h.kp.le

/- Narrow the original box using the same angles and the exact same count
that will be binned. No new analytic assumption is used. -/
set_option maxRecDepth 4096 in
theorem Ready.table (h : Ready N X K Q θ V) (hh : HardBox.Selected N Q θ V j s)
    (T : Finset (Part j)) (hl : (length s:ℝ) ≤ (mass s T:ℝ)^4)
    (hw : (mass s T:ℝ) ≤ (N:ℝ)^(2/5:ℝ))
    (hE : ((Q.card:ℝ)*V)^2 ≤ K * (groupEnd N s T:ℝ)^2 *
      closePairs (Q ×ˢ groupShort N s T) (fun p => p.2 • θ p.1) (groupEnd N s T)) :
    Table X K Q θ V (mass s T) (groupEnd N s T) (groupShort N s T) := by
  have hB := make_broad h hh T hl hw
  refine ⟨hB,?_,fun i hi => ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (min_le_right ..)⟩,hE⟩
  obtain ⟨Z,hz,hup,hlo⟩ := hB.amplifier
  have hx := h.xp
  have hk := h.kp
  have hdiag : 2*(8192*K*(groupEnd N s T:ℝ)*(groupHeight s T*Z)^2) ≤ V^2 := by
    apply le_trans _ (hup.trans h.vsq)
    rw [groupHeight, mul_assoc ((2:ℝ)^80), mul_pow]
    have he : 2*8192*((2:ℝ)^80)^2 ≤ K := le_trans (by norm_num) h.big
    linarith only [mul_le_mul_of_nonneg_right he (by positivity :
      0 ≤ K*(groupEnd N s T:ℝ)*((mass s T:ℝ)*Z)^2)]
  have ho := Orbit.grouped_orbit T hx h.scale (by norm_num : (0:ℝ) < 2) (by positivity)
    h.folded h.orders h.nonempty hh.upper hz hk.le hE hdiag
  apply hB.price (Nat.cast_pos.mpr hz) hlo
  apply ho.trans
  have he : 5242880*((2:ℝ)^80)^2 ≤ K := le_trans (by norm_num) h.big
  unfold groupHeight
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ K^2 * (groupEnd N s T:ℝ) * ((mass s T:ℝ)*Z)^2 * X^(1/6:ℝ))]


abbrev stretch : ℕ := 2^80

set_option maxRecDepth 4096 in
theorem Budget.const_le (h : Budget N X K) : (stretch:ℝ) ≤ K := by
  apply le_trans _ h.big
  unfold stretch
  push_cast
  norm_num

set_option maxRecDepth 4096 in
theorem Budget.up_to (h : Budget N X K) {i : ℕ} (hi : (i:ℝ) ≤ X^8) : i ≤ N^4 := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,← h.scale,← pow_mul]
  exact hi

set_option maxRecDepth 4096 in
theorem Table.sizes (h : Table X K Q θ V A B S) :
    2*(K*(A:ℝ)) < X ∧ X < B ∧ 6*(K*(A:ℝ))^2 < B := by
  have hx := zero_lt_one.trans_le h.broad.x
  have ha := zero_lt_one.trans_le h.broad.a
  have hk : 0 < K := by linarith only [h.broad.k]
  have hb := zero_lt_one.trans_le h.broad.b
  have hk2 := Real.log_le_log (by norm_num) h.broad.k
  have h6 := Real.log_le_log (by norm_num : (0:ℝ)<6) (by norm_num : (6:ℝ) ≤ 2^3)
  have hk0 := Real.log_pos (by linarith only [h.broad.k] : 1 < K)
  have hh := Real.log_le_log (by positivity) h.broad.small
  have hr := Real.log_le_log (by positivity) h.broad.rect
  have hu := Real.log_lt_log (by positivity) h.narrow
  rw [show (4:ℝ) = 2^2 by norm_num] at hr
  simp (disch:=positivity) only [Real.log_mul,Real.log_pow,Real.log_rpow,Nat.cast_ofNat] at hr hu hh h6
  refine ⟨?_,?_,?_⟩ <;> apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp <;>
    (try simp (disch:=positivity) only [Real.log_mul,Real.log_pow,Nat.cast_ofNat]) <;>
    linarith only [h6,hk0,hk2,hh,hr,hu]

set_option maxRecDepth 4096 in
theorem Table.ap (h : Table X K Q θ V A B S) : 0 < A := by exact_mod_cast h.broad.a
set_option maxRecDepth 4096 in
theorem Table.bp (h : Table X K Q θ V A B S) : 0 < B := by exact_mod_cast h.broad.b

set_option maxRecDepth 4096 in
theorem Table.card_labels (h : Table X K Q θ V A B S) : S.card ≤ stretch*A := by
  have hs : S ⊆ Icc 1 (stretch*A) := fun i hi =>
    mem_Icc.mpr ⟨h.ap.trans_le (h.labels i hi).1,(h.labels i hi).2⟩
  simpa using card_le_card hs

set_option maxRecDepth 4096 in
theorem Table.tiny (h : Table X K Q θ V A B S) (b : Budget N X K) :
    (↑(stretch*A : ℕ):ℝ) < X/2 := by
  rw [Nat.cast_mul,lt_div_iff₀ (by norm_num)]
  linarith only [h.sizes.1,mul_le_mul_of_nonneg_right b.const_le (Nat.cast_nonneg A)]

set_option maxRecDepth 4096 in
theorem Table.short_lt (h : Table X K Q θ V A B S) (hd : Ready N X K Q θ V)
    {i s : ℕ} (hi : i ∈ Q) (hs : s ∈ S) : s < i := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  exact lt_of_lt_of_le ((Nat.cast_le.mpr (h.labels s hs).2).trans_lt (h.tiny hd.toBudget))
    (hd.orders _ hi).2.1

variable {D L M : ℕ} {T I : Finset ℕ}

set_option maxRecDepth 4096 in
theorem Table.row_inj (h : Table X K Q θ V A B S) (hd : Ready N X K Q θ V)
    (he : D = 1024*B) (i : ℕ) (hi : i ∈ Q) :
    Set.InjOn (fun s : ℕ => cell D (s • θ i)) S := by
  have hb := h.bp
  have hD : 0 < D := by omega
  have hdx : X < (D:ℝ) := h.sizes.2.1.trans_le (Nat.cast_le.mpr (by omega))
  intro u hu v hv heq
  have h1 := h.short_lt hd hi hu
  have h2 := h.short_lt hd hi hv
  have ho := hd.order hi
  apply nsmul_injOn_Iio_addOrderOf (x:=θ i)
  · rwa [Set.mem_Iio,ho]
  · rwa [Set.mem_Iio,ho]
  by_contra hne
  have hz0 : i • θ i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp ho.dvd
  have hz : addOrderOf (u • θ i - v • θ i) ∣ i := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_sub,smul_comm i,smul_comm i v,
      hz0,smul_zero,smul_zero,sub_self]
  have hip := (hd.band hi).1
  have hh := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hz hip)) (sub_ne_zero.mpr hne)
  rw [nsmul_eq_mul] at hh
  have hd' := ((Nat.cast_le.mpr (Nat.le_of_dvd hip hz)).trans (hd.orders i hi).2.2).trans hdx.le
  exact (cell_close hD heq).not_ge ((div_le_iff₀' (by positivity : (0:ℝ) < D)).mpr
    (hh.trans (mul_le_mul_of_nonneg_right hd' (norm_nonneg _))))

set_option maxRecDepth 4096 in
theorem Table.occupancy (h : Table X K Q θ V A B S) (hd : Ready N X K Q θ V)
    (he : D = 1024*B) (sel : Dyad.Selection θ Q S B D L M T I) :
    (L:ℝ)*B ≤ K*X^2 := by
  obtain ⟨a,heq,ha⟩ := hd.rational
  have hb := h.bp
  have hD : 0 < D := by omega
  have hx := hd.xp
  have hc : (L:ℝ) ≤ ↑(stretch*A:ℕ) + 4*(1/(B:ℝ))*X^2 := by
    apply sel.L_le
    intro y _
    apply packing (a:=a) (z:=center D y) hx (by positivity)
    · intro p hp
      obtain ⟨hi,hs⟩ := mem_product.mp (mem_filter.mp hp).1
      exact ⟨h.ap.trans_le (h.labels _ hs).1,(h.labels _ hs).2,h.short_lt hd hi hs,
        (hd.orders _ hi).2.2,(ha _ hi).2⟩
    intro p hp
    have hy := (mem_filter.mp hp).2
    rw [← hy,ratImage,← heq]
    have hu : (B:ℝ) ≤ 2*D := by exact_mod_cast (show B ≤ 2*D by omega)
    exact (center_close hD _).trans (one_div_le_one_div_of_le (by positivity) hu)
  apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans
  rw [Nat.cast_mul,add_mul,mul_assoc (stretch:ℝ),show 4 * (1/(B:ℝ))*X^2 * B = 4*X^2 by field_simp]
  have hconst : 4*(stretch:ℝ)+4 ≤ K := by
    apply le_trans _ hd.big
    unfold stretch
    push_cast
    norm_num
  linarith only [mul_le_mul_of_nonneg_left h.broad.rect (Nat.cast_nonneg stretch),
    mul_le_mul_of_nonneg_right hconst (sq_nonneg X)]

set_option maxRecDepth 4096 in
theorem Table.population (h : Table X K Q θ V A B S) (hd : Ready N X K Q θ V)
    (he : D = 1024*B) (sel : Dyad.Selection θ Q S B D L M T I) :
    Ledger.Pop X K A B Q.card (Q.card*V^2) T.card L I.card M := by
  have hk := hd.kp
  have hx := hd.xp
  have hs : (S.card:ℝ) ≤ X := (Nat.cast_le.mpr h.card_labels).trans
    ((h.tiny hd.toBudget).le.trans (by linarith))
  have hs' := hd.logs S.card (hd.up_to (hs.trans (le_self_pow₀ hd.base (by decide))))
  have hi := hd.logs (Q.card*S.card) (hd.up_to (by
    rw [Nat.cast_mul]
    exact (mul_le_mul hd.size hs (Nat.cast_nonneg _) hx.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ hd.base (by norm_num))))
  refine ⟨h.broad,h.narrow,Nat.cast_pos.mpr (card_pos.mpr sel.cells.nonempty),
    Nat.cast_pos.mpr sel.cells.pos,Nat.cast_pos.mpr (card_pos.mpr sel.rows.nonempty),
    Nat.cast_pos.mpr sel.rows.pos,Nat.cast_le.mpr (card_le_card sel.rows.subset),?_,
    h.occupancy hd he sel,?_,?_⟩
  · apply (Nat.cast_le.mpr (sel.M_le.trans h.card_labels)).trans
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hd.const_le (Nat.cast_nonneg A)
  · rw [show (Q.card:ℝ) * (Q.card*V^2) = (Q.card*V)^2 by ring]
    apply h.count.trans
    apply (mul_le_mul_of_nonneg_left sel.collision_upper (by positivity : 0 ≤ K*(B:ℝ)^2)).trans
    have hc : 4096 * (depth (Q.card*S.card):ℝ) ≤ K^2 := by
      rw [sq]
      exact mul_le_mul (by linarith only [hd.big]) hi (Nat.cast_nonneg _) hk.le
    linarith only [mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ K*(B:ℝ)^2*T.card*(L:ℝ)^2)]
  · have h1 : 2 * (depth S.card:ℝ) ≤ K^2 := by
      rw [sq]
      exact mul_le_mul hd.k2 hs' (Nat.cast_nonneg _) hk.le
    exact le_trans (by exact_mod_cast sel.cells_le_rows : (T.card:ℝ)*L ≤ 2*↑(depth S.card)*I.card*M)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))


end Worst23
