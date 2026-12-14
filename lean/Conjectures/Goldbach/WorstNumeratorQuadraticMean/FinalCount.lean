import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Parameters
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Large

/-! The completed leg on the same table, with kernel and frequency cutoffs
chosen by explicit integer rounding. -/

namespace Worst23
open Finset WnqmGoldbach19 WnqmGoldbach19.Boxes WnqmGoldbach19.Sample
open scoped Classical

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {N A B D H L M j : ℕ} {X K V : ℝ} {Q S T I : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))}

noncomputable def powerLen (A H : ℕ) := depth ((stretch*H)*(stretch*A))

noncomputable def window (D H : ℕ) := (D:ℝ)/(4*(↑(stretch*H:ℕ):ℝ))

set_option maxRecDepth 4096 in
theorem power_bounds (ha : 0 < A) (hh : 0 < H) :
    (stretch*H)*(stretch*A) < 2^powerLen A H ∧
    2^powerLen A H ≤ 2*((stretch*H)*(stretch*A)) := by
  have hp : 0 < (stretch*H)*(stretch*A) := by unfold stretch; positivity
  unfold powerLen depth
  exact ⟨Nat.lt_pow_succ_log_self (by decide) _, by
    rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')⟩

set_option maxRecDepth 4096 in
theorem window_pos (hd : 0 < D) (hh : 0 < H) : 0 < window D H := by
  unfold window stretch
  positivity

set_option maxRecDepth 4096 in
private theorem freq (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) (hh : 0 < H) (d : ℕ) (hd : d ∈ (range ⌈window D H/16⌉₊).erase 0) :
    (d:ℝ) ≤ 4*X^2 ∧ (d:ℝ)*2^powerLen A H ≤ (K/2)*X^2 := by
  have hA := h.ap
  have hB := h.bp
  have hC : 0 < stretch := by unfold stretch; positivity
  have hCH : 16 ≤ (↑(stretch*H:ℕ):ℝ) := by
    exact_mod_cast (show 16 ≤ stretch*H from (show 16 ≤ stretch by decide).trans
      (Nat.le_mul_of_pos_right stretch hh))
  have hd' := Nat.lt_ceil.mp (mem_range.mp (mem_erase.mp hd).2)
  have hmul : (d:ℝ)*↑(stretch*H:ℕ) ≤ 16*B := by
    unfold window at hd'
    rw [he,Nat.cast_mul 1024,Nat.cast_ofNat,lt_div_iff₀ (by norm_num),
      lt_div_iff₀ (by positivity)] at hd'
    linarith only [hd']
  have hb : (B:ℝ) ≤ 4*X^2 := (le_mul_of_one_le_left (Nat.cast_nonneg _) h.broad.a).trans h.broad.rect
  refine ⟨by linarith only [hb,hmul,mul_le_mul_of_nonneg_left hCH (Nat.cast_nonneg d)],?_⟩
  have hconst : 128*(stretch:ℝ) ≤ K/2 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    apply le_trans _ rd.big
    unfold stretch
    push_cast
    norm_num
  have hlen : (2:ℝ)^powerLen A H ≤ 2*(↑(stretch*H:ℕ):ℝ)*↑(stretch*A:ℕ) := by
    rw [mul_assoc]; exact_mod_cast (power_bounds hA hh).2
  calc
    _ ≤ (d:ℝ)*(2*↑(stretch*H:ℕ)*↑(stretch*A:ℕ)) := mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg _)
    _ = 2*(d*↑(stretch*H:ℕ):ℝ)*↑(stretch*A:ℕ) := by ring
    _ ≤ 2*(16*B:ℝ)*↑(stretch*A:ℕ) := by gcongr
    _ = 32*(stretch:ℝ)*(A*B:ℝ) := by rw [Nat.cast_mul]; ring
    _ ≤ 32*(stretch:ℝ)*(4*X^2) := mul_le_mul_of_nonneg_left h.broad.rect (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hconst (sq_nonneg X)]

set_option maxRecDepth 4096 in
theorem Table.freq_fold (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) (hh : 0 < H) (d : ℕ) (hd : d ∈ (range ⌈window D H/16⌉₊).erase 0)
    (i : ℕ) (hi : i < powerLen A H) :
    ((Q.filter fun q => ‖d • θ q‖ ≤ 1/(2:ℝ)^i).card:ℝ) * 2^i ≤ K^2*X^(7/6:ℝ) := by
  have hx := rd.xp
  have hk := rd.kp
  obtain ⟨hd',ht⟩ := freq h rd he hh d hd
  have hl := rd.folded d (1/(2:ℝ)^i) (Nat.pos_of_ne_zero (mem_erase.mp hd).1) hd' (by positivity)
  have hd2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi.le) (Nat.cast_nonneg d)).trans ht
  have hu : (1/(2:ℝ)^i + d/X^2)*2^i ≤ K := by
    have hd3 := (div_le_iff₀ (by positivity : 0 < X^2)).mpr hd2
    rw [add_mul,div_mul_cancel₀ _ (by positivity),div_mul_eq_mul_div]
    linarith only [hd3,rd.k2]
  apply (mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2^i)).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K*X^(1/6:ℝ)*X)).trans_eq
  rw [show (7/6:ℝ) = 1/6 + 1 by norm_num,Real.rpow_add_one hx.ne']
  ring

/- Divide by the Fejer length only after bounding both terms. -/
set_option maxRecDepth 4096 in
private theorem pay_kernel {C A B D H K Y R n m J k t L : ℝ}
    (hk : 1024 ≤ K) (hc : 0 < C) (hc' : C ≤ K) (ha : 0 < A) (hb : 0 < B)
    (hd : B ≤ D) (hh : 0 < H) (hy : 0 < Y) (hr : 0 ≤ R) (hn : 0 ≤ n)
    (hm : 0 ≤ m) (hl : 0 ≤ L) (_ht : 0 ≤ t) (ht' : t ≤ K)
    (hj : J ≤ 2*(C*H)*(C*A)) (hj' : 0 ≤ J) (hj0 : 0 ≤ k) (hb' : k ≤ 2*K)
    {Z : ℝ} (hz : D ≤ 64*(C*H)*Z)
    (hs : Z*(L*m) ≤ t*(4*(R*J*(C*H*n)^2 + 2*(k*(K^2*Y))*(C*H*(K*(D*n)))))) :
    L*m ≤ K^22*H^2*n*(Y+R*A*H^2*n/B) := by
  have hd0 := hb.trans_le hd
  have hk1 : 1 ≤ K := by linarith only [hk]
  have ht0 : 512*K*C^5 ≤ K^22 := by
    have h5 : 512 ≤ K := by linarith only [hk]
    calc
      _ ≤ K*K*K^5 := by gcongr
      _ = K^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ hk1 (by norm_num)
  have ht1 : 1024*K^5*C^2 ≤ K^22 := by
    calc
      _ ≤ K*K^5*K^2 := by gcongr
      _ = K^8 := by ring
      _ ≤ _ := pow_le_pow_right₀ hk1 (by norm_num)
  have hm' : Z*(L*m) ≤ K*(4*(R*(2*(C*H)*(C*A))*(C*H*n)^2 +
      2*(2*K*(K^2*Y))*(C*H*(K*(D*n))))) := hs.trans (by gcongr)
  have he : 512*K*C^5 * (R*A*H^4*n^2) ≤ D * (K^22*H^2*n*(R*A*H^2*n/B)) := by
    apply (mul_le_mul_of_nonneg_right ht0 (by positivity : 0 ≤ R*A*H^4*n^2)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hd (by positivity))
    field_simp
    exact le_rfl
  apply le_of_mul_le_mul_left _ hd0
  apply (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ L*m)).trans
  rw [mul_assoc _ Z]
  apply (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 64*(C*H))).trans
  rw [mul_add (K^22*H^2*n),mul_add D]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right ht1
    (by positivity : 0 ≤ D*H^2*n*Y)) he |>.trans_eq (by ring))
  exact le_of_eq (by ring)


set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem Table.pay (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) (sel : Dyad.Selection θ Q S B D L M T I) (p : Params N K A D M H)
    (j : ℕ) :
    (L:ℝ)*(I.biUnion (row θ S T D H j)).card ≤ K^22*(H:ℝ)^2*T.card*
      (X^(7/6:ℝ) + (Q.card:ℝ)*A*(H:ℝ)^2*T.card/B) := by
  let b := powerLen A H
  let Z := ⌈window D H/16⌉₊
  let R := I.biUnion (row θ S T D H j)
  have hk := rd.kp
  have hx := rd.xp
  have ha := h.ap
  have hb := h.bp
  have hh := p.hp
  have hc : 0 < stretch := by unfold stretch; positivity
  have hd : 0 < D := by omega
  have hw := window_pos hd p.hp
  obtain ⟨hJ,hJ'⟩ := power_bounds ha hh
  have hbound : (2:ℝ)^b ≤ 2*((stretch:ℝ)*H)*(stretch*A:ℝ) := by
    rw [mul_assoc]
    exact_mod_cast hJ'
  have hsize := p.level
  have hb' : (b:ℝ)+1 ≤ 2*K := by
    have hx' : (b:ℝ) ≤ K := rd.logs _ ((Nat.le_mul_of_pos_left _
      (by decide : 0 < 2)).trans hsize)
    linarith only [hx',rd.k2]
  have hz : (D:ℝ) ≤ 64*((stretch:ℝ)*H)*Z := by
    have hh' : window D H/16 ≤ (Z:ℝ) := Nat.le_ceil _
    unfold window at hh'
    rw [Nat.cast_mul,div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)] at hh'
    linarith only [hh']
  have hwidth : 4*(↑(stretch*H:ℕ):ℝ)/D ≤ 1/window D H := by
    rw [window,one_div,inv_div]
  have hj (a : ℕ) (ha : a ∈ Icc 1 (stretch*H)) (s) (hs : s ∈ S) : a*s < 2^b :=
    (Nat.mul_le_mul (mem_Icc.mp ha).2 (h.labels s hs).2).trans_lt hJ
  have ht (u : ℕ) (hu : u ∈ (range (2^b)).erase 0) : u.divisors.card ≤ ⌊K⌋₊ :=
    p.divisor rd.toBudget ((mem_range.mp (mem_erase.mp hu).2).le.trans (hJ'.trans hsize))
  have hr (r) (hr : r ∈ R) : Complete.Valid D (stretch*H) T r := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact row_valid hd hi
  have hq : (Q.card:ℝ) ≤ K^2 * X^(7/6:ℝ) := rd.size.trans
    ((Real.self_le_rpow_of_one_le rd.base (by norm_num : (1:ℝ) ≤ 7/6)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [rd.k2]))))
  have hs := Complete.complete_original_grid (Q:=Q) (S:=S) (θ:=θ) (L:=L) (b:=b)
    (R:=R) (K:=Z) hw rfl hd sel.cells.subset hwidth
    (fun s h' => h.ap.trans_le (h.labels s h').1) hj ht hr (fun _ h' => (sel.cells.bounds h').1)
    (fun u hu => rd.divs u ((mem_range.mp (mem_erase.mp hu).2).le.trans p.grid)) hk.le
    hq (h.freq_fold rd he hh)
  rw [Nat.cast_mul] at hs
  exact pay_kernel (le_trans (by norm_num) rd.big) (by positivity) rd.const_le
    (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr (by omega : B ≤ D))
    (Nat.cast_pos.mpr hh) (by positivity : 0 < X^(7/6:ℝ)) (Nat.cast_nonneg Q.card)
    (Nat.cast_nonneg T.card) (Nat.cast_nonneg R.card) (Nat.cast_nonneg L) (Nat.cast_nonneg _)
    (Nat.floor_le hk.le) hbound (by positivity) (by positivity) hb' hz hs

/- An excess on a genuine dyadic layer cannot produce a collision table. -/
set_option maxRecDepth 4096 in
theorem no_table : NoTable := by
  intro N X K Q θ V A B S rd h
  let D := 1024*B
  have hE : 0 < WnqmGoldbach19.Collision.closePairs (Q ×ˢ S) (fun p => p.2 • θ p.1) B := by
    have hx := rd.xp
    have hv := (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ K^100*X^(23/6:ℝ)) rd.excess)
    have hq : 0 < (Q.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr rd.nonempty)
    have hf : 0 < ((Q.card:ℝ)*V)^2 := by rw [mul_pow,sq (Q.card:ℝ),mul_assoc]; exact mul_pos hq hv
    have hk := rd.kp
    exact pos_of_mul_pos_right (hf.trans_le h.count) (by positivity)
  obtain ⟨L,M,T,I,sel⟩ := Dyad.select θ Q S h.broad.b
    (show D = ⌈1024*(B:ℝ)⌉₊ by rw [← Nat.cast_ofNat (R:=ℝ) (n:=1024),← Nat.cast_mul,Nat.ceil_natCast]) hE
  obtain ⟨H,p⟩ := h.params rd rfl sel
  obtain ⟨j,hw⟩ := h.tally rd rfl sel p
  exact hw.reject (h.repeats (T:=T) (j:=j) rd rfl (Nat.floor_le rd.kp.le)
    (p.product rd.toBudget h) sel.rows.subset) (h.pay rd rfl sel p j)

set_option maxRecDepth 4096 in
theorem large_values : Target.LargeValues := of_no_table no_table


end Worst23
