import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjMixed
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDelta
import Mathlib.NumberTheory.Harmonic.Bounds

/- ProjRingSum -/
section SourceProjRingSum

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def stripValue (I : Finset ℕ) (A : Finset ZPoint) (a : Label) (F : ℕ → ℝ → ℝ)
    (S : ZPoint → ℝ) (U : ℝ) :=
  mixed I A A a a (atGrid (byDist F) (cell S U) close)

variable {I : Finset ℕ} {A : Finset ZPoint} {X S : ZPoint → ℝ} {α R N G T U : ℝ} {P : ℕ}

lemma stripValue_step (I : Finset ℕ) (A : Finset ZPoint) (a : Label) (F : ℕ → ℝ → ℝ)
    (S : ZPoint → ℝ) (U : ℝ) :
    stripValue I A a F S (2*U) = stripValue I A a F S U +
      mixed I A A a a (atGrid (byDist F) (cell S U) shell) := by
  unfold stripValue
  rw [← mixed_add]
  exact mixed_congr fun v _ w _ q _ => atGrid_double _ _ _ _ _ _

lemma strips_sum {Y W : ℝ} (hW : 0 ≤ W) (hY : 0 < Y) (hYn : Y ≤ N)
    (hf : Frame A X S) (ha : Shape N A) (I : Finset ℕ) (a : Label) (F : ℕ → ℝ → ℝ)
    (h0 : |stripValue I A a F S Y| ≤ W)
    (hs : ∀ U : ℝ, Y ≤ U → U ≤ N →
      |mixed I A A a a (atGrid (byDist F) (cell S U) shell)| ≤ W)
    (hg : 1 ≤ G) (hk : ∀ k : ℕ, (2:ℝ)^k ≤ N/Y → (k:ℝ)+1 ≤ G) :
    |mixed I A A a a (byDist F)| ≤ 2 * G * W := by
  have hh (m : ℕ) (hm : (2:ℝ)^m ≤ N/Y) :
      |stripValue I A a F S (2^(m+1)*Y)| ≤ ((m:ℝ)+2)*W := by
    induction m with
    | zero =>
      simp only [pow_one,Nat.cast_zero,zero_add]
      rw [stripValue_step]
      exact le_trans (abs_add_le _ _) (le_trans (add_le_add h0 (hs Y le_rfl hYn)) (by linarith))
    | succ m ih =>
      have hmp : (2:ℝ)^m ≤ N/Y := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hm
      have hl : Y ≤ 2^(m+1)*Y := le_mul_of_one_le_left hY.le (one_le_pow₀ (by norm_num))
      have hr : 2^(m+1)*Y ≤ N := (le_div_iff₀ hY).mp hm
      rw [pow_succ',mul_assoc,stripValue_step]
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add (ih hmp) (hs _ hl hr)) ?_)
      push_cast
      linarith
  obtain ⟨k,hk1,hk2⟩ := exists_nat_pow_near ((one_le_div hY).mpr hYn) (by norm_num : (1:ℝ)<2)
  have hn : N ≤ 2^(k+1)*Y := ((div_lt_iff₀ hY).mp hk2).le
  have he : mixed I A A a a (byDist F) = stripValue I A a F S (2^(k+1)*Y) := by
    apply mixed_congr
    intro v hv w hw q _
    rw [atGrid,ite_eq_left (hf.cells_at_top ha (by positivity) hn hv hw)]
  rw [he]
  exact le_trans (hh k hk1) (mul_le_mul_of_nonneg_right (by linarith [hk k hk1]) hW)

lemma ScaleData.nr_upper (h : ScaleData α R N P G) : N/R ≤ N :=
  div_le_self h.npos.le h.radius

lemma ScaleData.n_upper (h : ScaleData α R N P G) : 8*N ≤ 32*(R*N)^2 := by
  have h1 := le_mul_of_one_le_left h.npos.le h.radius
  nlinarith [h.area,one_le_mul_of_one_le_of_one_le h.radius h.area]

lemma ScaleData.period_n (h : ScaleData α R N P G) : N ≤ P := by
  linarith [h.period,h.limit,sq_nonneg R]

lemma ScaleData.strips (h : ScaleData α R N P G) (ha : Shape N A) (hf : Frame A X S)
    (a : Label) (ht : 1 ≤ T) (ht' : T ≤ N/R)
    (hi : ∀ q ∈ I, 0 < q ∧ T ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*T ∧ (q:ℝ) ≤ N/R) :
    |mixed I A A a a (byDist (weightedDiff R P))| ≤
      2 * G * (shellFactor * G^2 * switchSize α R N * wt A a) := by
  have hg := h.gpos
  have hr := h.rpos
  have ht0 := zero_lt_one.trans_le ht
  let Y := R*T/8
  have hy : 0 < Y := by unfold Y; positivity
  have hyn : Y ≤ N := by
    have hn := (le_div_iff₀ hr).mp ht'
    unfold Y
    nlinarith [h.npos]
  have hp (q : ℕ) (hq : q ∈ I) : q ≤ P := by
    exact_mod_cast (((hi q hq).2.2.2.trans h.nr_upper).trans h.period_n)
  have hI (q : ℕ) (hq : q ∈ I) : 0 < q ∧ (q:ℝ) ≤ 2*T :=
    ⟨(hi q hq).1,(hi q hq).2.2.1⟩
  have hw := wt_nonneg A a
  have hnn := h.size_nonneg
  have hff := shellFactor_pos
  refine strips_sum (by positivity) hy hyn hf ha I a _ ?_ ?_ h.cost ?_
  · have h0 (q : ℕ) (hq : q ∈ I) :
        |weightedDiff R P q 0| ≤ G * (R^2/Y) := by
      have hqt := (hi q hq).2.1
      refine le_trans (h.flat _ (hi q hq).1 (hp q hq)).1 (mul_le_mul_of_nonneg_left ?_ hg.le)
      have he : R^2/Y = 8*R/T := by unfold Y; field_simp
      rw [he]
      exact le_trans (div_le_div_of_nonneg_left hr.le ht0 hqt)
        (div_le_div_of_nonneg_right (by linarith) ht0.le)
    have hc (q : ℕ) (hq : q ∈ I) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 8*Y) :
        weightedDiff R P q z = weightedDiff R P q 0 := by
      apply (h.flat q (hi q hq).1 (hp q hq)).2 z hz
      exact le_trans hz' (le_trans (le_of_eq (show 8*Y = R*T by unfold Y; ring))
        (mul_le_mul_of_nonneg_left (hi q hq).2.1 hr.le))
    refine le_trans (hf.flat_bound ha hy (h.localBound T Y ht ht' le_rfl hyn)
      (by positivity) hI (by positivity) h0 hc a) ?_
    apply mul_le_mul_of_nonneg_right _ hw
    refine le_trans ?_ (h.block_cost ht ht' (le_refl Y))
    unfold blockBudget sepCost
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))) (by norm_num)
  · intro U hu hun
    have hu0 := hy.trans_le hu
    have hc : ∀ q ∈ I, LittleProfile (G*(R^2/U)) (fun z => weightedDiff R P q (U*z)) :=
      fun q hq => h.profile _ _ hu0 hun (hi q hq).1 (hp q hq)
    refine le_trans (hf.shell_bound (F := weightedDiff R P) ha hu0
      (h.localBound T U ht ht' hu hun) (by positivity) hI (by positivity) hc a) ?_
    exact mul_le_mul_of_nonneg_right (h.block_cost ht ht' hu) hw
  · intro k hk
    apply h.depth
    have hy8 : 1 ≤ 8*Y := by
      unfold Y
      nlinarith [one_le_mul_of_one_le_of_one_le h.radius ht]
    refine le_trans hk (le_trans ?_ h.n_upper)
    rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_left hy8 h.npos.le]

end

end WangSieve

end SourceProjRingSum

/- ProjFramed -/
section SourceProjFramed

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

lemma dyad_indices {J : Finset ℕ} {X : ℝ} {k : ℕ} (hx : X < 2^(k+1))
    (hj : ∀ q ∈ J, 0 < q ∧ (q:ℝ) ≤ X) :
    ∀ q ∈ J, Nat.log 2 q ∈ range (k+1) := by
  intro q hq
  rw [mem_range]
  exact Nat.log_lt_of_lt_pow (hj q hq).1.ne' (by exact_mod_cast (hj q hq).2.trans_lt hx)

lemma dyad_bounds {q j : ℕ} (hq : 0 < q) (he : Nat.log 2 q = j) :
    (2:ℝ)^j ≤ q ∧ (q:ℝ) ≤ 2*2^j := by
  subst j
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 hq.ne'
  · rw [← pow_succ']
    exact_mod_cast ((Nat.log_lt_iff_lt_pow (by norm_num : 1 < (2:ℕ)) hq.ne').mp
      (Nat.lt_succ_self (Nat.log 2 q))).le

lemma mixed_partition {k : ℕ} {I : Finset ℕ}
    (hi : ∀ q ∈ I, Nat.log 2 q ∈ range (k+1)) (A B : Finset ZPoint)
    (a b : Label) (F : Multiplier) :
    mixed I A B a b F =
      ∑ j ∈ range (k+1), mixed (I.filter (fun q => Nat.log 2 q = j)) A B a b F := by
  unfold mixed
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  exact (sum_fiberwise_of_maps_to hi _).symm

variable {I : Finset ℕ} {A : Finset ZPoint} {X S : ZPoint → ℝ} {α R N G : ℝ} {P : ℕ}

lemma ScaleData.framed (h : ScaleData α R N P G) (ha : Shape N A) (hf : Frame A X S)
    (a : Label) :
    |mixed (Icc 1 ⌊N/R⌋₊) A A a a (byDist (weightedDiff R P))| ≤
      (2 * shellFactor * G^4) * switchSize α R N * wt A a := by
  let J := Icc 1 ⌊N/R⌋₊
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near h.area (by norm_num : (1:ℝ)<2)
  have he (q : ℕ) (hq : q ∈ J) : 0 < q ∧ (q:ℝ) ≤ N/R := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hq
    exact ⟨h1,(Nat.le_floor_iff' (by omega)).mp h2⟩
  have hi := dyad_indices (J := J) hk' (fun q hq =>
    ⟨(he q hq).1,(he q hq).2.trans h.nr_upper⟩)
  let W := 2 * G * (shellFactor * G^2 * switchSize α R N * wt A a)
  have hw : 0 ≤ W := by
    have h1 := h.size_nonneg
    have h2 := h.gpos
    have h3 := wt_nonneg A a
    have h4 := shellFactor_pos
    unfold W
    positivity
  rw [mixed_partition hi]
  calc
    _ ≤ ∑ _ ∈ range (k+1), W := by
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
      let I := J.filter (fun q => Nat.log 2 q = j)
      have hb (q : ℕ) (hq : q ∈ I) :
          0 < q ∧ (2:ℝ)^j ≤ q ∧ (q:ℝ) ≤ 2*2^j ∧ (q:ℝ) ≤ N/R := by
        obtain ⟨hq,hj⟩ := mem_filter.mp hq
        obtain ⟨h1,h2⟩ := he q hq
        exact ⟨h1,(dyad_bounds h1 hj).1,(dyad_bounds h1 hj).2,h2⟩
      rcases I.eq_empty_or_nonempty with hi | hi
      · change |mixed I A A a a _| ≤ W
        simpa [hi,mixed] using hw
      obtain ⟨q,hq⟩ := hi
      exact h.strips ha hf a (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
        ((hb q hq).2.1.trans (hb q hq).2.2.2) hb
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have hc := h.depth k (hk.trans (le_trans (by linarith [h.area] : N ≤ 8*N) h.n_upper))
      exact le_trans (mul_le_mul_of_nonneg_right hc hw) (le_of_eq (by unfold W; ring))

end

end WangSieve

end SourceProjFramed

/- ProjRadial -/
section SourceProjRadial

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

variable {A : Finset ZPoint} {N : ℝ}

lemma frame_of_chart {A : Finset ZPoint} {L : ℝ} (hL : 0 < L)
    {x y : ZPoint → ℝ}
    (hx : ∀ v ∈ A, L ≤ |x v| ∧ |x v| ≤ 2*L)
    (hd : ∀ v w, (det v w:ℝ) = y v * x w - y w * x v) :
    Frame A (fun v => |x v| / L) (fun v => L^2 * (y v / x v)) := by
  constructor
  · intro v hv
    exact ⟨(one_le_div hL).mpr (hx v hv).1,(div_le_iff₀ hL).mpr (hx v hv).2⟩
  · intro v hv w hw
    have hv0 := abs_pos.mp (hL.trans_le (hx v hv).1)
    have hw0 := abs_pos.mp (hL.trans_le (hx w hw).1)
    have he : (det v w:ℝ) = -(x v / L * (x w / L) * (L^2*(y w/x w)-L^2*(y v/x v))) := by
      rw [hd]
      field_simp
      ring
    rw [he,abs_neg,abs_mul,abs_mul,abs_div,abs_div,abs_of_pos hL]

def radix (u v : ZPoint) : ℕ :=
  if det u v = 0 then 0 else Nat.log 2 (det u v).natAbs + 1

lemma Shape.radix_range (ha : Shape N A) {u : ZPoint} (hu : u ∈ A)
    {k : ℕ} (hk : N < 2^(k+1)) :
    ∀ v ∈ A, radix u v ∈ range (k+2) := by
  intro v hv
  rw [radix,mem_range]
  split
  · omega
  · rename_i hn
    have ht : (det u v).natAbs < 2^(k+1) := by
      have h : ((det u v).natAbs:ℝ) < 2^(k+1) := by simpa using (ha.diameter u hu v hv).trans_lt hk
      exact_mod_cast h
    have hl := Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr hn) ht
    omega

lemma Shape.radix_frame (ha : Shape N A) {u : ZPoint} (hu : u ∈ A) (j : ℕ) :
    ∃ X S, Frame (A.filter (fun v => radix u v = j)) X S := by
  cases j with
  | zero =>
    refine ⟨fun _ => 1,fun _ => 0,⟨fun _ _ => ⟨le_rfl,by norm_num⟩,?_⟩⟩
    intro v hv w hw
    have he (x : ZPoint) (hx : x ∈ A.filter (fun v => radix u v = 0)) : u = x := by
      obtain ⟨hx,hz⟩ := mem_filter.mp hx
      exact ha.separate u hu x hx (by by_contra hn; simp [radix,hn] at hz)
    rw [← he v hv,← he w hw]
    simp [det,mul_comm]
  | succ j =>
    obtain ⟨r,s,h⟩ := ha.primitive u hu
    let x := fun v : ZPoint => (det u v:ℝ)
    let y := fun v : ZPoint => ((r*v.1+s*v.2:ℤ):ℝ)
    refine ⟨_,_,frame_of_chart (x := x) (y := y) (L := 2^j) (by positivity) ?_ ?_⟩
    · intro v hv
      have he := (mem_filter.mp hv).2
      have hn : det u v ≠ 0 := fun hz => by simp [radix,hz] at he
      rw [radix,ite_eq_right hn,Nat.succ_inj] at he
      simpa [x] using dyad_bounds (Int.natAbs_pos.mpr hn) he
    · intro v w
      have he : det v w = (r*v.1+s*v.2)*det u w - (r*w.1+s*w.2)*det u v := by
        unfold det
        linear_combination -(v.1*w.2-v.2*w.1) * h
      unfold x y
      exact_mod_cast he

lemma wt_partitions {ι : Type*} [DecidableEq ι] (a : Label) {c : ZPoint → ι}
    {J : Finset ι} (h : ∀ v ∈ A, c v ∈ J) :
    (∑ j ∈ J, wt (A.filter (fun v => c v = j)) a) = wt A a :=
  sum_fiberwise_of_maps_to h _

lemma kform_partitions {ι : Type*} [DecidableEq ι] (a : Label) {c : ZPoint → ι}
    {J : Finset ι} (h : ∀ v ∈ A, c v ∈ J) (ha : ∀ v ∈ A, prim v) (q : ℕ) [NeZero q] :
    kform A a q ≤ J.card * ∑ j ∈ J, kform (A.filter (fun v => c v = j)) a q := by
  have he (j : ι) : kform (A.filter (fun v => c v = j)) a q =
      energy (packet (A.filter (fun v => c v = j)) (red q) a) :=
    kform_packet (fun v hv => ha v (mem_filter.mp hv).1) _ _
  rw [kform_packet ha]
  simp only [he,energy,← sum_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mass_pos q).le
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hp : packet A (red q) a x =
      ∑ j ∈ J, packet (A.filter (fun v => c v = j)) (red q) a x :=
    (sum_fiberwise_of_maps_to h _).symm
  rw [hp]
  let f := fun j => packet (A.filter (fun v => c v = j)) (red q) a x
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J f) _) ?_
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun j => ‖f j‖)

end

end WangSieve

end SourceProjRadial

/- WeightEuler -/
section SourceWeightEuler

namespace WangSieve.Block
open Finset RPoint
open scoped Classical
noncomputable section

lemma h_bounds {t : ℕ} (ht : 0 < t) : 0 ≤ hWeight t ∧ hWeight t ≤ 1 := by
  have : NeZero t := ⟨ht.ne'⟩
  exact ⟨div_nonneg (by positivity) (psi_nonneg t), (div_le_one (psi_pos t)).mpr (psi_lower t)⟩

def phi (p : ℕ) := -((p:ℝ)+1)⁻¹

lemma h_prod {t : ℕ} (ht : 0 < t) : hWeight t = ∏ p ∈ t.primeFactors, (1+phi p) := by
  have : NeZero t := ⟨ht.ne'⟩
  have h0 : (t:ℝ) ≠ 0 := by positivity
  rw [hWeight,psi_euler,← div_div,div_self h0,one_div,← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp0 := Nat.pos_of_mem_primeFactors hp
  rw [phi]
  field_simp
  ring

def admiss (t d : ℕ) : Prop :=
  (∏ p ∈ d.primeFactors, p) = d ∧ Disjoint d.primeFactors t.primeFactors

def coeff (t d : ℕ) : ℝ :=
  if admiss t d then hWeight t * ∏ p ∈ d.primeFactors, phi p else 0

lemma coeff_le {t d : ℕ} (ht : 0 < t) : |coeff t d| ≤ (d:ℝ)⁻¹ := by
  rw [coeff]
  split_ifs with h
  · rw [abs_mul,abs_of_nonneg (h_bounds ht).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (h_bounds ht).2).trans ?_
    have he : (∏ p ∈ d.primeFactors, (p:ℝ)⁻¹) = (d:ℝ)⁻¹ := by
      rw [prod_inv_distrib,← Nat.cast_prod,h.1]
    rw [← he,Finset.abs_prod]
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro p hp
    have hp0 := Nat.pos_of_mem_primeFactors hp
    rw [phi,abs_neg,abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) (by linarith)
  · simp

lemma h_sum {t k M : ℕ} (ht : 0 < t) (hk : 0 < k) (hkm : k ≤ M) :
    hWeight (t*k) = ∑ d ∈ Icc 1 M, if d ∣ k then coeff t d else 0 := by
  have he : (t.primeFactors ∪ k.primeFactors) \ t.primeFactors =
      k.primeFactors \ t.primeFactors := by ext; simp
  rw [h_prod (mul_pos ht hk),Nat.primeFactors_mul ht.ne' hk.ne',
      ← prod_sdiff (subset_union_left (s₂:=k.primeFactors)),he,
      mul_comm,← h_prod ht,prod_one_add,mul_sum]
  have hc : (∑ d ∈ Icc 1 M, if d ∣ k then coeff t d else 0) =
      ∑ d ∈ (Icc 1 M).filter (fun d => d ∣ k ∧ admiss t d), hWeight t * ∏ p ∈ d.primeFactors, phi p := by
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    unfold coeff
    by_cases hd : d ∣ k <;> simp [hd]
  rw [hc]
  have hd (s) (hs : s ∈ (k.primeFactors \ t.primeFactors).powerset) :
      (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors
      (mem_sdiff.mp (mem_powerset.mp hs hp)).1
  refine sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    have hp (p) (h : p ∈ s) := mem_sdiff.mp (mem_powerset.mp hs h)
    have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p h => Nat.pos_of_mem_primeFactors (hp p h).1
    have hdiv : (∏ p ∈ s, p) ∣ k := by
      have hsub : s ⊆ k.primeFactors := fun p h => (hp p h).1
      exact dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd k)
    rw [mem_filter,mem_Icc,admiss,hd s hs]
    exact ⟨⟨hpos,(Nat.le_of_dvd hk hdiv).trans hkm⟩,hdiv,rfl,
      disjoint_left.mpr (fun {p} h => (hp p h).2)⟩
  · intro s hs r hr heq
    exact (hd s hs).symm.trans ((congrArg Nat.primeFactors heq).trans (hd r hr))
  · intro d h
    obtain ⟨_,hdiv,ha,hdis⟩ := mem_filter.mp h
    exact ⟨d.primeFactors,mem_powerset.mpr fun p h => mem_sdiff.mpr
      ⟨Nat.primeFactors_mono hdiv hk.ne' h,disjoint_left.mp hdis h⟩,ha⟩
  · intro s hs
    rw [hd s hs]

end
end WangSieve.Block

end SourceWeightEuler

/- WeightFlat -/
section SourceWeightFlat

namespace WangSieve
open Finset Block

namespace Block
lemma w_small {x : ℝ} (hx : x ≤ 1) : blockW x = 0 := by
  rcases hx.eq_or_lt with rfl|h
  · norm_num [blockW]
  · exact ite_eq_right (not_le.mpr h)

lemma w_bound {x : ℝ} : |blockW x| ≤ 4/(1+x)^2 := by
  by_cases hx : x ≤ 1
  · rw [w_small hx,abs_zero]; positivity
  have h := le_of_not_ge hx
  have hx0 := zero_lt_one.trans_le h
  rw [blockW,ite_eq_left h]
  have h0 := sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ h0 (sub_le_self _ (by positivity)))).trans ?_
  rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma w_sum {s : ℝ} (hs : 0 < s) (K : ℕ) :
    s*(∑ k ∈ Icc 1 K, |blockW (s*k)|) ≤ 4-4/(1+s*K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),mul_add]
    have h := mul_le_mul_of_nonneg_left (w_bound (x:=s*↑(k+1:ℕ))) hs.le
    have he : s*(4/(1+s*↑(k+1:ℕ))^2) ≤ 4/(1+s*k) - 4/(1+s*↑(k+1:ℕ)) := by
      push_cast
      field_simp
      nlinarith [sq_nonneg s]
    linarith only [ih,h,he]

lemma w_at_zero (R : ℝ) (P t : ℕ) (hr : 1 ≤ R) (ht : 1 ≤ t) :
    |weightedDiff R P t 0| ≤ 4*(R/t) := by
  let s : ℝ := t/R
  have hs : 0 < s := by unfold s; positivity
  have he := w_sum hs (P/t)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (show ∑ k ∈ Icc 1 (P/t), |blockW (s*k)| ≤ 4*(R/t) from ?_))
  · refine sum_le_sum fun k hk => ?_
    have h := h_bounds (Nat.mul_pos ht (mem_Icc.mp hk).1)
    rw [zero_div,zero_mul,zero_sub,abs_mul,abs_neg,abs_of_nonneg h.1]
    rw [show s*k = (t:ℝ)*k/R by unfold s; rw [div_mul_eq_mul_div]]
    exact mul_le_of_le_one_left (abs_nonneg _) h.2
  · have hn : 0 ≤ 4/(1+s*↑(P/t)) := by positivity
    have hd := he.trans (sub_le_self _ hn)
    rw [show 4*(R/(t:ℝ)) = 4/s by unfold s; rw [div_div_eq_mul_div,mul_div_assoc]]
    exact (le_div_iff₀ hs).mpr (by rwa [mul_comm])

end Block

theorem weighted_flat : WeightedFlat := by
  refine ⟨4,by norm_num,?_⟩
  intro R P t hr ht _
  refine ⟨w_at_zero R P t hr ht,?_⟩
  intro D _ hd
  refine sum_congr rfl fun k hk => ?_
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  have hc : D/(R*t*k) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hd.trans (le_mul_of_one_le_right (by positivity) h1))
  rw [w_small hc,mul_zero,zero_div,zero_mul]

end WangSieve

end SourceWeightFlat

/- WeightSplit -/
section SourceWeightSplit

namespace WangSieve.Block
open Finset RPoint
open scoped Classical
noncomputable section

lemma sum_multiple {M d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ k ∈ (Icc 1 M).filter (d ∣ ·), f k) = ∑ k ∈ Icc 1 (M/d), f (d*k) := by
  symm
  refine sum_bij (fun k _ => d*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hl,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro k hk
    obtain ⟨hk,⟨l,rfl⟩⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    refine ⟨l,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩,rfl⟩
    exact Nat.pos_of_ne_zero (by intro h; simp [h] at hl)

lemma weighted_eq (R D : ℝ) (P : ℕ) {t : ℕ} (ht : 0 < t) :
    weightedDiff R P t D = ∑ d ∈ Icc 1 (P/t), coeff t d * blockDiff R P (t*d) D := by
  let f := fun k : ℕ =>
    D / ((t:ℝ)*k)^2 * blockW (D / (R*(t:ℝ)*k)) - blockW (((t:ℝ)*k)/R)
  have he : weightedDiff R P t D = ∑ k ∈ Icc 1 (P/t), ∑ d ∈ Icc 1 (P/t),
      if d ∣ k then coeff t d * f k else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [h_sum ht (mem_Icc.mp hk).1 (mem_Icc.mp hk).2,sum_mul]
    exact sum_congr rfl fun d _ => by split_ifs <;> simp [f]
  rw [he,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_multiple (mem_Icc.mp hd).1,Nat.div_div_eq_div_mul,
    blockDiff,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [f,Nat.cast_mul,mul_assoc]

lemma coeff_sum {P t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ P) {δ : ℝ} (hδ : 0 < δ) :
    (∑ d ∈ Icc 1 (P/t), |coeff t d|) ≤ (1+δ⁻¹)*(P:ℝ)^δ := by
  have hh := harmonic_le_one_add_log P
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  have hp : (1:ℝ) ≤ P := by exact_mod_cast ht.trans ht'
  refine (sum_le_sum (fun d _ => coeff_le ht)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (t:=Icc 1 P) (f:=fun d : ℕ => (d:ℝ)⁻¹)
    (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) (fun _ _ _ => by positivity)).trans (hh.trans ?_)
  rw [add_mul,one_mul,inv_mul_eq_div]
  exact add_le_add (Real.one_le_rpow hp hδ.le) (Real.log_le_rpow_div (by positivity) hδ)

end
end WangSieve.Block

end SourceWeightSplit

/- SwitchScalar -/
section SourceSwitchScalar

namespace WangSieve.Switch
open Finset RPoint Block
open scoped Classical
noncomputable section

def F (R : ℝ) (q : ℕ) := blockW ((q:ℝ)/R)
def G (R D : ℝ) (q : ℕ) := D/(q:ℝ)^2 * blockW (D/(R*q))
def diag (R : ℝ) (P : ℕ) := ∑ q ∈ Icc 1 P, q * F R q

lemma contract (P : ℕ) (D : ℤ) (f : ℕ → ℝ) :
    ∑ q ∈ Icc 1 P, (hWeight q * f q) * (∑ t ∈ q.divisors, kernel t D) =
      ∑ q ∈ (Icc 1 P).filter (fun q : ℕ => (q:ℤ) ∣ D), q * f q := by
  rw [sum_filter]
  refine sum_congr rfl fun q hq => ?_
  have h := (mem_Icc.mp hq).1
  have : NeZero q := ⟨Nat.ne_of_gt h⟩
  have hp := psi_pos q
  rw [kernel_sum q h,congrKernel_dvd,hWeight]
  split_ifs
  · field_simp
  · rw [mul_zero]

lemma filtered_eq {D : ℤ} (hd : D ≠ 0) {P : ℕ} (hp : D.natAbs ≤ P) :
    (Icc 1 P).filter (fun q : ℕ => (q:ℤ) ∣ D) = D.natAbs.divisors := by
  ext q
  have hn : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  rw [mem_filter,mem_Icc,Nat.mem_divisors,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact ⟨fun h => ⟨h.2,hn⟩,fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hn),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h.1).trans hp⟩,h.1⟩⟩

lemma swap_total {D : ℤ} {P : ℕ} (R : ℝ) (hp : D.natAbs ≤ P) :
    (∑ q ∈ Icc 1 P, (hWeight q * F R q) * (∑ t ∈ q.divisors, kernel t D)) =
    (if D = 0 then diag R P else 0) +
      ∑ q ∈ Icc 1 P, (hWeight q * G R |(D:ℝ)| q) * (∑ t ∈ q.divisors, kernel t D) := by
  rw [contract,contract]
  by_cases hd : D = 0
  · subst D
    simp [G,diag]
  rw [ite_eq_right hd,zero_add,filtered_eq hd hp]
  rw [← Nat.sum_div_divisors D.natAbs (fun q => (q:ℝ)*F R q)]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq',hn⟩ := Nat.mem_divisors.mp hq
  have hpos := Nat.pos_of_dvd_of_pos hq' (Nat.pos_of_ne_zero hn)
  rw [F,G,Nat.cast_div hq' (by positivity),Nat.cast_natAbs,Int.cast_abs]
  rw [div_div,mul_comm (q:ℝ) R]
  field_simp

lemma vanish {R N : ℝ} {D : ℤ} {q : ℕ} (hr : 1 ≤ R) (hd : |(D:ℝ)| ≤ N)
    (h : ⌊N/R⌋₊ < q) : G R |(D:ℝ)| q = 0 := by
  have hr0 := zero_lt_one.trans_le hr
  have hq : 0 < q := Nat.zero_le _ |>.trans_lt h
  have hh : N < R*q := by
    rw [mul_comm]
    exact (div_lt_iff₀ hr0).mp ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h))
  rw [G,w_small ((div_le_one (by positivity)).mpr (hd.trans hh.le)),mul_zero]

end
end WangSieve.Switch

end SourceSwitchScalar

/- SwitchCut -/
section SourceSwitchCut

namespace WangSieve.Switch
open Finset RPoint Block
open scoped Classical
noncomputable section

def low (Y q : ℕ) := q.divisors.filter (fun t => t ≤ Y)
def high (Y q : ℕ) := q.divisors.filter (fun t => ¬ t ≤ Y)

lemma small_iff {t q Y : ℕ} (hq : 0 < q) :
    t ∈ low Y q ↔ t ∈ Icc 1 Y ∧ t ∣ q := by
  rw [low,mem_filter,Nat.mem_divisors,mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hq,h.2⟩,h.1.1⟩,fun h => ⟨⟨h.2,hq.ne'⟩,h.1.2⟩⟩

lemma switch_small (P Y : ℕ) (f g : ℕ → ℝ) :
    (∑ q ∈ Icc 1 P, f q * ∑ t ∈ low Y q, g t) =
    ∑ t ∈ Icc 1 Y, g t * ∑ k ∈ Icc 1 (P/t), f (t*k) := by
  calc
    _ = ∑ q ∈ Icc 1 P, ∑ t ∈ Icc 1 Y, if t ∣ q then g t * f q else 0 := by
      refine sum_congr rfl fun q hq => ?_
      have he : low Y q = (Icc 1 Y).filter (· ∣ q) := by
        ext t
        rw [small_iff (mem_Icc.mp hq).1,mem_filter]
      rw [he,mul_comm,sum_mul,sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [← sum_filter,sum_multiple (mem_Icc.mp ht).1 (fun k => g t*f k),mul_sum]

lemma small_diff (R : ℝ) (P Y : ℕ) (D : ℤ) :
    (∑ q ∈ Icc 1 P, (hWeight q*(G R |(D:ℝ)| q-F R q)) *
      ∑ t ∈ low Y q, kernel t D) =
      ∑ t ∈ Icc 1 Y, kernel t D * weightedDiff R P t |(D:ℝ)| := by
  rw [switch_small P Y (fun q => hWeight q*(G R |(D:ℝ)| q-F R q)) (fun t => kernel t D)]
  refine sum_congr rfl fun t _ => ?_
  simp only [weightedDiff,G,F,Nat.cast_mul,mul_assoc]

lemma switched_entry {R N : ℝ} {D : ℤ} {P : ℕ} (hr : 1 ≤ R) (hd : |(D:ℝ)| ≤ N)
    (hp : N ≤ P) :
    (∑ q ∈ Icc 1 P, (hWeight q * F R q) * ∑ t ∈ high ⌊N/R⌋₊ q, kernel t D) =
    (if D = 0 then diag R P else 0) +
      ∑ t ∈ Icc 1 ⌊N/R⌋₊, kernel t D * weightedDiff R P t |(D:ℝ)| := by
  have hdp : D.natAbs ≤ P := by
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_natAbs,Int.cast_abs]
    exact hd.trans hp
  rw [← small_diff]
  have h := swap_total R hdp
  have he : (∑ q ∈ Icc 1 P, (hWeight q * F R q) *
      ∑ t ∈ q.divisors, kernel t D) =
      (∑ q ∈ Icc 1 P, (hWeight q * F R q) * ∑ t ∈ high ⌊N/R⌋₊ q, kernel t D) +
      ((∑ q ∈ Icc 1 P, (hWeight q * G R |(D:ℝ)| q) * ∑ t ∈ q.divisors, kernel t D) -
        ∑ q ∈ Icc 1 P, (hWeight q * (G R |(D:ℝ)| q - F R q)) * ∑ t ∈ low ⌊N/R⌋₊ q, kernel t D) := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have hk : (∑ t ∈ low ⌊N/R⌋₊ q, kernel t D) + (∑ t ∈ high ⌊N/R⌋₊ q, kernel t D) =
        ∑ t ∈ q.divisors, kernel t D :=
      sum_filter_add_sum_filter_not _ _ _
    rw [← hk]
    have hz : G R |(D:ℝ)| q * (∑ t ∈ high ⌊N/R⌋₊ q, kernel t D) = 0 := by
      by_cases hq' : ⌊N/R⌋₊ < q
      · rw [vanish hr hd hq',zero_mul]
      rw [sum_eq_zero,mul_zero]
      intro t ht
      obtain ⟨ht,hno⟩ := mem_filter.mp ht
      exact False.elim (hno ((Nat.le_of_dvd (mem_Icc.mp hq).1 (Nat.mem_divisors.mp ht).1).trans
        (le_of_not_gt hq')))
    linear_combination -(hWeight q) * hz
  linarith only [he,h]

end
end WangSieve.Switch

end SourceSwitchCut

/- SwitchForms -/
section SourceSwitchForms

namespace WangSieve.Switch
open Finset RPoint Block
open scoped Classical ComplexConjugate
noncomputable section

def massSum (R : ℝ) (P Y : ℕ) (A : Finset ZPoint) (a : Label) :=
  ∑ q ∈ Icc 1 P, (hWeight q * F R q) * ∑ t ∈ high Y q, kform A a t

lemma expand_mass (R : ℝ) (P Y : ℕ) (A : Finset ZPoint) (a : Label) :
    massSum R P Y A a = ∑ v ∈ A, ∑ w ∈ A, (conj (a v)*a w).re *
      (∑ q ∈ Icc 1 P, (hWeight q * F R q) * ∑ t ∈ high Y q, kernel t (det v w)) := by
  simp only [massSum,kform,mul_sum]
  conv_lhs =>
    arg 2; ext q
    rw [sum_comm]
    arg 2; ext v
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma mass_identity {R N : ℝ} {P : ℕ} {A : Finset ZPoint} (hr : 1 ≤ R) (hp : N ≤ P)
    (ha : Shape N A) (a : Label) :
    massSum R P ⌊N/R⌋₊ A a = diag R P * wt A a +
      mixed (Icc 1 ⌊N/R⌋₊) A A a a (byDist (weightedDiff R P)) := by
  rw [expand_mass,wt,mul_sum,mixed,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have he : ∑ w ∈ A, (conj (a v)*a w).re * (if det v w = 0 then diag R P else 0) =
      diag R P * ‖a v‖^2 := by
    rw [sum_eq_single_of_mem v hv]
    · have he : det v v = 0 := by unfold det; ring
      rw [ite_eq_left he,mul_comm,Complex.sq_norm]
      congr 1
      rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    · intro w hw hwv
      rw [ite_eq_right (fun h => hwv (ha.separate v hv w hw h).symm),mul_zero]
  rw [← he,← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [switched_entry hr (ha.diameter v hv w hw) hp,mul_add,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun t _ => (mul_assoc _ _ _).symm)

lemma f_le {R : ℝ} {q : ℕ} (hr : 1 ≤ R) (hq : 1 ≤ q) :
    (q:ℝ)*F R q ≤ R^2 * (q:ℝ)⁻¹ := by
  have hr0 := zero_lt_one.trans_le hr
  rw [F,blockW]
  split_ifs with h
  · have hm := sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
    have hh := pow_le_one₀ hm (sub_le_self (1:ℝ) (by positivity : 0 ≤ ((q:ℝ)/R)⁻¹)) (n:=5)
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) hh)
      (Nat.cast_nonneg _)).trans ?_
    exact le_of_eq (by field_simp)
  · rw [mul_zero]; positivity

lemma diag_bound {R : ℝ} {P : ℕ} {δ : ℝ} (hr : 1 ≤ R) (hp : 1 ≤ P) (hd : 0 < δ) :
    diag R P ≤ R^2 * ((1+δ⁻¹) * (P:ℝ)^δ) := by
  refine (sum_le_sum fun q hq => f_le hr (mem_Icc.mp hq).1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hh := harmonic_le_one_add_log P
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  rw [add_mul,one_mul,inv_mul_eq_div]
  exact hh.trans (add_le_add (Real.one_le_rpow (by exact_mod_cast hp) hd.le)
    (Real.log_le_rpow_div (by positivity) hd))

end
end WangSieve.Switch

end SourceSwitchForms

/- SwitchLower -/
section SourceSwitchLower

namespace WangSieve.Switch
open Finset RPoint Block
open scoped Classical
noncomputable section

lemma f_nonneg (R : ℝ) (q : ℕ) : 0 ≤ F R q := by
  rw [F,blockW]
  split_ifs with h
  · have := sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
    positivity
  · exact le_rfl

lemma f_lower {R : ℝ} {q : ℕ} (hr : 1 ≤ R) (hq : 2*R ≤ (q:ℝ)) (hq' : (q:ℝ) ≤ 8*R) :
    1 ≤ 2048*F R q := by
  have hr0 := zero_lt_one.trans_le hr
  have h2 := (le_div_iff₀ hr0).mpr hq
  have h8 := (div_le_iff₀ hr0).mpr hq'
  have hx : 0 < (q:ℝ)/R := by linarith
  have hl := inv_anti₀ hx h8
  have hu := inv_anti₀ (by norm_num : (0:ℝ)<2) h2
  have h : 1/2 ≤ 1-((q:ℝ)/R)⁻¹ := by linarith
  rw [F,blockW,ite_eq_left (by linarith : (1:ℝ) ≤ q/R)]
  calc
    _ = 2048 * (((8:ℝ)⁻¹)^2 * (1/2)^5) := by norm_num
    _ ≤ _ := by gcongr

lemma w_lower {R C : ℝ} {q : ℕ} (hr : 1 ≤ R) (hq : 2*R ≤ (q:ℝ)) (hq' : (q:ℝ) ≤ 8*R)
    (hc : (q.divisors.card:ℝ) ≤ C) :
    1 ≤ 2048 * C * (hWeight q * F R q) := by
  have hq0 : (0:ℝ) < q := by linarith
  have : NeZero q := ⟨(Nat.cast_pos.mp hq0).ne'⟩
  have hh : 1 ≤ C * hWeight q := by
    rw [hWeight,← mul_div_assoc,le_div_iff₀ (psi_pos q),one_mul,mul_comm]
    exact (psi_le_tau q).trans (mul_le_mul_of_nonneg_left hc hq0.le)
  exact (one_le_mul_of_one_le_of_one_le hh (f_lower hr hq hq')).trans_eq (by ring)

lemma mass_lower_bound {R N C : ℝ} {P : ℕ} {A : Finset ZPoint} {I : Finset ℕ}
    (hr : 1 ≤ R) (hN : 1 ≤ N) (hn : N ≤ R^2) (hp : 16*R^2 ≤ P) (hc : 0 ≤ C)
    (ht : ∀ q ∈ I, (q.divisors.card:ℝ) ≤ C)
    (ha : Shape N A) (hi : ∀ q ∈ I, 2*R ≤ (q:ℝ) ∧ (q:ℝ) ≤ 8*R) (a : Label) :
    (∑ q ∈ I, kform A a q) ≤ 2048*C*massSum R P ⌊N/R⌋₊ A a := by
  have hr0 := zero_lt_one.trans_le hr
  have hsub : I ⊆ Icc 1 P := by
    intro q hq
    obtain ⟨hl,hu⟩ := hi q hq
    exact mem_Icc.mpr ⟨by exact_mod_cast (show (1:ℝ) ≤ q by linarith),
      Nat.cast_le (α:=ℝ) |>.mp (by nlinarith)⟩
  have hk (q : ℕ) (h : q ∈ Icc 1 P) :
      0 ≤ hWeight q * F R q := mul_nonneg (h_bounds (mem_Icc.mp h).1).1 (f_nonneg R q)
  have hn' (q : ℕ) : 0 ≤ kform A a q := kform_nonneg ha.primitive a _
  rw [massSum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine sum_le_sum fun q hq => ?_
    obtain ⟨hl,hu⟩ := hi q hq
    have hh := w_lower hr hl hu (ht q hq)
    have hmem : q ∈ high ⌊N/R⌋₊ q := by
      have hq0 := (mem_Icc.mp (hsub hq)).1
      have hnr : N/R ≤ R := (div_le_iff₀ hr0).mpr (by nlinarith)
      have hlt : ⌊N/R⌋₊ < q := Nat.floor_lt (by positivity) |>.mpr (by linarith)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,Nat.ne_of_gt hq0⟩,not_le.mpr hlt⟩
    rw [← mul_assoc]
    exact (single_le_sum (f:=kform A a) (fun t _ => hn' t) hmem).trans
      (le_mul_of_one_le_left (sum_nonneg fun t _ => hn' t) hh)
  · exact fun q hq _ => mul_nonneg (by positivity) (mul_nonneg (hk q hq) (sum_nonneg fun t _ => hn' t))

end
end WangSieve.Switch

end SourceSwitchLower

/- SwitchCost -/
section SourceSwitchCost

namespace WangSieve.Switch
open Finset RPoint Block
open scoped Classical
noncomputable section

lemma scale_loss {P : ℕ} {R N δ : ℝ} (hr : 1 ≤ R) (hn : 1 ≤ N) (hd : 0 < δ)
    (hp : (P:ℝ) ≤ 32*R^2) :
    (P:ℝ)^δ ≤ (32:ℝ)^δ * (2*R*N)^(2*δ) := by
  have hr0 := zero_lt_one.trans_le hr
  have h : R ≤ 2*R*N := by nlinarith
  have hh := pow_le_pow_left₀ hr0.le h 2
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (hp.trans
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 32))) hd.le).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*R*N)]
  norm_num

lemma scale_budget {R N α : ℝ} (hr : 1 ≤ R) (hn : 1 ≤ N) (ha : α ≤ 2) :
    R^2 + N^(2*α-1)*R^(2-2*α) ≤ 4*((2*R)^2 + N^(2*α-1)*(2*R)^(2-2*α)) := by
  have hr0 := zero_lt_one.trans_le hr
  have hh : R^(2-2*α) ≤ 4*(2*R)^(2-2*α) := by
    rw [Real.mul_rpow (by norm_num) hr0.le,← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    have hx := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : (-2:ℝ) ≤ 2-2*α)
    have h : (2:ℝ)^(-2:ℝ) = 1/4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
    have hk : (1:ℝ)/4 ≤ (2:ℝ)^(2-2*α) := h.symm.trans_le hx
    exact (by norm_num : (1:ℝ) ≤ 4*(1/4)).trans (mul_le_mul_of_nonneg_left hk (by norm_num))
  have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ N^(2*α-1))
  nlinarith only [ht,sq_nonneg R]

lemma mass_upper {R N α δ C : ℝ} {P : ℕ} {A : Finset ZPoint} {a : Label}
    (hr : 1 ≤ R) (hn : 1 ≤ N) (hn' : N ≤ R^2) (ha : α ≤ 2) (hd : 0 < δ)
    (hp : 16*R^2 ≤ P) (hp' : (P:ℝ) ≤ 32*R^2)
    (hA : Shape N A) (hc : 1 ≤ C)
    (h : |mixed (Icc 1 ⌊N/R⌋₊) A A a a (byDist (weightedDiff R P))| ≤
      C*(R*N)^(2*δ) * (R^2 + N^(2*α-1) * R^(2-2*α)) * wt A a) :
    massSum R P ⌊N/R⌋₊ A a ≤
    ((1+δ⁻¹)*(32:ℝ)^δ + 4*C) * (2*R*N)^(2*δ) *
      ((2*R)^2 + N^(2*α-1)*(2*R)^(2-2*α)) * wt A a := by
  have hnp : N ≤ (P:ℝ) := by linarith
  have hp1 : 1 ≤ P := by exact_mod_cast (hn.trans hnp)
  have hw := wt_nonneg A a
  have h0 := zero_lt_one.trans_le hc
  rw [mass_identity hr hnp hA,add_mul,add_mul,add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ hw
    refine (diag_bound hr hp1 hd).trans ?_
    rw [mul_comm (R^2),mul_assoc (1+δ⁻¹) ((32:ℝ)^δ)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (scale_loss hr hn hd hp') (by positivity)) ?_
      (by positivity) (by positivity)
    exact (show R^2 ≤ (2*R)^2 by nlinarith).trans (le_add_of_nonneg_right (by positivity))
  · refine ((le_abs_self _).trans h).trans ?_
    apply mul_le_mul_of_nonneg_right _ hw
    have he := Real.rpow_le_rpow (by positivity : 0 ≤ R*N)
      (show R*N ≤ 2*R*N by nlinarith) (by positivity : 0 ≤ 2*δ)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left he h0.le) (scale_budget hr hn ha)
      (by positivity) (by positivity)).trans_eq ?_
    ring

end
end WangSieve.Switch

end SourceSwitchCost

/- SwitchMain -/
section SourceSwitchMain

namespace WangSieve
open Finset Switch
open scoped Classical

set_option maxHeartbeats 700000 in
theorem main_of_switched {α : ℝ} (_ha : 1 ≤ α) (hb : α ≤ 2) (h : SwitchedEstimate α) :
    MainWindow α := by
  intro ε hε
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hc,hh⟩ := h (2*δ) (by positivity)
  obtain ⟨D,hD,hτ⟩ := divisor_cost hd
  let V := D*(32:ℝ)^δ
  let B := (1+δ⁻¹)*(32:ℝ)^δ+4*C
  have hv : 0 < V := by unfold V; positivity
  have hb' : 0 < B := by unfold B; positivity
  refine ⟨2048*V*B,by positivity,?_⟩
  intro Q N hq hn hq' A hA I hI a
  let R := Q/2
  let P := ⌈16*R^2⌉₊
  have hr : 1 ≤ R := by unfold R; nlinarith
  have hrq : 2*R = Q := by unfold R; ring
  have hn' : N ≤ R^2 := by unfold R; linarith
  have hp : 16*R^2 ≤ (P:ℝ) := Nat.le_ceil _
  have hp' : (P:ℝ) ≤ 32*R^2 := by
    have hhP : (P:ℝ) < 16*R^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hi : ∀ q ∈ I, 2*R ≤ (q:ℝ) ∧ (q:ℝ) ≤ 8*R := by
    intro q hqI
    obtain ⟨hl,hh'⟩ := hI q hqI
    constructor <;> linarith
  have ht : ∀ q ∈ I, (q.divisors.card:ℝ) ≤ V*(2*R*N)^(2*δ) := by
    intro q hqI
    obtain ⟨hl,hh'⟩ := hi q hqI
    have h0 : (0:ℝ) < q := by linarith
    have hm : (q:ℝ) ≤ P := by nlinarith
    refine (hτ q (Nat.cast_pos.mp h0)).trans ?_
    rw [show V = D*(32:ℝ)^δ from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow h0.le hm hd.le).trans
      (scale_loss hr hn hd hp')) (by positivity)
  have hw := mass_upper hr hn hn' hb hd hp hp' hA hc (hh R N P hr hn hn' hp hp' A hA a)
  have hl := mass_lower_bound hr hn hn' hp (by positivity) ht hA hi a
  refine (hl.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq ?_
  rw [← hrq,show ε = 2*δ+2*δ by unfold δ; ring,Real.rpow_add (by positivity : 0 < 2*R*N)]
  unfold B wt
  ring

end WangSieve

end SourceSwitchMain
