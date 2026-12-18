import Conjectures.Erdos.P124.Part28
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPNTiming
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d m n u v W K t s R L H : ℕ}

def epnDense (B : Finset ℕ) (n W K : ℕ) :=
  ∀ S : Finset ℕ, epvSeparated W S → epvWindow (2^n) S →
    (∀ a ∈ S, epvMiss B a W K) → S.card ≤ 2^(n/10)

lemma epn_dense (H : epfAxes a b) (ha : a ∈ B) (hb : b ∈ B) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n W K m : ℕ, C ≤ n → n+3 ≤ m → m+8 ≤ W →
    W ≤ 4*n → W ≤ 2^n → C*K ≤ n → epfRecord a b m → epnDense B n W K := by
  let A := 5*(2*(a+b)+3)
  let C := 200*(200*A)+200+a
  have hA : 1 ≤ A := by unfold A; omega
  refine ⟨C,by unfold C; omega,?_⟩
  intro n W K m hn hm hw hw' hw'' hk hr S hs hu hf
  have h₁ : 200 ≤ n := by unfold C at hn; omega
  have h₂ : 200*(200*A)*K ≤ n :=
    (Nat.mul_le_mul_right K (show 200*(200*A) ≤ C from (Nat.le_add_right _ _).trans (Nat.le_add_right _ a))).trans hk
  apply evTiming_dense hA h₁ h₂
  apply (epn_record_card H ha hb hr hm hw hw'' (by unfold C at hn; omega) S hs hu hf).trans
  have he (r : ℕ) (hd : r ≤ a+b) :
      (evWords r W K).card ≤ 2^(2*(n/100))*(200*A)^K := by
    apply evWords_count (by omega)
    rw [show n/100*(200*A) = 5*(200*(n/100))*(2*(a+b)+3) by unfold A; ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply (Nat.mul_le_mul (show 7 ≤ 2^3 by decide)
    (Nat.mul_le_mul (he a (by omega)) (he b (by omega)))).trans
  rw [show 4*(n/100)+3 = 3+(2*(n/100)+2*(n/100)) by omega,pow_add,pow_add,
    show 2*K=K+K by omega,pow_add]
  exact le_of_eq (by ring)

lemma epn_records (H : epfAxes a b) (hL : 1 ≤ L) :
    ∃ᶠ m : ℕ in atTop, ∃ k : ℕ, L*m+3 ≤ k ∧ k ≤ 2*(L*m) ∧ epfRecord a b k := by
  obtain ⟨C,hC,h⟩ := H.records
  apply frequently_atTop.2
  intro M
  let N := L*(M+6)
  obtain ⟨k,_,hk,hr⟩ := h (C*(N+1)^3+1) (by
    have hh : 1 ≤ (N+1)^3 := Nat.one_le_pow _ _ (by omega)
    nlinarith)
  have hk' : N < k := by
    by_contra! h
    exact (Nat.not_succ_le_self _)
      (hk.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : k+1 ≤ N+1) 3)))
  let m := (k-3)/L
  have hk₃ : 3 ≤ k := by unfold N at hk'; nlinarith
  have hk₄ : k-3+3=k := Nat.sub_add_cancel hk₃
  have hm : M+3 ≤ m := (Nat.le_div_iff_mul_le hL).mpr (by unfold N at hk'; nlinarith only [hk₄,hk',hL])
  have hv : L*m ≤ k-3 := Nat.mul_div_le _ _
  have hw : k-3 < L*(m+1) := Nat.lt_mul_div_succ _ hL
  refine ⟨m,by omega,k,by omega,?_,hr⟩
  have he : 3*L ≤ m*L := Nat.mul_le_mul_right _ (by omega)
  nlinarith only [he,hw,hk₄,hL]

lemma epn_ignite (hp : epfModel B p) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n a W K, a ≤ 2^n → W ≤ 2^n →
      2^(C*K*(Nat.log 2 (n+2)+1)) ≤ W → ¬epvMiss B a W K := by
  obtain ⟨A,hA⟩ := evIgnite_events hp.radix hp.gcd hp.independent
  refine ⟨A+3,by omega,?_⟩
  intro n a W K ha hW hw h
  apply h
  intro x hx hx₁ hx₂
  obtain ⟨t,hat,ht,hx⟩ := evShell_of hx hx₁ hx₂
  let L := (A+3)*(Nat.log 2 (n+2)+1)
  have hW' : 2^(L*K) ≤ W := by convert hw using 2; unfold L; ring
  apply evIgnite_count hat ht hW'
  intro i hi
  let w := 2^(L*i)
  let R := 2^(L*(i+1))
  have hw' : w ≤ R := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.le_succ i))
  have hR : R ≤ W := (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L hi)).trans hW'
  apply hA t w R (n+2) _ (by omega) (by unfold w; exact Nat.two_pow_pos _) hw' x hx
  · unfold R w
    rw [Nat.mul_add,mul_one,pow_add]
    simpa only [L,mul_assoc,mul_left_comm,mul_comm] using
      Nat.mul_le_mul_left (2^(L*i)) (evIgnite_length A (n+2))
  rw [pow_add]
  norm_num
  omega

end EPNTiming

section EPNPush
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {A : ℕ → ℝ} {a b d m n u v W K t s R L H i : ℕ} {C D Z : ℝ}

def epnPush (A : ℕ → ℝ) (W : ℕ) (D Z : ℝ) (a : ℕ) :=
  (a = 0 ∨ 1/D ≤ epnMass A a (a+W)) → Z + 6/D ≤ epnMass A (a+W) (a+6*W)

def epnWork (B : Finset ℕ) (i : ℕ) (A : ℕ → ℝ) (C : ℝ) :=
  ∀ (a j s K v : ℕ) (full : Bool),
    a ≤ j → j+6 ≤ s → K ≤ s-j → s ≤ v → i ≤ v →
    (full = true → a = 0) → C * epfLL (v - a) ≤ K → epfIgnition B a s v K →
    0 < epfGain A full a j →
      (K:ℝ) ≤ C * Real.log (epfMax A v / epfGain A full a j)

lemma epn_push (ha : epfMeans A) (hc : 1 ≤ C) (h : epnWork B i A C)
    (hi : i+6 ≤ W) (hk : K ≤ W) (hD : 1 ≤ D)
    (hl : C*epfLL (6*W) ≤ K) (hr : C * (Z+6/D+Real.log (2*D)) ≤ K)
    (hg : ¬epvMiss B a W K) : epnPush A W D Z a := by
  intro hh
  let full := decide (a = 0)
  have ht : full = true → a = 0 := of_decide_eq_true
  have hm : full = false → 1/D ≤ epnMass A a (a+W) :=
    fun he => hh.resolve_left (of_decide_eq_false he)
  obtain ⟨j,hj,hj',hp,hv⟩ := epn_gain ha (Nat.le_add_right a W) hD ht hm
  have he := h a j (a+2*W) K (a+6*W) full hj (by omega) (by omega) (by omega)
    (by omega) ht (by simpa using hl) (of_not_not hg) hp
  have hp := zero_lt_one.trans_le hc
  have hh := (mul_le_mul_iff_right₀ hp).mp
    ((hr.trans he).trans (mul_le_mul_of_nonneg_left (hv _) hp.le))
  exact le_of_add_le_add_right hh

lemma epn_none (ha : epfMeans A) (hD : 1 ≤ D) (hz : 1 ≤ Z)
    (h : ∀ i < m, epnPush A W D Z (a+i*W))
    (hf : epnMass A (a+m*W) (a+(m+6)*W) < Z) :
    ∀ i < m, a+i*W ≠ 0 ∧ epnMass A (a+i*W) (a+(i+1)*W) < 1/D := by
  have hd := zero_lt_one.trans_le hD
  have hh (i : ℕ) (hi : i ≤ m) :
      ∀ j, i ≤ j → j < m → a+j*W ≠ 0 ∧ epnMass A (a+j*W) (a+(j+1)*W) < 1/D := by
    induction hi using Nat.decreasingInduction with
    | self => intros; omega
    | of_succ i hi ih =>
      intro j hj hj'
      rcases hj.eq_or_lt with rfl|he
      · change _ ∧ epnMass A _ _ < _
        by_contra! h'
        have ht : a+i*W = 0 ∨ 1/D ≤ epnMass A (a+i*W) (a+i*W+W) := by
          by_cases h₀ : a+i*W=0
          · exact Or.inl h₀
          exact Or.inr (by simpa [add_mul,add_assoc] using h' h₀)
        have hv := h i hi ht
        let r := min 5 (m-(i+1))
        have hr : r ≤ 5 := min_le_left _ _
        have hh : epnMass A (a+i*W+W) (a+i*W+W+r*W) ≤ 5/D := by
          rw [← epn_cells]
          refine (sum_le_sum (g:=fun _ => 1/D) (fun k hk => ?_)).trans ?_
          · have hk' : i+1+k < m := by rw [mem_range] at hk; unfold r at hk; omega
            simpa only [add_mul,one_mul,add_assoc] using (ih _ (by omega) hk').2.le
          rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hr) hd.le
        have h₀ : epnMass A (a+i*W+W+r*W) (a+i*W+6*W) < Z := by
          rcases le_total 5 (m-(i+1)) with hr|hr
          · simp only [r,min_eq_left hr,epnMass,show a+i*W+W+5*W = a+i*W+6*W by ring,
              sub_self]
            linarith
          have he : a+i*W+W+r*W = a+m*W := by
            unfold r
            rw [min_eq_right hr,show a+i*W+W = a+(i+1)*W by ring,add_assoc,← add_mul,
              Nat.add_sub_of_le hi]
          rw [he]
          refine lt_of_le_of_lt (epn_enlarge ha le_rfl ?_) hf
          rw [add_mul]
          have := Nat.mul_le_mul_right W (show i ≤ m by omega)
          omega
        rw [epn_split A _ (a+i*W+W+r*W)] at hv
        linarith only [hv,hh,h₀,show 5/D ≤ 6/D from div_le_div_of_nonneg_right (by norm_num) hd.le]
      exact ih j he hj'
  exact fun i hi => hh 0 (Nat.zero_le _) i (Nat.zero_le _) hi

end EPNPush

section EPNBlock
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {A : ℕ → ℝ} {a b d m n u v W V K Q P t s R L H i : ℕ} {C D Z : ℝ}

lemma epn_steady (ha : epfMeans A) (hv : a*V ≤ n)
    (h : ∀ t ≤ n, epnPush A V 1 1 t) :
    1 ≤ epnMass A (a*V) (a*V+6*V) := by
  by_cases h₀ : a = 0
  · have hh := h 0 (Nat.zero_le _) (Or.inl rfl)
    rw [h₀,zero_mul,zero_add]
    simp only [zero_add,div_one] at hh
    exact (le_trans (by norm_num) hh).trans (epn_enlarge ha (Nat.zero_le _) le_rfl)
  by_contra! h'
  have hh : ∀ k < a, epnPush A V 1 1 (0+k*V) := by
    intro k hk
    rw [zero_add]
    exact h _ ((Nat.mul_le_mul_right V hk.le).trans hv)
  rw [← add_mul] at h'
  have he := epn_none ha le_rfl le_rfl hh (by simpa using h') 0 (by omega)
  exact he.1 (by simp)

lemma epn_force_next (ha : epfMeans A) (hQ : 1 ≤ Q) (hZ : 1 ≤ Z)
    (hh : 1 ≤ epnMass A a (a+6*(Q*W))) (h : ∀ i < 12*Q, epnPush A W (6*Q) Z (a+i*W))
    (hi : i < Q) : Z ≤ epnMass A (a+6*(Q*W)+i*(6*W)) (a+6*(Q*W)+(i+1)*(6*W)) := by
  let m := 6*Q+i*6
  have hp : (1:ℝ) ≤ 6*Q := by exact_mod_cast (show 1 ≤ 6*Q by omega)
  by_contra! hn
  rw [show a+6*(Q*W)+i*(6*W) = a+m*W by unfold m; ring,
    show a+6*(Q*W)+(i+1)*(6*W) = a+(m+6)*W by unfold m; ring] at hn
  have he := epn_none ha hp hZ (fun j hj => h j (by unfold m at hj; omega)) hn
  have hs : ∑ j ∈ range (6*Q), epnMass A (a+j*W) (a+(j+1)*W) <
      ∑ _ ∈ range (6*Q), (1:ℝ)/(6*Q) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
      (fun j hj => (he j (by rw [mem_range] at hj; unfold m; omega)).2)
  rw [epn_cells,mul_assoc,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
    mul_one_div,div_self (by positivity)] at hs
  exact hs.not_ge hh

lemma epn_full_block (ha : epfMeans A) (hQ : 1 ≤ Q) (hZ : 1 ≤ Z)
    (hh : 1 ≤ epnMass A a (a+6*(Q*W))) (h : ∀ i < 12*Q, epnPush A W (6*Q) Z (a+i*W)) :
    Q*Z ≤ epnMass A a (a+12*(Q*W)) := by
  have ht := sum_le_sum (s:=range Q) (fun i hi => epn_force_next ha hQ hZ hh h (mem_range.mp hi))
  rw [epn_cells,sum_const,card_range,nsmul_eq_mul,
    show a+6*(Q*W)+Q*(6*W)=a+12*(Q*W) by ring] at ht
  exact ht.trans (epn_enlarge ha (Nat.le_add_right _ _) le_rfl)

def epnFault (B : Finset ℕ) (W K Q j : ℕ) :=
  ∃ k < 12*Q, epvMiss B (j*(12*(Q*W))+k*W) W K

lemma epn_faults (hd : epnDense B n W K) (hp : P*(12*(Q*W)) ≤ 2^n)
    (S : Finset ℕ) (hs : S ⊆ range P) (hf : ∀ j ∈ S, epnFault B W K Q j) (hw : 1 ≤ W) :
    S.card ≤ 2^(n/10) := by
  choose! k hk he using hf
  let t (j : ℕ) := j*(12*(Q*W))+k j*W
  have ht (i j : ℕ) (hi : i ∈ S) (h : i < j) : t i + W ≤ t j := by
    unfold t
    rw [add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,← mul_assoc 12]
    have h₁ := Nat.mul_le_mul_right W (show k i + 1 ≤ 12*Q from hk _ hi)
    have h₂ := Nat.mul_le_mul_right (12*Q*W) h
    rw [Nat.succ_mul] at h₂
    omega
  have hu : Set.InjOn t S := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · have := ht i j hi h
      omega
    · exact h
    · have := ht j i hj h
      omega
  rw [← card_image_of_injOn hu]
  apply hd
  · rintro _ hi _ hj h
    obtain ⟨i,hii,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hjj,rfl⟩ := mem_image.mp hj
    rcases lt_trichotomy i j with h'|rfl|h'
    · have := ht i j hii h'
      omega
    · omega
    · have := ht j i hjj h'
      omega
  · intro _ _ _ hj
    obtain ⟨j,hjj,rfl⟩ := mem_image.mp hj
    have hh := Nat.mul_le_mul_right (12*(Q*W)) (mem_range.mp (hs hjj))
    rw [Nat.succ_mul] at hh
    have he := Nat.mul_le_mul_right W (hk j hjj).le
    rw [mul_assoc] at he
    unfold t
    omega
  · intro _ hj
    obtain ⟨j,hjj,rfl⟩ := mem_image.mp hj
    exact he _ hjj

end EPNBlock

section EPNCount
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {A : ℕ → ℝ} {a b d m n u v W V K Q P t s R L H i : ℕ} {C D Z : ℝ}

lemma epn_count (ha : epfMeans A) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hZ : 1 ≤ Z)
    (hd : epnDense B n W K) (hp : P*(12*(Q*W)) ≤ 2^n) (hp' : 2*2^(n/10) ≤ P)
    (hl : ∀ t ≤ 2^n, epnPush A (Q*W) 1 1 t)
    (hs : ∀ t, ¬epvMiss B t W K → epnPush A W (6*Q) Z t) :
    (P:ℝ)*(Q*Z) ≤ 2*epnMass A 0 (P*(12*(Q*W))) := by
  let V := 12*(Q*W)
  let S := (range P).filter (epnFault B W K Q)
  let T := range P \ S
  have hh : S ⊆ range P := filter_subset _ _
  have h₀ := epn_faults hd hp S hh (fun _ hj => (mem_filter.mp hj).2) hW
  have hc : P ≤ 2*T.card := by rw [show T.card = P-S.card by simp [T,card_sdiff_of_subset hh]]; omega
  have h₁ (j : ℕ) (hj : j ∈ T) : Q*Z ≤ epnMass A (j*V) ((j+1)*V) := by
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    have he : ¬epnFault B W K Q j := fun h => hj' (mem_filter.mpr ⟨hj,h⟩)
    have hv : j*V ≤ 2^n := (Nat.mul_le_mul_right V (mem_range.mp hj).le).trans hp
    have hb : 1 ≤ epnMass A (j*V) (j*V+6*(Q*W)) := by
      unfold V at hv ⊢
      rw [← mul_assoc j] at hv ⊢
      exact epn_steady ha hv hl
    rw [add_mul,one_mul]
    exact epn_full_block ha hQ hZ hb (fun i hi => hs _ (fun h => he ⟨i,hi,h⟩))
  have hv := (sum_le_sum h₁).trans
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=range P) (t:=S))
      (fun j _ _ => epn_positive ha (Nat.mul_le_mul_right _ (Nat.le_succ j))))
  have he : ∑ j ∈ range P, epnMass A (j*V) ((j+1)*V) = epnMass A 0 (P*V) := by
    simpa using epn_cells A 0 V P
  rw [sum_const,nsmul_eq_mul,he] at hv
  have hz := zero_lt_one.trans_le hZ
  calc (P:ℝ)*(Q*Z)
    _ ≤ 2*T.card*(Q*Z) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by norm_num)

lemma epn_loglog {n u : ℕ} (h : u ≤ 2^n) :
    epfLL u ≤ (Nat.log 2 (n+2) + 2 : ℝ) := by
  have hh : (u:ℝ) ≤ 2^n := by exact_mod_cast h
  have hu : (u:ℝ)+4 ≤ 2^(n+3) := by
    rw [pow_add]
    linarith only [hh,one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)]
  have he := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at he
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+2)
  have ht' : (n:ℝ)+3 ≤ (2:ℝ)^(Nat.log 2 (n+2)+1) := by exact_mod_cast ht
  have ht'' : Real.log ((u:ℝ)+4) ≤ 2^(Nat.log 2 (n+2)+1) := by
    push_cast at he
    nlinarith only [he,ht',Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  have he' := Real.log_le_log (Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) u])) ht''
  rw [Real.log_pow] at he'
  push_cast at he'
  unfold epfLL
  nlinarith only [he',Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2))]

lemma epn_log_scale (H : ℕ) :
    ∀ᶠ m : ℕ in atTop, Nat.log 2 (H*m+2) + 2 ≤ 4*(Nat.log 2 m+1) := by
  filter_upwards [eventually_ge_atTop (H+2)] with m hm
  have hh : H*m+2 ≤ m^2 := by nlinarith
  have he := hh.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) m).le 2)
  rw [← pow_mul] at he
  have ht := Nat.log_mono_right (b:=2) he
  rw [Nat.log_pow (by decide)] at ht
  omega

end EPNCount

section EPNScale
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {A : ℕ → ℝ} {a b d m n u v W V K Q P t s R L H i : ℕ} {C D Z : ℝ}

lemma epn_size (hH : 8 ≤ H) (i : ℕ) :
    ∀ᶠ m : ℕ in atTop, let n := H*m; let W := 4*n
      1 ≤ m ∧ 8 ≤ n ∧ i+6 ≤ W ∧ 2^(n/2)*(12*(2^m*W)) ≤ 2^n ∧
        2*2^(n/10) ≤ 2^(n/2) ∧ m ≤ 2^(n/2)*(12*(2^m*W)) := by
  filter_upwards [eventually_ge_atTop (i+6),epf_dom_pow_nat 1 (48*H)] with m hm he
  let n := H*m
  let W := 4*n
  have hn : 8*m ≤ n := Nat.mul_le_mul_right _ hH
  have hW : m ≤ W := by unfold W; omega
  have hv : 12*W ≤ 2^m := by
    rw [pow_one] at he
    unfold W n
    nlinarith
  refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
  · rw [mul_left_comm 12]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)).trans (by
      rw [← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega)
  · rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    omega
  exact hW.trans (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 12))
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))

lemma epn_long (ha : epfMeans A) (hc : 1 ≤ C) (h : epnWork B i A C)
    (ht : 1 ≤ t) (hct : C ≤ t) (hw : i+6 ≤ V) (hv : 6*V ≤ 2^n)
    (hl : C*((Nat.log 2 (n+2):ℝ)+2) ≤ 4*t)
    (he : ¬epvMiss B a V (16*t)) (hk : 16*t ≤ V) : epnPush A V 1 1 a := by
  refine epn_push ha hc h hw hk le_rfl ?_ ?_ he
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left (epn_loglog hv) (zero_le_one.trans hc),hl,
      Nat.cast_nonneg (α:=ℝ) t]
  · push_cast
    norm_num
    nlinarith only [Real.log_two_lt_d9,hct,hc]

lemma epn_short (ha : epfMeans A) (hc : 1 ≤ C) (h : epnWork B i A C)
    (ht : C ≤ t) (hm : 1 ≤ m) (hw : i+6 ≤ W) (hv : 6*W ≤ 2^n)
    (hl : Nat.log 2 (n+2)+2 ≤ 4*m)
    (he : ¬epvMiss B a W (32*t*m)) (hk : 32*t*m ≤ W) : epnPush A W (6*↑(2^m:ℕ)) m a := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  refine epn_push ha hc h hw hk (by push_cast; linarith) ?_ ?_ he
  · have hh : epfLL (6*W) ≤ 4*m := (epn_loglog hv).trans (by exact_mod_cast hl)
    push_cast
    nlinarith only [hh,hc,ht,hp,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) m)]
  · push_cast
    rw [← mul_assoc,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2*6)
    have h₃ : 6/(6*(2:ℝ)^m) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hu : (m:ℝ)+6/(6*2^m)+(Real.log (2*6)+m*Real.log 2) ≤ 32*m := by
      have hk : (m:ℝ)*Real.log 2 ≤ m := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
      exact (add_le_add (add_le_add le_rfl h₃) (add_le_add h₁ hk)).trans (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hu (zero_le_one.trans hc),
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) m)]

end EPNScale

section EPNFire
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {A : ℕ → ℝ} {a b d m n u v W V K Q P t s R L H i : ℕ} {C : ℝ}

lemma epn_steady_all (hp : epfModel B p) (ha : epfMeans A) (hc : 1 ≤ C) (h : epnWork B i A C)
    (ht : C ≤ t) (H : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ V, i+6 ≤ V → 2^m ≤ V → 6*V ≤ 2^(H*m) →
      ∀ a ≤ 2^(H*m), epnPush A V 1 1 a := by
  obtain ⟨E,hE,he⟩ := epn_ignite hp
  have ht' : 1 ≤ t := by exact_mod_cast hc.trans ht
  filter_upwards [epn_log_scale H,epf_dom_log_nat 2 (E*(16*t)*4)] with m h₁ h₂ V hi hm hv a h₀
  let k := t*(Nat.log 2 m+1)
  have hk : t ≤ k := Nat.le_mul_of_pos_right _ (by omega)
  have hh : E*(16*k)*(Nat.log 2 (H*m+2)+1) ≤ m := by
    refine (Nat.mul_le_mul_left _ (show Nat.log 2 (H*m+2)+1 ≤ 4*(Nat.log 2 m+1)
      by omega)).trans ?_
    unfold k
    exact le_trans (le_of_eq (by ring)) h₂
  have h₃ : C*((Nat.log 2 (H*m+2):ℝ)+2) ≤ 4*k := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (Nat.log 2 (H*m+2):ℝ)+2)).trans ?_
    have h₃ := Nat.mul_le_mul_left t h₁
    have hu : t*(Nat.log 2 (H*m+2)+2) ≤ 4*k :=
      h₃.trans_eq (by unfold k; ring)
    exact_mod_cast hu
  have hk' : 16*k ≤ m :=
    (Nat.le_mul_of_pos_left _ hE).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hh)
  exact epn_long ha hc h (ht'.trans hk) (ht.trans (by exact_mod_cast hk)) hi hv h₃
    (he _ _ _ _ h₀ (by omega) ((Nat.pow_le_pow_right (by decide) hh).trans hm))
    (hk'.trans (m.lt_two_pow_self.le.trans hm))

lemma epn_small_all (ha : epfMeans A) (hc : 1 ≤ C) (h : epnWork B i A C)
    (ht : C ≤ t) (hH : 32*t ≤ H) :
    ∀ᶠ m : ℕ in atTop, let W := 4*(H*m); i+6 ≤ W → 6*W ≤ 2^(H*m) →
      ∀ a, ¬epvMiss B a W (32*t*m) → epnPush A W (6*↑(2^m:ℕ)) m a := by
  filter_upwards [epn_log_scale H,epf_dom_log_nat 1 1,eventually_ge_atTop 1] with m h₁ h₂ hm _W hW hv a he
  simp only [one_mul,pow_one] at h₂
  exact epn_short ha hc h ht hm hW hv (by omega) he
    ((Nat.mul_le_mul_right m hH).trans (by omega))

lemma epn_high_n (ha : epfMeans A) (hH : 8 ≤ H) :
    ∀ᶠ m : ℕ in atTop, let n := H*m; let W := 4*n
      2*epnMass A 0 (2^(n/2)*(12*(2^m*W))) < (↑(2^(n/2):ℕ):ℝ)*(↑(2^m:ℕ)*m:ℝ) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (epn_slow ha (by positivity : 0 < 1/(96*(H:ℝ))))
  filter_upwards [epn_size hH 0,eventually_ge_atTop M] with m hm h
  let n := H*m
  let W := 4*n
  have hu := hM _ (h.trans hm.2.2.2.2.2)
  have hpos : (0:ℝ) < H := by positivity
  change 2*epnMass A 0 (2^(n/2)*(12*(2^m*W))) < _
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hu (by norm_num : (0:ℝ)<2))
  push_cast
  field_simp
  <;> ring

theorem epn_free (hp : epfModel B p) (ha : epfMeans A) (hf : epfFreeChain B i A) : False := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨t,ht⟩ := exists_nat_gt C
  have ht' : 1 ≤ t := by exact_mod_cast hC.trans ht.le
  obtain ⟨a,ha',b,hb',hax⟩ := hp.axes
  obtain ⟨D,hD,hd⟩ := epn_dense hax ha' hb'
  let H := D*(32*t)+8
  have hH : 8 ≤ H := by unfold H; omega
  have htH : 32*t ≤ H := (Nat.le_mul_of_pos_left _ hD).trans (by unfold H; omega)
  have hv := (epn_records hax (show 1 ≤ H by omega)).and_eventually
    ((epn_size hH i).and ((epn_high_n ha hH).and
    ((epn_steady_all hp ha hC h ht.le H).and ((epn_small_all ha hC h ht.le htH).and
      (eventually_ge_atTop D)))))
  obtain ⟨m,⟨k,hk,hk',hr⟩,⟨hm,hn,hi,hu,hu',_⟩,hh,hl,hs,hm'⟩ := hv.exists
  let n := H*m
  let W := 4*n
  have h₁ : 6*(2^m*W) ≤ 2^n :=
    (show 6*(2^m*W) ≤ 12*(2^m*W) by omega).trans
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hu)
  have h₂ : W ≤ 2^m*W := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hd' : epnDense B n W (32*t*m) := by
    have hn' : 8 ≤ n := hn
    have h₃ : D ≤ n := hm'.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < H))
    apply hd n W _ k h₃ hk (by unfold W n; omega) le_rfl (by omega) _ hr
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold H; omega)
  exact hh.not_ge (epn_count ha (Nat.two_pow_pos _) (by omega)
    (by exact_mod_cast hm) hd' hu hu'
    (hl _ (hi.trans h₂) (Nat.le_mul_of_pos_right _ (by omega)) h₁)
    (hs hi ((Nat.mul_le_mul_left _ h₂).trans h₁)))

theorem epn_strict (hp : epfModel B p) (hs : epfStrict B p) (hc : epfClockCover B)
    (i : ℕ) (f : ℤ → ℝ) (hf : epfProfile B p i f) : False := by
  obtain ⟨A,ha,hA⟩ := epf_free_chain hp hf hs hc
  exact epn_free hp ha hA

end EPNFire

section EPGLiftWave
open Finset AddChar ZMod ComplexConjugate
open scoped Classical
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    {M : ℕ} [NeZero M]

noncomputable def epgWave (w : α → ℝ) (Z : α → ℤ) (k : ZMod M) :=
  ∑ x, (w x:ℂ) * stdAddChar ((Z x:ZMod M)*k)

noncomputable def epgMassAt (w : α → ℝ) (Z : α → ℤ) (z : ZMod M) :=
  ∑ x ∈ univ.filter (fun x => (Z x:ZMod M) = z), w x

lemma epg_mass_at (w : α → ℝ) (Z : α → ℤ) (z : ZMod M) :
    (M:ℂ) * epgMassAt w Z z =
      ∑ k : ZMod M, epgWave w Z k * stdAddChar (-(z*k)) := by
  have hh (x : α) (k : ZMod M) : (Z x:ZMod M)*k + -(z*k) = k*((Z x:ZMod M)-z) := by ring
  simp only [epgWave,sum_mul,mul_assoc,← map_add_eq_mul,hh]
  rw [sum_comm]
  simp only [← mul_sum,epf_char_orthog,mul_ite,mul_zero]
  simp only [epgMassAt,Complex.ofReal_sum,
    mul_sum,sum_filter]
  exact sum_congr rfl fun _ _ => by split <;> simp [mul_comm]

lemma epg_mass_le (w : α → ℝ) (Z : α → ℤ) (z : ZMod M) :
    (M:ℝ) * epgMassAt w Z z ≤ ∑ k : ZMod M, ‖epgWave w Z k‖ := by
  have hh := norm_sum_le univ (fun k : ZMod M => epgWave w Z k * stdAddChar (-(z*k)))
  rw [← epg_mass_at] at hh
  simp only [norm_mul,epf_char_norm,mul_one,Complex.norm_natCast,Complex.norm_real] at hh
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans hh

lemma epg_mass_set {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (Z : α → ℤ) (S : Finset α)
    (z : ZMod M) (hz : ∀ x ∈ S, (Z x:ZMod M) = z) :
    (M:ℝ) * (∑ x ∈ S, w x) ≤ ∑ k : ZMod M, ‖epgWave w Z k‖ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (epg_mass_le _ _ z)
  exact sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_filter.mpr ⟨mem_univ _,hz _ hx⟩) (fun x _ _ => hw x)

lemma epg_wave_add (w : α → ℝ) (v : β → ℝ) (X : α → ℤ) (Y : β → ℤ) (k : ZMod M) :
    epgWave (fun z : α × β => w z.1 * v z.2) (fun z => X z.1 + Y z.2) k =
      epgWave w X k * epgWave v Y k := by
  rw [epgWave,Fintype.sum_prod_type,epgWave,epgWave,sum_mul]
  simp only [Complex.ofReal_mul,Int.cast_add,add_mul,map_add_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma epg_wave_neg (w : α → ℝ) (X : α → ℤ) (k : ZMod M) :
    epgWave w (fun x => -X x) k = conj (epgWave w X k) := by
  simp only [epgWave,map_sum,map_mul,Complex.conj_ofReal,Int.cast_neg,neg_mul,epf_char_conj]

omit [Fintype ι] in
lemma epg_char_sum (S : Finset ι) (g : ι → ZMod M) :
    stdAddChar (∑ i ∈ S, g i) = ∏ i ∈ S, stdAddChar (g i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S h ih => rw [sum_insert h,prod_insert h,map_add_eq_mul,ih]

lemma epg_wave_prod [DecidableEq ι] {A : ι → Type*} [∀ i,Fintype (A i)]
    (w : ∀ i, A i → ℝ) (Z : ∀ i, A i → ℤ) (k : ZMod M) :
    epgWave (fun x : ∀ i, A i => ∏ i, w i (x i)) (fun x => ∑ i, Z i (x i)) k =
      ∏ i, epgWave (w i) (Z i) k := by
  simp only [epgWave,Complex.ofReal_prod,Int.cast_sum,sum_mul,epg_char_sum,
    ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => (w i z:ℂ) * stdAddChar ((Z i z:ZMod M)*k))).symm

end EPGLiftWave

section EPAtomRate
open Finset Filter Topology
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d m n u v i j : ℕ} {ζ τ : ℝ}

lemma epa_char (p : ℕ → ℝ) (i : ℕ) {M : ℕ} [NeZero M] (t : ZMod M) :
    epgWave (fun x : Fin b => p x) (fun x => ((x.val*b^i:ℕ):ℤ)) t =
      epfRay b p (t.val/(M:ℝ)*(b:ℝ)^i) := by
  rw [epf_ray_sum,← Fin.sum_univ_eq_sum_range,epgWave]
  apply sum_congr rfl
  intro x _
  rw [← epg_unit_grid,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow]
  exact congrArg (fun y => (p x:ℂ)*epfUnit y) (by ring)

lemma epa_moment (hp : epfModel B p) (hb : b ∈ B) (hj : j < b) (τ : ℝ) (n : ℕ) :
    ((b:ℝ)*p b j)^n ≤ ∑ a ∈ range (b^n),
      ∏ k ∈ range n, epfFloor b (p b) τ ((a:ℝ)/(b:ℝ)^n * (b:ℝ)^k) := by
  have hr := hp.radix _ hb
  haveI : NeZero (b^n) := ⟨by positivity⟩
  let X : Fin n → Fin b := fun _ => ⟨j,hj⟩
  let Z (i : Fin n) (x : Fin b) := ((x.val*b^i.val:ℕ):ℤ)
  let W (_ : Fin n) (x : Fin b) := p b x
  have hw (x : Fin n → Fin b) : 0 ≤ ∏ i, W i (x i) :=
    prod_nonneg fun _ _ => hp.nonneg b hb _
  have hh := epg_mass_set hw (fun x => ∑ i, Z i (x i)) {X}
    (↑(∑ i, Z i (X i)):ZMod (b^n)) (by simp)
  have he (t : ZMod (b^n)) :
      epgWave (fun x : Fin n → Fin b => ∏ i, W i (x i)) (fun x => ∑ i, Z i (x i)) t =
        ∏ k ∈ range n, epfRay b (p b) (t.val/(b:ℝ)^n*(b:ℝ)^k) := by
    rw [epg_wave_prod (A:=fun _ => Fin b) W Z,← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl (fun i _ => by simpa [Z,W] using epa_char (b:=b) (p b) i t)
  rw [mul_pow]
  refine le_trans ?_ (hh.trans ?_)
  · simp [W,X]
  rw [← epg_zmod_sum]
  apply sum_le_sum
  intro t _
  rw [he,norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_right _ _)

lemma epa_atom (hp : epfModel B p) (hb : b ∈ B) (hj : j < b)
    (hr : epfRate b (epfFloor b (p b) τ) (1-ζ)) :
    p b j ≤ Real.exp (-ζ*Real.log b) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b from lt_of_lt_of_le (by decide)
    (hp.radix _ hb))
  have hs : ∀ ε : ℝ, 0 < ε → (b:ℝ)*p b j ≤ (b:ℝ)^(1-ζ+ε) := by
    intro ε hε
    obtain ⟨N,hN⟩ := hr ε hε
    obtain ⟨Z,hZ,hz⟩ := hN (N+1) (by omega)
    rw [Real.rpow_mul_natCast hb'.le] at hz
    apply (pow_le_pow_iff_left₀ (mul_nonneg hb'.le (hp.nonneg _ hb j))
      (Real.rpow_nonneg hb'.le _) (Nat.succ_ne_zero N)).mp
    refine (epa_moment hp hb hj τ _).trans ((sum_le_sum (fun a ha => ?_)).trans hz)
    simpa using (hZ a (mem_range.mp ha)).2 0 le_rfl zero_le_one
  have hv : (b:ℝ)*p b j ≤ (b:ℝ)^(1-ζ+0:ℝ) := by
    have hh : Continuous (fun ε : ℝ => (b:ℝ)^(1-ζ+ε)) :=
      continuous_const.rpow (continuous_const.add continuous_id) (fun _ => Or.inl hb'.ne')
    exact ge_of_tendsto (hh.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
      (eventually_mem_nhdsWithin.mono fun ε he => hs ε he)
  rw [add_zero,sub_eq_add_neg,Real.rpow_add hb',Real.rpow_one,Real.rpow_def_of_pos hb',
    mul_comm (Real.log _)] at hv
  exact (mul_le_mul_iff_right₀ hb').mp hv

lemma epq_strong_strict (hp : epfModel B p) (h : epfStrict B p) : epqStrong B p := by
  obtain ⟨τ,κ,_,_,hs,hκ⟩ := h
  exact ⟨κ,hs,fun b hb => ⟨(hκ _ hb).1.le,fun _ hj =>
    epa_atom hp hb hj (hκ _ hb).2.2⟩⟩

lemma epq_strong_triple (hp : epfModel B p) (h : epfTriple B p d τ) : epqStrong B p := by
  refine ⟨epfAtom,?_,fun b hb => ⟨?_,fun i hi => ?_⟩⟩
  · rw [h.radices]
    rcases h.last with rfl|rfl <;> norm_num [epfAtom,epfSel]
  · unfold epfAtom epfSel
    split_ifs <;> norm_num
  have hu := hp.radix _ hb
  have he := h.atom b hb i hi
  rwa [Real.rpow_def_of_pos (by positivity : 0 < (b:ℝ)),mul_comm (Real.log _)] at he

end EPAtomRate

section EPStrictClose
open Finset Filter
open scoped Classical Pointwise

theorem ep_suffices_strict {M : epqBase} {W : epqWeight M}
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1)
    (hm : M.valid) (hi : M.independent) (ht : epfStrict M.B W.p)
    (hc : epfClockCover M.B) (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k := by
  have hp := W.model hm hi hg
  exact ep_suffices_positive hs hg hm hi (epq_strong_strict hp ht) (epn_strict hp ht hc) k

end EPStrictClose

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebRoots {Q : ℝ[X]} (hQ : Q ≠ 0)
    (ht : ∀ t < h, X^T ∣ taylor (t:ℝ) Q) : h*T ≤ Q.natDegree := by
  let S := (range h).image (fun t : ℕ => (t:ℝ))
  have hs : S.card = h := by
    unfold S
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
  have hc : ∀ x ∈ S, T ≤ Multiset.count x Q.roots := by
    intro x hx
    obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.count_roots,rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
    exact le_natTrailingDegree (mt (taylor_eq_zero _ _).mp hQ)
      (X_pow_dvd_iff.mp (ht t (mem_range.mp ht')))
  apply le_trans (b:=∑ x ∈ S, Multiset.count x Q.roots)
  · simpa only [sum_const,smul_eq_mul,hs] using Finset.sum_le_sum hc
  apply le_trans (b:=∑ x ∈ S ∪ Q.roots.toFinset, Multiset.count x Q.roots)
  · exact sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; omega)
  rw [Multiset.sum_count_eq_card (fun x hx => mem_union_right _ (Multiset.mem_toFinset.mpr hx))]
  exact Polynomial.card_roots' Q

open Matrix

lemma ebDet_dvd (hR : R ≤ r) {M : Matrix (Fin r) (Fin r) ℝ[X]}
    (hd : ∀ i j, j.val < R → X^T ∣ M i j) : X^(R*T) ∣ M.det := by
  let e : Fin R ↪ Fin r := Fin.castLEEmb hR
  let S := univ.map e
  have hs : S.card = R := by simp [S]
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset S univ _ (subset_univ _))
  have h : ∀ j ∈ S, X^T ∣ M (σ j) j := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    exact hd _ _ k.isLt
  have he := Finset.prod_dvd_prod_of_dvd (fun _ => (X:ℝ[X])^T) _ h
  simpa only [Finset.prod_const,hs,← pow_mul,mul_comm T R] using he

lemma ebDet_div (hR : R ≤ r) {M : Matrix (Fin r) (Fin r) ℝ[X]}
    {N : Matrix (Fin r) (Fin r) ℝ} (hn : N.det ≠ 0)
    (he : ∀ i j, j.val < R → ∀ u < T,
      ∑ k, (taylor (t:ℝ) (M i k)).coeff u * N k j = 0) :
    X^(R*T) ∣ taylor (t:ℝ) M.det := by
  have hu : IsUnit (C N.det : ℝ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)
  apply hu.dvd_mul_right.mp
  change X^(R*T) ∣ (taylorAlgHom (t:ℝ)).toRingHom M.det * (C : ℝ →+* ℝ[X]) N.det
  rw [RingHom.map_det,RingHom.map_det,← Matrix.det_mul]
  apply ebDet_dvd hR
  intro i j hj
  rw [X_pow_dvd_iff]
  intro u hu
  rw [Matrix.mul_apply,finsetSum_coeff]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,coeff_mul_C]
  exact he i j hj u hu

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

open Matrix
variable {A B : Fin r → ℝ} {F : Fin r → ℝ[X]}

noncomputable def ebShift (A : Fin r → ℝ) (F : Fin r → ℝ[X]) :=
  Matrix.of fun i j : Fin r => C (A j ^ i.val) * taylor (i.val:ℝ) (F j)

lemma ebShift_ne (ha : Function.Injective A) (ha' : ∀ i, A i ≠ 0) (hf : ∀ i, F i ≠ 0) :
    (ebShift A F).det ≠ 0 := by
  let M := ebShift A F
  have hn (i j) : M i j ≠ 0 := mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (ha' j)))
    (mt (taylor_eq_zero _ _).mp (hf j))
  have hd (i j) : (M i j).natDegree = (F j).natDegree := by
    unfold M ebShift
    rw [Matrix.of_apply,
      natDegree_C_mul (pow_ne_zero _ (ha' j)),natDegree_taylor]
  have hl : (Matrix.of fun i j => (M i j).leadingCoeff) =
      Matrix.of fun i j => (F j).leadingCoeff * (Matrix.vandermonde A)ᵀ i j := by
    ext i j
    simp [M,ebShift,leadingCoeff_mul,leadingCoeff_taylor,Matrix.vandermonde_apply,mul_comm]
  have he := elDet_top hd hn
  rw [hl,Matrix.det_mul_row,Matrix.det_transpose] at he
  intro h
  change M.det = 0 at h
  rw [h,coeff_zero] at he
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    leadingCoeff_ne_zero.mpr (hf i)) (Matrix.det_vandermonde_ne_zero_iff.mpr ha) he.symm

lemma ebZero (ha : Function.Injective A) (ha' : ∀ i, A i ≠ 0) (hb : Function.Injective B)
    (hf : ∀ i, F i ≠ 0) (hd : ∀ i, (F i).natDegree ≤ P)
    (hr : r ≤ h) (hR : R ≤ r)
    (he : ∀ t < 2*h, ∀ u < T, ∀ v < R,
      ∑ i, (taylor (t:ℝ) (F i)).coeff u * B i^v * A i^t = 0) :
    h*(R*T) ≤ r*P := by
  apply le_trans (b:=(ebShift A F).det.natDegree)
  · apply ebRoots (ebShift_ne ha ha' hf)
    intro t ht
    let N := Matrix.of fun i j => A i^t * Matrix.vandermonde B i j
    have hn : N.det ≠ 0 := by
      rw [Matrix.det_mul_column]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero t (ha' i))
        (Matrix.det_vandermonde_ne_zero_iff.mpr hb)
    apply ebDet_div hR hn
    intro i j hj u hu
    apply Eq.trans _ (he (t+i.val) (by omega) u hu j.val hj)
    apply Finset.sum_congr rfl
    intro k _
    simp only [N,ebShift,Matrix.of_apply,taylor_mul,taylor_C,taylor_taylor,
      coeff_C_mul,Matrix.vandermonde_apply,Nat.cast_add,pow_add]
    ring
  simpa only [Fintype.card_fin] using elDet_deg (A:=ebShift A F) (d:=P)
    (fun i j => (natDegree_C_mul_le _ _).trans ((natDegree_taylor _ _).le.trans (hd j)))

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

variable {ι σ : Type} [Fintype ι] [Fintype σ] {A B : ι → ℝ} {F : ι → ℝ[X]}

lemma ebFree (ha : Function.Injective A) (ha' : ∀ i, A i ≠ 0) (hb : Function.Injective B)
    (hd : ∀ i, (F i).natDegree ≤ K*h)
    (hs : Fintype.card ι ≤ h) (hk : K < T) (ht : Fintype.card ι*K < T*T)
    (he : ∀ t < 2*h, ∀ u < T, ∀ v < T,
      ∑ i, (taylor (t:ℝ) (F i)).coeff u * B i^v * A i^t = 0) :
    ∀ i, F i = 0 := by
  intro i
  by_contra hi
  let S := {i : ι // F i ≠ 0}
  let r := Fintype.card S
  let e := (Fintype.equivFin S).symm
  let f : Fin r → ι := Subtype.val ∘ e
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hr : r ≤ Fintype.card ι := by simpa using Fintype.card_le_of_injective f hf
  have hp : 0 < r := Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  have hh : h*(min r T*T) ≤ r*(K*h) := by
    apply ebZero (ha.comp hf) (fun j => ha' (f j)) (hb.comp hf) (F:=F ∘ f)
      (fun j => (e j).property) (fun j => hd (f j)) (hr.trans hs) (min_le_left _ _)
    intro t ht' u hu v hv
    let g (j : ι) := (taylor (t:ℝ) (F j)).coeff u * B j^v * A j^t
    have hg : (∑ j : S, g j.val) = ∑ j : ι, g j := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => F j ≠ 0) g]
      exact (add_zero _).symm.trans (congrArg _ (Finset.sum_eq_zero (fun j _ => by
        simp [g,not_not.mp j.property])).symm)
    exact (e.sum_comp (fun j => g j.val)).trans (hg.trans (he t ht' u hu v (by omega)))
  have hh' : min r T*T ≤ r*K := by
    rw [← mul_assoc r K,mul_comm (r*K)] at hh
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  rcases le_total r T with h1|h1
  · rw [min_eq_left h1] at hh'
    exact hk.not_ge (Nat.le_of_mul_le_mul_left hh' hp)
  rw [min_eq_right h1] at hh'
  exact ht.not_ge (hh'.trans (Nat.mul_le_mul_right _ hr))

abbrev ebRow (h T : ℕ) := Fin (2*h) × Fin T × Fin T

noncomputable def ebMat (A B : ι → ℝ) (U : σ → ℝ[X]) (h T : ℕ)
    (p : ebRow h T) (q : ι × σ) : ℝ :=
  (taylor (p.1.val:ℝ) (U q.2)).coeff p.2.1.val * B q.1^p.2.2.val * A q.1^p.1.val

lemma ebMat_expand (U : σ → ℝ[X]) (c : σ → ℝ) (x y z : ℝ) (u : ℕ) :
    (taylor x (∑ j, U j * C (c j))).coeff u * y * z =
      ∑ j, (taylor x (U j)).coeff u * y * z * c j := by
  simp only [map_sum,taylor_mul,taylor_C,finsetSum_coeff,coeff_mul_C,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ebMat_free {U : σ → ℝ[X]}
    (ha : Function.Injective A) (ha' : ∀ i, A i ≠ 0) (hb : Function.Injective B)
    (hd : ∀ j, (U j).natDegree ≤ K*h)
    (hs : Fintype.card ι ≤ h) (hk : K < T) (ht : Fintype.card ι*K < T*T)
    (hf : ∀ c : σ → ℝ, (∑ j, U j * C (c j)) = 0 → ∀ j, c j = 0)
    (c : ι × σ → ℝ) (he : ∀ p, ∑ q, ebMat A B U h T p q * c q = 0) : c = 0 := by
  let F (i : ι) := ∑ j, U j * C (c (i,j))
  have hd' (i : ι) : (F i).natDegree ≤ K*h := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact hd j
  have hh : ∀ i, F i = 0 := by
    apply ebFree ha ha' hb hd' hs hk ht
    intro t ht' u hu v hv
    have hh := he (⟨t,ht'⟩,⟨u,hu⟩,⟨v,hv⟩)
    rw [Fintype.sum_prod_type] at hh
    simp only [ebMat] at hh
    simp only [F,ebMat_expand]
    exact hh
  funext p
  obtain ⟨i,j⟩ := p
  exact hf (fun j => c (i,j)) (hh i) j

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

noncomputable def ebExp (x : ℝ) (J : ℕ) :=
  ∑ j ∈ range J, C (x^j/(j.factorial:ℝ)) * X^j

lemma ebExp_eval (x y : ℝ) (J : ℕ) : (ebExp x J).eval y = elSeries J (x*y) := by
  simp only [ebExp,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,elSeries,mul_pow,div_mul_eq_mul_div]

lemma ebExp_coeff (x : ℝ) (J n : ℕ) :
    (ebExp x J).coeff n = if n < J then x^n/(n.factorial:ℝ) else 0 := by
  simp [ebExp,finsetSum_coeff,coeff_C_mul,coeff_X_pow]

lemma ebExp_deg (x : ℝ) (J : ℕ) : (ebExp x J).natDegree ≤ J := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact (mem_range.mp hj).le

lemma ebExp_ch (x : ℝ) (n k : ℕ) :
    ((n+k).choose k : ℝ) * (x^(n+k)/((n+k).factorial:ℝ)) =
      x^k/(k.factorial:ℝ) * (x^n/(n.factorial:ℝ)) := by
  have he : (((n+k).choose k : ℝ) * k.factorial * n.factorial) = (n+k).factorial := by
    rw [mul_right_comm]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  rw [pow_add]
  field_simp
  linear_combination x^n*x^k*he

lemma ebExp_hasse (x : ℝ) (J k : ℕ) :
    hasseDeriv k (ebExp x J) = C (x^k/(k.factorial:ℝ)) * ebExp x (J-k) := by
  ext n
  rw [hasseDeriv_coeff,ebExp_coeff,coeff_C_mul,ebExp_coeff]
  split_ifs with h h' h'
  · exact ebExp_ch x n k
  · omega
  · omega
  · simp

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

noncomputable def ebTerm (α B : ℝ) (U : ℝ[X]) (J : ℕ) (x : ℝ) (u v : ℕ) :=
  (taylor x U).coeff u * B^v * elSeries (J-v) (α*B*x)

noncomputable def ebGen (α B : ℝ) (U : ℝ[X]) (J v : ℕ) :=
  U * (C (B^v) * ebExp (α*B) (J-v))

lemma ebGen_deg (α B : ℝ) (U : ℝ[X]) (J v : ℕ) :
    (ebGen α B U J v).natDegree ≤ U.natDegree + J := by
  apply natDegree_mul_le.trans
  exact Nat.add_le_add_left ((natDegree_C_mul_le _ _).trans
    ((ebExp_deg _ _).trans (Nat.sub_le _ _))) _

lemma ebGen_eq (α B : ℝ) (U : ℝ[X]) (J v : ℕ) (x : ℝ) (u : ℕ) :
    (taylor x (ebGen α B U J v)).coeff u =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u,
      (α^p.2/(p.2.factorial:ℝ)) * ebTerm α B U J x p.1 (v+p.2) := by
  rw [ebGen,taylor_mul,taylor_mul,taylor_C,coeff_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_C_mul,taylor_coeff x (ebExp _ _),ebExp_hasse,eval_mul,eval_C,ebExp_eval,
    ebTerm,Nat.sub_sub,pow_add,mul_pow]
  ring

variable {ι : Type} [Fintype ι] {B : ι → ℝ} {U : ι → ℝ[X]} {α : ℝ} {c : ι → ℝ}

lemma ebGen_rec (x : ℝ) (u v : ℕ)
    (hg : ∑ i, ebGen α (B i) (U i) J v * C (c i) = 0)
    (ih : ∀ a b, a+b=u → a<u →
      ∑ i, ebTerm α (B i) (U i) J x a (v+b) * c i = 0) :
    ∑ i, ebTerm α (B i) (U i) J x u v * c i = 0 := by
  have he := congrArg (fun Q => (taylor x Q).coeff u) hg
  simp only [map_sum,map_zero,coeff_zero,finsetSum_coeff,taylor_mul,taylor_C,coeff_mul_C,
    ebGen_eq,Finset.sum_mul] at he
  rw [Finset.sum_comm,Finset.sum_eq_single (u,0)] at he
  · simpa using he
  · rintro ⟨a,b⟩ hp hne
    have hh : a+b = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h' : a < u := by
      by_contra! h
      exact hne (Prod.ext (show a = u by omega) (show b = 0 by omega))
    simp only [mul_assoc,← Finset.mul_sum,ih a b hh h',mul_zero]
  · simp

lemma ebGen_zero (x : ℝ) (hg : ∀ v < T,
    ∑ i, ebGen α (B i) (U i) J v * C (c i) = 0) :
    ∀ u v, u+v<T → ∑ i, ebTerm α (B i) (U i) J x u v * c i = 0 := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro v h
    apply ebGen_rec x u v (hg v (by omega))
    exact fun a b ha hb => ih a hb (v+b) (by omega)

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

open Matrix Module
variable {ι σ κ : Type} [Fintype ι] [Fintype σ] [Fintype κ]
    {B : ι → ℝ} {U : ι → ℝ[X]} {α : ℝ} {c : ι → ℝ}

lemma ebRank {M : ι → σ → ℝ} {N : κ → σ → ℝ}
    (hk : ∀ c : σ → ℝ, (∀ k, ∑ j, N k j*c j = 0) → ∀ i, ∑ j, M i j*c j = 0) :
    ∃ W : Submodule ℝ (ι → ℝ), (∀ j, (fun i => M i j) ∈ W) ∧
      finrank ℝ W ≤ Fintype.card κ := by
  let f := (Matrix.of M).mulVecLin
  let g := (Matrix.of N).mulVecLin
  have he : LinearMap.ker g ≤ LinearMap.ker f := by
    intro c hc
    exact funext (hk c (fun k => congrFun (LinearMap.mem_ker.mp hc) k))
  refine ⟨LinearMap.range f,fun j => ⟨Pi.single j 1, Matrix.mulVec_single_one _ _⟩,?_⟩
  have h1 := Submodule.finrank_mono he
  have h2 := f.finrank_range_add_finrank_ker
  have h3 := g.finrank_range_add_finrank_ker
  have h4 := (LinearMap.range g).finrank_le
  rw [Module.finrank_pi] at h4
  omega

lemma ebGen_trivial (hU : ∀ i, (U i).natDegree ≤ P)
    (he : ∀ k ≤ P+J, ∑ i, (ebGen α (B i) (U i) J v).coeff k * c i = 0) :
    ∑ i, ebGen α (B i) (U i) J v * C (c i) = 0 := by
  ext k
  rw [finsetSum_coeff,coeff_zero]
  simp only [coeff_mul_C]
  rcases le_or_gt k (P+J) with h|h
  · exact he k h
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt ((ebGen_deg _ _ _ _ _).trans (Nat.add_le_add_right (hU i) J)) h),zero_mul]

noncomputable def ebApprox (α : ℝ) (B : ι → ℝ) (U : σ → ℝ[X]) (h T J : ℕ)
    (p : ebRow h T) (q : ι × σ) : ℝ :=
  ebTerm α (B q.1) (U q.2) J p.1.val p.2.1.val p.2.2.val

lemma ebApprox_ker (hU : ∀ i, (U i).natDegree ≤ P)
    (hc : ∀ p : Fin (2*T) × Fin (P+J+1),
      ∑ i, (ebGen α (B i) (U i) J p.1.val).coeff p.2.val * c i = 0)
    (x : ℝ) (hu : u < T) (hv : v < T) :
    ∑ i, ebTerm α (B i) (U i) J x u v * c i = 0 := by
  apply ebGen_zero x (T:=2*T) _ u v (by omega)
  intro w hw
  exact ebGen_trivial hU (fun k hk => hc (⟨w,hw⟩,⟨k,by omega⟩))

lemma ebApprox_rank {U : σ → ℝ[X]} (hU : ∀ i, (U i).natDegree ≤ P)
    (α : ℝ) (B : ι → ℝ) (h T J : ℕ) :
    ∃ W : Submodule ℝ (ebRow h T → ℝ),
      (∀ j, (fun i => ebApprox α B U h T J i j) ∈ W) ∧
      finrank ℝ W ≤ 2*T*(P+J+1) := by
  let N (p : Fin (2*T) × Fin (P+J+1)) (q : ι × σ) :=
    (ebGen α (B q.1) (U q.2) J p.1.val).coeff p.2.val
  rw [show 2*T*(P+J+1) = Fintype.card (Fin (2*T) × Fin (P+J+1)) by simp]
  apply ebRank (N:=N)
  intro c hc p
  simp only [N] at hc
  simp only [ebApprox]
  exact ebApprox_ker (ι:=ι × σ) (B:=fun i => B i.1) (U:=fun i => U i.2)
    (α:=α) (c:=c) (J:=J) (fun i => hU i.2) hc p.1.val p.2.1.isLt p.2.2.isLt

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebBin_degree (k : ℕ) : (elBin k).natDegree = k := by
  rw [elBin,natDegree_C_mul (by positivity),descPochhammer_natDegree]

lemma ebBin_ne (k : ℕ) : elBin k ≠ 0 := by
  intro h
  have he := elBin_nat k k
  simp [h] at he

lemma ebBin_zero : elBin 0 = 1 := by simp [elBin]

lemma ebBin_Pascal (k : ℕ) : taylor 1 (elBin (k+1)) = elBin (k+1) + elBin k := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℝ))).mono
  rintro _ ⟨i,rfl⟩
  change (taylor 1 (elBin (k+1))).eval (i:ℝ) = _
  rw [taylor_eval,← Nat.cast_succ,elBin_nat,eval_add,elBin_nat,elBin_nat,Nat.choose,
    Nat.cast_add,add_comm]

lemma ebBin_back (k : ℕ) :
    taylor (-1) (elBin (k+1)) = elBin (k+1) - taylor (-1) (elBin k) := by
  have he := congrArg (taylor (-1)) (ebBin_Pascal k)
  rw [taylor_taylor,neg_add_cancel,taylor_zero,map_add] at he
  exact eq_sub_iff_add_eq.mpr he.symm

lemma ebBin_step (k : ℕ) :
    elBin (k+1) = C (((k+1:ℕ):ℝ)⁻¹) * (X * taylor (-1) (elBin k)) := by
  simp only [elBin,descPochhammer_succ_left,Nat.factorial_succ,Nat.cast_mul,mul_inv,
    map_mul,mul_comp,C_comp,taylor_apply,map_neg,map_one,← sub_eq_add_neg]
  ring

lemma ebV_dvd (hk : k+1 ≤ h) :
    elInteger ((Nat.lcmUpto h:ℝ) * ((k+1:ℕ):ℝ)⁻¹) := by
  have hd : k+1 ∣ Nat.lcmUpto h := Finset.dvd_lcm
    (f:=id) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _,hk⟩)
  obtain ⟨j,hj⟩ := hd
  refine ⟨j,?_⟩
  rw [hj,Nat.cast_mul,Int.cast_natCast]
  field_simp

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

def ebNice (h T : ℕ) (Q : ℝ[X]) (x : ℝ) : Prop :=
  ∀ u < T, elInteger ((Nat.lcmUpto h:ℝ)^u * Q.coeff u) ∧ |Q.coeff u| ≤ x

variable {Q S : ℝ[X]}

lemma ebNice_mono (hQ : ebNice h T Q x) (hxy : x ≤ y) : ebNice h T Q y :=
  fun u hu => ⟨(hQ u hu).1,(hQ u hu).2.trans hxy⟩

lemma ebNice_one (h T : ℕ) : ebNice h T 1 1 := by
  intro u _
  cases u
  · simp [elInteger,coeff_one]
  simp [elInteger,coeff_one]

lemma ebInteger_add (hx : elInteger x) (hy : elInteger y) : elInteger (x+y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m+n,Int.cast_add _ _⟩

lemma ebNice_add (hQ : ebNice h T Q x) (hS : ebNice h T S y) :
    ebNice h T (Q+S) (x+y) := by
  intro u hu
  obtain ⟨h₁,h₂⟩ := hQ u hu
  obtain ⟨h₃,h₄⟩ := hS u hu
  rw [coeff_add,mul_add]
  exact ⟨ebInteger_add h₁ h₃,(abs_add_le _ _).trans (add_le_add h₂ h₄)⟩

lemma ebNice_sub (hQ : ebNice h T Q x) (hS : ebNice h T S y) :
    ebNice h T (Q-S) (x+y) := by
  intro u hu
  obtain ⟨h₁,h₂⟩ := hQ u hu
  obtain ⟨h₃,h₄⟩ := hS u hu
  rw [coeff_sub,mul_sub]
  exact ⟨elInteger_sub h₁ h₃,(abs_sub _ _).trans (add_le_add h₂ h₄)⟩

lemma ebNice_step (hQ : ebNice h T Q x) (hx : 0 ≤ x) (hk : k+1 ≤ h) :
    ebNice h T (C (((k+1:ℕ):ℝ)⁻¹) * (X*Q)) x := by
  rintro (_|u) hu
  · simp [elInteger,hx]
  obtain ⟨h₁,h₂⟩ := hQ u (by omega)
  rw [coeff_C_mul,coeff_X_mul,pow_succ]
  constructor
  · convert elInteger_mul (ebV_dvd hk) h₁ using 1
    ring
  rw [abs_mul,abs_inv,Nat.abs_cast]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
    (by exact_mod_cast Nat.succ_pos k))).trans h₂

lemma ebNice_zero (T : ℕ) (hk : k ≤ h) :
    ebNice h T (elBin k) (2^k) ∧ ebNice h T (taylor (-1) (elBin k)) (2^k) := by
  induction k with
  | zero =>
    simp only [ebBin_zero,taylor_one,pow_zero]
    exact ⟨ebNice_one _ _,ebNice_one _ _⟩
  | succ k ih =>
    have hh := (ih (by omega)).2
    have hu : ebNice h T (elBin (k+1)) (2^k) := by
      rw [ebBin_step]
      exact ebNice_step hh (by positivity) hk
    refine ⟨ebNice_mono hu (by rw [pow_succ]; linarith [show (0:ℝ) ≤ 2^k by positivity]),?_⟩
    rw [ebBin_back,pow_succ,mul_two]
    exact ebNice_sub hu hh

lemma ebNice_bin (T t : ℕ) (hk : k ≤ h) :
    ebNice h T (taylor (t:ℝ) (elBin k)) (2^(t+k)) := by
  induction t generalizing k with
  | zero =>
    rw [Nat.cast_zero,taylor_zero,zero_add]
    exact (ebNice_zero T hk).1
  | succ t ih =>
    cases k with
    | zero =>
      rw [ebBin_zero,taylor_one]
      exact ebNice_mono (ebNice_one _ _) (one_le_pow₀ (by norm_num))
    | succ k =>
      rw [Nat.cast_succ,← taylor_taylor,ebBin_Pascal,map_add]
      apply ebNice_mono (ebNice_add (ih hk) (ih (k:=k) (by omega)))
      rw [show t+1+(k+1) = t+(k+1)+1 by omega,pow_succ (2:ℝ) (t+(k+1)),mul_two]
      exact add_le_add le_rfl (pow_le_pow_right₀ (by norm_num) (by omega))

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebInteger_sum {ι : Type} {S : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ S, elInteger (f i)) : elInteger (∑ i ∈ S, f i) := by
  rw [← Finset.sum_attach]
  exact elInteger_sum fun i => h i.val i.property

lemma ebNice_mul {Q S : ℝ[X]} (hQ : ebNice h T Q x) (hS : ebNice h T S y) :
    ebNice h T (Q*S) (T*(x*y)) := by
  intro u hu
  rw [coeff_mul,Finset.mul_sum]
  constructor
  · apply ebInteger_sum
    intro p hp
    have hh : p.1+p.2=u := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hh,pow_add,mul_mul_mul_comm]
    exact elInteger_mul (hQ _ (by omega)).1 (hS _ (by omega)).1
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ ∈ Finset.HasAntidiagonal.antidiagonal u, x*y)
  · apply Finset.sum_le_sum
    intro p hp
    have hh : p.1+p.2=u := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [abs_mul]
    exact mul_le_mul (hQ _ (by omega)).2 (hS _ (by omega)).2 (abs_nonneg _)
      ((abs_nonneg _).trans (hQ _ (by omega)).2)
  rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul]
  have hx := (abs_nonneg _).trans (hQ u hu).2
  have hy := (abs_nonneg _).trans (hS u hu).2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)

noncomputable def ebBasis (h w r : ℕ) := (elBin h)^w * elBin r

lemma ebBasis_ne (h w r : ℕ) : ebBasis h w r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (ebBin_ne _)) (ebBin_ne _)

lemma ebBasis_deg (h w r : ℕ) : (ebBasis h w r).natDegree = h*w+r := by
  rw [ebBasis,natDegree_mul (pow_ne_zero _ (ebBin_ne _)) (ebBin_ne _),natDegree_pow,
    ebBin_degree,ebBin_degree,mul_comm]

lemma ebBasis_nice (ht : t < 2*h) (hr : r ≤ h) (hT : T ≤ 2^h) (w : ℕ) :
    ebNice h T (taylor (t:ℝ) (ebBasis h w r)) (2^(4*h*(w+1))) := by
  induction w with
  | zero =>
    rw [ebBasis,pow_zero,one_mul]
    exact ebNice_mono (ebNice_bin T t hr) (pow_le_pow_right₀ (by norm_num) (by omega))
  | succ w ih =>
    rw [show ebBasis h (w+1) r = elBin h * ebBasis h w r by
      rw [ebBasis,ebBasis,pow_succ',mul_assoc],taylor_mul]
    apply ebNice_mono (ebNice_mul (ebNice_bin T t le_rfl) ih)
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (T:ℝ) ≤ 2^h by exact_mod_cast hT) (by positivity))
    rw [← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebBase_free {ι : Type} [Fintype ι] {U : ι → ℝ[X]}
    (hu : ∀ i, U i ≠ 0) (hd : Function.Injective fun i => (U i).natDegree)
    (c : ι → ℝ) (he : (∑ i, U i * C (c i)) = 0) : ∀ i, c i = 0 := by
  intro i
  by_contra hi
  let S := univ.filter (fun j => c j ≠ 0)
  have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun j => (U j).natDegree) hs
  have hh := congrArg (fun Q => Q.coeff (U j).natDegree) he
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single j] at hh
  · rw [coeff_mul_C,coeff_natDegree] at hh
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hu j)) (mem_filter.mp hj).2 hh
  · intro l _ hl
    rw [coeff_mul_C]
    by_cases h : c l = 0
    · simp [h]
    have hn : (U l).natDegree ≠ (U j).natDegree := fun e => hl (hd e)
    rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_ne (hmax _ (mem_filter.mpr ⟨mem_univ _,h⟩)) hn),zero_mul]
  simp

noncomputable def ebBase (K h : ℕ) (j : Fin K × Fin h) := ebBasis h j.1.val j.2.val

lemma ebBase_deg (K h : ℕ) (j : Fin K × Fin h) : (ebBase K h j).natDegree ≤ K*h := by
  rw [ebBase,ebBasis_deg,mul_comm K]
  apply le_trans _ (Nat.mul_le_mul_left h j.1.isLt)
  rw [Nat.mul_succ]
  exact Nat.add_le_add_left j.2.isLt.le _

lemma ebBase_inj (K h : ℕ) :
    Function.Injective fun j => (ebBase K h j).natDegree := by
  intro i j he
  simp only [ebBase,ebBasis_deg] at he
  have hw : i.1.val = j.1.val := by
    rcases lt_trichotomy i.1.val j.1.val with h1|h1|h1
    · have h2 := Nat.mul_le_mul_left h h1
      rw [Nat.mul_succ] at h2
      omega
    · exact h1
    have h2 := Nat.mul_le_mul_left h h1
    rw [Nat.mul_succ] at h2
    omega
  rw [hw] at he
  exact Prod.ext (Fin.ext hw) (Fin.ext (Nat.add_left_cancel he))

lemma ebBase_nice (ht : t < 2*h) (hT : T ≤ 2^h) (j : Fin K × Fin h) :
    ebNice h T (taylor (t:ℝ) (ebBase K h j)) (2^(4*h*K)) :=
  ebNice_mono (ebBasis_nice ht j.2.isLt.le hT j.1.val)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left (4*h) j.1.isLt))

lemma ebNice_int {Q : ℝ[X]} (hQ : ebNice h T Q x) (hu : u < T) :
    elInteger ((Nat.lcmUpto h:ℝ)^T * Q.coeff u) := by
  have hh := (hQ u hu).1
  rw [show (Nat.lcmUpto h:ℝ)^T =
    (Nat.lcmUpto h:ℝ)^(T-u) * (Nat.lcmUpto h:ℝ)^u by rw [←pow_add,Nat.sub_add_cancel hu.le],
    mul_assoc]
  exact elInteger_mul ⟨(Nat.lcmUpto h:ℤ)^(T-u),by simp⟩ hh

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebLcm (hh : 1 ≤ h) : (h.lcmUpto:ℝ) ≤ Real.exp (8*h) := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hq : (0:ℝ) < h.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos h
  rw [← Real.log_le_log_iff hq (Real.exp_pos _),Real.log_exp,← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le (by exact_mod_cast hh)).trans
  have hs : Real.log h ≤ 2*Real.sqrt h := by
    have hu := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at hu
    linarith
  have ht := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (h:ℝ))
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  linarith [Real.sq_sqrt hp.le,mul_le_mul_of_nonneg_right hl hp.le]

lemma ebLcm_pow (hh : 1 ≤ h) (T : ℕ) :
    (h.lcmUpto:ℝ)^T ≤ Real.exp (8*T*h) := by
  apply (pow_le_pow_left₀ (by positivity) (ebLcm hh) T).trans
  rw [← Real.exp_nat_mul]
  exact le_of_eq (by ring_nf)

lemma ebMat_int {ι : Type} (A B : ι → ℕ) (hT : T ≤ 2^h)
    (p : ebRow h T) (q : ι × Fin K × Fin h) :
    elInteger ((h.lcmUpto:ℝ)^T *
      ebMat (fun i => (A i:ℝ)) (fun i => (B i:ℝ)) (ebBase K h) h T p q) := by
  rw [ebMat,← mul_assoc,← mul_assoc]
  apply elInteger_mul _ ⟨(A q.1:ℤ)^p.1.val,by simp⟩
  apply elInteger_mul _ ⟨(B q.1:ℤ)^p.2.2.val,by simp⟩
  exact ebNice_int (ebBase_nice p.1.isLt hT q.2) p.2.1.isLt

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

variable {d s : ℝ}
open Topology

lemma ebSeries_tail (hd : 1 ≤ d) (J : ℕ) (x : ℝ) :
    |Real.exp x - elSeries J x| ≤ Real.exp (d*|x| - J * Real.log d) := by
  have ht : Tendsto (fun n => elSeries n x) atTop (𝓝 (Real.exp x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  apply le_of_tendsto ((ht.sub_const (elSeries J x)).abs)
  filter_upwards [eventually_ge_atTop J] with n hn
  change |elSeries n x - elSeries J x| ≤ _
  rw [elSeries,elSeries,← Finset.sum_Ico_eq_sub _ hn,Real.exp_sub,
    Real.exp_nat_mul,Real.exp_log (by linarith : 0<d),le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [Finset.sum_mul]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (show 0 ≤ d*|x| by positivity) n)
  apply le_trans (b:=∑ k ∈ Ico J n, (d*|x|)^k/(k.factorial:ℝ))
  · apply Finset.sum_le_sum
    intro k hk
    rw [abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k.factorial),
      div_mul_eq_mul_div,mul_pow,mul_comm (|x|^k)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd (mem_Ico.mp hk).1) (by positivity)) (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) (fun _ _ _ => by positivity)

lemma ebSeries_diff (hd : 1 ≤ d) (ht : 1 ≤ s) (hx : |x| ≤ s) (hy : |y| ≤ s)
    (hdx : d*|y| ≤ s) (hj : 50*s ≤ J*Real.log d) (he : |x-y| ≤ Real.exp (-50*s)) :
    |Real.exp x - elSeries J y| ≤ Real.exp (-30*s) := by
  have h0 := elExp_diff (le_trans (le_abs_self x) hx) (le_trans (le_abs_self y) hy)
  have h1 : |Real.exp x - Real.exp y| ≤ Real.exp (-48*s) := by
    apply (h0.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have h2 : |Real.exp y - elSeries J y| ≤ Real.exp (-48*s) := by
    apply (ebSeries_tail hd J y).trans
    rw [Real.exp_le_exp]
    linarith
  have h3 : 2*Real.exp (-48*s) ≤ Real.exp (-30*s) := by
    rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    linarith only [ht,Real.add_one_le_exp (-30*s - -48*s)]
  apply (abs_sub_le _ (Real.exp y) _).trans
  linarith only [h1,h2,h3]

lemma ebEntry_bound {x y z w : ℝ} (hd : 1 ≤ d) (ht : 1 ≤ s) (hj : 50*s ≤ J*Real.log d) (hdx : d*|w| ≤ s)
    (hx : |x| ≤ Real.exp (s/4)) (hy : |y| ≤ Real.exp (s/4))
    (hz : |z| ≤ s/2) (hw : |w| ≤ s/2) (he : |z-w| ≤ Real.exp (-50*s)) :
    |x*y*Real.exp z - x*y*elSeries J w| ≤ Real.exp (-20*s) ∧
    |x*y*elSeries J w| ≤ Real.exp s := by
  constructor
  · rw [← mul_sub]
    apply (elTriple_abs hx hy
      (ebSeries_diff hd ht (by linarith : |z| ≤ s) (by linarith : |w| ≤ s) hdx hj he)).trans
    rw [Real.exp_le_exp]
    linarith
  apply (elTriple_abs hx hy (elSeries_abs J w)).trans
  rw [Real.exp_le_exp]
  linarith

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

structure ebConfig (H h D T J K L : ℕ) (s : ℝ) : Prop where
  hp : 1 ≤ h
  kp : 1 ≤ K
  lp : 1 ≤ L
  dp : 2 ≤ D
  hh : 1 ≤ H
  kh : K ≤ h
  lh : L * L ≤ h
  th : T ≤ 2^h
  kt : K < T
  zeros : L*L*K < T*T
  rank : 2*(2*T*(K*h+J+1)) ≤ L*L*(K*h)
  cost : 16*(T:ℝ)*h ≤ s
  scale : 4*(D:ℝ)*L*H*h ≤ s
  tail : 50*s ≤ ((J-T:ℕ):ℝ)*Real.log D

abbrev ebBakerBox (L : ℕ) := Fin L × Fin L

variable {H : ℕ} {s : ℝ}

lemma ebConfig.tp (c : ebConfig H h D T J K L s) : 1 ≤ T := by
  have := c.kt
  omega

lemma ebConfig.sp (c : ebConfig H h D T J K L s) : 1 ≤ s := by
  apply le_trans _ c.cost
  have h1 := c.tp
  have h2 := c.hp
  exact_mod_cast (show 1 ≤ 16*T*h by nlinarith [Nat.mul_pos h1 h2])

lemma ebConfig.sh (c : ebConfig H h D T J K L s) : 16*(h:ℝ) ≤ s := by
  apply le_trans _ c.cost
  have ht : (1:ℝ) ≤ T := by exact_mod_cast c.tp
  nlinarith [Nat.cast_nonneg (α:=ℝ) h]

lemma ebSelf (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

lemma ebConfig.q (c : ebConfig H h D T J K L s) :
    (Fintype.card (ebBakerBox L × Fin K × Fin h) : ℝ) ≤ Real.exp s := by
  simp only [ebBakerBox,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have hl : (L:ℝ)*L ≤ Real.exp h := by
    exact (show (L:ℝ)*L ≤ h by exact_mod_cast c.lh).trans (ebSelf h)
  have hk : (K:ℝ) ≤ Real.exp h := (Nat.cast_le.mpr c.kh).trans (ebSelf h)
  apply (mul_le_mul hl (mul_le_mul hk (ebSelf h) (by positivity) (by positivity))
    (by positivity) (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [c.sh, Nat.cast_nonneg (α:=ℝ) h]

lemma ebConfig.ub (c : ebConfig H h D T J K L s)
    (ht : t < 2*h) (hu : u < T) (j : Fin K × Fin h) :
    |(taylor (t:ℝ) (ebBase K h j)).coeff u| ≤ Real.exp (s/4) := by
  apply ((ebBase_nice ht c.th j u hu).2.trans (elBase_two _)).trans
  rw [Real.exp_le_exp]
  have hk : (K:ℝ) ≤ T := Nat.cast_le.mpr c.kt.le
  push_cast
  linarith [c.cost,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) h)]

lemma ebConfig.vb (c : ebConfig H h D T J K L s)
    (hv : v < T) (hn : n ≤ 2^(2*h)) :
    |(n:ℝ)^v| ≤ Real.exp (s/4) := by
  rw [abs_pow,Nat.abs_cast]
  have he : (n:ℝ) ≤ Real.exp (↑(2*h:ℕ)) := elHeight_cast hn
  apply (pow_le_pow_left₀ (by positivity) he v).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hv' : (v:ℝ) ≤ T := Nat.cast_le.mpr hv.le
  push_cast
  linarith [c.cost,c.sp,mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg (α:=ℝ) h)]

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

variable {H : ℕ} {s α : ℝ} {A B : ebBakerBox L → ℕ}

structure ebData (H L h : ℕ) (s α : ℝ) (A B : ebBakerBox L → ℕ) : Prop where
  ai : Function.Injective A
  bi : Function.Injective B
  ap : ∀ i, 0 < A i
  bn : ∀ i, B i ≤ 2^(2*h)
  az : ∀ i, |Real.log (A i:ℝ)| ≤ L*(H:ℝ)
  bz : ∀ i, |α*B i| ≤ L*(H:ℝ)
  gap : ∀ i, |Real.log (A i:ℝ)-α*B i| ≤ Real.exp (-60*s)

lemma ebConfig.logs (c : ebConfig H h D T J K L s)
    (ht : t < 2*h) (hx : |x| ≤ L*(H:ℝ)) :
    (D:ℝ)*|x*t| ≤ s ∧ |x*t| ≤ s/2 := by
  have ht' : (t:ℝ) ≤ 2*h := by exact_mod_cast ht.le
  have h1 := mul_le_mul hx ht' (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) D)
  rw [abs_mul,Nat.abs_cast]
  have h4 := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by exact_mod_cast c.dp)
    (show (0:ℝ) ≤ |x| * t by positivity)
  constructor <;> linarith only [c.scale,c.sp,h2,h4]

lemma ebConfig.prec (c : ebConfig H h D T J K L s)
    (ht : t < 2*h) (hx : |x-y| ≤ Real.exp (-60*s)) :
    |x*t-y*t| ≤ Real.exp (-50*s) := by
  have ht' : (t:ℝ) ≤ s := by
    have hh : (t:ℝ) ≤ 2*h := by exact_mod_cast ht.le
    linarith [c.sh,Nat.cast_nonneg (α:=ℝ) h]
  rw [← sub_mul,abs_mul,Nat.abs_cast]
  apply (mul_le_mul hx (ht'.trans (ebSelf s)) (by positivity) (by positivity)).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [c.sp]

lemma ebEntry (c : ebConfig H h D T J K L s) (d : ebData H L h s α A B)
    (p : ebRow h T) (q : ebBakerBox L × Fin K × Fin h) :
    let M := ebMat (fun i => (A i:ℝ)) (fun i => (B i:ℝ)) (ebBase K h) h T
    let N := ebApprox α (fun i => (B i:ℝ)) (ebBase K h) h T J
    |M p q - N p q| ≤ Real.exp (-20*s) ∧ |N p q| ≤ Real.exp s := by
  intro M N
  have hd : (1:ℝ) ≤ D := Nat.one_le_cast.mpr (le_trans (by decide : 1 ≤ 2) c.dp)
  have hj : 50*s ≤ ((J-p.2.2.val:ℕ):ℝ)*Real.log D := by
    exact c.tail.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_left p.2.2.isLt.le _)) (Real.log_nonneg hd))
  obtain ⟨hb,hb'⟩ := c.logs p.1.isLt (d.bz q.1)
  have he := ebEntry_bound hd c.sp hj hb (c.ub p.1.isLt p.2.1.isLt q.2)
    (c.vb p.2.2.isLt (d.bn q.1)) (c.logs p.1.isLt (d.az q.1)).2 hb'
    (c.prec p.1.isLt (d.gap q.1))
  rw [mul_comm (Real.log (A q.1:ℝ)) (p.1.val:ℝ),Real.exp_nat_mul,
    Real.exp_log (Nat.cast_pos.mpr (d.ap q.1))] at he
  exact he

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

variable {H : ℕ} {s α : ℝ} {A B : ebBakerBox L → ℕ}

lemma ebImpossible (c : ebConfig H h D T J K L s) (d : ebData H L h s α A B) : False := by
  let M := ebMat (fun i => (A i:ℝ)) (fun i => (B i:ℝ)) (ebBase K h) h T
  let N := ebApprox α (fun i => (B i:ℝ)) (ebBase K h) h T J
  obtain ⟨W,hw,hr⟩ := ebApprox_rank (ebBase_deg K h) α (fun i => (B i:ℝ)) h T J
  have hd : 0 < (h.lcmUpto:ℝ)^T := pow_pos (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) _
  have hx : (h.lcmUpto:ℝ)^T ≤ Real.exp s := by
    apply (ebLcm_pow c.hp T).trans
    rw [Real.exp_le_exp]
    linarith [c.cost,c.sp]
  have : NeZero L := ⟨Nat.ne_of_gt c.lp⟩
  have : NeZero K := ⟨Nat.ne_of_gt c.kp⟩
  have : NeZero h := ⟨Nat.ne_of_gt c.hp⟩
  have hm : 2*Module.finrank ℝ W ≤ Fintype.card (ebBakerBox L × Fin K × Fin h) := by
    simp only [ebBakerBox,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ hr).trans c.rank
  apply elNoRank (M:=M) (N:=N) (ebMat_int A B c.th) _ (fun i j => (ebEntry c d i j).1)
    (fun i j => (ebEntry c d i j).2) c.q hd hx c.sp hw hm
  have ha : Function.Injective fun i => (A i:ℝ) := Nat.cast_injective.comp d.ai
  have hb : Function.Injective fun i => (B i:ℝ) := Nat.cast_injective.comp d.bi
  exact ebMat_free ha (fun i => (Nat.cast_pos.mpr (d.ap i)).ne') hb (ebBase_deg K h)
    (by simpa [ebBakerBox] using c.lh) c.kt (by simpa [ebBakerBox] using c.zeros)
    (ebBase_free (fun _ => ebBasis_ne _ _ _) (ebBase_inj K h))

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebParam_big (hd : 64 ≤ D) : 64*(D^2) ≤ 2*D^4 := by
  have he : 64 ≤ 2*D^2 := by nlinarith
  exact (Nat.mul_le_mul_right (D^2) he).trans_eq (by ring)

lemma ebParam_count (hk : 64*K ≤ T) (ht : T*T = 4*(L*L*K)) (hT : 1 ≤ T)
    (hh : 256 ≤ h) :
    2*(2*T*(K*h+T*h/64+1)) ≤ L*L*(K*h) := by
  have h1 := Nat.mul_le_mul_right h hk
  rw [mul_assoc] at h1
  have h2 : 256*T ≤ T*h := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hh
  have h3 : 16*(K*h+T*h/64+1) ≤ T*h := by omega
  have h4 := Nat.mul_le_mul_left T h3
  rw [← mul_assoc T T,ht] at h4
  linarith

lemma ebParam_tail {H : ℕ} (ht : 1 ≤ T) (hh : 256 ≤ h)
    (hd : 1000000*(H:ℝ) ≤ Real.log D) :
    50*(↑(64*H*T:ℕ)*(h:ℝ)) ≤ ((T*h/64-T:ℕ):ℝ)*Real.log D := by
  have h1 : 256*T ≤ T*h := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hh
  have h2 : (T:ℝ)*h ≤ 128*((T*h/64-T:ℕ):ℝ) := by
    exact_mod_cast (show T*h ≤ 128*(T*h/64-T) by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
  push_cast
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) H),
    show (0:ℝ) ≤ H*((T*h/64-T:ℕ):ℝ) by positivity]

lemma ebConfig_make {H : ℕ} (hH : 1 ≤ H) (hD : 64 ≤ D)
    (hD' : 1000000*(H:ℝ) ≤ Real.log D)
    (hh : 256+2*D^4+D^3*D^3 ≤ h) :
    ebConfig H h D (2*D^4) (2*D^4*h/64) (D^2) (D^3) (↑(64*H*(2*D^4):ℕ)*(h:ℝ)) := by
  have hp : 0 < D := by omega
  have hk := ebParam_big hD
  have ht : 0 < 2*D^4 := by positivity
  have hh' : 256 ≤ h := by omega
  refine ⟨by omega,by exact Nat.one_le_iff_ne_zero.mpr (by positivity),
    by exact Nat.one_le_iff_ne_zero.mpr (by positivity),by omega,hH,
    by omega,by omega,le_trans (show 2*D^4 ≤ h by omega) Nat.lt_two_pow_self.le,
    by omega,?_,ebParam_count hk (by ring) ht hh',?_,?_,ebParam_tail ht hh' hD'⟩
  · rw [show 2*D^4*(2*D^4) = 4*(D^3*D^3*D^2) by ring]
    have hn : 0 < D^3*D^3*D^2 := by positivity
    omega
  · push_cast
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
    linarith [mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 128*D^4*h by positivity),
      show (0:ℝ) ≤ D^4*h by positivity]
  push_cast
  linarith [show (0:ℝ) ≤ H*D^4*h by positivity]

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

def ebA (a b : ℕ) (i : ebBakerBox L) := a^i.1.val * b^i.2.val
def ebB (n m : ℕ) (i : ebBakerBox L) := m*i.1.val + n*i.2.val

lemma ebA_log (ha : 1 < a) (hb : 1 < b) (i : ebBakerBox L) :
    Real.log (ebA a b i:ℝ) = i.1.val * Real.log (a:ℝ) + i.2.val * Real.log (b:ℝ) := by
  simp only [ebA,Nat.cast_mul,Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]

lemma ebA_inj (ha : 1 < a) (hb : 1 < b) (hi : elIndependent a b) :
    Function.Injective (ebA (L:=L) a b) := by
  intro i j he
  have hh := congrArg (fun k : ℕ => Real.log (k:ℝ)) he
  rw [ebA_log ha hb,ebA_log ha hb] at hh
  have ht := hi (i.1.val-j.1.val) (j.2.val-i.2.val) (by push_cast; linarith)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma ebB_inj (h : elNoShort L 1 n m) :
    Function.Injective (ebB (L:=L) n m) := by
  intro i j he
  by_contra hn
  have hs : ((i.2.val:ℤ)-j.2.val ≠ 0 ∨ (j.1.val:ℤ)-i.1.val ≠ 0) := by
    by_contra! hne
    exact hn (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have ht := h _ _ (by rw [abs_le]; omega) (by rw [abs_le]; omega) hs
  have hh := congrArg (Nat.cast (R:=ℤ)) he
  simp only [ebB,Nat.cast_add,Nat.cast_mul] at hh
  rw [show ((i.2.val:ℤ)-j.2.val)*n - (j.1.val-i.1.val)*m = 0 by linarith,abs_zero] at ht
  omega

lemma ebB_bound (hl : L*L ≤ h) (he : n+m ≤ 2^h) (i : ebBakerBox L) :
    ebB n m i ≤ 2^(2*h) := by
  have hl' : L ≤ 2^h := le_trans (show L ≤ h by nlinarith) Nat.lt_two_pow_self.le
  rw [two_mul,pow_add]
  apply le_trans _ (Nat.mul_le_mul he hl')
  rw [add_mul,add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ i.1.isLt.le) (Nat.mul_le_mul_left _ i.2.isLt.le)

lemma ebA_bound (ha : 1 < a) (hb : 1 < b) (i : ebBakerBox L) :
    |Real.log (ebA a b i:ℝ)| ≤ L*(|Real.log (a:ℝ)|+|Real.log (b:ℝ)|) := by
  rw [ebA_log ha hb,mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.1.isLt.le) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (abs_nonneg _))

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

variable {H : ℕ} {s α : ℝ} {A B : ebBakerBox L → ℕ}

lemma ebPoint_diff (ha : 1 < a) (hb : 1 < b) (hm : 0 < m) (i : ebBakerBox L) :
    |Real.log (ebA a b i:ℝ)-Real.log (a:ℝ)/m * ebB n m i| ≤
      L * |n*Real.log (a:ℝ)-m*Real.log (b:ℝ)| := by
  rw [ebA_log ha hb]
  have h1 : (i.2.val:ℝ)/m ≤ L := by
    exact (div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hm)).trans
      (Nat.cast_le.mpr i.2.isLt.le)
  rw [show i.1.val * Real.log (a:ℝ) + i.2.val * Real.log (b:ℝ) -
    Real.log (a:ℝ)/m * ebB n m i =
    (i.2.val:ℝ)/m * -(n*Real.log (a:ℝ)-m*Real.log (b:ℝ)) by
      unfold ebB
      push_cast
      field_simp
      ring,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (i.2.val:ℝ)/m)]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

lemma ebPoint (c : ebConfig H h D T J K L s) (ha : 1 < a) (hb : 1 < b)
    (hi : elIndependent a b) (hm : 0 < m) (hn : n+m ≤ 2^h) (hs : elNoShort L 1 n m)
    (hH : |Real.log (a:ℝ)|+|Real.log (b:ℝ)|+1 ≤ H)
    (he : |n*Real.log (a:ℝ)-m*Real.log (b:ℝ)| ≤ Real.exp (-64*s)) : False := by
  have hh : (L:ℝ) ≤ s := by
    have hu := c.lh
    have ht : (L:ℝ) ≤ h := by exact_mod_cast (show L ≤ h by nlinarith)
    linarith [c.sh,Nat.cast_nonneg (α:=ℝ) h]
  apply ebImpossible c (α:=Real.log a/m) (A:=ebA a b) (B:=ebB n m)
  refine ⟨ebA_inj ha hb hi,ebB_inj hs,fun i => ?_,ebB_bound c.lh hn,?_,?_,?_⟩
  · unfold ebA
    positivity
  · intro i
    exact (ebA_bound ha hb i).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro i
    have hz : |n*Real.log (a:ℝ)-m*Real.log (b:ℝ)| ≤ 1 :=
      he.trans (Real.exp_le_one_iff.mpr (by linarith [c.sp]))
    have htriangle (x y : ℝ) : |y| ≤ |x| + |x-y| := by
      simpa only [zero_sub,abs_neg] using abs_sub_le 0 x y
    apply (htriangle (Real.log (ebA a b i:ℝ)) _).trans
    apply (add_le_add (ebA_bound ha hb i) (ebPoint_diff (n:=n) ha hb hm i)).trans
    linarith [mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α:=ℝ) L),
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) L)]
  intro i
  apply (ebPoint_diff ha hb hm i).trans
  apply (mul_le_mul (hh.trans (ebSelf s)) he (abs_nonneg _) (by positivity)).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [c.sp]

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebLog_large (ha : 1 < a) (hb : 1 < b) (hi : elIndependent a b) :
    ∃ C N : ℕ, ∀ n m h : ℕ, 0 < m → N ≤ n+m → n+m ≤ 2^h →
      Real.exp (-(C:ℝ)*h) ≤ |n*Real.log (a:ℝ)-m*Real.log (b:ℝ)| := by
  obtain ⟨H,hH⟩ := exists_nat_gt (|Real.log (a:ℝ)|+|Real.log (b:ℝ)|+1)
  have hH' : 1 ≤ H := by
    exact Nat.one_le_cast.mp (show (1:ℝ) ≤ H by
      linarith [abs_nonneg (Real.log (a:ℝ)),abs_nonneg (Real.log (b:ℝ))])
  obtain ⟨D,hD⟩ := exists_nat_gt (Real.exp (1000000*(H:ℝ))+64)
  have hD₁ : 64 ≤ D := by
    have hh : (64:ℝ) ≤ D := by linarith [Real.exp_pos (1000000*(H:ℝ))]
    exact_mod_cast hh
  have hD₂ : 1000000*(H:ℝ) ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  obtain ⟨E,_,hE⟩ := elShort_exists hi (D^3)
  let h₀ := 256+2*D^4+D^3*D^3
  let c := 64*H*(2*D^4)
  refine ⟨64*c,2*E+1+2^h₀,?_⟩
  intro n m h hm hn hh
  have ht : h₀ ≤ h := by
    by_contra! h'
    have h'' := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) h'.le
    omega
  have hc := ebConfig_make hH' hD₁ hD₂ ht
  by_contra! hbad
  have hs : elNoShort (D^3) 1 n m := by
    have h1 := le_max_left n m
    have h2 := le_max_right n m
    have h3 := hn.trans (Nat.add_le_add h1 h2)
    apply hE n m 1 (by rw [mul_one]; exact lt_of_not_ge (by intro h4; linarith only [h3,h4,Nat.zero_le (2^h₀)]))
    apply hbad.le.trans
    have he : Real.exp (-(↑(64*c:ℕ):ℝ)*h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    simpa only [Nat.cast_one,mul_one] using he.trans (by norm_num : (1:ℝ) ≤ 2)
  apply ebPoint hc ha hb hi hm hh hs hH.le
  apply hbad.le.trans
  rw [Real.exp_le_exp,Nat.cast_mul (m:=64)]
  unfold c
  push_cast
  exact le_of_eq (by ring)

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebExp_gap {C : ℕ} (h : 2 ≤ n) :
    2^(2*(C*(Nat.log 2 n+1))+1) ≤ n^(4*C+1) := by
  have hh : 2^(Nat.log 2 n+1) ≤ n^2 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) h
  have ht := Nat.pow_le_pow_left hh (2*C)
  rw [← pow_mul,← pow_mul,show 2*(2*C) = 4*C by omega,
    show (Nat.log 2 n+1)*(2*C) = 2*(C*(Nat.log 2 n+1)) by ring] at ht
  rw [pow_succ,pow_succ n]
  exact Nat.mul_le_mul ht h

lemma ebGap_pos (ha : 1 < a) (hb : 1 < b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j)
    (h : 0 < n+m) : 1 ≤ Nat.dist (a^n) (b^m) := by
  have hh : a^n ≠ b^m := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [pow_zero]
      exact (one_lt_pow₀ hb (by omega : m ≠ 0)).ne
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · rw [pow_zero]
      exact (one_lt_pow₀ ha hn.ne').ne'
    exact hi n m hn hm
  unfold Nat.dist
  omega

theorem epf_pair_gap (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) : epfPairGap a b := by
  obtain ⟨C,N,hC⟩ := ebLog_large ha hb (elIndependent_nat ha hb hi)
  refine ⟨4*C+1+b*N,?_⟩
  intro n m hn
  by_cases hs : 0 < m ∧ N ≤ n+m
  · let h := Nat.log 2 (2+n+m)+1
    have hh : n+m ≤ 2^h := by
      exact (show n+m ≤ 2+n+m by omega).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    have hl := hC n m h (by omega) (by omega) hh
    have he := elRatio_eq ha hb (by decide : 0 < 1) (by decide : 0 < 1) n m
    simp only [one_mul,elForm,Nat.cast_one,div_one,Real.log_one,sub_zero] at he
    have hp := elDist_lower (k:=C*h) he (by push_cast; rw [neg_mul] at hl; exact hl)
    apply hp.trans
    exact Nat.mul_le_mul_right _ ((ebExp_gap (C:=C) (by omega : 2 ≤ 2+n+m)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hm : m ≤ N := by omega
  have h1 : b^m ≤ (2+n+m)^(4*C+1+b*N) := by
    apply (Nat.pow_le_pow_left (show b ≤ 2^b from Nat.lt_two_pow_self.le) m).trans
    rw [←pow_mul]
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ 2+n+m) (b*m)).trans
      (Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_left b hm).trans (by omega)))
  exact h1.trans (Nat.le_mul_of_pos_right _ (ebGap_pos ha hb hi hn))

end
end

section

section
open Finset Filter Polynomial
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r : ℕ} {x y z : ℝ}

lemma ebTwo {B : Finset ℕ} (hr : ∀ b ∈ B, 2 ≤ b) (hg : B.gcd id = 1) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b := by
  have hn : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.gcd_empty] at hg
    contradiction
  obtain ⟨a,ha⟩ := hn
  refine ⟨a,ha,?_⟩
  by_contra! h
  have hd : a ∣ B.gcd id := Finset.dvd_gcd (fun b hb => (h b hb) ▸ dvd_rfl)
  rw [hg,Nat.dvd_one] at hd
  have hp := hr a ha
  omega

theorem epv_timing {B : Finset ℕ} (hr : ∀ b ∈ B, 2 ≤ b)
    (hg : B.gcd id = 1) (hi : evIndependent B) :
    ∃ C : ℕ, epvTiming B C := by
  obtain ⟨a,ha,b,hb,hne⟩ := ebTwo hr hg
  exact evTiming hr hg hi ha hb (epf_pair_gap (hr _ ha) (hr _ hb) (hi _ ha _ hb hne))

theorem epv_spacings (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) : epvSpacings a b :=
  evSpacings ha hb (epf_pair_gap ha hb hi)

end
end

section EPZSum
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}

noncomputable def epzStep (A : ℕ → ℝ) (x : ℕ) := epnMass A x (x+1)

lemma epz_nn (ha : epfMeans A) (x : ℕ) : 0 ≤ epzStep A x :=
  epn_positive ha (by omega)

lemma epz_total (hab : a ≤ b) :
    ∑ y ∈ Ico a b, epzStep A y = epnMass A a b := by
  simpa only [epzStep,epnMass] using sum_Ico_sub (epnLog A) hab

lemma epz_restrict (hab : a ≤ b) (h : b ≤ u) :
    ∑ y ∈ Ico a u, (if y < b then (1:ℝ) else 0)*epzStep A y = epnMass A a b := by
  rw [← epz_total hab]
  have he : (Ico a u).filter (· < b) = Ico a b := by ext y; simp; omega
  rw [← he,sum_filter]
  exact sum_congr rfl fun _ _ => by split <;> simp

lemma epz_geom (hr : 0 < R) (hr' : R < 1) (m : ℕ) :
    ∑ n ∈ range m, R^n ≤ 1/(1-R) := by
  rw [geom_sum_eq hr'.ne,← neg_div_neg_eq,neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr.le m)) (by linarith)

lemma epz_discount (hr : 0 < R) (hr' : R < 1) (v : ℕ → ℕ)
    (hh : ∀ n < m, y < v (n+1) → j ≤ n+1) :
    ∑ n ∈ range m, R^n * (if y < v (n+1) then (1:ℝ) else 0) ≤
      R^j * (1/(R*(1-R))) := by
  have ht : 0 < 1-R := by linarith
  apply le_of_mul_le_mul_left _ hr
  rw [mul_sum]
  have h₁ : ∑ n ∈ range m, R * (R^n * (if y < v (n+1) then (1:ℝ) else 0)) ≤
      ∑ n ∈ Ico j (m+1+j), R^n := by
    simp only [mul_ite,mul_one,mul_zero,← pow_succ',← sum_filter]
    rw [← sum_image (g := fun n : ℕ => n+1) (f:=fun n => R^n) (by intro i _ j _ he; simp at he; exact he)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    rintro _ hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hv⟩ := mem_filter.mp hn
    rw [mem_range] at hn
    exact mem_Ico.mpr ⟨hh n hn hv,by omega⟩
  refine h₁.trans ?_
  rw [show m+1+j = j+(m+1) by omega,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left,pow_add,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (epz_geom hr hr' _) (by positivity : 0 ≤ R^j)).trans_eq ?_
  field_simp

end EPZSum

section EPZKernel
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}

noncomputable def epzF (A : ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℕ) (R : ℝ)
    (W a x : ℕ) := R^(G W a (x-a)) * epzStep A x

noncomputable def epzBill (A : ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℕ) (R : ℝ)
    (W a b : ℕ) := ∑ x ∈ Ico (a+W) b, epzF A G R W a x

variable {G : ℕ → ℕ → ℕ → ℕ}

lemma epz_f_nn (ha : epfMeans A) (hr : 0 < R) (G : ℕ → ℕ → ℕ → ℕ)
    (W a x : ℕ) : 0 ≤ epzF A G R W a x :=
  mul_nonneg (pow_nonneg hr.le _) (epz_nn ha _)

lemma epz_bill_nn (ha : epfMeans A) (hr : 0 < R) (G : ℕ → ℕ → ℕ → ℕ)
    (W a b : ℕ) : 0 ≤ epzBill A G R W a b :=
  sum_nonneg fun _ _ => epz_f_nn ha hr _ _ _ _

lemma epz_mono (ha : epfMeans A) (hr : 0 < R) (G : ℕ → ℕ → ℕ → ℕ)
    (W a : ℕ) : Monotone (epzBill A G R W a) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico (le_refl _) h) (fun _ _ _ => epz_f_nn ha hr _ _ _ _)

lemma epz_simple (ha : epfMeans A) (hr : 0 < R) (hr' : R < 1)
    (G : ℕ → ℕ → ℕ → ℕ) (h : a+W ≤ b) :
    epzBill A G R W a b ≤ epnMass A (a+W) b := by
  rw [← epz_total h]
  exact sum_le_sum fun _ _ => mul_le_of_le_one_left (epz_nn ha _) (pow_le_one₀ hr.le hr'.le)

lemma epz_apply_discount (ha : epfMeans A) (hr : 0 < R) (hr' : R < 1)
    (v : ℕ → ℕ) (hv : a+W ≤ v 0) (hm : v m = a+h)
    (hi : ∀ n < m, v n < v (n+1)) (hh : ∀ n < m, ∀ y, a+y < v (n+1) → G W a y ≤ n+1) :
    ∑ n ∈ range m, R^n * epnMass A (a+W) (v (n+1)) ≤
      epzBill A G R W a (a+h) * (1/(R*(1-R))) := by
  have ht (i j : ℕ) (hi' : i ≤ j) (hj : j ≤ m) : v i ≤ v j := by
    induction hi' with
    | refl => exact le_rfl
    | @step n _ ih => exact (ih (by omega)).trans (hi n (by omega)).le
  let g (n y : ℕ) := R^n * (if y < v (n+1) then (1:ℝ) else 0)
  have he (n : ℕ) (hn : n ∈ range m) :
      R^n * epnMass A (a+W) (v (n+1)) = ∑ y ∈ Ico (a+W) (a+h), g n y * epzStep A y := by
    rw [mem_range] at hn
    rw [← epz_restrict (hv.trans (ht 0 (n+1) (by omega) hn))
      ((ht (n+1) m hn le_rfl).trans_eq hm),mul_sum]
    simp only [g,mul_assoc]
  rw [sum_congr rfl he,sum_comm,epzBill,sum_mul]
  refine sum_le_sum fun y hy => ?_
  have hy' := (mem_Ico.mp hy).1
  have hb : ∀ n < m, y < v (n+1) → G W a (y-a) ≤ n+1 := by
    intro n hn hy
    exact hh n hn (y-a) (by omega)
  rw [← sum_mul,epzF,mul_right_comm (R^_)]
  exact mul_le_mul_of_nonneg_right (epz_discount hr hr' v hb) (epz_nn ha y)

end EPZKernel

section EPZPack
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}

structure epzPack where
  B : Finset ℕ
  A : ℕ → ℝ
  R : ℝ
  U : ℝ
  θ : ℝ
  C : ℝ
  L : ℕ
  M : ℝ
  E : ℕ
  T : ℕ → ℝ
  G : ℕ → ℕ → ℕ → ℕ
  ha : epfMeans A
  sch : epvSchedule B R U θ C L T G
  tim : epvTiming B E
  unit : 1 ≤ M
  lower : ∀ a W h K : ℕ, ∀ D Z : ℝ, L ≤ W → 8*W ≤ h → K ≤ W →
    1 ≤ D → M*epfLL h ≤ K → M*(Z + Real.log (2*D)) ≤ K →
    ¬epvMiss B a W K → (a = 0 ∨ 1/D ≤ epnMass A a (a+W)) →
      Z ≤ R^(G W a h) * h + epzBill A G R W a (a+h)

lemma epvSchedule.up {B : Finset ℕ} {S θ C : ℝ} {T : ℕ → ℝ} {G : ℕ → ℕ → ℕ → ℕ}
    (hs : epvSchedule B R S θ C i T G) (ht : i ≤ j) :
    epvSchedule B R S θ C j T G :=
  ⟨hs.rpos,hs.slack,hs.lt_one,hs.decay,hs.cost,hs.pos.trans ht,hs.mono,hs.small,
    fun _ _ _ h => hs.chain _ _ _ (ht.trans h),fun _ _ h => hs.fixed _ _ (ht.trans h),
    fun _ _ _ h => hs.varying _ _ _ (ht.trans h),fun _ _ _ _ h => hs.remote _ _ _ _ (ht.trans h),
    fun _ _ _ _ _ h => hs.pair _ _ _ _ _ (ht.trans h),fun _ _ _ _ h => hs.absolute _ _ _ _ (ht.trans h)⟩

lemma epz_pack {B : Finset ℕ} {p : ℕ → ℕ → ℝ} (hb : epfModel B p)
    (hd : d = 6 ∨ d = 7) (he : B = {81,4,d}) (ha : epfMeans A)
    (hh : epfTripChain B i A d) :
    ∃ P : epzPack, P.A = A := by
  obtain ⟨R,hr,hr',hh⟩ := hh
  have hs : epvSchedules B R := he ▸ epv_schedules hd hr hr'
  obtain ⟨U,θ,C,L,T,G,hs⟩ := hs
  obtain ⟨E,ht⟩ := epv_timing hb.radix hb.gcd hb.independent
  obtain ⟨M,hM,hw⟩ := hh T
  have h₀ := zero_lt_one.trans_le hM
  have hr' := hs.slack.trans hs.lt_one
  have h₁ : 0 < 1-R := by linarith
  let c := 1/(R*(1-R))
  have hc : 1 ≤ c := by
    refine (one_le_div (by positivity)).mpr ?_
    nlinarith
  have hc' : 1/(1-R) ≤ c := by
    exact one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_left h₁.le hr'.le)
  refine ⟨⟨B,A,R,U,θ,C,L+(i+6),M*c,E,T,G,ha,hs.up (by omega),ht,one_le_mul_of_one_le_of_one_le hM hc,?_⟩,rfl⟩
  intro a W h K D Z hl hw' hk hD hl' hz hfire hmass
  let full := decide (a = 0)
  have ht : full = true → a = 0 := of_decide_eq_true
  have hm : full = false → 1/D ≤ epnMass A a (a+W) :=
    fun hu => hmass.resolve_left (of_decide_eq_false hu)
  obtain ⟨j,hj,hj',hp,hv⟩ := epn_gain ha (Nat.le_add_right a W) hD ht hm
  obtain ⟨v,hv₀,hm',hm'',hh',hc₀⟩ := hs.chain W a h (by omega) hw'
  have hu : M*epfLL (v (G W a h)-a) ≤ K := by
    rw [hm',Nat.add_sub_cancel_left]
    by_cases h : 0 ≤ epfLL h
    · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h₀.le hc) h).trans hl'
    exact (mul_nonpos_of_nonneg_of_nonpos h₀.le (le_of_not_ge h)).trans (by positivity)
  have hf : epfIgnition B a (a+2*W) (v 0) K := by
    intro x hx hx' hx''
    refine (of_not_not hfire x hx hx' hx'').trans (card_le_card ?_)
    exact filter_subset_filter _ (Ico_subset_Ico (le_refl _) (by omega))
  have ht₀ := hw a j _ K (G W a h) v full hj (by omega : j+6 ≤ a+2*W) (by omega)
    (by omega) (by omega) ht hm'' hh' hu hf hp
  have hsum : ∑ n ∈ range (G W a h), R^n * Real.log (epfMax A (v (n+1)) / epfGain A full a j)
      ≤ (epzBill A G R W a (a+h) + Real.log (2*D))*c := by
    refine (sum_le_sum (s:=range (G W a h)) (fun n _ =>
      mul_le_mul_of_nonneg_left (hv (v (n+1))) (pow_nonneg hr.le n))).trans ?_
    simp only [mul_add,sum_add_distrib,← sum_mul]
    rw [add_mul,mul_comm (Real.log _)]
    exact add_le_add (epz_apply_discount ha hr hr' v (by omega) hm' hm'' hc₀)
      (mul_le_mul_of_nonneg_right ((epz_geom hr hr' _).trans hc') (Real.log_nonneg (by linarith)))
  rw [hm',Nat.add_sub_cancel_left] at ht₀
  apply le_of_add_le_add_right (a:=Real.log (2*D))
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hM hc))
  refine hz.trans (ht₀.trans ?_)
  rw [mul_assoc M]
  apply mul_le_mul_of_nonneg_left _ h₀.le
  rw [add_assoc,mul_comm c,add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) hc) hsum

end EPZPack

section EPZCost
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack)

lemma epzPack.rpos : 0 < P.R := P.sch.rpos
lemma epzPack.rlt : P.R < 1 := P.sch.slack.trans P.sch.lt_one
lemma epzPack.upos : 0 < P.U := P.rpos.trans P.sch.slack
lemma epzPack.cpos : 0 < P.C := zero_lt_one.trans_le P.sch.cost
lemma epzPack.mpos : 0 < P.M := zero_lt_one.trans_le P.unit
lemma epzPack.tpos : 0 < P.θ := P.sch.decay.1
lemma epzPack.tlt : P.θ < 1 := P.sch.decay.2.trans (by norm_num)
lemma epzPack.cost (W a x : ℕ) : 0 ≤ epzF P.A P.G P.R W a x :=
  epz_f_nn P.ha P.rpos _ _ _ _
lemma epzPack.bill (W a b : ℕ) : 0 ≤ epzBill P.A P.G P.R W a b :=
  epz_bill_nn P.ha P.rpos _ _ _ _
lemma epzPack.inc (a : ℕ) : 0 ≤ epzStep P.A a := epz_nn P.ha _

lemma epz_each {s : Finset ℕ} (hw : P.L ≤ W)
    (hs : epvSeparated W s) (hx : ∀ a ∈ s, a ≤ x ∧ x-a ≤ h)
    (hD : 0 ≤ D) (hc : ∀ a ∈ s, (P.R/P.U)^(P.G W a (x-a)) ≤ D) :
    ∑ a ∈ s, epzF P.A P.G P.R W a x ≤ D * (P.C * epvIter h) * epzStep P.A x := by
  simp only [epzF,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (P.inc x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.sch.varying W h x hw s hs hx) hD)
  rw [mul_sum]
  exact sum_le_sum fun a h => (div_le_iff₀ (pow_pos P.upos _)).mp (by rw [← div_pow]; exact hc a h)

lemma epz_range {s : Finset ℕ} (hw : P.L ≤ W)
    (hs : epvSeparated W s) (h₁ : ∀ a ∈ s, b ≤ a)
    (h₂ : b ≤ u) (h₃ : u-b ≤ h) :
    ∑ a ∈ s, epzBill P.A P.G P.R W a u ≤ P.C * epvIter h * epnMass P.A b u := by
  let f (a x : ℕ) := if a+W ≤ x then epzF P.A P.G P.R W a x else 0
  have he (a : ℕ) (ha : a ∈ s) :
      epzBill P.A P.G P.R W a u = ∑ x ∈ Ico b u, f a x := by
    have := h₁ a ha
    unfold f
    rw [← sum_filter]
    unfold epzBill
    congr 1
    ext x; simp; omega
  rw [sum_congr rfl he,sum_comm,← epz_total h₂,mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hx' := mem_Ico.mp hx
  unfold f
  rw [← sum_filter]
  rw [← one_mul (P.C * _)]
  refine epz_each P hw (fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    ?_ (by norm_num) (fun _ _ => pow_le_one₀ (div_nonneg P.rpos.le P.upos.le)
      ((div_le_one P.upos).mpr P.sch.slack.le))
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  have := h₁ a ha
  omega

lemma epz_tail_fixed {s : Finset ℕ} (hw : P.L ≤ W)
    (hs : epvSeparated W s) (hx : epvWindow h s) (h₀ : ∀ a ∈ s, P.G W a h ≤ m) :
    (s.card:ℝ) * P.U^m ≤ P.C := by
  refine le_trans ?_ (P.sch.fixed W h hw s hs hx)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a ha =>
    pow_le_pow_of_le_one P.upos.le P.sch.lt_one.le (h₀ a ha)

lemma epz_tail_vary {s : Finset ℕ} (hw : P.L ≤ W)
    (hs : epvSeparated W s) (hx : epvWindow h s) (h₀ : ∀ a ∈ s, m ≤ P.G W a h) :
    ∑ a ∈ s, P.R^(P.G W a h) ≤ (P.R/P.U)^m * P.C := by
  have hp := div_pos P.rpos P.upos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.sch.fixed W h hw s hs hx) (pow_nonneg hp.le m))
  rw [mul_sum]
  refine sum_le_sum fun a ha => (div_le_iff₀ (pow_pos P.upos _)).mp ?_
  rw [← div_pow]
  exact pow_le_pow_of_le_one hp.le ((div_le_one P.upos).mpr P.sch.slack.le) (h₀ a ha)

end EPZCost
