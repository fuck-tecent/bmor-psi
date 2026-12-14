import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Basics

namespace DyadicRec
open Finset Filter
noncomputable section
open scoped Classical Topology

lemma dl_index {ν : ℝ} (hv : 0 < ν) {N j : ℕ} (hs : samp ν j < 2*N) :
    j ≤ ⌊(2*(N:ℝ))^ν⌋₊ := by
  have h0 : 0 ≤ (j:ℝ)^(1/ν) := by positivity
  have h := (Nat.floor_lt h0).mp hs
  push_cast at h
  apply Nat.le_floor
  have hj := Real.rpow_le_rpow h0 h.le hv.le
  rwa [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ hv.ne',Real.rpow_one] at hj

lemma dl_gap {ν : ℝ} (hv : 0 < ν) {N H : ℕ}
    (hcnt : ⌊(2*(N:ℝ))^ν⌋₊ * 3 * (4*H) + 4*H ≤ N) :
    ∃ X : ℕ, N ≤ X ∧ X+4*H ≤ 2*N ∧ location ν N H X := by
  let J := ⌊(2*(N:ℝ))^ν⌋₊
  let pts := fun j => ({samp ν j,2*samp ν j,4*samp ν j} : Finset ℕ)
  let endpoints := (Icc 1 J).biUnion pts
  let bad := endpoints.biUnion (fun n => Ico (n-4*H) n)
  have hpt : endpoints.card ≤ J*3 := by
    have hc := card_biUnion_le_card_mul (Icc 1 J) pts 3 (fun _ _ => card_le_three)
    simpa [Nat.card_Icc] using hc
  have hb : bad.card ≤ J*3*(4*H) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hpt)
    refine card_biUnion_le_card_mul _ _ _ fun n _ => ?_
    rw [Nat.card_Ico]
    omega
  have hgap : bad.card < (Icc N (2*N-4*H)).card := by
    rw [Nat.card_Icc]
    change J*3*(4*H)+4*H ≤ N at hcnt
    omega
  obtain ⟨X,hX,hout⟩ := exists_mem_notMem_of_card_lt_card hgap
  obtain ⟨hx,hx'⟩ := mem_Icc.mp hX
  have hright : X+4*H ≤ 2*N := by omega
  refine ⟨X,hx,hright,?_⟩
  intro j hj n hn
  by_contra! h
  have hs : samp ν j ≤ n := by
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with h|h|h <;> omega
  have hj' : j ≤ J := dl_index hv (by omega : samp ν j < 2*N)
  have he : n ∈ endpoints := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hj,hj'⟩,hn⟩
  exact hout (mem_biUnion.mpr ⟨n,he,mem_Ico.mpr ⟨by omega,by omega⟩⟩)

lemma dl_grow {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C < (N:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop C)

lemma dl_double {N k : ℝ} (hN : 0 ≤ N) (hk : k ≤ 1) :
    (2*N)^k ≤ 2*N^k := by
  rw [Real.mul_rpow (by norm_num) hN]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq
      (Real.rpow_one 2)) (Real.rpow_nonneg hN _)

lemma dl_bound {N n T : ℕ} {b c d : ℝ} (hc : 0 ≤ c) (hbc : b ≤ c) (hc1 : c ≤ 1)
    (hN : 1 ≤ (N:ℝ)) (hn : N ≤ n) (hn' : n ≤ 2*N)
    (hg : 2*(T:ℝ)+1 < (N:ℝ)^(d-c)) :
    (T:ℝ)*(n:ℝ)^b < (⌊(N:ℝ)^d⌋₊:ℝ) := by
  have hnr : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hnr' : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hn'
  have hpow : (n:ℝ)^b ≤ 2*(N:ℝ)^c :=
    (Real.rpow_le_rpow_of_exponent_le (hN.trans hnr) hbc).trans
      ((Real.rpow_le_rpow (by positivity) hnr' hc).trans (dl_double (by positivity) hc1))
  have hN0 : 0 < (N:ℝ) := zero_lt_one.trans_le hN
  have hg' := mul_lt_mul_of_pos_right hg (Real.rpow_pos_of_pos hN0 c)
  rw [← Real.rpow_add hN0,sub_add_cancel] at hg'
  have hT := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) T)
  linarith only [hT,hg',Real.one_le_rpow hN hc,Nat.lt_floor_add_one ((N:ℝ)^d)]

lemma dl_count {N : ℕ} {d e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hN : 1 ≤ (N:ℝ)) (hg : 28 < (N:ℝ)^(1-(d+e))) :
    ⌊(2*(N:ℝ))^e⌋₊ * 3 * (4*⌊(N:ℝ)^d⌋₊) + 4*⌊(N:ℝ)^d⌋₊ ≤ N := by
  have hN0 : 0 < (N:ℝ) := zero_lt_one.trans_le hN
  have hJ := (Nat.floor_le (by positivity : 0 ≤ (2*(N:ℝ))^e)).trans
    (dl_double (by positivity) he1)
  have hH := Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^d)
  have hJH := mul_le_mul hJ hH (by positivity) (by positivity)
  have hD := mul_le_mul_of_nonneg_left (Real.one_le_rpow hN he)
    (Real.rpow_nonneg hN0.le d)
  have hg' := mul_lt_mul_of_pos_right hg (Real.rpow_pos_of_pos hN0 (d+e))
  rw [← Real.rpow_add hN0,sub_add_cancel,Real.rpow_one,Real.rpow_add hN0] at hg'
  have h : (⌊(2*(N:ℝ))^e⌋₊:ℝ) * 3 * (4*(⌊(N:ℝ)^d⌋₊:ℝ)) +
      4*(⌊(N:ℝ)^d⌋₊:ℝ) ≤ (N:ℝ) := by
    linarith only [hJH,hD,hH,hg']
  exact_mod_cast h

theorem positions {α ν b : ℝ} (ha : 0 < α) (ha2 : α < 2) (hv : 0 < ν) (hv1 : ν ≤ 1)
    (hb : b < max (1-α/2) (1-ν)) (L T : ℕ) :
    ∃ N H X : ℕ, L < N ∧ 1 ≤ H ∧ N ≤ X ∧ X+4*H ≤ 2*N ∧
      (∀ n : ℕ, N ≤ n → n ≤ 2*N → T*(n:ℝ)^b < (H:ℝ)) ∧
      ((H:ℝ)^2 ≤ (N:ℝ)^(2-α) ∨ location ν N H X) := by
  let c := max 0 b
  have hc : c < max (1-α/2) (1-ν) :=
    max_lt (lt_of_lt_of_le (by linarith only [ha2] : 0 < 1-α/2) (le_max_left _ _)) hb
  obtain ⟨d,hcd,hd⟩ := exists_between hc
  have hc0 : 0 ≤ c := le_max_left _ _
  have hd0 := hc0.trans_lt hcd
  have hd1 : d < 1 := hd.trans (max_lt (by linarith only [ha]) (by linarith only [hv]))
  let e := if d < 1-α/2 then (0:ℝ) else ν
  have he : 0 ≤ e := by unfold e; split <;> [exact le_rfl; exact hv.le]
  have he1 : e ≤ 1 := by unfold e; split <;> [exact zero_le_one; exact hv1]
  have hde : 0 < 1-(d+e) := by
    unfold e
    split
    · linarith only [hd1]
    · next h =>
      have hdv := (lt_max_iff.mp hd).resolve_left h
      linarith only [hdv]
  obtain ⟨N,hN,hg,hg'⟩ := ((eventually_gt_atTop L).and
    ((dl_grow (sub_pos.mpr hcd) (2*(T:ℝ)+1)).and (dl_grow hde 28))).exists
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  let H := ⌊(N:ℝ)^d⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_rpow hN1 hd0.le)
  have hbig (n : ℕ) (hn : N ≤ n) (hn' : n ≤ 2*N) : T*(n:ℝ)^b < (H:ℝ) :=
    dl_bound hc0 (le_max_right _ _) (hcd.trans hd1).le hN1 hn hn' hg
  have hcnt : ⌊(2*(N:ℝ))^e⌋₊ * 3 * (4*H) + 4*H ≤ N := dl_count he he1 hN1 hg'
  by_cases ha' : d < 1-α/2
  · refine ⟨N,H,N,hN,hH,le_rfl,by omega,hbig,Or.inl ?_⟩
    calc
      _ ≤ ((N:ℝ)^d)^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) 2
      _ = (N:ℝ)^(d*(2:ℝ)) := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [ha'])
  · have heq : e = ν := ite_eq_right ha'
    rw [heq] at hcnt
    obtain ⟨X,hx,hx',hl⟩ := dl_gap hv hcnt
    exact ⟨N,H,X,hN,hH,hx,hx',hbig,Or.inr hl⟩

structure Block (α ν b : ℝ) (T : ℕ) where
  N : ℕ
  H : ℕ
  X : ℕ
  z : ℕ → ℤ
  big : 1 < N
  hp : 1 ≤ H
  lo : N ≤ X
  hi : X+4*H ≤ 2*N
  grow : ∀ n : ℕ, N ≤ n → n ≤ 2*N → T*(n:ℝ)^b < (H:ℝ)
  alt : (H:ℝ)^2 ≤ (N:ℝ)^(2-α) ∨ location ν N H X
  tent : Tent N H X z

variable {α ν b : ℝ}

theorem area_free {T : ℕ} (B : Block α ν b T) {n : ℕ}
    (h : n ≤ B.X ∨ B.X+4*B.H ≤ n) : |area B.z n| ≤ 1/(B.N:ℝ) := by
  rcases h with h|h
  · have e : area B.z n = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [B.tent.supp i (.inl ((mem_Icc.mp hi).2.trans h)),Int.cast_zero,zero_div]
    rw [e,abs_zero]
    positivity
  · have e : area B.z n - area B.z (B.X+4*B.H) = 0 := by
      unfold area
      rw [interval_sum _ h]
      apply sum_eq_zero
      intro i hi
      rw [B.tent.supp i (.inr (mem_Ioc.mp hi).1.le),Int.cast_zero,zero_div]
    rw [sub_eq_zero.mp e]
    exact B.tent.net

theorem area_small {T : ℕ} (ha : 0 < α) (ha2 : α < 2) (B : Block α ν b T)
    {j n : ℕ} (hj : 0 < j) (hn : n = samp ν j) (np : 0 < n)
    (h1 : B.N ≤ 4*n) (h2 : n ≤ 2*B.N)
    {k : ℕ} (hk : k ∈ ({n,2*n,4*n}:Finset ℕ)) :
    |area B.z k| ≤ 128*(n:ℝ)^(1-α) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
  have n0 : (0:ℝ) < n := by positivity
  have N0 : (0:ℝ) < B.N := by exact_mod_cast (show 0 < B.N by linarith [B.big])
  have he : (0:ℝ) ≤ 2-α := by linarith
  have hn' : 1 ≤ (n:ℝ)^(2-α) := Real.one_le_rpow n1 he
  have hh : (B.N:ℝ)^(2-α) ≤ 16*(n:ℝ)^(2-α) := by
    calc
      _ ≤ (4*(n:ℝ))^(2-α) := Real.rpow_le_rpow N0.le (by exact_mod_cast h1) he
      _ = (4:ℝ)^(2-α)*(n:ℝ)^(2-α) := Real.mul_rpow (by norm_num) n0.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
          (show 2-α ≤ (2:ℝ) by linarith)).trans (by norm_num)
  have ht : |area B.z k| ≤ 64*(n:ℝ)^(2-α)/B.N := by
    rcases B.alt with ht|ht
    · exact (B.tent.small k).trans (div_le_div_of_nonneg_right (by linarith) N0.le)
    · have le := ht j hj k (by rwa [← hn])
      exact (area_free B le).trans (div_le_div_of_nonneg_right (by linarith) N0.le)
  rw [pow_shift n0,← mul_div_assoc]
  exact ht.trans ((div_le_div_iff₀ N0 n0).mpr (by
    have h2' : (n:ℝ) ≤ 2*B.N := by exact_mod_cast h2
    nlinarith only [mul_le_mul_of_nonneg_right h2' (by positivity : 0 ≤ (n:ℝ)^(2-α))]))

abbrev Train (α ν b : ℝ) := ∀ t : ℕ, Block α ν b t
def isolated (B : Train α ν b) := ∀ t, 8*(B t).N < (B (t+1)).N
def covers (B : Train α ν b) (n t : ℕ) := (B t).N ≤ 4*n ∧ n ≤ 2*(B t).N
def total (B : Train α ν b) (i : ℕ) : ℤ :=
  if h : ∃ t, (B t).N ≤ i ∧ i ≤ 2*(B t).N then (B h.choose).z i else 0

theorem unique_cover {B : Train α ν b} (hs : isolated B) {n s t : ℕ}
    (a : covers B n s) (c : covers B n t) : s = t := by
  have hm : StrictMono (fun t => (B t).N) := strictMono_nat_of_lt_succ fun i => by
    linarith [hs i]
  have gap : ∀ i j, i < j → 8*(B i).N < (B j).N :=
    fun i j h => (hs i).trans_le (hm.monotone (show i+1 ≤ j from h))
  unfold covers at a c
  rcases lt_trichotomy s t with h|h|h
  · linarith [gap s t h]
  · exact h
  · linarith [gap t s h]

theorem agree {B : Train α ν b} (hs : isolated B) {n t i : ℕ}
    (h : covers B n t) (lo : n ≤ i) (hi : i ≤ 4*n) : total B i = (B t).z i := by
  unfold total
  split
  · next hh =>
      have eq := unique_cover hs (n := n) (s := hh.choose)
        ⟨hh.choose_spec.1.trans hi,lo.trans hh.choose_spec.2⟩ h
      rw [eq]
  · next hh =>
      symm
      apply (B t).tent.supp
      by_contra! bad
      exact hh ⟨t,(B t).lo.trans bad.1.le,bad.2.le.trans (B t).hi⟩

theorem absent {B : Train α ν b} {n i : ℕ} (h : ¬∃ t, covers B n t)
    (lo : n ≤ i) (hi : i ≤ 4*n) : total B i = 0 := by
  unfold total
  split
  · next hh => exact (h ⟨hh.choose,hh.choose_spec.1.trans hi,lo.trans hh.choose_spec.2⟩).elim
  · rfl

theorem total_initial (B : Train α ν b) (i : ℕ) (hi : i ≤ 1) : total B i = 0 := by
  unfold total
  rw [dite_eq_right]
  exact fun ⟨t,ht,_⟩ => (B t).big.not_ge (ht.trans hi)

def steps (B : Train α ν b) (i : ℕ) := (1 + total B i - total B (i-1)).toNat

theorem steps_aux {B : Train α ν b} (hs : isolated B) (i : ℕ) :
    (steps B (i+1) : ℤ) = 1 + total B (i+1) - total B i ∧ steps B (i+1) ≤ 2 := by
  have h : |total B (i+1)-total B i| ≤ 1 := by
    by_cases hi : i=0
    · subst i; simp [total_initial B _ (by decide : 0 ≤ (1:ℕ)),total_initial B 1 le_rfl]
    by_cases ex : ∃ t, covers B i t
    · obtain ⟨t,ht⟩ := ex
      rw [agree hs ht (i := i+1) (by omega) (by omega),agree hs ht le_rfl (by omega)]
      exact (B t).tent.lip i
    · rw [absent ex (i := i+1) (by omega) (by omega),absent ex le_rfl (by omega)]
      norm_num
  rw [abs_le] at h
  unfold steps
  rw [Nat.add_sub_cancel]
  omega

theorem steps_err {B : Train α ν b} (hs : isolated B) (n : ℕ) :
    err (steps B) n = (total B n:ℝ) := by
  induction n with
  | zero => simp [err,A,total_initial B 0 (by decide)]
  | succ n ih =>
      have hs' := (steps_aux hs n).1
      have cast : (steps B (n+1):ℝ) = 1 + (total B (n+1):ℝ) - total B n := by exact_mod_cast hs'
      unfold err A at *
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
      push_cast
      linarith

theorem total_area {B : Train α ν b} (hs : isolated B)
    (z : ℕ → ℤ) {u v : ℕ} (h : u ≤ v)
    (hz : ∀ i, u ≤ i → i ≤ v → total B i = z i) :
    D (steps B) v - D (steps B) u = area z v - area z u := by
  rw [Dinterval _ h]
  unfold area
  rw [interval_sum _ h]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
  rw [steps_err hs,hz i hi1.le hi2]

theorem train_hyp {B : Train α ν b} (hs : isolated B)
    (ha : 0 < α) (ha2 : α < 2) (hv : 0 < ν) : hyp α ν (steps B) := by
  refine ⟨512,by norm_num,?_⟩
  intro j hj
  let n := samp ν j
  have hn : 0 < n := pos_samp ν hv hj
  change |F (steps B) (4*n)-2*F (steps B) (2*n)+F (steps B) n - n| ≤ _
  rw [← step4]
  unfold step
  rw [show 4*n/2=2*n by omega,show 4*n/4=n by omega]
  have split (z : ℕ → ℤ) (h : ∀ i, n ≤ i → i ≤ 4*n → total B i = z i) :
      D (steps B) (4*n) - 2*D (steps B) (2*n) + D (steps B) n =
        area z (4*n) - 2*area z (2*n) + area z n := by
    have h1 := total_area hs z (show n ≤ 4*n by omega) h
    have h2 := total_area hs z (show n ≤ 2*n by omega) (fun i l u => h i l (by omega))
    linarith
  by_cases he : ∃ t, covers B n t
  · obtain ⟨t,ht⟩ := he
    rw [split (B t).z (fun _ => agree hs ht)]
    have u (k : ℕ) := area_small ha ha2 (B t) hj (n := n) rfl hn ht.1 ht.2 (k := k)
    have e1 := abs_le.mp (u (k := n) (by simp))
    have e2 := abs_le.mp (u (k := 2*n) (by simp))
    have e4 := abs_le.mp (u (k := 4*n) (by simp))
    change _ ≤ 512*(n:ℝ)^(1-α)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [split (fun _ => 0) (fun _ => absent he)]
    simp [area]
    positivity

theorem disprove (ha : 0 < α) (ha2 : α < 2) (hv : 0 < ν)
    (build : ∀ T L : ℕ, ∃ C : Block α ν b T, L < C.N)
    (bound : ∀ a : ℕ → ℕ, (∀ i : ℕ, 1 ≤ i → a i ≤ 2) → hyp α ν a →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → |A a n-n| ≤ C*(n:ℝ)^b) : False := by
  choose new hnew using build
  let B : Train α ν b := fun t => Nat.rec (motive := fun i => Block α ν b i) (new 0 1)
    (fun i last => new (i+1) (8*last.N)) t
  have hs : isolated B := fun t => hnew (t+1) (8*(B t).N)
  have hu : ∀ i, 1 ≤ i → steps B i ≤ 2 := by
    intro i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (steps_aux hs n).2
  obtain ⟨C,_,hC⟩ := bound (steps B) hu (train_hyp hs ha ha2 hv)
  obtain ⟨t,ht⟩ := exists_nat_gt C
  let n := (B t).X + 3*(B t).H
  have hl : (B t).N ≤ n := (B t).lo.trans (Nat.le_add_right _ _)
  have hr : n ≤ 2*(B t).N := by unfold n; linarith [(B t).hi]
  have hn : 0 < n := by linarith [(B t).big]
  have hc : covers B n t := ⟨by omega,hr⟩
  have h := hC n hn
  change |err (steps B) n| ≤ _ at h
  rw [steps_err hs,agree hs hc le_rfl (by omega),show (B t).z n = _ from (B t).tent.peak] at h
  push_cast at h
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact ((B t).grow n hl hr).not_ge (h.trans (mul_le_mul_of_nonneg_right ht.le (by positivity)))

end
end DyadicRec
