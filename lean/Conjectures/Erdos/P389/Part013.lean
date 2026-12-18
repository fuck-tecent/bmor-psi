import Conjectures.Erdos.P389.Part012


                       
section
                                                                          
                                                                           

open Finset

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E389Window (K : ℕ) where
  wt : ℕ → ℝ
  pos : ∀ i, 0 < wt i
  dec : Antitone wt
  total : ∑ i ∈ range K, wt i = 1

variable {K : ℕ} (W : E389Window K)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389WindowLaw : E389Law (Fin K) where
  wt i := W.wt i.val
  pos i := W.pos i.val
  total := by
    have h := W.total
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389PeriodLaw (B : ℕ) [NeZero B] : E389Law (ZMod B) where
  wt _ := 1 / B
  pos _ := by have hp := NeZero.pos B; positivity
  total := by
    have hp := NeZero.pos B
    rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card]
    field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Number (n : ℕ) (i : Fin K) := n + i.val

variable {ι : Type*} [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389FullSide (e : ℕ) (U : Finset ι) (q t : ι → ℕ) (n : ℕ) :
    ZMod e × Finset ι := (n, e389Hits U q t n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Arithmetic_near {d e B : ℕ} [NeZero d] [NeZero e] [NeZero B]
    (n R : ℕ) (U : Finset ι) (q t : ι → ℕ)
    (hq : ∀ i ∈ U, 0 < q i) (hm : e * (∏ i ∈ U, q i) ∣ B)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    (hcop : ∀ i ∈ U, (d * e).Coprime (q i)) (hdB : d.Coprime B) :
    e389Near (e389WindowLaw W) (e389Uniform (e389PeriodLaw B) (ZMod d))
      (fun i => (e389Number n i : ZMod d))
      (fun i => e389FullSide e U q t (e389Number n i))
      Prod.snd (fun y => e389FullSide e U q t y.1.val)
      (e389SparseError (d * e) U.card R (W.wt 0) (∑ i ∈ U, (1 : ℝ) / q i)) := by
  intro M F hF
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF (0,∅) 0)
  have he := e389Sparse_resample K n R W.wt U q t (fun i => (W.pos i).le)
    W.dec W.total hq hm hc hcop hdB (fun c v s => F (v,s) c) M hM
    (fun c v s => hF (v,s) c)
  rw [← Fin.sum_univ_eq_sum_range, abs_sub_comm] at he
  have ht := sub_le_iff_le_add'.mp ((le_abs_self _).trans he)
  simpa only [e389Uniform, e389PeriodLaw, e389WindowLaw, e389Number, e389FullSide,
    ZMod.card] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Arithmetic_defect {d e B : ℕ} [NeZero d] [NeZero e] [NeZero B]
    (n R : ℕ) (U : Finset ι) (q t : ι → ℕ)
    (hq : ∀ i ∈ U, 0 < q i) (hm : e * (∏ i ∈ U, q i) ∣ B)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    (hcop : ∀ i ∈ U, (d * e).Coprime (q i)) (hdB : d.Coprime B)
    (S : Setoid (Fin K)) (hside : Setoid.ker (fun i : Fin K =>
      e389FullSide e U q t (e389Number n i)) ≤ S) (δ : ℝ) (hδ : 0 < δ) :
    Real.log d ≤ e389Cond (e389WindowLaw W)
      (Setoid.ker fun i => (e389Number n i : ZMod d)) S +
      (δ + Real.log ((1 + δ) * d / δ) *
        e389SparseError (d * e) U.card R (W.wt 0) (∑ i ∈ U, (1 : ℝ) / q i)) := by
  have he := e389Uniform_defect (e389WindowLaw W) (e389PeriodLaw B)
    (fun i => (e389Number n i : ZMod d))
    (fun i => e389FullSide e U q t (e389Number n i))
    (fun u => e389FullSide e U q t u.val) _ _ hδ
    (e389Arithmetic_near W n R U q t hq hm hc hcop hdB)
  rw [ZMod.card, add_assoc] at he
  exact he.trans (add_le_add_left (e389Cond_mono _ _ hside) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Window_one_shift (f : ℕ → ℝ) (M : ℝ) (hM : 0 < M) (hf : ∀ i, |f i| ≤ M) :
    |(∑ i ∈ range K, W.wt i * f (i+1)) - ∑ i ∈ range K, W.wt i * f i| ≤
      2 * W.wt 0 * M := by
  let g (i : ℕ) := (f i + M) / (2 * M)
  have hg (i : ℕ) : 0 ≤ g i ∧ g i ≤ 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hf i)
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr
      (by linarith)⟩
  have he := e389Weighted_diff K W.wt g (fun i => (W.pos i).le) W.dec hg
  have h0 := W.pos 0
  have hb : |∑ i ∈ range K, W.wt i * (g (i+1) - g i)| ≤ W.wt 0 := by
    rw [abs_le]
    exact ⟨(neg_le_neg (mul_le_of_le_one_right h0.le (hg 0).2)).trans he.1,
      he.2.trans (mul_le_of_le_one_right h0.le (sub_le_self _ (hg 0).1))⟩
  have hh : (∑ i ∈ range K, W.wt i * f (i+1)) - ∑ i ∈ range K, W.wt i * f i =
      (2 * M) * ∑ i ∈ range K, W.wt i * (g (i+1) - g i) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl ?_
    intro i _
    unfold g
    field_simp
    ring
  rw [hh, abs_mul, abs_of_pos (by positivity : 0 < 2 * M)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * M)).trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Window_shift (f : ℕ → ℝ) (h : ℕ) (M : ℝ) (hf : ∀ i, |f i| ≤ M) :
    |(∑ i ∈ range K, W.wt i * f (i+h)) - ∑ i ∈ range K, W.wt i * f i| ≤
      2 * h * W.wt 0 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  rcases hM.eq_or_lt with hz | hp
  · have hh (i : ℕ) : f i = 0 := abs_eq_zero.mp (le_antisymm ((hf i).trans hz.ge) (abs_nonneg _))
    simp [hh, ← hz]
  induction h with
  | zero => simp
  | succ h ih =>
    have hs := e389Window_one_shift W (fun i => f (i+h)) M hp (fun i => hf _)
    simp only [show ∀ i : ℕ, i + 1 + h = i + h.succ by intros; omega] at hs
    refine (abs_sub_le _ (∑ i ∈ range K, W.wt i * f (i+h)) _).trans ?_
    rw [Nat.cast_succ]
    exact (add_le_add hs ih).trans_eq (by ring)

variable {Γ Λ : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev e389At (K n : ℕ) (f : ℕ → Γ) := Setoid.ker (fun i : Fin K => f (e389Number n i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Window_near (f : ℕ → Γ) (b : ℕ → Λ) (n h : ℕ) :
    e389Near (e389WindowLaw W) (e389WindowLaw W)
      (fun i => f (e389Number n i)) (fun i => b (e389Number n i))
      (fun i => f (e389Number (n+h) i)) (fun i => b (e389Number (n+h) i))
      (2 * h * W.wt 0) := by
  intro M F hF
  have he := e389Window_shift W (fun i => F (b (n+i)) (f (n+i))) h M
    (fun _ => hF _ _)
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    mul_comm (2 * (h : ℝ) * W.wt 0)] at he
  have hh := sub_le_iff_le_add'.mp ((le_abs_self _).trans he)
  simpa only [e389WindowLaw,e389Number,show ∀ i : ℕ, n + (i + h) = n + h + i by
    intros; omega] using hh

                                                                          
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Shift_entropy [Fintype Γ] [Nonempty Γ]
    (f : ℕ → Γ) (b : ℕ → Λ) (n h : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    e389Cond (e389WindowLaw W) (e389At K (n+h) f) (e389At K (n+h) b) ≤
      e389Cond (e389WindowLaw W) (e389At K n f) (e389At K n b) + δ +
        Real.log ((1 + δ) * (Fintype.card Γ : ℝ) / δ) * (2 * h * W.wt 0) :=
  e389Cond_cont _ _ _ _ _ _ _ _ hδ (e389Window_near W f b n h)

                                                                      
                                                                           
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Split_entropy [Fintype Γ] [Nonempty Γ]
    (f : ℕ → Γ) (b : ℕ → Λ) (n h : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (C B : Setoid (Fin K))
    (hC : e389At K n f ⊓ e389At K (n+h) f ≤ C)
    (hB : B ≤ e389At K n b ⊓ e389At K (n+h) b) :
    e389Cond (e389WindowLaw W) C B ≤
      2 * e389Cond (e389WindowLaw W) (e389At K n f) (e389At K n b) + δ +
        Real.log ((1 + δ) * (Fintype.card Γ : ℝ) / δ) * (2 * h * W.wt 0) := by
  have hco := e389Cond_coarsen (e389WindowLaw W) (B := B) (inf_le_of_left_le hC)
  have hsp := e389Split (e389WindowLaw W) B _ _ (e389At K n f) (e389At K (n+h) f)
    (le_trans hB inf_le_left) (le_trans hB inf_le_right)
  have ht := e389Shift_entropy W f b n h δ hδ
  linarith only [hco,hsp,ht]

                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Discrepancy (n p : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range K, W.wt i * (((if p ∣ n+i then (p : ℝ) else 0) - 1) * f (n+i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Hit_shift {p P : ℕ} [NeZero p] (n : ℕ) (j : Fin P)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |(∑ x : Fin K, (e389WindowLaw W).wt x *
      e389ResidueHit (e389NegResidue P p)
        (fun i h => f (e389Number n i + h.val)) x ((e389Number n x : ℕ) : ZMod p) j)
      - e389Discrepancy W n p f| ≤ 2 * j.val * W.wt 0 * p := by
  let g (i : ℕ) := ((if p ∣ n+i then (p : ℝ) else 0) - 1) * f (n+i)
  have hg (i : ℕ) : |g i| ≤ (p : ℝ) := by
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    unfold g
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans ?_
    split <;> rw [abs_le] <;> constructor <;> linarith
  have h := e389Window_shift W g j.val p hg
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp_rw [e389ResidueHit_nat]
  simpa only [e389WindowLaw, e389Number, e389Discrepancy, g, add_assoc] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Word (f : ℕ → Γ) (h n : ℕ) (i : Fin h) := f (n + i.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Word_eq {f : ℕ → Γ} {h n m : ℕ} :
    e389Word f h n = e389Word f h m ↔ ∀ i < h, f (n+i) = f (m+i) := by
  constructor
  · intro he i hi
    exact congrFun he ⟨i,hi⟩
  · intro he
    exact funext fun i => he i.val i.isLt

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Word_double {f : ℕ → Γ} {h n m : ℕ} :
    e389Word f (2*h) n = e389Word f (2*h) m ↔
      e389Word f h n = e389Word f h m ∧ e389Word f h (n+h) = e389Word f h (m+h) := by
  simp only [e389Word_eq]
  constructor
  · intro he
    refine ⟨fun i hi => he i (by omega),?_⟩
    intro i hi
    rw [add_assoc, add_assoc]
    exact he _ (by omega)
  · rintro ⟨h0,h1⟩ i hi
    by_cases h' : i < h
    · exact h0 i h'
    · have he := h1 (i - h) (by omega)
      rw [add_assoc, add_assoc, Nat.add_sub_of_le (le_of_not_gt h')] at he
      exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389SideWord (g : ℕ → Λ) (h e n : ℕ) := ((n : ZMod e),e389Word g h n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389SideWord_eq {g : ℕ → Λ} {h e n m : ℕ} :
    e389SideWord g h e n = e389SideWord g h e m ↔
      n ≡ m [MOD e] ∧ e389Word g h n = e389Word g h m := by
  simp only [e389SideWord, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Word_halves (f : ℕ → Γ) (K n h : ℕ) :
    e389At K n (e389Word f h) ⊓ e389At K (n+h) (e389Word f h) ≤
      e389At K n (e389Word f (2*h)) := by
  intro i j he
  refine e389Word_double.mpr ⟨he.1, ?_⟩
  have hr : e389Word f h (n+h+i.val) = e389Word f h (n+h+j.val) := he.2
  unfold e389Number
  rw [add_right_comm n, add_right_comm n j.val]
  exact hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389SideWord_halves (g : ℕ → Λ) (K n h e : ℕ) :
    e389At K n (e389SideWord g (2*h) e) ≤
      e389At K n (e389SideWord g h e) ⊓ e389At K (n+h) (e389SideWord g h e) := by
  intro i j he
  change e389SideWord g (2*h) e (n+i.val) = e389SideWord g (2*h) e (n+j.val) at he
  obtain ⟨hm,hs⟩ := e389SideWord_eq.mp he
  obtain ⟨hl,hr⟩ := e389Word_double.mp hs
  refine ⟨e389SideWord_eq.mpr ⟨hm,hl⟩, ?_⟩
  change e389SideWord g h e (n+h+i.val) = e389SideWord g h e (n+h+j.val)
  rw [add_right_comm n, add_right_comm n h]
  exact e389SideWord_eq.mpr ⟨hm.add_right h,hr⟩

variable {σ : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Active_eq (K n : ℕ) (T : Finset σ) (p : σ → ℕ)
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (p i).Coprime (p j)) :
    (T.inf fun i => e389At K n (fun x => (x : ZMod (p i)))) =
      e389At K n (fun x => (x : ZMod (∏ i ∈ T, p i))) := by
  refine le_antisymm ?_ (Finset.le_inf ?_)
  · intro i j hij
    refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((e389Coprime_iff T p hc _ _).mpr ?_)
    intro k hk
    have h : (T.inf fun i => e389At K n (fun x => (x : ZMod (p i)))) ≤
        e389At K n (fun x => (x : ZMod (p k))) := Finset.inf_le hk
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (h hij)
  · intro k hk i j hij
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (((ZMod.natCast_eq_natCast_iff _ _ _).mp hij).of_dvd (dvd_prod_of_mem p hk))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389SideWord_new (g : ℕ → Λ) (K n h e d : ℕ) (hd : d.Coprime e) :
    e389At K n (e389SideWord g h (d*e)) =
      e389At K n (fun x => (x : ZMod d)) ⊓ e389At K n (e389SideWord g h e) := by
  apply Setoid.ext
  intro i j
  change (e389SideWord g h (d*e) (e389Number n i) =
    e389SideWord g h (d*e) (e389Number n j)) ↔
    ((e389Number n i : ZMod d) = (e389Number n j : ZMod d) ∧
      e389SideWord g h e (e389Number n i) = e389SideWord g h e (e389Number n j))
  rw [e389SideWord_eq, e389SideWord_eq, ← Nat.modEq_and_modEq_iff_modEq_mul hd,
    ZMod.natCast_eq_natCast_iff, and_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389EntropyLoss (d e R : ℕ) (U : Finset ι) (q : ι → ℕ) (δ : ℝ) :=
  δ + Real.log ((1 + δ) * d / δ) *
    e389SparseError (d * e) U.card R (W.wt 0) (∑ i ∈ U, (1 : ℝ) / q i)

                                                                      
                                                                         
                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389JointBand (n h e R : ℕ) (he : 0 < e) (g : ℕ → Λ)
    (T : Finset σ) (p : σ → ℕ) (hp : ∀ i, 0 < p i)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (p i).Coprime (p j))
    (hprev : (∏ i ∈ T, p i).Coprime e)
    (U : Finset ι) (q t : ι → ℕ) (hq : ∀ i ∈ U, 0 < q i)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    (hcop : ∀ i ∈ U, ((∏ j ∈ T, p j) * e).Coprime (q i))
    (hread : ∀ x y, x ≡ y [MOD e] → e389Hits U q t x = e389Hits U q t y →
      e389Word g h x = e389Word g h y) (δ : ℝ) (hδ : 0 < δ) :
    ∑ i ∈ T, Real.log (p i) ≤
      e389Cond (e389WindowLaw W) (T.inf fun i => e389At K n (fun x => (x : ZMod (p i))))
        (e389At K n (e389SideWord g h e)) +
      e389EntropyLoss W (∏ i ∈ T, p i) e R U q δ := by
  let d := ∏ i ∈ T, p i
  let B := e * ∏ i ∈ U, q i
  have hd : 0 < d := prod_pos (fun i _ => hp i)
  have hB : 0 < B := Nat.mul_pos he (prod_pos hq)
  have : NeZero B := ⟨hB.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  have hdB : d.Coprime B := hprev.mul_right
    (Nat.coprime_prod_right_iff.mpr fun i hi =>
      Nat.Coprime.of_dvd_left (dvd_mul_right _ _) (hcop i hi))
  have hs : Setoid.ker (fun i : Fin K => e389FullSide e U q t (e389Number n i)) ≤
      e389At K n (e389SideWord g h e) := by
    intro i j hij
    change e389FullSide e U q t (e389Number n i) = e389FullSide e U q t (e389Number n j) at hij
    simp only [e389FullSide, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff] at hij
    exact e389SideWord_eq.mpr ⟨hij.1,hread _ _ hij.1 hij.2⟩
  have ha := e389Arithmetic_defect W n R U q t hq (dvd_refl B) hc hcop hdB _ hs δ hδ
  have hlog : Real.log d = ∑ i ∈ T, Real.log (p i) := by
    unfold d
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne')]
  rw [← hlog,e389Active_eq K n T p hpair]
  exact ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389SplitLoss (N h : ℕ) (δ : ℝ) :=
  (δ + Real.log ((1 + δ) * (N : ℝ) ^ h / δ) * (2 * h * W.wt 0)) / 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389SplitBand [Fintype Γ] [Nonempty Γ] (f : ℕ → Γ) (g : ℕ → Λ)
    (n h e : ℕ) (T : Finset σ) (p : σ → ℕ)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (p i).Coprime (p j))
    (hprev : (∏ i ∈ T, p i).Coprime e)
    (δ : ℝ) (hδ : 0 < δ) :
    e389Cond (e389WindowLaw W) (e389At K n (e389Word f (2*h)))
      (e389At K n (e389SideWord g (2*h) ((∏ i ∈ T, p i)*e))) ≤
      2 * (e389Cond (e389WindowLaw W) (e389At K n (e389Word f h))
         ((T.inf fun i => e389At K n (fun x => (x : ZMod (p i)))) ⊓
           e389At K n (e389SideWord g h e)) +
        e389SplitLoss W (Fintype.card Γ) h δ) := by
  have ht := e389Split_entropy W (e389Word f h)
    (e389SideWord g h ((∏ i ∈ T, p i)*e)) n h δ hδ _ _
    (e389Word_halves f K n h) (e389SideWord_halves g K n h _)
  rw [e389Active_eq K n T p hpair, ← e389SideWord_new g K n h e _ hprev]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at ht
  unfold e389SplitLoss
  linarith only [ht]

                                                                         
                                                                         
                                                                       
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Dyadic_estimate [Fintype Γ] [Nonempty Γ]
    (n L R : ℕ) (P H e : ℕ → ℕ) (f : ℕ → Γ) (g : ℕ → Λ)
    (T : ℕ → Finset σ) (p : σ → ℕ) (A : σ → ℕ → ℝ)
    (U : Finset ι) (q t : ι → ℕ) (ε δ : ℝ)
    (hP : ∀ k, 0 < P k) (hPd : ∀ k, P (k+1) = 2 * P k)
    (hHd : ∀ k, H (k+1) = 2 * H k)
    (he : ∀ k, 0 < e k) (hed : ∀ k < L, e (k+1) = (∏ i ∈ T k, p i) * e k)
    (hp : ∀ i, 0 < p i)
    (hsize : ∀ k < L, ∀ i ∈ T k, P k ≤ p i ∧ p i ≤ 2 * P k)
    (hpair : ∀ k < L, ∀ i ∈ T k, ∀ j ∈ T k, i ≠ j → (p i).Coprime (p j))
    (hprev : ∀ k < L, (∏ i ∈ T k, p i).Coprime (e k))
    (hq : ∀ i ∈ U, 0 < q i)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ∀ n : ℕ, n ≡ t i [MOD q i] → n ≡ t j [MOD q j] → (q i).Coprime (q j))
    (hcop : ∀ k < L, ∀ i ∈ U, (e (k+1)).Coprime (q i))
    (hread : ∀ k < L, ∀ x y, x ≡ y [MOD e k] → e389Hits U q t x = e389Hits U q t y →
      e389Word g (H k) x = e389Word g (H k) y)
    (hobs : ∀ k < L, ∀ i ∈ T k, ∀ x y,
      e389Word f (H k) x = e389Word f (H k) y →
      e389SideWord g (H k) (e k) x = e389SideWord g (H k) (e k) y →
      ∀ j < P k, A i (x+j) = A i (y+j))
    (hb : ∀ i, ∀ x, |A i x| ≤ 1) (hδ : 0 < δ)
    (hε : ∀ k < L, ∀ i ∈ T k, 2 * (P k : ℝ) * W.wt 0 * p i ≤ ε) :
    let M := ∑ k ∈ range L, ∑ i ∈ T k, (1 : ℝ) / p i
    (∑ k ∈ range L, ∑ i ∈ T k, (1 : ℝ) / p i * |e389Discrepancy W n (p i) (A i)|) ^ 2 ≤
      2 * (M * ε) ^ 2 + 144 * M *
        (e389Cond (e389WindowLaw W) (e389At K n (e389Word f (H 0)))
          (e389At K n (e389SideWord g (H 0) (e 0))) / P 0 +
        ∑ k ∈ range L,
          (e389EntropyLoss W (∏ i ∈ T k, p i) (e k) R U q δ +
            e389SplitLoss W (Fintype.card Γ) (H k) δ) / P k) := by
  have hpnz (i : σ) : NeZero (p i) := ⟨(hp i).ne'⟩
  have hPnz (k : ℕ) : NeZero (P k) := ⟨(hP k).ne'⟩
  let B k := e389At K n (e389SideWord g (H k) (e k))
  let C k := e389At K n (e389Word f (H k))
  let a (i : σ) (x : Fin K) := (e389Number n x : ZMod (p i))
  let D (k : ℕ) (i : σ) (x : Fin K) (j : Fin (P k)) := A i (e389Number n x + j.val)
  let η k := e389EntropyLoss W (∏ i ∈ T k, p i) (e k) R U q δ
  let ξ k := e389SplitLoss W (Fintype.card Γ) (H k) δ
  have h1 (k : ℕ) (hk : k < L) :
      ∑ i ∈ T k, Real.log (Fintype.card (ZMod (p i))) ≤
        e389Cond (e389WindowLaw W) ((T k).inf fun i => Setoid.ker (a i)) (B k) + η k := by
    simp_rw [ZMod.card]
    refine e389JointBand W n (H k) (e k) R (he k) g (T k) p hp (hpair k hk)
      (hprev k hk) U q t hq hc ?_ (hread k hk) δ hδ
    rw [← hed k hk]
    exact hcop k hk
  have h2 (k : ℕ) (hk : k < L) :
      e389Cond (e389WindowLaw W) (C (k+1)) (B (k+1)) ≤
        2 * (e389Cond (e389WindowLaw W) (C k) (((T k).inf fun i => Setoid.ker (a i)) ⊓ B k)
          + ξ k) := by
    unfold B C
    rw [hHd, hed k hk]
    exact e389SplitBand W f g n (H k) (e k) (T k) p (hpair k hk) (hprev k hk) δ hδ
  have h3 (k : ℕ) (hk : k < L) (i : σ) (hi : i ∈ T k) (j : Fin (P k)) :
      |(∑ x : Fin K, (e389WindowLaw W).wt x *
        e389ResidueHit (e389NegResidue (P k) (p i)) (D k i) x (a i x) j)
        - e389Discrepancy W n (p i) (A i)| ≤ ε := by
    refine (e389Hit_shift W (p := p i) n j (A i) (hb i)).trans ?_
    have hw := (W.pos 0).le
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show (j.val : ℝ) ≤ P k by exact_mod_cast j.isLt.le) (by norm_num)) hw)
      (Nat.cast_nonneg _)) (hε k hk i hi)
  have hout := e389Residue_decrement (e389WindowLaw W) L T (fun i => ZMod (p i))
    (fun k => Fin (P k)) B C a (fun k i => e389NegResidue (P k) (p i)) D
    (fun _ i => e389Discrepancy W n (p i) (A i)) η ξ ε
    (fun k => by simpa only [Fintype.card_fin] using hPd k)
    (fun k hk i hi => e389NegResidue_inj (hsize k hk i hi).1)
    (fun k hk i hi => by simpa only [ZMod.card,Fintype.card_fin] using (hsize k hk i hi).2)
    (fun k hk i hi x y h => funext fun j => hobs k hk i hi _ _ h.1 h.2 j.val j.isLt)
    (fun _ _ i _ _ _ => hb i _) h1 h2 h3
  simpa only [ZMod.card,Fintype.card_fin] using hout


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389PrimeHits (Q : Finset ℕ) (H : ℕ) := Q ×ˢ range H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Taken (i : ℕ × ℕ) := i.1 - i.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Taken_iff {q j : ℕ} (hj : j < q) (n : ℕ) :
    n ≡ q-j [MOD q] ↔ q ∣ n+j := by
  have hq : q ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro hn
    have hh := hn.add_right j
    rw [Nat.sub_add_cancel hj.le] at hh
    exact hh.trans hq
  · intro hn
    apply Nat.ModEq.add_right_cancel' j
    rw [Nat.sub_add_cancel hj.le]
    exact hn.trans hq.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Taken_compatible (Q : Finset ℕ) (H : ℕ)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ H ≤ q) :
    ∀ i ∈ e389PrimeHits Q H, ∀ j ∈ e389PrimeHits Q H, i ≠ j →
      ∀ n : ℕ, n ≡ e389Taken i [MOD i.1] → n ≡ e389Taken j [MOD j.1] →
        i.1.Coprime j.1 := by
  rintro ⟨p,a⟩ hi ⟨q,b⟩ hj hne n ha hb
  obtain ⟨hp,ha'⟩ := mem_product.mp hi
  obtain ⟨hq,hb'⟩ := mem_product.mp hj
  refine (Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr ?_
  rintro rfl
  have h1 := (mem_range.mp ha').trans_le (hQ p hp).2
  have h2 := (mem_range.mp hb').trans_le (hQ p hp).2
  have he := (Nat.modEq_zero_iff_dvd.mpr ((e389Taken_iff h1 n).mp ha)).trans
    (Nat.modEq_zero_iff_dvd.mpr ((e389Taken_iff h2 n).mp hb)).symm
  have h := (Nat.ModEq.add_left_cancel' n he).eq_of_lt_of_lt h1 h2
  exact hne (Prod.ext rfl h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Taken_read (Q : Finset ℕ) (H h b e : ℕ) (g : ℕ → Λ)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ H ≤ q) (hh : h ≤ H) (hbe : b ∣ e)
    (hg : ∀ x y, x ≡ y [MOD b] → (∀ q ∈ Q, q ∣ x ↔ q ∣ y) → g x = g y)
    (x y : ℕ) (hm : x ≡ y [MOD e])
    (hs : e389Hits (e389PrimeHits Q H) Prod.fst e389Taken x =
      e389Hits (e389PrimeHits Q H) Prod.fst e389Taken y) :
    e389Word g h x = e389Word g h y := by
  rw [e389Word_eq]
  intro j hj
  refine hg _ _ ((hm.of_dvd hbe).add_right j) ?_
  intro q hq
  have hj' := hj.trans_le hh
  have hjq := hj'.trans_le (hQ q hq).2
  have hh' : (q,j) ∈ e389PrimeHits Q H := mem_product.mpr ⟨hq,mem_range.mpr hj'⟩
  rw [← e389Taken_iff hjq, ← e389Taken_iff hjq]
  have ht := Finset.ext_iff.mp hs (q,j)
  constructor
  · intro hn
    exact (mem_filter.mp (ht.mp (mem_filter.mpr ⟨hh', hn⟩))).2
  · intro hn
    exact (mem_filter.mp (ht.mpr (mem_filter.mpr ⟨hh', hn⟩))).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Taken_intensity (Q : Finset ℕ) (H : ℕ) :
    (∑ i ∈ e389PrimeHits Q H, (1 : ℝ) / i.1) = H * ∑ q ∈ Q, (1 : ℝ) / q := by
  unfold e389PrimeHits
  rw [sum_product, mul_sum]
  simp [sum_const, nsmul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389PartPrime (P : Finset ℕ) (j : ℕ) := P.filter fun a => Nat.log 2 a = j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Past (P : Finset ℕ) (b j : ℕ) := (∏ i ∈ P with Nat.log 2 i < j, i) * b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389PartPrime_sum (P : Finset ℕ) (j L : ℕ)
    (hj : ∀ i ∈ P, j ≤ Nat.log 2 i ∧ Nat.log 2 i < j + L) (f : ℕ → ℝ) :
    (∑ k ∈ range L, ∑ i ∈ e389PartPrime P (j+k), f i) = ∑ i ∈ P, f i := by
  have h (i : ℕ) (hi : i ∈ P) : Nat.log 2 i - j ∈ range L := by
    obtain ⟨h0,h1⟩ := hj _ hi
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to h f]
  refine sum_congr rfl ?_
  intro k _
  congr 1
  ext i
  simp only [e389PartPrime, mem_filter]
  refine and_congr_right ?_
  intro hi
  have := hj _ hi
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Past_step (P : Finset ℕ) (b j : ℕ) :
    e389Past P b (j+1) = (∏ i ∈ e389PartPrime P j, i) * e389Past P b j := by
  have he : {i ∈ P | Nat.log 2 i < j+1} =
      e389PartPrime P j ∪ {i ∈ P | Nat.log 2 i < j} := by
    ext i
    simp only [mem_filter, mem_union, e389PartPrime]
    by_cases hi : i ∈ P <;> simp [hi]
    omega
  have hd : Disjoint (e389PartPrime P j) {i ∈ P | Nat.log 2 i < j} := by
    rw [disjoint_left]
    intro i hi h
    exact (mem_filter.mp h).2.ne (mem_filter.mp hi).2
  unfold e389Past
  rw [he, prod_union hd, mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Past_coprime (P : Finset ℕ) (b j : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime b) :
    (∏ i ∈ e389PartPrime P j, i).Coprime (e389Past P b j) := by
  refine Nat.coprime_prod_left_iff.mpr ?_
  intro i hi
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  refine Nat.Coprime.mul_right ?_ (hp i hi).2
  refine Nat.coprime_prod_right_iff.mpr ?_
  intro l hl
  obtain ⟨hl,hlj⟩ := mem_filter.mp hl
  exact (Nat.coprime_primes (hp _ hi).1 (hp _ hl).1).mpr
    (fun h => hlj.ne (h ▸ hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389PartPrime_size (P : Finset ℕ) (j i : ℕ) (hi : i ∈ e389PartPrime P j)
    (hp : ∀ p ∈ P, Nat.Prime p) : 2 ^ j ≤ i ∧ i ≤ 2 * 2 ^ j := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [← he, ← pow_succ']
  exact ⟨Nat.pow_log_le_self _ (hp _ hi).ne_zero,
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389PartPrime_cast (P : Finset ℕ) (j : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) :
    (∏ i ∈ e389PartPrime P j, max 1 i) = ∏ i ∈ e389PartPrime P j, i :=
  prod_congr rfl fun i hi => max_eq_right (hp i (mem_filter.mp hi).1).pos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389PartPrime_sum_safe (P : Finset ℕ) (j L : ℕ)
    (hj : ∀ i ∈ P, j ≤ Nat.log 2 i ∧ Nat.log 2 i < j + L)
    (hp : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ) :
    (∑ k ∈ range L, ∑ i ∈ e389PartPrime P (j+k), f (max 1 i)) = ∑ i ∈ P, f i := by
  rw [← e389PartPrime_sum P j L hj f]
  refine sum_congr rfl ?_
  intro k _
  refine sum_congr rfl ?_
  intro i hi
  rw [max_eq_right (hp i (mem_filter.mp hi).1).pos]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389PrimeLoss (P Q : Finset ℕ) (b h R J N : ℕ) (δ : ℝ) (s : ℕ) :=
  (e389EntropyLoss W (∏ i ∈ e389PartPrime P s, i) (e389Past P b s) R
    (e389PrimeHits Q (h * 2 ^ J)) Prod.fst δ +
    e389SplitLoss W N (h * 2 ^ s) δ) / ((2 ^ s : ℕ) : ℝ)

                                                                     
                                                                          
                                                                          
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Prime_estimate [Fintype Γ] [Nonempty Γ]
    (n j L h b R : ℕ) (f : ℕ → Γ) (g : ℕ → Λ)
    (P Q : Finset ℕ) (A : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hb : 0 < b) (hp : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime b)
    (hj : ∀ i ∈ P, j ≤ Nat.log 2 i ∧ Nat.log 2 i < j + L)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ h * 2 ^ (j+L) ≤ q ∧ b.Coprime q)
    (hdisj : Disjoint P Q)
    (hg : ∀ x y, x ≡ y [MOD b] → (∀ q ∈ Q, q ∣ x ↔ q ∣ y) → g x = g y)
    (hobs : ∀ p ∈ P, ∀ x y,
      e389Word f (h * 2 ^ Nat.log 2 p) x = e389Word f (h * 2 ^ Nat.log 2 p) y →
      e389Word g (h * 2 ^ Nat.log 2 p) x = e389Word g (h * 2 ^ Nat.log 2 p) y →
      ∀ a < 2 ^ Nat.log 2 p, A p (x+a) = A p (y+a))
    (hA : ∀ p, ∀ x, |A p x| ≤ 1) :
    let M := ∑ p ∈ P, (p : ℝ)⁻¹
    let ε := 2 * (((2 ^ (j+L) : ℕ) : ℝ) ^ 2) * W.wt 0
    (∑ p ∈ P, (p : ℝ)⁻¹ * |e389Discrepancy W n p (A p)|) ^ 2 ≤
      2 * (M * ε) ^ 2 + 144 * M *
        (e389Cond (e389WindowLaw W) (e389At K n (e389Word f (h * 2 ^ j)))
          (e389At K n (e389SideWord g (h * 2 ^ j) (e389Past P b j))) / ((2 ^ j : ℕ) : ℝ) +
        ∑ k ∈ range L, e389PrimeLoss W P Q b h R (j+L) (Fintype.card Γ) δ (j+k)) := by
  intro M ε
  let T (k : ℕ) := e389PartPrime P (j+k)
  let Y (k : ℕ) := 2 ^ (j+k)
  let H (k : ℕ) := h * Y k
  let e (k : ℕ) := e389Past P b (j+k)
  let U := e389PrimeHits Q (H L)
  let p (i : ℕ) := max 1 i
  have hp' (i : ℕ) (hi : i ∈ P) := (hp i hi).1
  have hq' (q : ℕ) (hq0 : q ∈ Q) : Nat.Prime q ∧ H L ≤ q :=
    ⟨(hq q hq0).1,(hq q hq0).2.1⟩
  have hTp (k i : ℕ) (hi : i ∈ T k) : i ∈ P := (mem_filter.mp hi).1
  have hpi (k i : ℕ) (hi : i ∈ T k) : p i = i := max_eq_right (hp' i (hTp k i hi)).pos
  have hy (k : ℕ) : Y (k+1) = 2 * Y k := by unfold Y; rw [← add_assoc, pow_succ']
  have hh (k : ℕ) : H (k+1) = 2 * H k := by unfold H; rw [hy]; ring
  have he (k : ℕ) : 0 < e k :=
    Nat.mul_pos (prod_pos (fun i hi => (hp' i (mem_filter.mp hi).1).pos)) hb
  have ht (k : ℕ) : (∏ i ∈ T k, p i) = (∏ i ∈ e389PartPrime P (j+k), i) :=
    e389PartPrime_cast _ _ hp'
  have he' (k : ℕ) : e (k+1) = (∏ i ∈ T k, p i) * e k := by
    rw [ht]
    unfold e
    rw [← add_assoc, e389Past_step]
  have hsize (k i : ℕ) (hi : i ∈ T k) : Y k ≤ p i ∧ p i ≤ 2 * Y k := by
    rw [hpi k i hi]
    exact e389PartPrime_size P _ i hi hp'
  have hpair (k : ℕ) (i : ℕ) (hi : i ∈ T k) (l : ℕ) (hl : l ∈ T k)
      (hne : i ≠ l) : (p i).Coprime (p l) := by
    rw [hpi k i hi,hpi k l hl]
    exact (Nat.coprime_primes (hp' i (hTp k i hi)) (hp' l (hTp k l hl))).mpr hne
  have hprev (k : ℕ) : (∏ i ∈ T k, p i).Coprime (e k) := by
    rw [ht]
    exact e389Past_coprime _ _ _ hp
  have hcop (k : ℕ) (u : ℕ × ℕ) (hu : u ∈ U) : (e (k+1)).Coprime u.1 := by
    have huq : u.1 ∈ Q := (mem_product.mp hu).1
    refine Nat.Coprime.mul_left ?_ (hq _ huq).2.2
    refine Nat.coprime_prod_left_iff.mpr ?_
    intro i hi
    have hi' : i ∈ P := (mem_filter.mp hi).1
    exact (Nat.coprime_primes (hp' i hi') (hq _ huq).1).mpr
      (fun heq => disjoint_left.mp hdisj hi' (heq.symm ▸ huq))
  have hmono : Monotone Y := fun _ _ hle =>
    Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left hle j)
  have heps (k : ℕ) (hk : k < L) (i : ℕ) (hi : i ∈ T k) :
      2 * (Y k : ℝ) * W.wt 0 * p i ≤ ε := by
    have h0 : (Y k : ℝ) ≤ Y L := by exact_mod_cast hmono hk.le
    have h1 : (p i : ℝ) ≤ Y L := by
      exact_mod_cast ((hsize k i hi).2.trans_eq (hy k).symm).trans (hmono hk)
    have hwt := W.pos 0
    calc
      _ ≤ 2 * (Y L : ℝ) * W.wt 0 * Y L := by gcongr
      _ = ε := by change _ = 2 * (Y L : ℝ) ^ 2 * W.wt 0; ring
  have htests (k : ℕ) (i : ℕ) (hi : i ∈ T k) (x y : ℕ)
      (hx : e389Word f (H k) x = e389Word f (H k) y)
      (hy' : e389SideWord g (H k) (e k) x = e389SideWord g (H k) (e k) y) :
      ∀ a < Y k, A (p i) (x+a) = A (p i) (y+a) := by
    have hv := hobs i (hTp k i hi) x y
    rw [show Nat.log 2 i = j+k from (mem_filter.mp hi).2] at hv
    rw [hpi k i hi]
    exact hv hx (e389SideWord_eq.mp hy').2
  have hs := e389Dyadic_estimate W n L R Y H e f g T p (fun i => A (p i))
    U Prod.fst e389Taken ε δ (fun k => by unfold Y; positivity) hy hh he
    (fun k _ => he' k) (fun i => by unfold p; omega) (fun k _ => hsize k)
    (fun k _ => hpair k) (fun k _ => hprev k)
    (fun i hi => (hq' _ (mem_product.mp hi).1).1.pos)
    (e389Taken_compatible Q (H L) hq') (fun k _ => hcop k)
    (fun k hk => e389Taken_read Q (H L) (H k) b (e k) g hq'
      (Nat.mul_le_mul_left _ (hmono hk.le)) (dvd_mul_left _ _) hg)
    (fun k _ => htests k)
    (fun i => hA (p i)) hδ heps
  have hc1 := e389PartPrime_sum_safe P j L hj hp' (fun i => (i : ℝ)⁻¹)
  have hc2 := e389PartPrime_sum_safe P j L hj hp'
    (fun i => (i : ℝ)⁻¹ * |e389Discrepancy W n i (A i)|)
  dsimp only at hs
  simp_rw [ht, one_div] at hs
  unfold T p at hs
  rw [hc1,hc2] at hs
  exact hs


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Sparse_small (N D R : ℕ) (u L : ℝ)
    (hu : 0 ≤ u) (hL : 8 * L ≤ R * Real.log 2)
    (hcost : (N : ℝ) * (R + 1 : ℝ) * (D + 1 : ℝ) ^ R * u * 4 ^ R ≤ 1) :
    e389SparseError N D R u L ≤ 3 / 2 ^ R := by
  have he : Real.exp (8 * L) ≤ (2 : ℝ) ^ R := by
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    exact hL
  let c := (N : ℝ) * (R + 1 : ℝ) * (D + 1 : ℝ) ^ R * u
  have hcp : 0 ≤ c := by unfold c; positivity
  have ht : c ≤ 1 / 4 ^ R := (le_div_iff₀ (by positivity)).mpr hcost
  change 2 ^ R * (2 * (Real.exp (8 * L) / 8 ^ R) + c) ≤ 3 / 2 ^ R
  calc
    _ ≤ 2 ^ R * (2 * ((2 : ℝ) ^ R / 8 ^ R) + 1 / 4 ^ R) := by gcongr
    _ = _ := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        ← pow_mul, ← pow_mul, Nat.mul_comm 3 R, Nat.mul_comm 2 R, pow_mul, pow_mul]
      field_simp
      ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Past_le (P : Finset ℕ) (b j : ℕ) (hp : ∀ i ∈ P, Nat.Prime i) :
    e389Past P b j ≤ (∏ i ∈ P, i) * b := by
  have he : (∏ i ∈ P with Nat.log 2 i < j, i) ∣ ∏ i ∈ P, i :=
    prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
  exact Nat.mul_le_mul_right b (Nat.le_of_dvd (prod_pos (fun i hi => (hp i hi).pos)) he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Log_double {x : ℝ} (hx : 0 < x) : Real.log ((1+1)*x/1) ≤ 1 + Real.log x := by
  rw [div_one, Real.log_mul (by positivity) hx.ne']
  linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1+1 by norm_num)]

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389EntropyLoss_small (N d e R : ℕ) (U : Finset ι) (q : ι → ℕ)
    (hd : 0 < d) (he : 0 < e) (hN : d * e ≤ N)
    (hL : 8 * (∑ i ∈ U, (1 : ℝ) / q i) ≤ R * Real.log 2)
    (hcost : (N : ℝ) * (R + 1 : ℝ) * (U.card + 1 : ℝ) ^ R * W.wt 0 * 4 ^ R ≤ 1)
    (hlog : 3 * (1 + Real.log N) ≤ 2 ^ R) :
    e389EntropyLoss W d e R U q 1 ≤ 2 := by
  have hw := W.pos 0
  have hcost' : ((d * e : ℕ) : ℝ) * (R + 1 : ℝ) * (U.card + 1 : ℝ) ^ R *
      W.wt 0 * 4 ^ R ≤ 1 := by
    refine le_trans ?_ hcost
    gcongr
  have hs := e389Sparse_small _ _ _ _ _ hw.le hL hcost'
  have hl : Real.log ((1+1)*(d : ℝ)/1) ≤ 1 + Real.log N := by
    refine (e389Log_double (by positivity)).trans (add_le_add_right
      (Real.log_le_log (by positivity) ?_) _)
    exact_mod_cast (Nat.le_mul_of_pos_right d he).trans hN
  have hp : 0 ≤ e389SparseError (d*e) U.card R (W.wt 0) (∑ i ∈ U, (1 : ℝ) / q i) := by
    unfold e389SparseError
    positivity
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.mul_pos hd he).trans_le hN
  have hn' := Real.log_nonneg hn
  have hbound : (1 + Real.log N) * (3 / 2 ^ R) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity), mul_comm]
    exact hlog
  unfold e389EntropyLoss
  have hm := (mul_le_mul hl hs hp (by positivity)).trans hbound
  linarith only [hm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389SplitLoss_small (N H h : ℕ) (hN : 0 < N) (hh : h ≤ H)
    (hcost : (1 + (H : ℝ) * Real.log N) * (2 * H * W.wt 0) ≤ 1) :
    e389SplitLoss W N h 1 ≤ 1 := by
  have hw := W.pos 0
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' := Real.log_nonneg hn
  have hl : Real.log ((1+1)*(N : ℝ)^h/1) ≤ 1 + H * Real.log N := by
    refine (e389Log_double (by positivity)).trans ?_
    rw [Real.log_pow]
    gcongr
  have hm : Real.log ((1+1)*(N : ℝ)^h/1) * (2 * h * W.wt 0) ≤ 1 := by
    refine le_trans ?_ hcost
    exact mul_le_mul hl (by gcongr) (by positivity) (by positivity)
  unfold e389SplitLoss
  linarith only [hm]


                                                                        
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E389Budget (N H R A : ℕ) (Q : Finset ℕ) (u : ℝ) : Prop where
  hits : 8 * ((H : ℝ) * ∑ q ∈ Q, (1 : ℝ) / q) ≤ R * Real.log 2
  cost : (N : ℝ) * (R + 1 : ℝ) * (Q.card * H + 1 : ℝ) ^ R * u * 4 ^ R ≤ 1
  logs : 3 * (1 + Real.log N) ≤ 2 ^ R
  shift : (1 + (H : ℝ) * Real.log A) * (2 * H * u) ≤ 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389PrimeLoss_sum (P Q : Finset ℕ) (j L h b R A : ℕ)
    (hb : 0 < b) (hA : 0 < A) (hp : ∀ p ∈ P, Nat.Prime p)
    (hcost : E389Budget ((∏ p ∈ P, p) * b) (h * 2 ^ (j+L)) R A Q (W.wt 0)) :
    (∑ k ∈ range L, e389PrimeLoss W P Q b h R (j+L) A 1 (j+k)) ≤
      6 / ((2 ^ j : ℕ) : ℝ) := by
  let Z (k : ℕ) := 6 / ((2 ^ (j+k) : ℕ) : ℝ)
  calc
    _ ≤ ∑ k ∈ range L, (Z k - Z (k+1)) := by
      refine sum_le_sum ?_
      intro k hk
      have hk' := mem_range.mp hk
      let d := ∏ p ∈ e389PartPrime P (j+k), p
      let e := e389Past P b (j+k)
      have hd : 0 < d := prod_pos (fun p h => (hp p (mem_filter.mp h).1).pos)
      have he : 0 < e := Nat.mul_pos
        (prod_pos (fun p h => (hp p (mem_filter.mp h).1).pos)) hb
      have hn : d * e ≤ (∏ p ∈ P, p) * b := by
        unfold d e
        rw [← e389Past_step]
        exact e389Past_le _ _ _ hp
      have h1 := e389EntropyLoss_small W _ d e R
        (e389PrimeHits Q (h * 2 ^ (j+L))) Prod.fst hd he hn
        (by rw [e389Taken_intensity]; exact hcost.hits)
        (by simpa only [e389PrimeHits,card_product,card_range,Nat.cast_mul] using hcost.cost)
        hcost.logs
      have h2 := e389SplitLoss_small W A _ (h * 2 ^ (j+k)) hA
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_left hk'.le j))) hcost.shift
      unfold e389PrimeLoss
      refine le_trans (div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity)) ?_
      unfold Z
      rw [← add_assoc, pow_succ]
      push_cast
      exact le_of_eq (by field_simp; ring)
    _ ≤ _ := by
      rw [sum_range_sub']
      exact sub_le_self _ (by unfold Z; positivity)


                                                                      
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Prime_clean [Fintype Γ] [Nonempty Γ]
    (n j L h b R : ℕ) (f : ℕ → Γ) (g : ℕ → Λ)
    (P Q : Finset ℕ) (A : ℕ → ℕ → ℝ)
    (hb : 0 < b) (hp : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime b)
    (hj : ∀ i ∈ P, j ≤ Nat.log 2 i ∧ Nat.log 2 i < j + L)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ h * 2 ^ (j+L) ≤ q ∧ b.Coprime q)
    (hdisj : Disjoint P Q)
    (hg : ∀ x y, x ≡ y [MOD b] → (∀ q ∈ Q, q ∣ x ↔ q ∣ y) → g x = g y)
    (hobs : ∀ p ∈ P, ∀ x y,
      e389Word f (h * 2 ^ Nat.log 2 p) x = e389Word f (h * 2 ^ Nat.log 2 p) y →
      e389Word g (h * 2 ^ Nat.log 2 p) x = e389Word g (h * 2 ^ Nat.log 2 p) y →
      ∀ a < 2 ^ Nat.log 2 p, A p (x+a) = A p (y+a))
    (hA : ∀ p, ∀ x, |A p x| ≤ 1)
    (hcost : E389Budget ((∏ p ∈ P, p) * b) (h * 2 ^ (j+L)) R (Fintype.card Γ) Q (W.wt 0)) :
    let M := ∑ p ∈ P, (p : ℝ)⁻¹
    let ε := 2 * (((2 ^ (j+L) : ℕ) : ℝ) ^ 2) * W.wt 0
    (∑ p ∈ P, (p : ℝ)⁻¹ * |e389Discrepancy W n p (A p)|) ^ 2 ≤
      2 * (M * ε) ^ 2 + 144 * M *
        ((e389Cond (e389WindowLaw W) (e389At K n (e389Word f (h * 2 ^ j)))
          (e389At K n (e389SideWord g (h * 2 ^ j) b)) + 6) / ((2 ^ j : ℕ) : ℝ)) := by
  intro M ε
  have he : e389Past P b j = b := by
    have hh : {i ∈ P | Nat.log 2 i < j} = ∅ := by
      ext i
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun hi => not_lt_of_ge (hj i hi.1).1 hi.2
    rw [e389Past, hh, prod_empty, one_mul]
  have hs := e389Prime_estimate W n j L h b R f g P Q A 1 zero_lt_one hb hp hj hq
    hdisj hg hobs hA
  dsimp only at hs
  rw [he] at hs
  refine hs.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ ?_) _)
  · rw [add_div]
    exact add_le_add_right
      (e389PrimeLoss_sum W P Q j L h b R (Fintype.card Γ) hb Fintype.card_pos
        (fun p hh => (hp p hh).1) hcost) _
  · positivity
end
end

                   
section
                                              
open Finset Filter Topology
noncomputable section

variable {Γ Λ : Type*} {j L h b R K : ℕ} {P Q : Finset ℕ}
  {f : ℕ → Γ} {g : ℕ → Λ} {A : ℕ → ℕ → ℝ} {C : ℝ}

                                                                      
                                                                        
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E389Plan (j L h b : ℕ) (f : ℕ → Γ) (g : ℕ → Λ)
    (P Q : Finset ℕ) (A : ℕ → ℕ → ℝ) : Prop where
  pos : 0 < b
  active : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime b
  bands : ∀ p ∈ P, j ≤ Nat.log 2 p ∧ Nat.log 2 p < j + L
  side : ∀ q ∈ Q, Nat.Prime q ∧ h * 2 ^ (j+L) ≤ q ∧ b.Coprime q
  disj : Disjoint P Q
  readSide : ∀ x y, x ≡ y [MOD b] → (∀ q ∈ Q, q ∣ x ↔ q ∣ y) → g x = g y
  read : ∀ p ∈ P, ∀ x y,
    e389Word f (h * 2 ^ Nat.log 2 p) x = e389Word f (h * 2 ^ Nat.log 2 p) y →
    e389Word g (h * 2 ^ Nat.log 2 p) x = e389Word g (h * 2 ^ Nat.log 2 p) y →
    ∀ a < 2 ^ Nat.log 2 p, A p (x+a) = A p (y+a)
  bdd : ∀ p, ∀ x, |A p x| ≤ 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Prime_coded [Fintype Γ] [Nonempty Γ] (W : E389Window K) (n : ℕ)
    (plan : E389Plan j L h b f g P Q A)
    (budget : E389Budget ((∏ p ∈ P, p) * b) (h * 2 ^ (j+L)) R (Fintype.card Γ) Q (W.wt 0))
    (code : e389Cond (e389WindowLaw W) (e389At K n (e389Word f (h * 2 ^ j)))
      (e389At K n (e389SideWord g (h * 2 ^ j) b)) ≤ C) :
    let M := ∑ p ∈ P, (p : ℝ)⁻¹
    let ε := 2 * (((2 ^ (j+L) : ℕ) : ℝ) ^ 2) * W.wt 0
    (∑ p ∈ P, (p : ℝ)⁻¹ * |e389Discrepancy W n p (A p)|) ^ 2 ≤
      2 * (M * ε) ^ 2 + 144 * M * ((C + 6) / ((2 ^ j : ℕ) : ℝ)) := by
  intro M ε
  have h0 := e389Prime_clean W n j L h b R f g P Q A plan.pos plan.active plan.bands
    plan.side plan.disj plan.readSide plan.read plan.bdd budget
  dsimp only at h0
  exact h0.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add_left code _) (by positivity)) (by positivity)) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Prime_plain [Fintype Γ] [Nonempty Γ] (W : E389Window K) (n : ℕ)
    (plan : E389Plan j L h b f g P Q A)
    (budget : E389Budget ((∏ p ∈ P, p) * b) (h * 2 ^ (j+L)) R (Fintype.card Γ) Q (W.wt 0)) :
    let M := ∑ p ∈ P, (p : ℝ)⁻¹
    let ε := 2 * (((2 ^ (j+L) : ℕ) : ℝ) ^ 2) * W.wt 0
    (∑ p ∈ P, (p : ℝ)⁻¹ * |e389Discrepancy W n p (A p)|) ^ 2 ≤
      2 * (M * ε) ^ 2 + 144 * M * (h * Real.log (Fintype.card Γ) +
        6 / ((2 ^ j : ℕ) : ℝ)) := by
  intro M ε
  have hc := e389Cond_card (e389WindowLaw W)
    (fun i => e389Word f (h * 2 ^ j) (e389Number n i))
    (e389At K n (e389SideWord g (h * 2 ^ j) b))
  have hs := e389Prime_coded W n plan budget hc
  dsimp only at hs
  rw [Fintype.card_fun,Fintype.card_fin] at hs
  push_cast at hs
  rw [Real.log_pow] at hs
  push_cast at hs
  unfold M ε
  push_cast
  refine hs.trans (le_of_eq ?_)
  field_simp


                      
end
end

                     
section
                                                
open Finset Filter Topology
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e389Harmonic (X Y : ℕ) (hX : 0 < X) (hXY : 1 ≤ lowDigitHarm X Y) :
    E389Window (Y-X) where
  wt i := lowDigitWeightAB X Y (X+i)
  pos i := by
    have hpos : 0 < lowDigitHarm X Y := zero_lt_one.trans_le hXY
    unfold lowDigitWeightAB
    positivity
  dec := by
    intro i j hij
    unfold lowDigitWeightAB
    apply div_le_div_of_nonneg_right _ (lowDigitHarm_nonneg X Y)
    exact one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (Nat.add_le_add_left hij X)) |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  total := by
    have hw := lowDigitWeightAB_sum (zero_lt_one.trans_le hXY)
    rw [Finset.sum_Ico_eq_sum_range] at hw
    exact hw

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Harmonic_avg (X Y : ℕ) (hX : 0 < X) (hXY : 1 ≤ lowDigitHarm X Y)
    (f : ℕ → ℝ) :
    (∑ i ∈ range (Y-X), (e389Harmonic X Y hX hXY).wt i * f (X+i)) =
      lowDigitRAvg X Y f := by
  rw [lowDigitRAvg, sum_Ico_eq_sum_range]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Harmonic_small (X Y : ℕ) (hX : 0 < X) (hXY : 1 ≤ lowDigitHarm X Y) :
    (e389Harmonic X Y hX hXY).wt 0 ≤ (X : ℝ)⁻¹ := by
  change (((X+0 : ℕ) : ℝ)⁻¹ / lowDigitHarm X Y) ≤ _
  rw [Nat.add_zero]
  exact div_le_self (by positivity) hXY

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Harmonic_discrepancy (X Y : ℕ) (hX : 0 < X) (hXY : 1 ≤ lowDigitHarm X Y)
    (p : ℕ) (f : ℕ → ℝ) :
    e389Discrepancy (e389Harmonic X Y hX hXY) X p f =
      lowDigitRAvg X Y (fun n => ((if p ∣ n then (p : ℝ) else 0) - 1) * f n) :=
  e389Harmonic_avg X Y hX hXY (fun n => ((if p ∣ n then (p : ℝ) else 0) - 1) * f n)


                      
end
end

                 
section
                             
open Finset Filter Topology
noncomputable section

variable {Q : Finset ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem e389Pow_step (R : ℕ) (h : 4 ≤ R) : 3 * (1 + (R : ℝ)) ≤ 2 ^ R := by
  induction R, h using Nat.le_induction with
  | base => norm_num
  | succ R h ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) R]

                                                                               
                                                                             
                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E389Budget.of_pow {N H R A : ℕ} {u : ℝ} (hu : 0 ≤ u) (hr : 4 ≤ R)
    (hH : H ≤ R) (hA : (H : ℝ) * Real.log A ≤ R)
    (hN : N ≤ 2 ^ R) (hQ : Q.card * H + 1 ≤ 2 ^ R)
    (hHits : 16 * ((H : ℝ) * ∑ q ∈ Q, (1 : ℝ) / q) ≤ R)
    (hCost : u * 2 ^ (2 * R ^ 2) ≤ 1) :
    E389Budget N H R A Q u := by
  have ht := e389Pow_step R hr
  have hr' : 4 ≤ (R : ℝ) := by exact_mod_cast hr
  have hH' : (H : ℝ) ≤ R := by exact_mod_cast hH
  have hR : (R : ℝ) + 1 ≤ 2 ^ R := by linarith
  have hN' : (N : ℝ) ≤ 2 ^ R := by exact_mod_cast hN
  have hQ' : (Q.card * H + 1 : ℝ) ≤ 2 ^ R := by exact_mod_cast hQ
  constructor
  · have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg R)]
  · calc
      _ ≤ (2 : ℝ)^R * 2^R * (2^R)^R * u * 4^R := by gcongr
      _ = u * 2 ^ (R^2 + 4*R) := by
        rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
        rw [show R^2 + 4*R = R+R+(R*R)+(2*R) by ring]
        simp only [pow_add]
        ring
      _ ≤ u * 2 ^ (2 * R ^ 2) := by
        have h : R^2 + 4*R ≤ 2*R^2 := by nlinarith
        gcongr
        norm_num
      _ ≤ _ := hCost
  · have hlog : Real.log N ≤ R := by
      by_cases hn : N = 0
      · simp [hn]
      refine (Real.log_le_iff_le_exp (by positivity)).mpr (hN'.trans ?_)
      have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      exact (pow_le_pow_left₀ (by norm_num) h R).trans (by rw [← Real.exp_nat_mul, mul_one])
    linarith
  · have hbnd : (1 : ℝ) + H * Real.log A ≤ 2 ^ R := by linarith
    have hmul : 2 * (H : ℝ) ≤ 2 ^ R := by linarith
    calc
      _ ≤ (2 : ℝ)^R * (2^R * u) := by gcongr
      _ = u * 2^(R+R) := by rw [pow_add]; ring
      _ ≤ u * 2 ^ (2 * R ^ 2) := by
        have h : R+R ≤ 2*R^2 := by nlinarith
        gcongr
        norm_num
      _ ≤ _ := hCost


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E389Budget.of_size {N H R A X : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ (X:ℝ)⁻¹)
    (hr : 4 ≤ R) (hH : H ≤ R) (hA : (H : ℝ) * Real.log A ≤ R)
    (hN : N ≤ 2 ^ R) (hQ : Q.card * H + 1 ≤ 2 ^ R)
    (hHits : 16 * ((H : ℝ) * ∑ q ∈ Q, (1 : ℝ) / q) ≤ R)
    (hCost : 2 ^ (2 * R ^ 2) ≤ X) :
    E389Budget N H R A Q u := by
  refine E389Budget.of_pow hu hr hH hA hN hQ hHits ?_
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hCost
  have hc : (2 : ℝ) ^ (2 * R ^ 2) ≤ X := by exact_mod_cast hCost
  exact (mul_le_mul hu' hc (by positivity) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E389Budget.fixed (N H A : ℕ) (Q : Finset ℕ) :
    ∃ R : ℕ, ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ (X:ℝ)⁻¹ → E389Budget N H R A Q u := by
  obtain ⟨r,h⟩ := exists_nat_gt (max ((H : ℝ) * Real.log A)
    (16 * ((H : ℝ) * ∑ q ∈ Q, (1 : ℝ) / q)))
  let R := r + 4 + H + N + (Q.card * H + 1)
  have hr : r ≤ R := by unfold R; omega
  have hr' : (r:ℝ) ≤ R := by exact_mod_cast hr
  have hN : N ≤ R := by unfold R; omega
  have hQ : Q.card * H + 1 ≤ R := by unfold R; omega
  have hpow := (Nat.lt_two_pow_self (n := R)).le
  refine ⟨R, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ (2 * R ^ 2) : ℕ)] with X hX
  intro u hu hu'
  exact E389Budget.of_size hu hu' (by unfold R; omega) (by unfold R; omega)
    ((le_max_left _ _).trans (h.le.trans hr')) (hN.trans hpow) (hQ.trans hpow)
    ((le_max_right _ _).trans (h.le.trans hr')) hX


                      
end
end

           
section
open Filter Topology Finset

section
variable {ι : Type} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_finite_alphabet {ε : ℝ} (hε : 0 < ε) :
    ∃ (Γ : Type) (_ : Fintype Γ) (_ : Nonempty Γ) (code : ℝ → Γ) (read : Γ → ℝ),
      (∀ a, |read a| ≤ 1) ∧ ∀ x : ℝ, |x| ≤ 1 → |x - read (code x)| ≤ ε := by
  classical
  obtain ⟨t,ht,htf,hcov⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).finite_cover_balls hε
  have hc : ∀ x : ℝ, |x| ≤ 1 → ∃ z : t, |x - z.val| ≤ ε := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov (show x ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp hx))
    refine ⟨⟨y,hy⟩,?_⟩
    exact (Real.dist_eq x y ▸ Metric.mem_ball.mp hxy : |x - y| < ε).le
  obtain ⟨z,_⟩ := hc 0 (by norm_num)
  refine ⟨t,htf.fintype,⟨z⟩,fun x => if hx : |x| ≤ 1 then (hc x hx).choose else z,
    Subtype.val,fun a => abs_le.mpr (ht a.property),?_⟩
  intro x hx
  simpa only [dite_eq_left hx] using (hc x hx).choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_firstPrimes (M : ℕ) := (Icc 1 M).filter Nat.Prime

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_firstPrimes_prime {M p : ℕ} (h : p ∈ e396_firstPrimes M) :
    p.Prime := (mem_filter.mp h).2

variable {Γ : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_readAt (g : ι → ℤ → Γ) (a : ι → ℕ) (n : ℕ) (i : ι) (r : Fin (a i)) : Γ :=
  g i ((a i : ℤ) * n + r.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_affRec (g : ι → ℤ → Γ) (read : Γ → ℝ) (a b : ι → ℕ)
    (p : ℕ) (n : ℤ) :=
  ∏ i, read (g i ((a i : ℤ)*n + p*(b i:ℤ)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affRec_bdd (g : ι → ℤ → Γ) (read : Γ → ℝ) (hr : ∀ x, |read x| ≤ 1)
    (a b : ι → ℕ) (p : ℕ) (n : ℤ) : |e396_affRec g read a b p n| ≤ 1 := by
  rw [e396_affRec,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hr _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affRec_pos (a b p x j : ℕ) :
    (a:ℤ) * ((x+j:ℕ):ℤ) + (p:ℤ)*b =
        (a:ℤ) * ((x+(j+p*b/a):ℕ):ℤ) + ((p*b % a:ℕ):ℤ) := by
  have he : (p:ℤ) * b = (a:ℤ) * ((p*b/a:ℕ):ℤ) + ((p*b % a:ℕ):ℤ) := by
    exact_mod_cast (Nat.div_add_mod (p*b) a).symm
  push_cast at he ⊢
  linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_plain_plan (M : ℕ) (g : ι → ℤ → Γ)
    (read : Γ → ℝ) (hr : ∀ x, |read x| ≤ 1) (a b : ι → ℕ)
    (ha : ∀ i, 0 < a i) (B : ℕ) (hb : ∀ i, b i ≤ B) :
    E389Plan 0 (M+1) (2*B+1) 1 (e396_readAt g a) (fun _ => ())
      (e396_firstPrimes M) ∅ (fun p n => e396_affRec g read a b p n) := by
  refine ⟨one_pos,fun _ hp => ⟨e396_firstPrimes_prime hp, Nat.coprime_one_right _⟩,
    ?_,by simp, by simp, by simp,?_,fun p x => e396_affRec_bdd g read hr a b p x⟩
  · intro p hp
    have := (Nat.log_le_self 2 p).trans (mem_Icc.mp (mem_filter.mp hp).1).2
    exact ⟨Nat.zero_le _, by omega⟩
  · intro p hp x y hxy _ j hj
    apply prod_congr rfl
    intro i _
    have hp2 : p < 2 * 2^Nat.log 2 p := by
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide) p
    have hk : j+p*b i / a i < (2*B+1)*2^Nat.log 2 p := by
      have hh := (Nat.div_le_self (p*b i) (a i)).trans (Nat.mul_le_mul hp2.le (hb i))
      nlinarith
    have hh := congrFun (congrFun (e389Word_eq.mp hxy _ hk) i)
      (⟨p*b i % a i,Nat.mod_lt _ (ha i)⟩ : Fin (a i))
    rw [e396_affRec_pos (a i) (b i) p x j,e396_affRec_pos (a i) (b i) p y j]
    exact congrArg read hh


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_plain_scalar {D m ε δ C : ℝ} (hd : 0 < δ)
    (hm : 0 < m) (hc : 288*C ≤ δ^2*m) (he : |ε| ≤ δ/2)
    (h : D^2 ≤ 2*(m*ε)^2 + 144*m*C) : D ≤ δ*m := by
  have hc' := mul_le_mul_of_nonneg_left hc hm.le
  have he' := mul_le_mul_of_nonneg_left (sq_le_sq.mpr
    (show |ε| ≤ |δ/2| from he.trans (le_abs_self _))) (sq_nonneg m)
  have he'' : D^2 ≤ (δ*m)^2 := by nlinarith only [hc',he',h]
  exact (le_abs_self _).trans ((sq_le_sq.mp he'').trans_eq (abs_of_pos (mul_pos hd hm)))

variable {w : E396Window} {Y : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.disc (w : E396Window) (A : ℕ → ℕ → ℤ → ℝ)
    (X p : ℕ) :=
  w.avg X (fun n => (if (p:ℤ) ∣ n then (p:ℝ) else 0) * A X p n) -
    w.avg X (A X p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.disc_eq (hw : w.harmonic Y) (A : ℕ → ℕ → ℤ → ℝ) :
    ∀ᶠ X in w.base, ∀ hX : 0 < X, ∀ hY : 1 ≤ lowDigitHarm X (Y X), ∀ p : ℕ,
      e389Discrepancy (e389Harmonic X (Y X) hX hY) X p (fun n => A X p n) = w.disc A X p := by
  filter_upwards [hw] with X he hX hY p
  rw [e389Harmonic_discrepancy,E396Window.disc,← map_sub,he]
  congr 1
  funext n
  simp only [Int.natCast_dvd_natCast, Pi.sub_apply, sub_mul, one_mul]

variable [Fintype Γ] [Nonempty Γ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.plain_discrepancy
    (hw : w.harmonic Y) (h : lowDigitLong id Y)
    (g : ℕ → ι → ℤ → Γ) (read : Γ → ℝ) (hr : ∀ x, |read x| ≤ 1) (a b : ι → ℕ)
    (ha : ∀ i, 0 < a i) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ M in atTop, ∀ᶠ X in w.base,
      e396_weighted (e396_firstPrimes M)
        (fun p => |w.disc (fun X => e396_affRec (g X) read a b) X p|) ≤
          δ * e396_mass (e396_firstPrimes M) := by
  classical
  let B := univ.sup b
  let H := 2*B+1
  let T := ∀ i, Fin (a i) → Γ
  let C := (H:ℝ) * Real.log (Fintype.card T) + 6
  have hm : Tendsto (fun M => e396_mass (e396_firstPrimes M)) atTop atTop :=
    e396_prime_mass_infinite
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_ge_atTop (288*C/δ^2))] with M hm₀ hm₁
  let P := e396_firstPrimes M
  obtain ⟨R,hR⟩ := E389Budget.fixed ((∏ p ∈ P, p) * 1) (H*2^(0+(M+1))) (Fintype.card T) ∅
  let D := 2 * (((2 ^ (0+(M+1)) : ℕ) : ℝ) ^ 2)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul D
  rw [mul_zero] at ht
  filter_upwards [hw.disc_eq (fun X => e396_affRec (g X) read a b),
    w.cofinal (eventually_gt_atTop 0), w.cofinal (h.eventually (eventually_ge_atTop 1)),
    w.cofinal hR, w.cofinal (ht.eventually (gt_mem_nhds (half_pos hd)))]
    with X hdisc hX hXY hc he
  let W := e389Harmonic X (Y X) hX hXY
  have hu : W.wt 0 ≤ (X:ℝ)⁻¹ := e389Harmonic_small _ _ _ _
  have hb (i : ι) : b i ≤ B := le_sup (f := b) (mem_univ i)
  have ht := e389Prime_plain W X (e396_plain_plan M (g X) read hr a b ha B hb)
    (hc (W.wt 0) (W.pos 0).le hu)
  have hD : 0 ≤ D := by unfold D; positivity
  have hp : |D * W.wt 0| ≤ δ/2 := by
    rw [abs_of_nonneg (mul_nonneg hD (W.pos 0).le)]
    exact (mul_le_mul_of_nonneg_left hu hD).trans he.le
  have hm₁' : 288*C ≤ δ^2*e396_mass P := (div_le_iff₀' (by positivity)).mp hm₁
  refine e396_plain_scalar hd hm₀ hm₁' hp ?_
  dsimp only at ht
  simp only [W,hdisc hX hXY,pow_zero,Nat.cast_one,div_one] at ht
  exact ht

end
end

            
section
open Filter Topology Finset

section
variable {w : E396Window} {Y : ℕ → ℕ} {ι : Type} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.avg_weight_le (hw : w.harmonic Y) (h : lowDigitLong id Y)
    {p : ℕ} (hp : 0 < p) :
    ∀ᶠ X in w.base, w.avg X (fun n => if (p:ℤ) ∣ n then (p:ℝ) else 0) ≤ 2 := by
  have hh := hw.avg_dilate h hp (fun _ _ => 1) (C := 1) (by simp)
  simp only [mul_one, w.const_avg] at hh
  filter_upwards [hh.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with X hX
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.disc_approx (hw : w.harmonic Y) (h : lowDigitLong id Y)
    (A B : ℕ → ℕ → ℤ → ℝ) {δ : ℝ} (hd : 0 < δ)
    (ha : ∀ X p n, |A X p n - B X p n| ≤ δ) {p : ℕ} (hp : 0 < p) :
    ∀ᶠ X in w.base, |w.disc A X p| ≤ 3*δ + |w.disc B X p| := by
  filter_upwards [hw.avg_weight_le h hp] with X hX
  let W : ℤ → ℝ := fun n => if (p:ℤ) ∣ n then (p:ℝ) else 0
  have hW (n : ℤ) : 0 ≤ W n := by unfold W; split <;> positivity
  let F : ℤ → ℝ := fun n => (W n - 1) * (A X p n - B X p n)
  have he : w.disc A X p - w.disc B X p = w.avg X F := by
    unfold E396Window.disc
    rw [← map_sub,← map_sub,← map_sub]
    congr 1
    ext n
    simp only [F,W,Pi.sub_apply]
    ring
  have hb (n : ℤ) : |F n| ≤ δ * (W n + 1) := by
    unfold F
    rw [abs_mul,mul_comm]
    have hm := abs_sub (W n) 1
    rw [abs_of_nonneg (hW n),abs_one] at hm
    exact mul_le_mul (ha _ _ _) hm (abs_nonneg _) hd.le
  let G := δ • (W + 1)
  have hg : w.avg X G ≤ 3*δ := by
    change w.avg X W ≤ 2 at hX
    rw [show G = δ • (W + 1) from rfl, map_smul,map_add,w.norm,smul_eq_mul]
    nlinarith
  have hh : |w.avg X F| ≤ 3*δ := by
    refine abs_le.mpr ⟨?_,(w.mono X (show F ≤ G from fun n => (abs_le.mp (hb n)).2)).trans hg⟩
    have hn := w.mono X (show -G ≤ F from fun n => (abs_le.mp (hb n)).1)
    rw [map_neg] at hn
    exact (neg_le_neg hg).trans hn
  rw [← he] at hh
  linarith only [hh, abs_sub_abs_le_abs_sub (w.disc A X p) (w.disc B X p)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_sum {P : Finset ℕ} (f g : ℕ → ℝ) (C : ℝ)
    (h : ∀ p ∈ P, f p ≤ C + g p) :
    e396_weighted P f ≤ C * e396_mass P + e396_weighted P g := by
  unfold e396_weighted e396_mass
  rw [Finset.mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun p hp => by
    simpa only [mul_add,mul_comm C] using
      mul_le_mul_of_nonneg_left (h p hp) (by positivity : 0 ≤ (p:ℝ)⁻¹)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.affineRow (w : E396Window) (f : ι → w.A) (a b : ι → ℕ)
    (X p : ℕ) (n : ℤ) := ∏ i, (f i).val X (a i*n+p*(b i:ℤ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.real_discrepancy (hw : w.harmonic Y) (h : lowDigitLong id Y)
    (f : ι → w.A) (a b : ι → ℕ) (ha : ∀ i, 0 < a i)
    (hf : ∀ i X n, |(f i).val X n| ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ M in atTop, ∀ᶠ X in w.base,
      e396_weighted (e396_firstPrimes M)
        (fun p => |w.disc (w.affineRow f a b) X p|) ≤
          4*δ * e396_mass (e396_firstPrimes M) := by
  let ε := δ / (Fintype.card ι + (1:ℝ))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨Γ,hΓ,hΓ',c,r,hr,hc⟩ := e396_finite_alphabet he
  let g (X : ℕ) (i : ι) (n : ℤ) := c ((f i).val X n)
  let A := fun X => e396_affRec (g X) r a b
  have ha' (X p : ℕ) (n : ℤ) : |w.affineRow f a b X p n - A X p n| ≤ δ := by
    let x (i : ι) := (f i).val X (a i*n + p*(b i:ℤ))
    have hx (i : ι) : |x i| ≤ 1 := hf i _ _
    refine (e396_abs_prod_sub_prod univ x (fun i => r (c (x i))) hx (fun _ => hr _)).trans ?_
    have hε : (Fintype.card ι + (1:ℝ)) * ε = δ := mul_div_cancel₀ _ (by positivity)
    refine (sum_le_sum (s := univ) (fun i _ => hc (x i) (hx i))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    linarith
  filter_upwards [hw.plain_discrepancy h g r hr a b ha hd] with M hm
  have ht : ∀ᶠ X in w.base, ∀ p ∈ e396_firstPrimes M,
      |w.disc (w.affineRow f a b) X p| ≤ 3*δ + |w.disc A X p| :=
    (eventually_all_finset _).mpr (fun p hp => hw.disc_approx h (w.affineRow f a b) A hd ha' (e396_firstPrimes_prime hp).pos)
  filter_upwards [hm,ht] with X hmX htX
  refine (e396_affine_sum _ (fun p => |w.disc A X p|) (3*δ) htX).trans ?_
  exact (add_le_add_right hmX _).trans_eq (by ring)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_normalize (P : Finset ℕ) (hp : 0 < e396_mass P)
    (F G : ℕ → ℝ) (s δ : ℝ) (he : e396_weighted P G ≤ 4*δ * e396_mass P)
    (h : ∀ p ∈ P, |s - F p| ≤ 2*δ + G p) :
    |s - e396_weighted P F / e396_mass P| ≤ 6*δ := by
  have hh := e396_affine_sum (fun p => |s-F p|) G (2*δ) h
  rw [show s - e396_weighted P F / e396_mass P = (s * e396_mass P - e396_weighted P F) / e396_mass P by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hc : |s * e396_mass P - e396_weighted P F| ≤ e396_weighted P (fun p => |s-F p|) := by
    unfold e396_mass e396_weighted
    rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro p _
    rw [mul_comm s,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.affineCut (w : E396Window) (f : ι → w.A) (a b : ι → ℕ)
    (Q X p : ℕ) :=
  w.avg X (fun n => (if (Q:ℤ) ∣ n then (Q:ℝ) else 0) *
    ∏ i, (f i).val X (n+((Q/a i : ℕ):ℤ)*(b i:ℤ)*(p:ℤ)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.affineFull (w : E396Window) (f : ι → w.A) (a b : ι → ℕ)
    (X : ℕ) := w.avg X (fun n => ∏ i, (f i).val X (a i*n+(b i:ℤ)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.affine_error_p (hw : w.harmonic Y) (h : lowDigitLong id Y)
    (f : ι → w.A) (a b : ι → ℕ) (ha : ∀ i, 0 < a i)
    (hf : ∀ i X n, |(f i).val X n| ≤ 1) (hs : ∀ i, w.dStable (f i))
    {Q : ℕ} (hQ : 0 < Q) (hdvd : ∀ i, a i ∣ Q)
    {δ : ℝ} (hd : 0 < δ) {p : ℕ} (hp : 0 < p) :
    ∀ᶠ X in w.base, |w.affineFull f a b X - w.affineCut f a b Q X p| ≤
      2*δ + |w.disc (w.affineRow f a b) X p| := by
  let b' (i : ι) := (b i:ℤ)
  have he := hw.affine_prime h f a b' ha hf hs hp
  have he' := hw.affine_lcm h f a b' ha hf hs hQ hdvd (fun _ => p)
    (fun C => w.cofinal (eventually_ge_atTop (C*p)))
  filter_upwards [he.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa using hd)),
    he'.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa using hd))] with X hu hv
  let W := w.avg X (fun n => (if (p:ℤ) ∣ n then (p:ℝ) else 0) * w.affineRow f a b X p n)
  let A := w.avg X (w.affineRow f a b X p)
  change |w.affineFull f a b X - W| < δ at hu
  change |A - w.affineCut f a b Q X p| < δ at hv
  change _ ≤ 2*δ + |W-A|
  linarith only [hu,hv,abs_sub_le (w.affineFull f a b X) W (w.affineCut f a b Q X p),
    abs_sub_le W A (w.affineCut f a b Q X p)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.affine_near (hw : w.harmonic Y) (h : lowDigitLong id Y)
    (f : ι → w.A) (a b : ι → ℕ) (ha : ∀ i, 0 < a i)
    (hf : ∀ i X n, |(f i).val X n| ≤ 1) (hs : ∀ i, w.dStable (f i))
    {Q : ℕ} (hQ : 0 < Q) (hdvd : ∀ i, a i ∣ Q)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ M in atTop, ∀ᶠ X in w.base, |w.affineFull f a b X -
      e396_weighted (e396_firstPrimes M) (w.affineCut f a b Q X) /
        e396_mass (e396_firstPrimes M)| ≤ 6*δ := by
  have hm : Tendsto (fun M => e396_mass (e396_firstPrimes M)) atTop atTop :=
    e396_prime_mass_infinite
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    hw.real_discrepancy h f a b ha hf hd] with M hm₀ he
  have hh : ∀ᶠ X in w.base, ∀ p ∈ e396_firstPrimes M,
      |w.affineFull f a b X - w.affineCut f a b Q X p| ≤
        2*δ + |w.disc (w.affineRow f a b) X p| :=
    (eventually_all_finset _).mpr fun _ hp =>
      hw.affine_error_p h f a b ha hf hs hQ hdvd hd (e396_firstPrimes_prime hp).pos
  filter_upwards [he,hh] with X heX hhX
  exact e396_affine_normalize _ hm₀ _ _ _ _ heX hhX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slow (w : E396Window) (R : ℕ → ℕ → Prop)
    (hR : ∀ᶠ M in atTop, ∀ᶠ X in w.base, R M X) :
    ∃ M : ℕ → ℕ, Tendsto M w.base atTop ∧ (∀ C : ℕ, ∀ᶠ X in w.base, C * M X ≤ X) ∧
      ∀ᶠ X in w.base, R (M X) X := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 hR
  let S (i X : ℕ) := R (m+i) X ∧ (m+i)*(m+i) ≤ X
  have hS (i : ℕ) : ∀ᶠ X in w.base, S i X :=
    (hm _ (Nat.le_add_right _ _)).and (w.cofinal (eventually_ge_atTop _))
  obtain ⟨k,hk,hk'⟩ := w.diagonal S hS
  have ht := tendsto_atTop_mono (fun X => Nat.le_add_left (k X) m) hk
  refine ⟨fun X => m+k X,ht,?_,hk'.mono (fun _ hx => hx.1)⟩
  intro C
  filter_upwards [ht.eventually (eventually_ge_atTop C),hk'] with X hX hX'
  exact (Nat.mul_le_mul_right _ hX).trans hX'.2

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scale_inj (a : ι → ℕ) (b : ι → ℤ)
    (hinj : ∀ i j, b i * (a j:ℤ) = b j * (a i:ℤ) → i = j)
    {Q : ℕ} (hQ : 0 < Q) (hdvd : ∀ i, a i ∣ Q) :
    Function.Injective (fun i => ((Q/a i : ℕ):ℤ)*b i) := by
  intro i j he
  dsimp only at he
  have hh (t : ι) : ((Q/a t : ℕ):ℤ) * (a t : ℤ) = Q := by
    exact_mod_cast Nat.div_mul_cancel (hdvd t)
  apply hinj
  apply mul_left_cancel₀ (show (Q : ℤ) ≠ 0 by omega)
  calc
    _ = ((Q/a i : ℕ):ℤ) * b i * ((a i:ℤ)*a j) := by
      conv_lhs => lhs; rw [← hh i]
      ring
    _ = ((Q/a j : ℕ):ℤ) * b j * ((a i:ℤ)*a j) := by rw [he]
    _ = _ := by
      conv_rhs => lhs; rw [← hh j]
      ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.affine_pos (hw : w.harmonic Y) (h : lowDigitLong id Y)
    {H : ℕ → ℕ} (hH : Tendsto H w.base atTop)
    (f : ι → w.A) (a b : ι → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hinj : ∀ i j, (b i:ℤ) * a j = (b j:ℤ) * a i → i = j)
    (hf : ∀ i X n, |(f i).val X n| ≤ 1) (hs : ∀ i, w.dStable (f i))
    {s : ℕ} (hs' : Fintype.card ι + 2 ≤ s)
    (ho : ∃ r, w.perp s (w.bottom H) (f r)) :
    Tendsto (w.affineFull f a b) w.base (𝓝 0) := by
  let Q := ∏ i, a i
  have hQ : 0 < Q := prod_pos fun i _ => ha i
  have hdvd (i : ι) : a i ∣ Q := dvd_prod_of_mem _ (mem_univ i)
  let c (i : ι) : ℤ := ((Q/a i : ℕ):ℤ)*(b i:ℤ)
  have hc : Function.Injective c := e396_scale_inj a (fun i => b i) hinj hQ hdvd
  have hc₀ (i : ι) : c i ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd hQ (hdvd i)) (ha i)
    have := hb i
    unfold c
    positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := ε/8
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,hM,hslow,hnear⟩ := w.slow (fun M X => |w.affineFull f a b X -
    e396_weighted (e396_firstPrimes M) (w.affineCut f a b Q X) /
      e396_mass (e396_firstPrimes M)| ≤ 6*d) (hw.affine_near h f a b ha hf hs hQ hdvd hd)
  let G (X : ℕ) := e396_weighted (e396_firstPrimes (M X)) (w.affineCut f a b Q X) /
      e396_mass (e396_firstPrimes (M X))
  have hg : Tendsto G w.base (𝓝 0) :=
    E396Window.prime_corr_cutoff hw h M hM hslow (w.bottom_APscales _ hH) Q f c hc hc₀ hf hs' ho
  filter_upwards [hnear,hg.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < d by simpa using hd))]
    with X hX hgX
  rw [Real.dist_eq,sub_zero]
  change |w.affineFull f a b X - G X| ≤ 6*d at hX
  change |G X| < d at hgX
  linarith only [hX,hgX,he,abs_sub_abs_le_abs_sub (w.affineFull f a b X) (G X),
    show 8*d=ε by unfold d; ring]


                                                                        
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.affine (hw : w.harmonic Y) (h : lowDigitLong id Y)
    {H : ℕ → ℕ} (hH : Tendsto H w.base atTop) (t : ℕ) :
    w.affineNull t w.dStable (w.perp (t+2) (w.bottom H)) := by
  intro ι _ f a b ht ha _ hinj hf hs ho
  obtain ⟨B,hB⟩ := e396_slope_bound b
  let r : ℤ := B+1
  let c (i : ι) := ((a i:ℤ)*r+b i).toNat
  have hc' (i : ι) : 0 < (a i:ℤ)*r + b i := by
    have hu := (abs_le.mp (hB i)).1
    have hv : (1:ℤ) ≤ a i := by exact_mod_cast ha i
    have hw : 0 ≤ r := by unfold r; omega
    have hh := mul_le_mul_of_nonneg_right hv hw
    unfold r at *
    omega
  have he (i : ι) : (c i : ℤ) = (a i:ℤ)*r + b i :=
    Int.toNat_of_nonneg (hc' i).le
  have hc (i : ι) : 0 < c i := by have := hc' i; unfold c; omega
  have hc₁ (i j : ι) (hij : (c i:ℤ) * a j = (c j:ℤ) * a i) : i = j := by
    rw [he,he] at hij
    apply hinj i j
    linarith
  let F (X : ℕ) (n : ℤ) := ∏ i, (f i).val X (a i*n+b i)
  have hF (X : ℕ) (n : ℤ) : |F X n| ≤ 2 := by
    unfold F
    rw [abs_prod]
    exact (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf i X _)).trans (by norm_num)
  have hu : Tendsto (fun X => w.avg X (fun n => F X (n+r))) w.base (𝓝 0) := by
    refine (hw.affine_pos h hH f a c ha hc hc₁ hf hs (Nat.add_le_add_right ht 2) ho).congr ?_
    intro X
    unfold E396Window.affineFull F
    simp only [he,mul_add,add_assoc]
  have hv := hw.avg_small_shift h F hF (fun _ => r)
    (by filter_upwards [w.cofinal (eventually_gt_atTop r.natAbs)] with X hh; rw [← Int.natCast_natAbs]; exact_mod_cast hh)
  have hm := hu.sub hv
  simp only [sub_sub_cancel,sub_zero] at hm
  exact hm

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_entropy {B H : ℕ → ℕ}
    (h : lowDigitLong id B) (hB : lowDigitShort B) (hH : Tendsto H atTop atTop)
    (hs : ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀,
      ∀ w : E396Window, w.harmonic B → w.hasBands u d H) : carryInput :=
  carryInput_of_bands h hB (fun w hw => hw.affine h (hH.mono_left w.cofinal)) hs
end

                  
section
open Filter Topology Finset

                                                                         
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_smooth_cancellation {B : ℕ → ℕ} (h : lowDigitLong id B)
    (hB : lowDigitShort B) {K j : ℕ} (hj : j ∈ range K)
    (u : ℕ) {v L : ℕ} (a : Fin L → ℤ) (ha : a ≠ 0)
    (hv : 2*2^(4*K+2) * (L+2) < v) :
    Tendsto (fun X => (∑ n ∈ e396_blockSet K u X (B X),
      (carryWt n : ℂ)*lowDigitMarker v (n+j) a) / (lowDigitHarm X (B X) : ℂ))
        atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  let w := e396_harmonic B l hl
  have hw : w.harmonic B := e396_harmonic_h B l hl h
  let d := 4*K+2
  have hd : 2 ≤ d := by unfold d; omega
  have : Fact (1 < d) := ⟨by omega⟩
  let R := w.bottom id
  obtain ⟨F,hF,hproj⟩ := w.project_tests d R (w.Y u) (w.Y_unit u)
  have hf := hw.estimator_dStable h (fun _ hc => w.bottom_scaleClosed id hc) hd hF hproj
  have hg := (w.Y_dStable u).sub hf
  have hnull := hw.affine h (tendsto_id.mono_left w.cofinal) (4*K)
  refine Tendsto.congr (fun X => w.block_marker K u X (B X) j v L a) ?_
  refine hnull.smooth_block_marker hw h hB hj (by omega) (fun _ hL => hL.1)
    hF (fun r _ _ => hf.pow r ?_) (fun r _ _ => hg.pow r ?_) hproj a ha hv
  · intro X n
    exact (abs_of_nonneg (w.unit_val hF.2 X n).1).le.trans (w.unit_val hF.2 X n).2
  · intro X n
    change |(w.Y u).val X n - F.val X n| ≤ 1
    have hu' := w.unit_val (w.Y_unit u) X n
    have hf' := w.unit_val hF.2 X n
    exact abs_le.mpr ⟨by linarith, by linarith⟩
end

                  
section
open scoped BigOperators
open Finset Function

noncomputable section

variable {ι Z X Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]
variable {q : ℕ} [NeZero q]

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MaskBit (a : Fin q) : ℝ := if a = 0 then q else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_bit_mean (q : ℕ) [NeZero q] :
    (𝔼 a : Fin q, e396MaskBit a) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [e396MaskBit, NeZero.ne q]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_at_mean (z : Z) (q : ℕ) [NeZero q] :
    (𝔼 r : Z → Fin q, e396MaskBit (r z)) = 1 := by
  rw [← e396_update_avg_scalar z (fun r : Z → Fin q => e396MaskBit (r z))]
  simp only [update_self, e396_mask_bit_mean, Fintype.expect_const]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_at_pair (z w : Z) (q : ℕ) [NeZero q] :
    (𝔼 r : Z → Fin q, e396MaskBit (r z) * e396MaskBit (r w)) =
       if z = w then (q : ℝ) else 1 := by
  by_cases he : z = w
  · subst w
    have hh : ∀ a : Fin q, e396MaskBit a * e396MaskBit a = (q : ℝ) * e396MaskBit a := by
      intro a
      unfold e396MaskBit
      split <;> simp
    simp only [hh, ← Finset.mul_expect, e396_mask_at_mean, mul_one, ite_true]
  · rw [← e396_update_avg_scalar z (fun r : Z → Fin q =>
        e396MaskBit (r z) * e396MaskBit (r w))]
    simp only [update_self, update_of_ne (Ne.symm he), ← Finset.expect_mul,
      e396_mask_bit_mean, one_mul, e396_mask_at_mean, ite_eq_right he]

                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Mask (v : ι → Z) (r : ι → Z → Fin q) : ℝ :=
  ∏ i, e396MaskBit (r i (v i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_mean (v : ι → Z) (q : ℕ) [NeZero q] :
    (𝔼 r : ι → Z → Fin q, e396Mask v r) = 1 := by
  unfold e396Mask
  rw [← e396_prod_expect (fun i (a : Z → Fin q) => e396MaskBit (a (v i)))]
  simp [e396_mask_at_mean]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_pair (v w : ι → Z) (q : ℕ) [NeZero q] :
    (𝔼 r : ι → Z → Fin q, e396Mask v r * e396Mask w r) =
      ∏ i, if v i = w i then (q : ℝ) else 1 := by
  unfold e396Mask
  simp only [← Finset.prod_mul_distrib]
  rw [← e396_prod_expect (fun i (a : Z → Fin q) =>
    e396MaskBit (a (v i)) * e396MaskBit (a (w i)))]
  simp only [e396_mask_at_pair]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_cov (v w : ι → Z) (q : ℕ) [NeZero q]
    (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (𝔼 r : ι → Z → Fin q,
      (a * e396Mask v r - a) * (b * e396Mask w r - b)) ≤
      (q : ℝ) ^ Fintype.card ι * ∑ i, if v i = w i then (1 : ℝ) else 0 := by
  have he : ∀ r : ι → Z → Fin q,
      (a * e396Mask v r - a) * (b * e396Mask w r - b) =
      a * b * (e396Mask v r * e396Mask w r - e396Mask v r - e396Mask w r + 1) := by
    intro r
    ring
  simp only [he, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, e396_mask_pair, e396_mask_mean, Fintype.expect_const,
    sub_add_cancel]
  let c (i : ι) : ℝ := if v i = w i then (q : ℝ) else 1
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ i, 1 ≤ c i := fun i => by unfold c; split <;> simp [hq]
  have hcl : 1 ≤ ∏ i, c i := Finset.one_le_prod₀ (fun i _ => hc i)
  have hcu : ∏ i, c i ≤ (q : ℝ)^Fintype.card ι := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod₀ (s := (univ : Finset ι)) (f := c) (g := fun _ => (q : ℝ))
        (fun i _ => zero_le_one.trans (hc i)) (fun i _ => by unfold c; split <;> simp [hq])
  have hab : a * b ≤ 1 := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb)
  refine (mul_le_of_le_one_left (sub_nonneg.mpr hcl) hab).trans ?_
  by_cases hvw : ∀ i, v i ≠ w i
  · simp [c, hvw]
  · push Not at hvw
    obtain ⟨i,hi⟩ := hvw
    have hs : (1 : ℝ) ≤ ∑ j, if v j = w j then (1 : ℝ) else 0 := by
      simpa only [ite_eq_left hi] using (Finset.single_le_sum (s := univ)
        (f := fun j => if v j = w j then (1 : ℝ) else 0)
        (fun j _ => by split <;> simp) (mem_univ i))
    exact (sub_le_self _ zero_le_one).trans (hcu.trans
      (le_mul_of_one_le_right (by positivity) hs))

variable [Fintype Y]

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_variance (p : Y → ι → Z) (f : Y → ℝ) (hf : ∀ y, |f y| ≤ 1)
    (q : ℕ) [NeZero q] (δ : ℝ)
    (hp : ∀ i, (𝔼 y, 𝔼 y', if p y i = p y' i then (1 : ℝ) else 0) ≤ δ) :
    (𝔼 r : ι → Z → Fin q, ((𝔼 y, f y * e396Mask (p y) r) - 𝔼 y, f y)^2) ≤
      (q : ℝ)^Fintype.card ι * (Fintype.card ι * δ) := by
  let G (r : ι → Z → Fin q) (y : Y) := f y * e396Mask (p y) r - f y
  have he : ∀ r : ι → Z → Fin q,
      ((𝔼 y, f y * e396Mask (p y) r) - 𝔼 y, f y)^2 =
       𝔼 y, 𝔼 y', G r y * G r y' := by
    intro r
    simp only [G, ← Finset.mul_expect, ← Finset.expect_mul, Finset.expect_sub_distrib,
      pow_two]
  simp only [he]
  rw [Finset.expect_comm]
  calc
    _ ≤ 𝔼 y, 𝔼 y', (q : ℝ) ^ Fintype.card ι *
          ∑ i, if p y i = p y' i then (1 : ℝ) else 0 := by
        apply Finset.expect_le_expect
        intro y _
        rw [Finset.expect_comm]
        exact Finset.expect_le_expect fun y' _ =>
          e396_mask_cov (p y) (p y') q (f y) (f y') (hf y) (hf y')
    _ ≤ _ := by
        simp only [← Finset.mul_expect, Finset.expect_sum_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [sum_const, nsmul_eq_mul, card_univ] using
          Finset.sum_le_sum (s := univ) (fun i _ => hp i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MaskSupport (r : ι → Z → Fin q) : Finset (ι × Z) :=
  univ.filter fun t => r t.1 t.2 = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_support_mean (ι Z : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] (q : ℕ) [NeZero q] :
    (𝔼 r : ι → Z → Fin q, (q : ℝ) * (e396MaskSupport r).card) =
       (Fintype.card ι : ℝ) * Fintype.card Z := by
  have he : ∀ r : ι → Z → Fin q,
      (q : ℝ) * (e396MaskSupport r).card =
      ∑ t : ι × Z, e396MaskBit (r t.1 t.2) := by
    intro r
    simp only [e396MaskSupport, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : r t.1 t.2 = 0 <;> simp [e396MaskBit, h]
  simp only [he, Finset.expect_sum_comm]
  have hh : ∀ t : ι × Z, (𝔼 r : ι → Z → Fin q, e396MaskBit (r t.1 t.2)) = 1 := by
    intro t
    rw [← e396_update_avg_scalar t.1 (fun r : ι → Z → Fin q => e396MaskBit (r t.1 t.2))]
    simp only [update_self, e396_mask_at_mean, Fintype.expect_const]
  simp [hh]

variable [Fintype X] [Nonempty X] [Nonempty Z]

                                                                                          
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_exists (p : X → Y → ι → Z) (f : X → Y → ℝ)
    (hf : ∀ x y, |f x y| ≤ 1) (q : ℕ) [NeZero q] (δ : ℝ) (hδ : 0 < δ)
    (hp : ∀ x i, (𝔼 y, 𝔼 y', if p x y i = p x y' i then (1 : ℝ) else 0) ≤ δ) :
    ∃ r : ι → Z → Fin q,
      q * (e396MaskSupport r).card ≤ 2 * Fintype.card ι * Fintype.card Z ∧
      (𝔼 x, ((𝔼 y, f x y * e396Mask (p x y) r) - 𝔼 y, f x y)^2) ≤
        2 * (q : ℝ)^Fintype.card ι * (Fintype.card ι * δ) := by
  let L : ℝ := (q : ℝ)^Fintype.card ι * δ
  let N : ℝ := Fintype.card Z
  let m : ℝ := Fintype.card ι
  let A (r : ι → Z → Fin q) := 𝔼 x, ((𝔼 y, f x y * e396Mask (p x y) r) - 𝔼 y, f x y)^2
  let B (r : ι → Z → Fin q) : ℝ := q * (e396MaskSupport r).card
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 0 < L := by unfold L; positivity
  have hN : 0 < N := by unfold N; positivity
  have hA : (𝔼 r, A r) ≤ L * m := by
    unfold A
    rw [Finset.expect_comm]
    apply Finset.expect_le univ_nonempty
    intro x _
    exact (e396_mask_variance (p x) (f x) (hf x) q δ (hp x)).trans_eq (by unfold L m; ring)
  have hB : (𝔼 r, B r) = m * N := e396_mask_support_mean ι Z q
  have hscore : (𝔼 r, (N * A r + L * B r)) ≤ 2 * L * m * N := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, hB]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hA hN.le) _).trans_eq (by ring)
  obtain ⟨r, _, hr⟩ := Finset.exists_le_of_expect_le univ_nonempty hscore
  have hAr : 0 ≤ A r := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have hBr : 0 ≤ B r := by unfold B; positivity
  refine ⟨r, ?_, ?_⟩
  · have hh : B r ≤ 2 * m * N := by
      apply le_of_mul_le_mul_left _ hL
      exact ((le_add_of_nonneg_left (mul_nonneg hN.le hAr)).trans hr).trans_eq (by ring)
    unfold B m N at hh
    exact_mod_cast hh
  · have hh : A r ≤ 2 * L * m := by
      apply le_of_mul_le_mul_left _ hN
      exact ((le_add_of_nonneg_right (mul_nonneg hL.le hBr)).trans hr).trans_eq (by ring)
    exact hh.trans_eq (by unfold L m; ring)

end
end

                  
section
open scoped BigOperators
open Finset Function

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Seg (h : ℕ) := ↥(Ico (0 : ℤ) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Slots (s : Finset ι) := ↥(s.powerset.erase ∅)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Inputs (s : Finset ι) (h : ℕ) :=
  E396Slots s × E396Seg ((Fintype.card ι + 1) * h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_seg_card (h : ℕ) : Fintype.card (E396Seg h) = h := by
  simp [E396Seg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_seg_nonempty {h : ℕ} (hh : 0 < h) : Nonempty (E396Seg h) :=
  ⟨⟨0, by simp [hh]⟩⟩

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396InputPos {s : Finset ι} {h : ℕ} (x : E396Seg h)
    (y : ι → E396Seg h) (T : E396Slots s) : E396Seg ((Fintype.card ι + 1) * h) :=
  ⟨x.val + ∑ i ∈ T.val, (y i).val, by
    obtain ⟨hx,hx'⟩ := Finset.mem_Ico.mp x.property
    rw [Finset.mem_Ico]
    refine ⟨add_nonneg hx (sum_nonneg (fun i _ => (mem_Ico.mp (y i).property).1)), ?_⟩
    have hu : ∑ i ∈ T.val, (y i).val ≤ (Fintype.card ι : ℤ) * h := by
      calc
        _ ≤ ∑ _i ∈ T.val, (h : ℤ) :=
          sum_le_sum (fun i _ => (mem_Ico.mp (y i).property).2.le)
        _ = (T.val.card : ℤ) * h := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast T.val.card_le_univ) (by positivity)
    push_cast
    linarith⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_input_inj {s : Finset ι} {h : ℕ} (x : E396Seg h)
    (y : ι → E396Seg h) (T : E396Slots s) (i : ι) (hi : i ∈ T.val) :
    Function.Injective (fun a => e396InputPos x (update y i a) T) := by
  intro a b hab
  have he := congrArg Subtype.val hab
  change x.val + (∑ j ∈ T.val, (update y i a j).val) =
         x.val + (∑ j ∈ T.val, (update y i b j).val) at he
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ (fun j => (update y i b j).val) hi,
    update_self, update_self] at he
  have hs : ∑ j ∈ T.val.erase i, (update y i a j).val =
            ∑ j ∈ T.val.erase i, (update y i b j).val := by
    refine sum_congr rfl fun j hj => ?_
    simp only [update_of_ne (mem_erase.mp hj).1]
  rw [hs] at he
  exact Subtype.ext (add_left_cancel (add_left_cancel he))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_match_probability {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (z : β) :
    (𝔼 a, if f a = z then (1 : ℝ) else 0) ≤ 1 / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hh : ∃ a, f a = z
  · obtain ⟨a,rfl⟩ := hh
    simp
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hf ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · push Not at hh
    simp [hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_input_collision {s : Finset ι} {h : ℕ} (hh : 0 < h)
    (x : E396Seg h) (T : E396Slots s) :
    (𝔼 y : ι → E396Seg h, 𝔼 y' : ι → E396Seg h,
      if e396InputPos x y T = e396InputPos x y' T then (1 : ℝ) else 0) ≤
        1 / (h : ℝ) := by
  have := e396_seg_nonempty hh
  have hT : T.val ≠ ∅ := (mem_erase.mp T.property).1
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  rw [Finset.expect_comm]
  apply Finset.expect_le univ_nonempty
  intro y' _
  rw [← e396_update_avg_scalar i (fun y : ι → E396Seg h =>
    if e396InputPos x y T = e396InputPos x y' T then (1 : ℝ) else 0)]
  apply Finset.expect_le univ_nonempty
  intro y _
  simpa only [e396_seg_card] using e396_match_probability
    _ (e396_input_inj x y T i hi) (e396InputPos x y' T)

                                                                           
                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Word {s : Finset ι} {h : ℕ} (v : E396Inputs s h → ℝ)
    (x : E396Seg h) : ℝ :=
  𝔼 y : ι → E396Seg h, ∏ T : E396Slots s, v (T,e396InputPos x y T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_word_dual (s : Finset ι) (h : ℕ) (g : Finset ι → ℤ → ℝ)
    (u : ℤ) (x : E396Seg h) :
    e396Word (s := s) (fun t => g t.1.val (u + t.2.val)) x =
      e396_interval_dual s h g (u+x.val) := by
  unfold e396Word e396_interval_dual
  apply Finset.expect_congr rfl
  intro y _
  rw [← Finset.prod_coe_sort (s.powerset.erase ∅)]
  simp only [e396InputPos, add_assoc]

                                                                           
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_compress_word {s : Finset ι} {h : ℕ} (hh : 0 < h)
    (v : E396Inputs s h → ℝ) (hv : ∀ t, |v t| ≤ 1) (q : ℕ) [NeZero q] :
    ∃ R : Finset (E396Inputs s h),
      q * R.card ≤ 2 * Fintype.card (E396Inputs s h) ∧
      (𝔼 x : E396Seg h, (e396Word (s := s) (fun t => if t ∈ R then q * v t else 0) x -
          e396Word v x)^2) ≤ 2 * (q : ℝ)^Fintype.card (E396Slots s) *
            (Fintype.card (E396Slots s) * (1 / (h : ℝ))) := by
  have := e396_seg_nonempty hh
  have := e396_seg_nonempty (h := (Fintype.card ι + 1) * h) (by positivity)
  let p := fun (x : E396Seg h) (y : ι → E396Seg h) (T : E396Slots s) =>
    e396InputPos x y T
  let f := fun (x : E396Seg h) (y : ι → E396Seg h) =>
    ∏ T : E396Slots s, v (T,p x y T)
  have hf : ∀ x y, |f x y| ≤ 1 := by
    intro x y
    unfold f
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hv _)
  obtain ⟨r, hr, hvar⟩ := e396_mask_exists p f hf q (1 / (h : ℝ)) (by positivity)
    (fun x T => e396_input_collision hh x T)
  let R : Finset (E396Inputs s h) := e396MaskSupport r
  refine ⟨R, ?_, ?_⟩
  · simpa only [E396Inputs, Fintype.card_prod, ← Nat.mul_assoc] using hr
  · have he : ∀ x : E396Seg h,
        e396Word (s := s) (fun t => if t ∈ R then q * v t else 0) x =
          𝔼 y, f x y * e396Mask (p x y) r := by
      intro x
      unfold e396Word
      apply Finset.expect_congr rfl
      intro y _
      unfold f e396Mask
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro T _
      by_cases hT : r T (e396InputPos x y T) = 0 <;>
        simp only [R, e396MaskSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          e396MaskBit, p, mul_comm, hT, ite_true, ite_false, zero_mul]
    simp only [he]
    exact hvar

end
end

                  
section
open scoped BigOperators
open Finset Function

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Alphabet (K : ℕ) := ↥(Icc (-(K : ℤ)) K)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_alphabet_card (K : ℕ) : Fintype.card (E396Alphabet K) = 2 * K + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Letter (K : ℕ) (u : ℝ) (hu : |u| ≤ 1) : E396Alphabet K :=
  ⟨⌊(K : ℝ) * u⌋, by
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    have h₁ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    have h₂ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    rw [mem_Icc]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith
    · have h := (Int.floor_le ((K : ℝ) * u)).trans (show (K : ℝ) * u ≤ K by linarith)
      exact_mod_cast h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Read {K : ℕ} (u : E396Alphabet K) : ℝ := (u.val : ℝ) / K

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_read_bound {K : ℕ} (hK : 0 < K) (u : E396Alphabet K) : |e396Read u| ≤ 1 := by
  have hp : (0 : ℝ) < K := by positivity
  obtain ⟨hl,hr⟩ := mem_Icc.mp u.property
  unfold e396Read
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul, abs_le]
  exact_mod_cast And.intro hl hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_letter_error {K : ℕ} (hK : 0 < K) (u : ℝ) (hu : |u| ≤ 1) :
    |e396Read (e396Letter K u hu) - u| ≤ 1 / (K : ℝ) := by
  have hp : (0 : ℝ) < K := by positivity
  change |(⌊(K : ℝ) * u⌋ : ℝ) / K - u| ≤ _
  have hd : ∀ a : ℝ, a / K - u = (a - K * u) / K := by
    intro a
    field_simp
  rw [hd, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((K : ℝ) * u), Int.lt_floor_add_one ((K : ℝ) * u)]

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Table (U : Type*) [Fintype U] (q K : ℕ) :=
  Fin (2 * Fintype.card U / q) → Option (U × E396Alphabet K)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_table_card (U : Type*) [Fintype U] (q K : ℕ) :
    Fintype.card (E396Table U q K) =
      (Fintype.card U * (2 * K + 1) + 1) ^ (2 * Fintype.card U / q) := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    e396_alphabet_card, Fintype.card_fin]

variable {U : Type*} [Fintype U] {q K : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Unpack (c : E396Table U q K) (u : U) : ℝ := by
  classical
  exact if h : ∃ a : E396Alphabet K, ∃ i, c i = some (u,a)
    then (q : ℝ) * e396Read (Classical.choose h) else 0

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_encode [DecidableEq U] (v : U → E396Alphabet K) (R : Finset U)
    (hq : 0 < q) (hR : q * R.card ≤ 2 * Fintype.card U) :
    ∃ c : E396Table U q K, ∀ u, e396Unpack c u =
      if u ∈ R then (q : ℝ) * e396Read (v u) else 0 := by
  classical
  let B := 2 * Fintype.card U / q
  have hs : Fintype.card R ≤ B := by
    rw [Fintype.card_coe, Nat.le_div_iff_mul_le hq, Nat.mul_comm]
    exact hR
  let e := Fintype.equivFin R
  let c : E396Table U q K := fun i =>
    if h : i.val < Fintype.card R then
      let x : R := e.symm ⟨i.val,h⟩
      some (x.val, v x.val) else none
  have hc : ∀ u a, (∃ i, c i = some (u,a)) → u ∈ R ∧ a = v u := by
    intro u a he
    obtain ⟨i,hi⟩ := he
    dsimp only [c] at hi
    split at hi
    · obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Option.some.inj hi)
      subst u
      exact ⟨(e.symm _).property, h₂.symm⟩
    · contradiction
  refine ⟨c, fun u => ?_⟩
  by_cases hu : u ∈ R
  · let r : R := ⟨u,hu⟩
    let i : Fin B := ⟨(e r).val, (e r).isLt.trans_le hs⟩
    have hh : ∃ a : E396Alphabet K, ∃ i, c i = some (u,a) := by
      refine ⟨v u, i, ?_⟩
      simp [c, i, r]
      simpa only [Fintype.card_coe, r] using (e r).isLt
    unfold e396Unpack
    rw [dite_eq_left hh, (hc u _ (Classical.choose_spec hh)).2, ite_eq_left hu]
  · have hh : ¬∃ a : E396Alphabet K, ∃ i, c i = some (u,a) := by
      rintro ⟨a,ha⟩
      exact hu (hc u a ha).1
    unfold e396Unpack
    rw [dite_eq_right hh, ite_eq_right hu]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι} {h : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_word_bound (hh : 0 < h) (v : E396Inputs s h → ℝ)
    (hv : ∀ t, |v t| ≤ 1) (x : E396Seg h) : |e396Word v x| ≤ 1 := by
  have := e396_seg_nonempty hh
  unfold e396Word
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
  intro y _
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hv _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_word_quant_error (hh : 0 < h) (hK : 0 < K)
    (v : E396Inputs s h → ℝ) (hv : ∀ t, |v t| ≤ 1) (x : E396Seg h) :
    |e396Word (s := s) (h := h) (fun t => e396Read (e396Letter K (v t) (hv t))) x -
        e396Word v x| ≤ Fintype.card (E396Slots s) * (1 / (K : ℝ)) := by
  have := e396_seg_nonempty hh
  unfold e396Word
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
  intro y _
  refine (e396_prod_diff univ _ _ (fun _ => e396_read_bound hK _) (fun _ => hv _)).trans ?_
  simpa only [sum_const, nsmul_eq_mul, card_univ] using
    Finset.sum_le_sum (s := (univ : Finset (E396Slots s)))
      (fun T _ => e396_letter_error hK (v (T,e396InputPos x y T)) (hv _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396CubeTable (s : Finset ι) (h q K : ℕ) := E396Table (E396Inputs s h) q K

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Reconstruct (c : E396CubeTable s h q K) (x : E396Seg h) : ℝ :=
  e396Word (s := s) (h := h) (e396Unpack c) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_approx_table (hh : 0 < h) (hq : 0 < q) (hK : 0 < K)
    (v : E396Inputs s h → ℝ) (hv : ∀ t, |v t| ≤ 1) :
    ∃ c : E396CubeTable s h q K,
      (𝔼 x : E396Seg h, (e396Reconstruct c x - e396Word v x)^2) ≤
        4 * (q : ℝ)^Fintype.card (E396Slots s) *
            (Fintype.card (E396Slots s) * (1 / (h : ℝ))) +
        2 * (Fintype.card (E396Slots s) * (1 / (K : ℝ)))^2 := by
  have := e396_seg_nonempty hh
  have : NeZero q := ⟨hq.ne'⟩
  let u := fun t => e396Letter K (v t) (hv t)
  let w := fun t => e396Read (u t)
  obtain ⟨R, hR, he⟩ := e396_compress_word hh w (fun t => e396_read_bound hK _) q
  obtain ⟨c,hc⟩ := e396_encode u R hq hR
  have eq : e396Unpack c = (fun t => if t ∈ R then q * w t else 0) := funext hc
  refine ⟨c, ?_⟩
  unfold e396Reconstruct
  rw [eq]
  let a := fun x => e396Word (s := s) (h := h) (fun t => if t ∈ R then q * w t else 0) x
  let δ : ℝ := Fintype.card (E396Slots s) * (1 / (K : ℝ))
  have hpoint : ∀ x, (a x - e396Word v x)^2 ≤
      2 * (a x - e396Word w x)^2 + 2 * δ^2 := by
    intro x
    have h₁ : |e396Word w x - e396Word v x| ≤ δ :=
      e396_word_quant_error hh hK v hv x
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    nlinarith only [h₂, sq_nonneg (a x - 2*e396Word w x + e396Word v x)]
  refine (Finset.expect_le_expect (s := univ) (fun x _ => hpoint x)).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  unfold δ a
  linarith only [he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396UnitClip (u : ℝ) : ℝ := min 1 (max (-1) u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clip_bound (u : ℝ) : |e396UnitClip u| ≤ 1 := by
  unfold e396UnitClip
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clip_dist (u v : ℝ) (hv : |v| ≤ 1) :
    |e396UnitClip u - v| ≤ |u-v| := by
  unfold e396UnitClip
  obtain ⟨hl,hr⟩ := abs_le.mp hv
  rw [abs_le]
  constructor
  · apply le_sub_iff_add_le.mpr
    apply le_min
    · linarith [abs_nonneg (u-v)]
    · exact le_trans (by linarith [neg_abs_le (u-v)]) (le_max_right (-1) u)
  · apply sub_le_iff_le_add.mpr
    refine le_trans (min_le_right _ _) (max_le ?_ ?_)
    · linarith [abs_nonneg (u-v)]
    · linarith [le_abs_self (u-v)]

                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396CubeDecoder (c : E396CubeTable s h q K) (x : E396Seg h) : E396Alphabet K :=
  e396Letter K (e396UnitClip (e396Reconstruct c x)) (e396_clip_bound _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_table_card (s : Finset ι) (h q K : ℕ) :
    Fintype.card (E396CubeTable s h q K) =
      let m := Fintype.card (E396Slots s) * ((Fintype.card ι + 1) * h)
      (m * (2 * K + 1) + 1) ^ (2 * m / q) := by
  rw [e396_table_card]
  simp only [E396Inputs, Fintype.card_prod, e396_seg_card]

                                                                                         
                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_compress_dual (s : Finset ι) (h q K : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hK : 0 < K) (g : Finset ι → ℤ → ℝ)
    (hg : ∀ T ∈ s.powerset.erase ∅, ∀ z, |g T z| ≤ 1) (u : ℤ) :
    ∃ c : E396CubeTable s h q K,
      (𝔼 x : E396Seg h, (e396Read (e396CubeDecoder c x) -
          e396_interval_dual s h g (u+x.val))^2) ≤
        8 * (q : ℝ)^Fintype.card (E396Slots s) *
            (Fintype.card (E396Slots s) * (1 / (h : ℝ))) +
        4 * (Fintype.card (E396Slots s) * (1 / (K : ℝ)))^2 +
        2 * (1 / (K : ℝ))^2 := by
  have := e396_seg_nonempty hh
  let v : E396Inputs s h → ℝ := fun t => g t.1.val (u + t.2.val)
  have hv : ∀ t, |v t| ≤ 1 := fun t => hg t.1.val t.1.property _
  obtain ⟨c,hc⟩ := e396_approx_table hh hq hK v hv
  refine ⟨c, ?_⟩
  let δ : ℝ := 1 / K
  have hpoint : ∀ x : E396Seg h,
      (e396Read (e396CubeDecoder c x) - e396_interval_dual s h g (u+x.val))^2 ≤
        2 * (e396Reconstruct c x - e396Word v x)^2 + 2 * δ^2 := by
    intro x
    rw [← e396_word_dual s h g u x]
    change (e396Read (e396CubeDecoder c x) - e396Word v x)^2 ≤ _
    have h₁ : |e396Read (e396CubeDecoder c x) - e396UnitClip (e396Reconstruct c x)| ≤ δ :=
      e396_letter_error hK _ _
    have h₂ := e396_clip_dist (e396Reconstruct c x) _ (e396_word_bound hh v hv x)
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₃
    rw [sq_abs, sq_abs] at h₄
    nlinarith only [h₃, h₄, sq_nonneg (e396Read (e396CubeDecoder c x) -
      2 * e396UnitClip (e396Reconstruct c x) + e396Word v x)]
  refine (Finset.expect_le_expect (s := univ) (fun x _ => hpoint x)).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  unfold δ
  linarith only [hc]

end
end

                  
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MaskRate (h : ℕ) := ⌊(Real.log h)^2⌋₊ + 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_rate_pos (h : ℕ) : 0 < e396MaskRate h := Nat.succ_pos _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_rate_lower (h : ℕ) : (Real.log h)^2 ≤ (e396MaskRate h : ℝ) := by
  unfold e396MaskRate
  push_cast
  exact (Nat.lt_floor_add_one _).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mask_rate_pow (m : ℕ) :
    Tendsto (fun h : ℕ => (e396MaskRate h : ℝ)^m / h) atTop (𝓝 0) := by
  have hc : Tendsto (fun h : ℕ => Real.log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun h : ℕ => (2 : ℝ)^m * ((Real.log h)^(2*m) / h))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero, mul_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 (2*m) one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((2 : ℝ)^m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hc.eventually (eventually_ge_atTop 1)] with h hh
  have hr : (e396MaskRate h : ℝ) ≤ 2 * (Real.log h)^2 := by
    unfold e396MaskRate
    push_cast
    nlinarith only [Nat.floor_le (sq_nonneg (Real.log h)), hh]
  rw [← mul_div_assoc, pow_mul, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_table_rate (a b : ℕ) :
    Tendsto (fun h : ℕ =>
      Real.log ((((a*h*b+1) ^ (2 * (a*h) / e396MaskRate h) : ℕ) : ℝ)) / h)
      atTop (𝓝 0) := by
  have hc : Tendsto (fun h : ℕ => Real.log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun h : ℕ => 4 * (a : ℝ) * (Real.log h)⁻¹) atTop (𝓝 0) := by
    simpa using hc.inv_tendsto_atTop.const_mul (4 * (a : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · apply Eventually.of_forall
    intro h
    apply div_nonneg _ (by positivity)
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ (a*h*b+1) ^ (2 * (a*h) / e396MaskRate h) from
      Nat.one_le_iff_ne_zero.mpr (by positivity))
  filter_upwards [hc.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (a*b+1)] with h hl hh
  have hpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have he : (((2 * (a*h) / e396MaskRate h) : ℕ) : ℝ) ≤
      (2 * ((a : ℝ)*h)) / (Real.log h)^2 := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (e396_mask_rate_lower h)
  have hlog : Real.log (((a*h*b+1 : ℕ) : ℝ)) ≤ 2 * Real.log (h : ℝ) := by
    rw [← show Real.log ((h : ℝ)^2) = 2 * Real.log (h : ℝ) by
      rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show a*h*b+1 ≤ h^2 by
      have hh' := Nat.mul_le_mul_right h hh
      nlinarith only [hh', hh, Nat.zero_le (a*b)])
  rw [Nat.cast_pow, Real.log_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul he hlog (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (a*h*b)))
      (by positivity)) hpos.le).trans_eq ?_
  field_simp
  <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_code_rate (s : Finset ι) (K : ℕ) :
    Tendsto (fun h : ℕ =>
      Real.log (Fintype.card (E396CubeTable s h (e396MaskRate h) K)) / h)
      atTop (𝓝 0) := by
  simp only [e396_cube_table_card, ← Nat.mul_assoc]
  simpa only [← Nat.mul_assoc] using e396_table_rate
    (Fintype.card (E396Slots s) * (Fintype.card ι + 1)) (2*K+1)

                                                                                
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dual_compression (s : Finset ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧
      Tendsto (fun h : ℕ =>
        Real.log (Fintype.card (E396CubeTable s h (e396MaskRate h) K)) / h)
        atTop (𝓝 0) ∧
      ∀ᶠ h : ℕ in atTop, ∀ g : Finset ι → ℤ → ℝ,
        (∀ T ∈ s.powerset.erase ∅, ∀ z, |g T z| ≤ 1) → ∀ u : ℤ,
        ∃ c : E396CubeTable s h (e396MaskRate h) K,
          (𝔼 x : E396Seg h, (e396Read (e396CubeDecoder c x) -
            e396_interval_dual s h g (u+x.val))^2) ≤ ε := by
  let m := Fintype.card (E396Slots s)
  have ht := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht' : Tendsto (fun K : ℕ =>
      4 * ((m : ℝ) * (1 / (K : ℝ)))^2 + 2 * (1 / (K : ℝ))^2) atTop (𝓝 0) := by
    simpa using ((((ht.const_mul (m : ℝ)).pow 2).const_mul 4).add ((ht.pow 2).const_mul 2))
  have hs : Tendsto (fun h : ℕ =>
      8 * (e396MaskRate h : ℝ)^m * ((m : ℝ) * (1 / (h : ℝ)))) atTop (𝓝 0) := by
    convert (e396_mask_rate_pow m).const_mul (8 * (m : ℝ)) using 1
    · ext h
      ring
    · simp
  obtain ⟨K,hK,hB⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht'.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨K,hK,e396_dual_code_rate s K,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hs.eventually (gt_mem_nhds (half_pos hε))] with h hh hA
  intro g hg u
  obtain ⟨c,hc⟩ := e396_compress_dual s h (e396MaskRate h) K hh
    (e396_mask_rate_pos h) hK g hg u
  refine ⟨c,hc.trans ?_⟩
  unfold m at hA hB
  linarith only [hA, hB]

end
end
