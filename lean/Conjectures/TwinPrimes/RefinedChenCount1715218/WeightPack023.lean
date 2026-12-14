import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveColumn
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSievePlan
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack001

section PartWeightExpansion

open Finset Filter Real Dyadic2k.RI
open scoped Classical

namespace Chen1715.Weight

 
structure Shape (t q r s : ℝ) : Prop where
  qNonneg : 0 ≤ q
  rNonneg : 0 ≤ r
  sNonneg : 0 ≤ s
  short : q + 1/10^7 ≤ t
  shortProduct : t + q ≤ 1 - 1/10^7
  total : q + r + s ≤ 5814/10000
  linked : r + s ≤ 1/4
  branch :
    (t ≤ 44/100 ∧ s = 0 ∧ ChenTriangle.TripleShape (1/10^8) t q s r) ∨
    (s ≤ 1-2*t ∧
      t/2 + q/2 + 4*(r+s) - s/2 + 1/10^8 ≤ 1 ∧
      t + q/2 + (5/2)*(r+s) - s/4 + 1/10^8 ≤ 1)

noncomputable def cutoff (X : ℕ) (q : ℝ) : ℕ := ⌊(X:ℝ)^q⌋₊

noncomputable def oddRestriction (Q : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n ∈ Q then (c n : ℂ) else 0

 
def Expansion (X : ℕ) (t u : ℝ) (B : ℕ) (cost : ℝ) (c : ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (q r s : Fin m → ℝ) (W : Fin m → ℂ)
      (a b d : Fin m → ArithmeticFunction ℂ),
    (∀ j, Shape t (q j) (r j) (s j)) ∧
    (∑ j, ‖W j‖) ≤ cost ∧
    (∀ j n, ‖a j n‖ ≤ (n.divisors.card:ℝ)^B ∧
      ‖b j n‖ ≤ (n.divisors.card:ℝ)^B ∧ ‖d j n‖ ≤ (n.divisors.card:ℝ)^B) ∧
    (∀ j n, (cutoff X (q j) < n → a j n = 0) ∧
      (cutoff X (r j) < n → b j n = 0) ∧ (cutoff X (s j) < n → d j n = 0)) ∧
    (∀ j n p, p.Prime → p ∣ n → (b j n ≠ 0 ∨ d j n ≠ 0) → (X:ℝ)^u ≤ p) ∧
    ∀ n, Odd n → c n = ∑ j, W j*(a j*b j*d j) n

 
def Eligible (u : ℝ) (B K : ℕ) (C : ℝ) (k : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 333/1000 ≤ t → t ≤ 1/2 →
    Expansion (2^k) t u B (C*(log ((2^k:ℕ):ℝ))^K) (oddRestriction Q c)

namespace Expansion

variable {X B : ℕ} {t u cost : ℝ} {c : ℕ → ℂ}

theorem congr {d : ℕ → ℂ} (h : Expansion X t u B cost c)
    (he : ∀ n, Odd n → d n = c n) : Expansion X t u B cost d := by
  obtain ⟨m,q,r,s,W,a,b,f,hs,hw,hb,hc,hr,hid⟩ := h
  exact ⟨m,q,r,s,W,a,b,f,hs,hw,hb,hc,hr,fun n ho => (he n ho).trans (hid n ho)⟩

theorem cost_mono {cost' : ℝ} (h : Expansion X t u B cost c) (he : cost ≤ cost') :
    Expansion X t u B cost' c := by
  obtain ⟨m,q,r,s,W,a,b,f,hs,hw,hb,hc,hr,hid⟩ := h
  exact ⟨m,q,r,s,W,a,b,f,hs,hw.trans he,hb,hc,hr,hid⟩

theorem exponent_mono {B' : ℕ} (h : Expansion X t u B cost c) (hB : B ≤ B') :
    Expansion X t u B' cost c := by
  obtain ⟨m,q,r,s,W,a,b,f,hs,hw,hb,hc,hr,hid⟩ := h
  refine ⟨m,q,r,s,W,a,b,f,hs,hw,?_,hc,hr,hid⟩
  intro j n
  by_cases hn : n = 0
  · subst n
    simp
  have hc' : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩⟩)
  have hle := pow_le_pow_right₀ hc' hB
  exact ⟨(hb j n).1.trans hle,(hb j n).2.1.trans hle,(hb j n).2.2.trans hle⟩

theorem zero (hc : 0 ≤ cost) : Expansion X t u B cost (fun _ => 0) := by
  refine ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,
    (fun j => j.elim0),?_,(fun j => j.elim0),(fun j => j.elim0),(fun j => j.elim0),?_⟩
  · simpa using hc
  · simp

theorem scale (h : Expansion X t u B cost c) (a₀ : ℂ) :
    Expansion X t u B (‖a₀‖*cost) (fun n => a₀*c n) := by
  obtain ⟨m,q,r,s,W,a,b,f,hs,hw,hb,hc,hr,hid⟩ := h
  refine ⟨m,q,r,s,(fun i => a₀*W i),a,b,f,hs,?_,hb,hc,hr,?_⟩
  · simp only [norm_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  · intro n hn
    change a₀ * c n = ∑ j, (a₀ * W j) * (a j*b j*f j) n
    rw [hid n hn, mul_sum]
    simp only [mul_assoc]

theorem of_columns {ι : Type} [Fintype ι] {q r s : ℝ}
    (hs : Shape t q r s) (W : ι → ℂ) (a b d : ι → ArithmeticFunction ℂ)
    (hw : (∑ j, ‖W j‖) ≤ cost)
    (hb : ∀ j n, ‖a j n‖ ≤ (n.divisors.card:ℝ)^B ∧
      ‖b j n‖ ≤ (n.divisors.card:ℝ)^B ∧ ‖d j n‖ ≤ (n.divisors.card:ℝ)^B)
    (hc : ∀ j n, (cutoff X q < n → a j n = 0) ∧
      (cutoff X r < n → b j n = 0) ∧ (cutoff X s < n → d j n = 0))
    (hr : ∀ j n p, p.Prime → p ∣ n → (b j n ≠ 0 ∨ d j n ≠ 0) → (X:ℝ)^u ≤ p)
    (hid : ∀ n, Odd n → c n = ∑ j, W j*(a j*b j*d j) n) :
    Expansion X t u B cost c := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, (fun _ => q), (fun _ => r), (fun _ => s),
    W ∘ e.symm, a ∘ e.symm, b ∘ e.symm, d ∘ e.symm, (fun _ => hs),
    ?_, fun i => hb (e.symm i), fun i => hc (e.symm i), fun i => hr (e.symm i), ?_⟩
  · exact (e.symm.sum_comp (fun j => ‖W j‖)).trans_le hw
  · intro n hn
    exact (hid n hn).trans (e.symm.sum_comp (fun j => W j*(a j*b j*d j) n)).symm

theorem sum_type {ι : Type} [Fintype ι] (c : ι → ℕ → ℂ) (ω : ι → ℝ)
    (h : ∀ j, Expansion X t u B (ω j) (c j)) :
    Expansion X t u B (∑ j, ω j) (fun n => ∑ j, c j n) := by
  classical
  choose m q r s W a b f hs hw hb hc hr hid using h
  let σ := Σ i, Fin (m i)
  let e := Fintype.equivFin σ
  refine ⟨Fintype.card σ, (fun j => q (e.symm j).1 (e.symm j).2),
    (fun j => r (e.symm j).1 (e.symm j).2), (fun j => s (e.symm j).1 (e.symm j).2),
    (fun j => W (e.symm j).1 (e.symm j).2), (fun j => a (e.symm j).1 (e.symm j).2),
    (fun j => b (e.symm j).1 (e.symm j).2), (fun j => f (e.symm j).1 (e.symm j).2),
    fun j => hs (e.symm j).1 (e.symm j).2,
    ?_, fun j => hb (e.symm j).1 (e.symm j).2, fun j => hc (e.symm j).1 (e.symm j).2,
    fun j => hr (e.symm j).1 (e.symm j).2, ?_⟩
  · rw [e.symm.sum_comp (fun j => ‖W j.1 j.2‖), Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hw i
  · intro n hn
    rw [e.symm.sum_comp (fun j => W j.1 j.2*(a j.1 j.2*b j.1 j.2*f j.1 j.2) n),
      Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => hid i n hn

theorem sum_finset {ι : Type} (S : Finset ι) (c : ι → ℕ → ℂ) (ω : ι → ℝ)
    (h : ∀ j ∈ S, Expansion X t u B (ω j) (c j)) :
    Expansion X t u B (∑ j ∈ S, ω j) (fun n => ∑ j ∈ S, c j n) := by
  have hh := sum_type (fun j : S => c j) (fun j : S => ω j) (fun j => h j j.2)
  simp only [Finset.univ_eq_attach, Finset.sum_attach] at hh
  exact hh.congr (fun n _ => (Finset.sum_attach S (fun j => c j n)).symm)

private theorem product_cutoff (X : ℕ) {t q r s : ℝ}
    (hX : 1 ≤ X) (h : Shape t q r s) :
    cutoff X q*cutoff X r*cutoff X s ≤ cutoff X (5815/10000) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ (X:ℝ)^q*(X:ℝ)^r*(X:ℝ)^s := by
      have cap (a : ℝ) : (cutoff X a:ℝ) ≤ (X:ℝ)^a := Nat.floor_le (by positivity)
      gcongr <;> apply cap
    _ = (X:ℝ)^(q+r+s) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith [h.total])

set_option maxHeartbeats 600000 in
theorem norm_le (h : Expansion X t u B cost c) (hX : 1 ≤ X)
    {E : ℕ → ℂ} {err : ℝ} (herr : 0 ≤ err)
    (htest : ∀ {q r s}, Shape t q r s →
      ChenTriangle.ColumnTest E (cutoff X q) (cutoff X r) (cutoff X s) B ((X:ℝ)^u) err) :
    ‖∑ n ∈ oddModuli (cutoff X (5815/10000)), c n*E n‖ ≤ cost*err := by
  obtain ⟨m,q,r,s,W,a,b,f,hs,hw,hb,hc,hr,hid⟩ := h
  let D := cutoff X (5815/10000)
  have heq : (∑ n ∈ oddModuli D, c n*E n) =
      ∑ j, W j*(∑ n ∈ oddModuli D, (a j*b j*f j) n*E n) := by
    calc
      _ = ∑ n ∈ oddModuli D, ∑ j, W j*((a j*b j*f j) n*E n) := by
        apply sum_congr rfl
        intro n hn
        rw [hid n (mem_filter.mp hn).2, sum_mul]
        simp only [mul_assoc]
      _ = _ := by rw [sum_comm]; simp only [mul_sum]
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ ∑ j, ‖W j‖*err := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (htest (hs j)).convolution (product_cutoff X hX (hs j)) _ _ _
        (fun n hn => (hc j n).1 hn) (fun n hn => (hc j n).2.1 hn)
        (fun n hn => (hc j n).2.2 hn) (hb j) (fun n p => hr j n p)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hw herr

end Expansion

theorem Eligible.abs_signed_le {u : ℝ} {B K k : ℕ} {C t err : ℝ} {Q : Finset ℕ}
    {c E : ℕ → ℝ} (h : Eligible u B K C k Q c)
    (ht : 333/1000 ≤ t) (ht' : t ≤ 1/2)
    (hQ : Q ⊆ oddModuli (cutoff (2^k) (5815/10000))) (herr : 0 ≤ err)
    (htest : ∀ {q r s}, Shape t q r s →
      ChenTriangle.ColumnTest (fun n => (E n:ℂ)) (cutoff (2^k) q) (cutoff (2^k) r)
        (cutoff (2^k) s) B (((2^k:ℕ):ℝ)^u) err) :
    |∑ n ∈ Q, c n*E n| ≤ (C*(log ((2^k:ℕ):ℝ))^K)*err := by
  have heq :
      (∑ n ∈ oddModuli (cutoff (2^k) (5815/10000)), oddRestriction Q c n * (E n:ℂ)) =
        ((∑ n ∈ Q, c n*E n : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
    refine (sum_subset hQ ?_).symm.trans (sum_congr rfl ?_)
    · intro n hn hnot
      simp [oddRestriction,hnot]
    · intro n hn
      simp [oddRestriction,hn]
  have hh := (h t ht ht').norm_le (Nat.one_le_pow _ _ (by decide)) herr htest
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

end Chen1715.Weight

end PartWeightExpansion

section PartWeightBox

open Finset Real Dyadic2k.RI TwinSwitch.Sieve
open scoped Classical

namespace Chen1715.Weight

noncomputable def rosserBoxPrice (X n : ℕ) : ℝ :=
  (3+2*Real.log (rosserGridModulus X n))^Fintype.card (RosserRow n)

private theorem box_eq_masked {n X D : ℕ} (P : Finset ℕ) (j : Fin n → ℕ)
    (parity : Bool) (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ X) (d : ℕ) :
    rosserBoxCount P j D parity d =
      maskedPrimeBox (fun i => primeBin P (j i))
        (rowCutoff X D (rosserGridScale X n))
        (rowCoordinate X (rosserGridScale X n) parity) d := by
  classical
  unfold rosserBoxCount maskedPrimeBox
  apply sum_congr rfl
  intro x hx
  have hx' (i : Fin n) := hp _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hs : (n+4)*D ≤ rosserGridScale X n := by
    unfold rosserGridScale
    exact Nat.mul_le_mul_left _ (hDX.trans (Nat.le_succ _))
  have he := rosser_rows_iff (by omega : 0 < X) hD hs parity x
    (fun i => ⟨(hx' i).1.pos,(hx' i).2⟩)
  by_cases hc : tupleRosserCut D parity x
  · rw [prod_eq_one (fun i _ => ite_eq_left (he.mp hc i)), one_mul]
    by_cases hd : d = ∏ i, x i <;> simp [hc, hd, eq_comm]
  · obtain ⟨i,hi⟩ := not_forall.mp (fun h => hc (he.mpr h))
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
    simp [hc]

 
theorem expansion_box {n X H D U B : ℕ} {t v : ℝ} {P : Finset ℕ} (j : Fin n → ℕ)
    (parity : Bool) (seed : ArithmeticFunction ℂ) (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ (H:ℝ)^v ≤ p)
    (hseed : ∀ d, U < d → seed d = 0)
    (hbound : ∀ d, ‖seed d‖ ≤ (d.divisors.card:ℝ)^B)
    (L R S : Finset (Fin n)) (q r s : ℝ)
    (hU : L ∪ (R ∪ S) = univ) (hLR : Disjoint L (R ∪ S)) (hRS : Disjoint R S)
    (hShape : Shape t q r s)
    (hL : U*(∏ i ∈ L, binEnd (j i)) ≤ cutoff H q)
    (hR : (∏ i ∈ R, binEnd (j i)) ≤ cutoff H r)
    (hS : (∏ i ∈ S, binEnd (j i)) ≤ cutoff H s) :
    Expansion H t v (B+n+1) (rosserBoxPrice X n)
      (fun d => ∑ a ∈ d.divisors, seed a*rosserBoxCount P j D parity (d/a)) := by
  let Q (i : Fin n) := primeBin P (j i)
  let U₀ := rosserGridScale X n
  have hgrid := rosser_grid_size (r := n) hX hD hDX parity
  have hPrime (i : Fin n) (p : ℕ) (hp : p ∈ Q i) : p.Prime ∧ p ≤ binEnd (j i) := by
    have h := mem_filter.mp hp
    refine ⟨(hP p h.1).1, ?_⟩
    rw [binEnd, ← h.2]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p).le
  obtain ⟨W,a,b,d,hw,hb,hc,hr,heq⟩ :=
    masked_prime_box_trilinear Q (rowCutoff X D U₀) (rowCoordinate X U₀ parity)
      (fun i => binEnd (j i)) seed L R S hU hLR hRS hPrime hseed hbound hL hR hS
      hgrid.1 (fun x hx => hgrid.2 x fun i =>
        let h := hP _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
        ⟨h.1.pos,h.2.1⟩)
  refine Expansion.of_columns hShape W a b d hw hb hc ?_ ?_
  · intro i n p hpr hpd hn
    obtain ⟨a,ha⟩ := hr i n p hpr hpd hn
    exact (hP p (mem_filter.mp ha).1).2.2
  · intro m _
    simp only [box_eq_masked P j parity hX hD hDX (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)]
    exact heq m

end Chen1715.Weight

end PartWeightBox

section PartWeightRank

open Finset Filter Real Dyadic2k.RI
open scoped Classical

namespace Chen1715.Weight

noncomputable def keptRosser (P : Finset ℕ) (D : ℕ) (b : Bool) (keep : Finset ℕ → Prop) (d : ℕ) : ℝ :=
  if keep d.primeFactors then mainRosser P D b d else 0

noncomputable def keptBoxes (P : Finset ℕ) (X n D : ℕ) (b : Bool)
    (keep : Finset ℕ → Prop) : Finset (Fin n → ℕ) :=
  (boxProfiles P X n D b).filter fun j =>
    ∃ x ∈ Fintype.piFinset (fun i => primeBin P (j i)),
      tupleRosserCut D b x ∧ keep (tuplePrimes x)

theorem keptBox_witness {P : Finset ℕ} {X n D : ℕ} {b : Bool}
    {keep : Finset ℕ → Prop} {j : Fin n → ℕ} (h : j ∈ keptBoxes P X n D b keep) :
    ∃ x ∈ Fintype.piFinset (fun i => primeBin P (j i)),
      tupleRosserCut D b x ∧ keep (tuplePrimes x) :=
  (mem_filter.mp h).2

def KeepsBoxes {n : ℕ} (keep : Finset ℕ → Prop) : Prop :=
  ∀ {x y : Fin n → ℕ}, StrictAnti x → StrictAnti y →
    (∀ i, Nat.log 2 (x i) = Nat.log 2 (y i)) → (keep (tuplePrimes x) ↔ keep (tuplePrimes y))

theorem eventually_keptBoxes_cost (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (P : Finset ℕ) (D : ℕ) (b : Bool) (keep : Finset ℕ → Prop),
      (∑ n : Fin (K+1), (keptBoxes P X n.val D b keep).card*rosserBoxPrice X n.val) ≤
        (K+1:ℕ)*(log (X:ℝ))^((K+1)^2+1) := by
  filter_upwards [ChenTriangle.eventually_rosserExpansionCost_sum K (K+1)] with X h
  intro P D b keep
  refine (sum_le_sum (g := fun n : Fin (K+1) => rosserExpansionCost X n.val) (?_)).trans ?_
  · intro n _
    have hc : (keptBoxes P X n.val D b keep).card ≤ (Nat.log 2 X + 1)^n.val := by
      unfold keptBoxes boxProfiles
      exact (Finset.card_filter_le _ _).trans
        ((Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_piFinset,prod_const]))
    have hb : 0 ≤ rosserBoxPrice X n := by
      unfold rosserBoxPrice
      have := Real.log_natCast_nonneg (rosserGridModulus X n.val)
      positivity
    unfold rosserExpansionCost
    have hh := mul_le_mul_of_nonneg_right (show ((keptBoxes P X n.val D b keep).card:ℝ)
        ≤ ((Nat.log 2 X + 1:ℕ):ℝ)^n.val by exact_mod_cast hc) hb
    refine hh.trans ?_
    unfold rosserBoxPrice
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hb
    exact le_mul_of_one_le_right (by positivity) (by norm_num)
  · exact h univ Fin.val (by simp) fun n _ => Nat.le_of_lt_succ n.isLt

set_option maxHeartbeats 800000 in
theorem kept_degree_by_boxes {n X D : ℕ} (P : Finset ℕ) (b : Bool)
    (keep : Finset ℕ → Prop) (hk : KeepsBoxes (n := n) keep)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X) (d : ℕ) :
    (if keep d.primeFactors then rosserDegreeCount P n D b d else 0) =
      ∑ j ∈ keptBoxes P X n D b keep, rosserBoxCount P j D b d := by
  classical
  have hs : keptBoxes P X n D b keep ⊆ boxProfiles P X n D b := filter_subset _ _
  have hcompat {x : Fin n → ℕ} {j : Fin n → ℕ}
      (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i)))
      (hcut : tupleRosserCut D b x) (he : (∏ i, x i) = d) :
      keep d.primeFactors ↔ keep (tuplePrimes x) := by
    have hpr (i : Fin n) := (hP _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).1
    simp only [← he, (tuple_primes_facts hcut.1 hpr).1]
  by_cases hd : keep d.primeFactors
  · rw [ite_eq_left hd, rosserDegreeCount, rosser_group_by_bins P X _ D _ b (fun _ hp => (hP _ hp).2)]
    symm
    refine sum_subset hs (fun j hj hj' => ?_)
    unfold rosserBoxCount
    apply sum_eq_zero
    intro x hx
    refine ite_eq_right (fun h => hj' (mem_filter.mpr ⟨hj,x,hx,h.1,(hcompat hx h.1 h.2).mp hd⟩))
  · rw [ite_eq_right hd]
    symm
    apply sum_eq_zero
    intro j hj
    obtain ⟨_, y, hy, hyc, hyk⟩ := mem_filter.mp hj
    unfold rosserBoxCount
    apply sum_eq_zero
    intro x hx
    refine ite_eq_right (fun h => hd ((hcompat hx h.1 h.2).mpr ?_))
    apply (hk h.1.1 hyc.1 (fun i =>
      (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2.trans
        (mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2.symm)).mpr
    exact hyk

private theorem degree_cast (P : Finset ℕ) (n D d : ℕ) (b : Bool) :
    ((rosserDegreeCount P n D b d).re:ℂ) = rosserDegreeCount P n D b d := by
  unfold rosserDegreeCount
  rw [Complex.re_sum, Complex.ofReal_sum]
  exact sum_congr rfl fun x _ => by split <;> simp

set_option maxHeartbeats 800000 in
theorem cast_keptRosser {X D K : ℕ} {u : ℝ} (P : Finset ℕ) (b : Bool)
    (keep : Finset ℕ → Prop) (hu : 0 < u) (hX : 1 < X) (hD : D ≤ X)
    (hK : ⌈1/u⌉₊ ≤ K) (hP : ∀ p ∈ P, p.Prime ∧ (X:ℝ)^u ≤ p) (d : ℕ) :
    (keptRosser P D b keep d:ℂ) =
      ∑ n : Fin (K+1), (-1:ℂ)^n.val *
        (if keep d.primeFactors then rosserDegreeCount P n.val D b d else 0) := by
  have hp (p : ℕ) (hp : p ∈ P) := (hP p hp).1
  let z := fun n : ℕ => (-1:ℂ)^n *
    (if keep d.primeFactors then rosserDegreeCount P n D b d else 0)
  change (keptRosser P D b keep d:ℂ) = ∑ n : Fin (K+1), z n.val
  rw [Fin.sum_univ_eq_sum_range z]
  have hterm (n : ℕ) :
      z n = ((if d.primeFactors.card=n then keptRosser P D b keep d else 0 : ℝ):ℂ) := by
    by_cases hd : keep d.primeFactors
    · unfold z keptRosser
      rw [ite_eq_left hd, ite_eq_left hd, rosser_degree_eq_count P D n d b hp, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, degree_cast]
    · simp [z, keptRosser,hd]
  simp_rw [hterm]
  by_cases hd : d.primeFactors.card ≤ K
  · rw [sum_eq_single_of_mem d.primeFactors.card (mem_range.mpr (by omega))]
    · simp
    · intro n hn hne
      simp [hne.symm]
  · have hz : keptRosser P D b keep d = 0 := by
      unfold keptRosser
      rw [rosser_signed_indicator]
      split
      · refine ite_eq_right ?_
        intro h
        obtain ⟨x,hx,hleg,_⟩ := permitted_tuple_exists hp h rfl
        exact hd ((rosser_tuple_rank_le hu hX hD (fun i => (hP _ (hx i)).2) hleg).trans hK)
      · rfl
    simp [hz]

set_option maxHeartbeats 900000 in
theorem seeded_rank_expansion {X H D U K B : ℕ} {t u v C : ℝ}
    (P : Finset ℕ) (b : Bool) (keep : Finset ℕ → Prop) (hk : ∀ n, KeepsBoxes (n := n) keep)
    (seed : ArithmeticFunction ℂ) (hu : 0 < u) (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X)
    (hK : ⌈1/u⌉₊ ≤ K)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ (X:ℝ)^u ≤ p ∧ (H:ℝ)^v ≤ p)
    (hseed : ∀ d, U < d → seed d = 0)
    (hbound : ∀ d, ‖seed d‖ ≤ (d.divisors.card:ℝ)^B)
    (hcost : (∑ n : Fin (K+1), (keptBoxes P X n.val D b keep).card*rosserBoxPrice X n.val) ≤ C)
    (hpack : ∀ {n} (j : Fin n → ℕ), n ≤ K → j ∈ keptBoxes P X n D b keep →
      ∃ (L R S : Finset (Fin n)) (q r s : ℝ),
        L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧ Shape t q r s ∧
        U*(∏ i ∈ L, binEnd (j i)) ≤ cutoff H q ∧
        (∏ i ∈ R, binEnd (j i)) ≤ cutoff H r ∧ (∏ i ∈ S, binEnd (j i)) ≤ cutoff H s) :
    Expansion H t v (B+K+1) C
      (fun n => ∑ d ∈ n.divisors, seed d*(keptRosser P D b keep (n/d):ℂ)) := by
  let boxes (n : Fin (K+1)) := keptBoxes P X n.val D b keep
  let boxCoef (n : Fin (K+1)) (j : Fin n.val → ℕ) (d : ℕ) :=
    ∑ a ∈ d.divisors, seed a*rosserBoxCount P j D b (d/a)
  have hpiece (n : Fin (K+1)) (j : Fin n.val → ℕ) (hj : j ∈ boxes n) :
      Expansion H t v (B+K+1) (rosserBoxPrice X n.val) (boxCoef n j) := by
    have hn : n.val ≤ K := Nat.le_of_lt_succ n.isLt
    obtain ⟨L,R,S,q,r,s,hU,hLR,hRS,hShape,hL,hR,hS⟩ := hpack j hn hj
    exact (expansion_box j b seed hX hD hDX
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.2⟩)
      hseed hbound L R S q r s hU hLR hRS hShape hL hR hS).exponent_mono (by omega)
  have hrow (n : Fin (K+1)) :
      Expansion H t v (B+K+1) ((boxes n).card*rosserBoxPrice X n.val)
        (fun d => (-1:ℂ)^n.val * ∑ j ∈ boxes n, boxCoef n j d) := by
    have hs := Expansion.sum_finset (boxes n) (boxCoef n) (fun _ => rosserBoxPrice X n.val) (hpiece n)
    simpa only [sum_const,nsmul_eq_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using
      hs.scale ((-1:ℂ)^n.val)
  have hsum := (Expansion.sum_type _ _ hrow).cost_mono hcost
  refine hsum.congr (fun n _ => ?_)
  simp only [cast_keptRosser P b keep hu hX hDX hK (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2.1⟩),
    mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have he (d : ℕ) := kept_degree_by_boxes (n:=r.val) (D:=D) P b keep (hk _)
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) d
  have he' (d : ℕ) : (if keep d.primeFactors then rosserDegreeCount P r.val D b d else 0) =
      ∑ j ∈ boxes r, rosserBoxCount P j D b d := he d
  simp_rw [he', mul_sum]
  rw [sum_comm (s:=n.divisors) (t:=boxes r)]
  refine sum_congr rfl fun j _ => ?_
  unfold boxCoef
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by ring

end Chen1715.Weight

end PartWeightRank

section PartWeightCaps

open Finset Real Dyadic2k.RI
open scoped Classical

namespace Chen1715.Weight

theorem end_eq_rpow {X : ℕ} (hX : 1 < (X:ℝ)) (j : ℕ) :
    (binEnd j : ℝ) = (X:ℝ)^(Chen1715.Base.tag X j) := by
  rw [binEnd,Nat.cast_pow,Nat.cast_ofNat,Chen1715.Base.tag,
    Real.rpow_def_of_pos (zero_lt_one.trans hX),mul_comm (log (X:ℝ)),
    div_mul_cancel₀ _ (Real.log_pos hX).ne',mul_comm,← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← Nat.cast_add_one,Real.rpow_natCast]

theorem sum_end_eq_rpow {X n : ℕ} (hX : 1 < (X:ℝ)) (j : Fin n → ℕ) (S : Finset (Fin n)) :
    ((∏ i ∈ S, binEnd (j i):ℕ):ℝ) = (X:ℝ)^(∑ i ∈ S, Chen1715.Base.tag X (j i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,Nat.cast_mul,end_eq_rpow hX,ih,
      Real.rpow_add (zero_lt_one.trans hX)]

theorem label_nonneg {X : ℕ} (hX : 1 < (X:ℝ)) (j : ℕ) : 0 ≤ Chen1715.Base.tag X j := by
  unfold Chen1715.Base.tag
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity [Real.log_pos hX]

theorem dyadic_caps {X H U n : ℕ} {μ κ : ℝ} {j x : Fin n → ℕ}
    (hX : 1 < (X:ℝ)) (hH : X ≤ H) (hU : (U:ℝ) ≤ (X:ℝ)^(μ+κ))
    (hμ : 0 ≤ μ+κ) (hj : ∀ i, Nat.log 2 (x i) = j i) (L R S : Finset (Fin n)) :
    U*(∏ i ∈ L, binEnd (j i)) ≤
        cutoff H (μ+(∑ i ∈ L, Chen1715.Base.dyad X (x i))+κ) ∧
    (∏ i ∈ R, binEnd (j i)) ≤ cutoff H (∑ i ∈ R, Chen1715.Base.dyad X (x i)) ∧
    (∏ i ∈ S, binEnd (j i)) ≤ cutoff H (∑ i ∈ S, Chen1715.Base.dyad X (x i)) := by
  have hd (T : Finset (Fin n)) :
      (∑ i ∈ T, Chen1715.Base.dyad X (x i)) = ∑ i ∈ T, Chen1715.Base.tag X (j i) := by
    exact sum_congr rfl fun i _ => by simp only [Chen1715.Base.dyad,hj]
  rw [hd L,hd R,hd S]
  have hnn (T : Finset (Fin n)) : 0 ≤ ∑ i ∈ T, Chen1715.Base.tag X (j i) :=
    sum_nonneg fun i _ => label_nonneg hX _
  have hx := zero_lt_one.trans hX
  have hH' : (X:ℝ) ≤ H := by exact_mod_cast hH
  have hcap (T : Finset (Fin n)) :
      (∏ i ∈ T, binEnd (j i)) ≤ cutoff H (∑ i ∈ T, Chen1715.Base.tag X (j i)) := by
    apply Nat.le_floor
    rw [sum_end_eq_rpow hX]
    exact Real.rpow_le_rpow hx.le hH' (hnn T)
  refine ⟨?_,hcap R,hcap S⟩
  apply Nat.le_floor
  rw [Nat.cast_mul,sum_end_eq_rpow hX]
  calc
    _ ≤ (X:ℝ)^(μ+κ)*(X:ℝ)^(∑ i ∈ L, Chen1715.Base.tag X (j i)) := by gcongr
    _ = (X:ℝ)^(μ+(∑ i ∈ L, Chen1715.Base.tag X (j i))+κ) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow hx.le hH' (by linarith [hnn L])

end Chen1715.Weight

end PartWeightCaps
