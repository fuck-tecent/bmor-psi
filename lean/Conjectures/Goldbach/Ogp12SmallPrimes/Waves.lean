import Conjectures.Goldbach.Ogp12SmallPrimes.Spacing

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.Gallagher (phase poly)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (rootSample tau harmonicIndex harmonicIndex_inj localWave localWave_energy gcd_charge center center_phase split_signed)
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
open scoped ComplexConjugate
noncomputable section

variable {β color : ℕ}

lemma index_large_sieve {T q K Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hk : 0 < K) (hy : 0 < Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y) (b : ℕ × ℕ → ℂ) :
    (∑ p ∈ S, ‖∑ i ∈ Icc 1 K ×ˢ P, b i * phase (harmonicIndex i) (rootSample p)‖ ^ 2) ≤
      (4 * (q : ℝ) * T + 4 * Real.pi * (K * (Y : ℝ))) * ∑ i ∈ Icc 1 K ×ˢ P, ‖b i‖ ^ 2 := by
  classical
  let F := Icc 1 K ×ˢ P
  let G := F.image harmonicIndex
  let a := fun n => b (Function.invFunOn harmonicIndex F n)
  have hhinj := harmonicIndex_inj (K := K) (P := P) (fun n hn => ⟨(hp n hn).1, (hp n hn).2.1⟩)
  have ha (i : ℕ × ℕ) (hi : i ∈ F) : a (harmonicIndex i) = b i :=
    congrArg b (hhinj.leftInvOn_invFunOn hi)
  have hM (i : ℕ × ℕ) (hi : i ∈ F) : harmonicIndex i ∈ Icc 1 (K * Y) := by
    obtain ⟨hk', hn⟩ := mem_product.mp hi
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hk').1 (hp _ hn).1.pos,
      Nat.mul_le_mul (mem_Icc.mp hk').2 (hp _ hn).2.2⟩
  let c := fun n => if n ∈ G then a n else 0
  have hf (i : ℕ × ℕ) (hi : i ∈ F) : c (harmonicIndex i) = b i :=
    (ite_eq_left (show harmonicIndex i ∈ G from mem_image_of_mem _ hi)).trans (ha i hi)
  have hc (x : ℝ) : poly (Icc 1 (K * Y)) c x =
      ∑ i ∈ F, b i * phase (harmonicIndex i) x := by
    rw [poly, ← sum_subset (show G ⊆ Icc 1 (K * Y) by
      intro n hn; obtain ⟨i, hi, rfl⟩ := mem_image.mp hn; exact hM i hi)
      (fun n _ hn => by simp [c, hn]), show G = F.image harmonicIndex from rfl, sum_image hhinj]
    exact sum_congr rfl fun i hi => by rw [hf i hi]
  have he : (∑ n ∈ Icc 1 (K * Y), ‖c n‖ ^ 2) = ∑ i ∈ F, ‖b i‖ ^ 2 := by
    rw [← sum_subset (show G ⊆ Icc 1 (K * Y) by
      intro n hn; obtain ⟨i, hi, rfl⟩ := mem_image.mp hn; exact hM i hi)
      (fun n _ hn => by simp [c, hn]), show G = F.image harmonicIndex from rfl, sum_image hhinj]
    exact sum_congr rfl fun i hi => by rw [hf i hi]
  have h := root_large_sieve hq ht hs (Nat.mul_pos hk hy) c
  simp only [hc, he, Nat.cast_mul] at h
  exact h

theorem grouped_large_sieve {R : Type*} [DecidableEq R] {T q K Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hk : 0 < K) (hy : 0 < Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    (a : ℕ × ℕ → R) (r : Finset R) (ha : ∀ p ∈ S, a p ∈ r) (b : R → ℕ × ℕ → ℂ) :
    (∑ p ∈ S, ‖∑ i ∈ Icc 1 K ×ˢ P, b (a p) i * phase (harmonicIndex i) (rootSample p)‖) ^ 2 ≤
      20 * T * ((4 * (q : ℝ) * T + 4 * Real.pi * (K * (Y : ℝ))) *
        ∑ v ∈ r, ∑ i ∈ Icc 1 K ×ˢ P, ‖b v i‖ ^ 2) := by
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (hs.card ht) ?_ (by positivity) (by positivity))
  rw [← sum_fiberwise_of_maps_to ha, mul_sum]
  refine sum_le_sum fun v _ => ?_
  let U := S.filter fun p => a p = v
  have hu : RootBlock β color T q U := fun p h => hs p (mem_filter.mp h).1
  refine le_trans (le_of_eq ?_) (index_large_sieve hq ht hu hk hy hp (b v))
  exact sum_congr rfl fun p h => by rw [(mem_filter.mp h).2]

def conicSection (β q c n : ℕ) := (range q).filter fun v => q ≤ n ∧ (n % q, v) ∈ conic β q c

theorem conicSection_sum {q Y c : ℕ} (hq : 0 < q) (_hy : q ≤ Y) (_hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n ≤ Y) :
    (∑ n ∈ P, ((conicSection β q c n).card : ℝ)) ≤ 2 * Y * tau q := by
  let U := P ×ˢ range q
  let S := U.filter fun p => q ≤ p.1 ∧ (p.1 % q, p.2) ∈ conic β q c
  let V := Icc 1 (Y / q) ×ˢ conic β q c
  have hcard : S.card ≤ V.card := by
    refine card_le_card_of_injOn (fun p => (p.1 / q, p.1 % q, p.2)) ?_ ?_
    · intro p h
      obtain ⟨h, hq', hs⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hq' hq,
        Nat.div_le_div_right (hp p.1 (mem_product.mp h).1)⟩, hs⟩
    · intro p _ r _ he
      simp only [Prod.mk.injEq] at he
      refine Prod.ext ?_ he.2.2
      have h := Nat.div_add_mod p.1 q
      rw [he.1, he.2.1, Nat.div_add_mod] at h
      exact h.symm
  have he : ∑ n ∈ P, (conicSection β q c n).card = S.card := by
    simp only [S, U, conicSection, card_eq_sum_ones, sum_filter, sum_product]
  have hb : S.card ≤ 2 * Y * q.divisors.card := by
    refine hcard.trans ?_
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    refine (Nat.mul_le_mul_left _ (conic_bound β c hq)).trans ?_
    rw [← mul_assoc, mul_comm 2 Y, mul_assoc Y]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self Y q)
  unfold tau
  rw [← Nat.cast_sum, he]
  exact_mod_cast hb

def blockWave (β : ℕ) {q : ℕ} [NeZero q] (c : ℕ) (b : ℕ × ℕ → ℂ) (a : ZMod q) (i : ℕ × ℕ) :=
  b i * localWave (conicSection β q c i.2) i.1 a

lemma blockWave_energy {q : ℕ} [NeZero q] {c K Y : ℕ} (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n ≤ Y) {B : ℝ} {b : ℕ × ℕ → ℂ}
    (hb : ∀ i ∈ Icc 1 K ×ˢ P, ‖b i‖ ≤ B) :
    (∑ a : ZMod q, ∑ i ∈ Icc 1 K ×ˢ P, ‖blockWave β c b a i‖ ^ 2) ≤
      2 * q * K * Y * tau q ^ 2 * B ^ 2 := by
  have hq := NeZero.pos q
  have ht : 0 ≤ tau q := by unfold tau; positivity
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ Icc 1 K ×ˢ P, B ^ 2 * (((conicSection β q c i.2).card : ℝ) * (q.gcd i.1 * (q : ℝ))) := by
      refine sum_le_sum fun i hi => ?_
      simp only [blockWave, norm_mul, mul_pow, ← mul_sum]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2)
        (localWave_energy (filter_subset _ _) _) (by positivity) (sq_nonneg _)
    _ = B ^ 2 * ((∑ n ∈ P, ((conicSection β q c n).card : ℝ)) *
        ((∑ k ∈ Icc 1 K, (q.gcd k : ℝ)) * q)) := by
      rw [sum_product]
      simp only [← sum_mul, ← mul_sum]
    _ ≤ B ^ 2 * (2 * Y * tau q * (tau q * K * q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (conicSection_sum (β := β) hq hy hc hp)
        (mul_le_mul_of_nonneg_right (gcd_charge hq K) (by positivity)) (by positivity)
        (by positivity)) (sq_nonneg _)
    _ = _ := by ring

theorem conic_large_sieve {q : ℕ} [NeZero q] {c T K Y : ℕ}
    (ht : 0 < T) [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hk : 0 < K)
    (hy : q ≤ Y) (hc : c.Coprime q) {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    (a : ℕ × ℕ → ZMod q) {B : ℝ} {b : ℕ × ℕ → ℂ} (hb : ∀ i ∈ Icc 1 K ×ˢ P, ‖b i‖ ≤ B) :
    (∑ p ∈ S, ‖∑ i ∈ Icc 1 K ×ˢ P,
      blockWave β c b (a p) i * phase (harmonicIndex i) (rootSample p)‖) ^ 2 ≤
      20 * T * ((4 * (q : ℝ) * T + 4 * Real.pi * (K * (Y : ℝ))) *
        (2 * q * K * Y * tau q ^ 2 * B ^ 2)) := by
  have hq := NeZero.pos q
  refine (grouped_large_sieve hq ht hs hk (hq.trans_le hy) hp a univ
    (fun _ _ => mem_univ _) (blockWave β c b)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (blockWave_energy hy hc (fun n hn => (hp n hn).2.2) hb) (by positivity)) (by positivity)

def rootPacket (β q c K : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (b : ℕ × ℕ → ℂ) :=
  ∑ i ∈ Icc 1 K ×ˢ P, ∑ v ∈ conicSection β q c i.2, b i * ePhase (i.1 * center q p i.2 v)

def packetCost (q T K Y : ℕ) : ℝ := Real.sqrt (20 * T *
  ((4 * (q : ℝ) * T + 4 * Real.pi * (K * (Y : ℝ))) * (2 * q * K * Y * tau q ^ 2)))

theorem packet_bound {q c T K Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hk : 0 < K)
    (hy : q ≤ Y) (hc : c.Coprime q) {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    {B : ℝ} (hB : 0 ≤ B) {b : ℕ × ℕ → ℂ} (hb : ∀ i ∈ Icc 1 K ×ˢ P, ‖b i‖ ≤ B) :
    (∑ p ∈ S, ‖rootPacket β q c K P p b‖) ≤ packetCost q T K Y * B := by
  let : NeZero q := ⟨hq.ne'⟩
  let a := fun p : ℕ × ℕ => -((p.1 : ZMod q)⁻¹)
  have he (p : ℕ × ℕ) : rootPacket β q c K P p b = ∑ i ∈ Icc 1 K ×ˢ P,
      blockWave β c b (a p) i * phase (harmonicIndex i) (rootSample p) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [center_phase, blockWave, localWave, mul_sum, sum_mul, mul_assoc, a]
  simp_rw [he]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by unfold packetCost; positivity) hB)
  rw [packetCost, mul_pow, Real.sq_sqrt (by positivity)]
  exact (conic_large_sieve ht hs hk hy hc hp a hb).trans_eq (by ring)

theorem packet_variation {q c T K Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hk : 0 < K)
    (hy : q ≤ Y) (hc : c.Coprime q) {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    {B : ℝ} (hB : 0 ≤ B) {b : ℕ → ℕ × ℕ → ℂ} (hb : ∀ i ∈ Icc 1 K ×ˢ P, ‖b T i‖ ≤ B)
    (hd : ∀ d ∈ Ico T (2 * T), ∀ i ∈ Icc 1 K ×ˢ P, ‖b (d + 1) i - b d i‖ ≤ B / T) :
    (∑ p ∈ S, ‖rootPacket β q c K P p (b p.1)‖) ≤ 2 * packetCost q T K Y * B := by
  let R := rootPacket β q c K P
  let D := fun d i => b (d + 1) i - b d i
  have he (p : ℕ × ℕ) (h : p ∈ S) :
      R p (b p.1) = R p (b T) + ∑ d ∈ Ico T p.1, R p (D d) := by
    have hi (d : ℕ) : R p (D d) = R p (b (d + 1)) - R p (b d) := by
      simp only [R, D, rootPacket, sub_mul, sum_sub_distrib]
    simp_rw [hi]
    rw [sum_Ico_sub (fun d => R p (b d)) (mem_Icc.mp (hs p h).1).1]
    abel
  calc
    _ ≤ ∑ p ∈ S, (‖R p (b T)‖ + ∑ d ∈ Ico T (2 * T), ‖R p (D d)‖) := by
      refine sum_le_sum fun p h => ?_
      change ‖R p (b p.1)‖ ≤ _
      rw [he p h]
      exact (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
        (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (mem_Icc.mp (hs p h).1).2)
          (fun _ _ _ => norm_nonneg _))) _)
    _ ≤ packetCost q T K Y * B + ∑ _d ∈ Ico T (2 * T), packetCost q T K Y * (B / T) := by
      rw [sum_add_distrib, sum_comm (s := S) (t := Ico _ _)]
      exact add_le_add (packet_bound hq ht hs hk hy hc hp hB hb) (sum_le_sum fun d h =>
        packet_bound hq ht hs hk hy hc hp (by positivity) (hd d h))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * T - T = T by omega]
      field_simp; ring

def signedPacket (β q c : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (A : Finset ℤ) (b : ℕ → ℤ → ℕ → ℂ) :=
  ∑ h ∈ A, ∑ n ∈ P, ∑ v ∈ conicSection β q c n, b p.1 h n * ePhase (h * center q p n v)

theorem signed_variation {q c T K Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hk : 0 < K)
    (hy : q ≤ Y) (hc : c.Coprime q) {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    {A : Finset ℤ} (ha : ∀ h ∈ A, h ≠ 0 ∧ h.natAbs ≤ K) {B : ℝ} (hB : 0 ≤ B)
    {b : ℕ → ℤ → ℕ → ℂ} (hb : ∀ h ∈ A, ∀ n ∈ P, ‖b T h n‖ ≤ B)
    (hd : ∀ d ∈ Ico T (2 * T), ∀ h ∈ A, ∀ n ∈ P, ‖b (d + 1) h n - b d h n‖ ≤ B / T) :
    (∑ p ∈ S, ‖signedPacket β q c P p A b‖) ≤ 4 * packetCost q T K Y * B := by
  let bp := fun (d : ℕ) (i : ℕ × ℕ) => if (i.1 : ℤ) ∈ A then b d i.1 i.2 else 0
  let bm := fun (d : ℕ) (i : ℕ × ℕ) => if -(i.1 : ℤ) ∈ A then conj (b d (-i.1 : ℤ) i.2) else 0
  let R := rootPacket β q c K P
  have he (p : ℕ × ℕ) : signedPacket β q c P p A b = R p (bp p.1) + conj (R p (bm p.1)) := by
    unfold R
    rw [signedPacket, split_signed K A ha, rootPacket, rootPacket, sum_product, sum_product, map_sum]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      by_cases h : (k : ℤ) ∈ A <;> simp [bp, h]
    · refine sum_congr rfl fun k _ => ?_
      by_cases h : -(k : ℤ) ∈ A <;> simp [bm, h, map_sum, star_ePhase, neg_mul]
  simp_rw [he]
  refine (sum_le_sum fun p _ => norm_add_le _ _).trans ?_
  rw [sum_add_distrib, show (4 : ℝ) = 2 + 2 by norm_num, add_mul, add_mul]
  simp only [R, Complex.norm_conj]
  apply add_le_add
  · refine packet_variation hq ht hs hk hy hc hp hB ?_ ?_
    · intro i hi; unfold bp; split
      next h => exact hb _ h _ (mem_product.mp hi).2
      next => simpa using hB
    · intro d hd' i hi; unfold bp; split
      next h => exact hd _ hd' _ h _ (mem_product.mp hi).2
      next => simp; positivity
  · refine packet_variation hq ht hs hk hy hc hp hB ?_ ?_
    · intro i hi; unfold bm; split
      next h => rw [Complex.norm_conj]; exact hb _ h _ (mem_product.mp hi).2
      next => simpa using hB
    · intro d hd' i hi; unfold bm; split
      next h => rw [← map_sub, Complex.norm_conj]; exact hd _ hd' _ h _ (mem_product.mp hi).2
      next => simp; positivity

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
