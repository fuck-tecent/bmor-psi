import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIArcSpacing
import Conjectures.Goldbach.Ogp12DiagonalWeighted.LocalDensity

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
open Gallagher (phase poly)
noncomputable section

def harmonicIndex (i : ℕ × ℕ) : ℕ := i.1 * i.2

lemma harmonicIndex_inj {K : ℕ} {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n) :
    Set.InjOn harmonicIndex (Icc 1 K ×ˢ P : Finset (ℕ × ℕ)) := by
  rintro ⟨k, n⟩ hk ⟨l, m⟩ hl h
  obtain ⟨hk, hn⟩ := mem_product.mp hk
  obtain ⟨hl, hm⟩ := mem_product.mp hl
  obtain ⟨hn, hn'⟩ := hp _ hn
  obtain ⟨hm, _⟩ := hp _ hm
  change k * n = l * m at h
  have hd : n ∣ l * m := h ▸ dvd_mul_left n k
  have hn' : l < n := (mem_Icc.mp hl).2.trans_lt hn'
  have hnm : n = m := (Nat.prime_dvd_prime_iff_eq hn hm).mp ((hn.dvd_mul.mp hd).resolve_left
    (fun hd => hn'.not_ge (Nat.le_of_dvd (mem_Icc.mp hl).1 hd)))
  subst m
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hn.pos h) rfl

lemma index_large_sieve {a b T q K Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hk : 0 < K) (hy : 0 < Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y) (c : ℕ × ℕ → ℂ) :
    (∑ p ∈ S, ‖∑ i ∈ Icc 1 K ×ˢ P, c i * phase (harmonicIndex i) (rootSample p)‖ ^ 2) ≤
      (2 * (a : ℝ)) * (4 * (b : ℝ) * (q : ℝ) * T + 4 * Real.pi * (K * (Y : ℝ))) *
        ∑ i ∈ Icc 1 K ×ˢ P, ‖c i‖ ^ 2 := by
  classical
  let F := Icc 1 K ×ˢ P
  let G := F.image harmonicIndex
  let a' := fun n => c (Function.invFunOn harmonicIndex F n)
  have hhinj := harmonicIndex_inj (K := K) (P := P) (fun n hn => ⟨(hp n hn).1, (hp n hn).2.1⟩)
  have ha' (i : ℕ × ℕ) (hi : i ∈ F) : a' (harmonicIndex i) = c i :=
    congrArg c (hhinj.leftInvOn_invFunOn hi)
  have hM (i : ℕ × ℕ) (hi : i ∈ F) : harmonicIndex i ∈ Icc 1 (K * Y) := by
    obtain ⟨hk', hn⟩ := mem_product.mp hi
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hk').1 (hp _ hn).1.pos,
      Nat.mul_le_mul (mem_Icc.mp hk').2 (hp _ hn).2.2⟩
  let g := fun n => if n ∈ G then a' n else 0
  have hf (i : ℕ × ℕ) (hi : i ∈ F) : g (harmonicIndex i) = c i :=
    (ite_eq_left (show harmonicIndex i ∈ G from mem_image_of_mem _ hi)).trans (ha' i hi)
  have hg (x : ℝ) : poly (Icc 1 (K * Y)) g x =
      ∑ i ∈ F, c i * phase (harmonicIndex i) x := by
    rw [poly, ← sum_subset (show G ⊆ Icc 1 (K * Y) by
      intro n hn; obtain ⟨i, hi, rfl⟩ := mem_image.mp hn; exact hM i hi)
      (fun n _ hn => by simp [g, hn]), show G = F.image harmonicIndex from rfl, sum_image hhinj]
    exact sum_congr rfl fun i hi => by rw [hf i hi]
  have he : (∑ n ∈ Icc 1 (K * Y), ‖g n‖ ^ 2) = ∑ i ∈ F, ‖c i‖ ^ 2 := by
    rw [← sum_subset (show G ⊆ Icc 1 (K * Y) by
      intro n hn; obtain ⟨i, hi, rfl⟩ := mem_image.mp hn; exact hM i hi)
      (fun n _ hn => by simp [g, hn]), show G = F.image harmonicIndex from rfl, sum_image hhinj]
    exact sum_congr rfl fun i hi => by rw [hf i hi]
  have h := root_large_sieve ha hb hq ht hs (Nat.mul_pos hk hy) g
  simp only [hg, he, Nat.cast_mul] at h
  exact h

theorem grouped_large_sieve {R : Type*} [DecidableEq R] {a b T q K Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hk : 0 < K) (hy : 0 < Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    (idx : ℕ × ℕ → R) (r : Finset R) (hidx : ∀ p ∈ S, idx p ∈ r) (c : R → ℕ × ℕ → ℂ) :
    (∑ p ∈ S, ‖∑ i ∈ Icc 1 K ×ˢ P, c (idx p) i * phase (harmonicIndex i) (rootSample p)‖) ^ 2 ≤
      40 * (a : ℝ) * b * T *
        ((2 * (a : ℝ)) * (4 * (b : ℝ) * (q : ℝ) * T + 4 * Real.pi * (K * (Y : ℝ))) *
          ∑ v ∈ r, ∑ i ∈ Icc 1 K ×ˢ P, ‖c v i‖ ^ 2) := by
  refine sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul (hs.card ha hb ht) ?_ (by positivity) (by positivity))
  rw [← sum_fiberwise_of_maps_to hidx, mul_sum]
  refine sum_le_sum fun v _ => ?_
  let U := S.filter fun p => idx p = v
  have hu : RootBlock a b T q U := fun p h => hs p (mem_filter.mp h).1
  refine le_trans (le_of_eq ?_) (index_large_sieve ha hb hq ht hu hk hy hp (c v))
  exact sum_congr rfl fun p h => by rw [(mem_filter.mp h).2]

def localWave {q : ℕ} [NeZero q] (V : Finset ℕ) (k : ℕ) (x : ZMod q) : ℂ :=
  ∑ v ∈ V, ZMod.stdAddChar (x * ((k : ZMod q) * (v : ZMod q)))

lemma scaledFiber {q : ℕ} [NeZero q] {V : Finset ℕ} (hv : V ⊆ range q) (k v : ℕ) :
    (V.filter (fun w : ℕ => (k : ZMod q) * v = (k : ZMod q) * w)).card ≤ q.gcd k := by
  let m := q / q.gcd k
  have hq := NeZero.pos q
  have hg : m * q.gcd k = q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hg; omega
  rw [← card_range (q.gcd k)]
  refine card_le_card_of_injOn (fun w => w / m) ?_ ?_
  · intro w hw
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hm, mul_comm, hg]
    exact mem_range.mp (hv (mem_filter.mp hw).1)
  · have hmod (w : ℕ) (hw : (k : ZMod q) * v = (k : ZMod q) * w) : Nat.ModEq m v w := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at hw
      exact hw.cancel_left_div_gcd hq
    intro w hw u hu h
    have he : w % m = u % m := (hmod w (mem_filter.mp hw).2).symm.trans (hmod u (mem_filter.mp hu).2)
    change w / m = u / m at h
    have hh := Nat.div_add_mod w m
    rw [h, he, Nat.div_add_mod] at hh
    exact hh.symm

theorem localWave_energy {q : ℕ} [NeZero q] {V : Finset ℕ} (hv : V ⊆ range q) (k : ℕ) :
    ∑ x : ZMod q, ‖localWave V k x‖ ^ 2 ≤ (V.card : ℝ) * (q.gcd k * (q : ℝ)) := by
  let z : ℕ → ZMod q := fun v => (k : ZMod q) * v
  have hpair (x : ZMod q) : ‖localWave V k x‖ ^ 2 =
      ∑ v ∈ V, ∑ w ∈ V, (ZMod.stdAddChar (x * (z v - z w))).re := by
    have hcast : ((‖localWave V k x‖ ^ 2 : ℝ) : ℂ) = localWave V k x * star (localWave V k x) := by
      rw [Complex.star_def, Complex.ofReal_pow]; exact (RCLike.mul_conj _).symm
    have h := congrArg Complex.re hcast
    rw [Complex.ofReal_re] at h
    rw [h, localWave, star_sum, sum_mul, Complex.re_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    rfl
  simp_rw [hpair]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ w ∈ V with z v = z w, (q : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun w _ => ?_
      rw [← Complex.re_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      by_cases h : z v = z w <;> simp [h, sub_eq_zero]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (scaledFiber hv k v)) (by positivity)

lemma gcd_charge {q : ℕ} (hq : 0 < q) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (q.gcd k : ℝ) ≤ tau q * K := by
  have h : ∑ k ∈ Icc 1 K, q.gcd k ≤ q.divisors.card * K := by
    calc
      _ ≤ ∑ k ∈ Icc 1 K, ∑ d ∈ q.divisors with d ∣ k, d := by
        refine sum_le_sum fun k _ => single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
          (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k, hq.ne'⟩, Nat.gcd_dvd_right q k⟩)
      _ ≤ ∑ _d ∈ q.divisors, K := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun d hd => ?_
        have hpos := Nat.pos_of_mem_divisors hd
        have hc : ((Icc 1 K).filter fun k => d ∣ k).card ≤ K / d := by
          suffices ((Icc 1 K).filter fun k => d ∣ k).card ≤ (Icc 1 (K / d)).card by simpa using this
          refine card_le_card_of_injOn (fun k => k / d) ?_ ?_
          · intro k hk
            obtain ⟨hk, hd⟩ := mem_filter.mp hk
            exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hk).1 hd) hpos,
              Nat.div_le_div_right (mem_Icc.mp hk).2⟩
          · intro k hk l hl heq
            change k / d = l / d at heq
            exact (Nat.div_mul_cancel (mem_filter.mp hk).2).symm.trans
              ((congrArg (· * d) heq).trans (Nat.div_mul_cancel (mem_filter.mp hl).2))
        rw [← sum_filter, sum_const, smul_eq_mul]
        exact (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)
      _ = _ := by simp
  unfold tau; exact_mod_cast h

def conicSection (a b q c n : ℕ) : Finset ℕ :=
  (range q).filter fun v => (n % q, v) ∈ solutions a b q c

theorem conicSection_sum {a b q Y c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n ≤ Y) :
    (∑ n ∈ P, ((conicSection a b q c n).card : ℝ)) ≤ 2 * Y * tau q := by
  let U := P ×ˢ range q
  let S := U.filter fun p => (p.1 % q, p.2) ∈ solutions a b q c
  let V := range (Y / q + 1) ×ˢ solutions a b q c
  have hcard : S.card ≤ V.card := by
    refine card_le_card_of_injOn (fun p => (p.1 / q, p.1 % q, p.2)) ?_ ?_
    · intro p h
      obtain ⟨h, hs⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hp p.1 (mem_product.mp h).1))), hs⟩
    · intro p _ r _ he
      simp only [Prod.mk.injEq] at he
      refine Prod.ext ?_ he.2.2
      have h := Nat.div_add_mod p.1 q
      rw [he.1, he.2.1, Nat.div_add_mod] at h
      exact h.symm
  have he : ∑ n ∈ P, (conicSection a b q c n).card = S.card := by
    simp only [S, U, conicSection, card_eq_sum_ones, sum_filter, sum_product]
  have hbind : S.card ≤ 2 * Y * q.divisors.card := by
    refine hcard.trans ?_
    rw [card_product, card_range, show (solutions a b q c).card = conic a b q c from rfl]
    refine (Nat.mul_le_mul_left _ (conic_le ha hb hab hq hc)).trans ?_
    rw [mul_comm q.divisors.card, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith [Nat.div_mul_le_self Y q])
  unfold tau
  rw [← Nat.cast_sum, he]
  exact_mod_cast hbind

def blockWave {q : ℕ} [NeZero q] (a b c : ℕ) (w : ℕ × ℕ → ℂ) (x : ZMod q) (i : ℕ × ℕ) : ℂ :=
  w i * localWave (conicSection a b q c i.2) i.1 x

lemma blockWave_energy {q : ℕ} [NeZero q] {a b c K Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n ≤ Y) {B : ℝ} {w : ℕ × ℕ → ℂ}
    (hw : ∀ i ∈ Icc 1 K ×ˢ P, ‖w i‖ ≤ B) :
    (∑ x : ZMod q, ∑ i ∈ Icc 1 K ×ˢ P, ‖blockWave a b c w x i‖ ^ 2) ≤
      2 * q * K * Y * tau q ^ 2 * B ^ 2 := by
  have hq := NeZero.pos q
  have ht : 0 ≤ tau q := by unfold tau; positivity
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ Icc 1 K ×ˢ P, B ^ 2 * (((conicSection a b q c i.2).card : ℝ) * (q.gcd i.1 * (q : ℝ))) := by
      refine sum_le_sum fun i hi => ?_
      simp only [blockWave, norm_mul, mul_pow, ← mul_sum]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw i hi) 2)
        (localWave_energy (filter_subset _ _) _) (by positivity) (sq_nonneg _)
    _ = B ^ 2 * ((∑ n ∈ P, ((conicSection a b q c n).card : ℝ)) *
        ((∑ k ∈ Icc 1 K, (q.gcd k : ℝ)) * q)) := by
      rw [sum_product]
      simp only [← sum_mul, ← mul_sum]
    _ ≤ B ^ 2 * (2 * Y * tau q * (tau q * K * q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (conicSection_sum ha hb hab hq hy hc hp)
        (mul_le_mul_of_nonneg_right (gcd_charge hq K) (by positivity)) (by positivity)
        (by positivity)) (sq_nonneg _)
    _ = _ := by ring

theorem conic_large_sieve {q : ℕ} [NeZero q] {a b c T K Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (ht : 0 < T) {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hk : 0 < K)
    (hy : q ≤ Y) (hc : c.Coprime q) {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    (idx : ℕ × ℕ → ZMod q) {B : ℝ} {w : ℕ × ℕ → ℂ} (hw : ∀ i ∈ Icc 1 K ×ˢ P, ‖w i‖ ≤ B) :
    (∑ p ∈ S, ‖∑ i ∈ Icc 1 K ×ˢ P,
      blockWave a b c w (idx p) i * phase (harmonicIndex i) (rootSample p)‖) ^ 2 ≤
      40 * (a : ℝ) * b * T *
        ((2 * (a : ℝ)) * (4 * (b : ℝ) * (q : ℝ) * T + 4 * Real.pi * (K * (Y : ℝ))) *
          (2 * q * K * Y * tau q ^ 2 * B ^ 2)) := by
  have hq := NeZero.pos q
  refine (grouped_large_sieve ha hb hq ht hs hk (hq.trans_le hy) hp idx univ
    (fun _ _ => mem_univ _) (blockWave a b c w)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (blockWave_energy ha hb hab hy hc (fun n hn => (hp n hn).2.2) hw) (by positivity)) (by positivity)

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
