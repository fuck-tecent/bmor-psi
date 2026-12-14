import Conjectures.Goldbach.Ogp07LocalLaw.Part1Base
import Conjectures.Goldbach.Ms07SignedShiftValidDomainVariationAndCrt
import Conjectures.Goldbach.Ms07BernsteinMgfAndEvenTaylorMomentTransfer

namespace OgpLaw
open Filter Conjectures.Goldbach.Ogp07.Common
open scoped Classical
noncomputable section
variable {k : ℕ} {P : Fin (k+1) → Polynomial ℤ}

def tuples (P : Fin (k+1) → Polynomial ℤ) (N a : ℕ) :=
  Fintype.piFinset (fun _ : Fin a => primes P N)

def mixed (V : Sample) (P : Fin (k+1) → Polynomial ℤ) (N : ℕ)
    (t : Fin (k+1) → ℝ) {a : ℕ} (u : Fin a → ℕ) :=
  ∑ i, wt V i * ∏ j, obs V (block P N t (u j)) i

theorem expand_moment (V : Sample) (P : Fin (k+1) → Polynomial ℤ) (N : ℕ)
    (t : Fin (k+1) → ℝ) (a : ℕ) :
    moment V (truncSum P N t) a = ∑ u ∈ tuples P N a, mixed V P N t u := by
  unfold mixed
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact (show (∑ p ∈ primes P N, obs V (block P N t p) i) ^ a = _ by
    simpa only [tuples, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_univ_sum (fun _ : Fin a => primes P N)
        (fun _ p => obs V (block P N t p) i)))

namespace M4

abbrev Pt := ℤ × ℤ
def liftPt (z : ℕ × ℕ) : Pt := (z.1,z.2)
def period (q : ℕ) (F : Pt → ℝ) :=
  ∀ x y u v : ℤ, Int.ModEq q x u → Int.ModEq q y v → F (x,y) = F (u,v)

def square (q : ℕ) := Finset.range q ×ˢ Finset.range q
def avg (q : ℕ) (F : Pt → ℝ) :=
  (∑ z ∈ square q, F (liftPt z)) / (q : ℝ)^2

lemma as_sum (V : Sample) (F : ℕ × ℕ → ℝ) :
    ∑ i, wt V i * F (V.equivFin.symm i).val = (∑ z ∈ V, F z) / V.card := by
  unfold wt
  rw [← Finset.mul_sum, div_eq_inv_mul, ← Finset.sum_coe_sort V F]
  congr 1
  exact Fintype.sum_equiv V.equivFin.symm _ _ (fun _ => rfl)

def rep {q : ℕ} (z : ZMod q × ZMod q) : Pt := (z.1.val,z.2.val)
lemma avg_z (q : ℕ) [NeZero q] (F : Pt → ℝ) :
    avg q F = (∑ z : ZMod q × ZMod q, F (rep z)) / (q : ℝ)^2 := by
  unfold avg
  congr 1
  symm
  refine Finset.sum_bij' (fun z _ => (z.1.val,z.2.val))
    (fun z _ => ((z.1 : ZMod q),(z.2 : ZMod q))) ?_ (by intros; simp) ?_ ?_ (by intros; rfl)
  · exact fun z _ => Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr z.1.val_lt, Finset.mem_range.mpr z.2.val_lt⟩
  · simp
  · intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    exact Prod.ext (ZMod.val_natCast_of_lt (Finset.mem_range.mp hx))
      (ZMod.val_natCast_of_lt (Finset.mem_range.mp hy))

lemma avg_one {q : ℕ} (hq : 0 < q) : avg q (fun _ => 1) = 1 := by
  simp [avg,square,pow_two, hq.ne']

/-- Apply CRT in both coordinates, then group the two residues at each modulus. -/
lemma crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    {F G : Pt → ℝ} (hf : period m F) (hg : period n G) :
    avg (m*n) (fun z => F z * G z) = avg m F * avg n G := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let e := (ZMod.chineseRemainder hc).toEquiv
  let E := (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)
  have he (x : ZMod (m*n)) : e x = (x.val : ZMod m × ZMod n) := by
    change ZMod.chineseRemainder hc x = _
    rw [← map_natCast (ZMod.chineseRemainder hc), ZMod.natCast_zmod_val]
  have h1 (x : ZMod (m*n)) : Int.ModEq m x.val (e x).1.val := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [he]; rfl
  have h2 (x : ZMod (m*n)) : Int.ModEq n x.val (e x).2.val := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [he]; rfl
  rw [avg_z, avg_z, avg_z, Nat.cast_mul, mul_pow, div_mul_div_comm]
  congr 1
  refine (Fintype.sum_equiv E _ (fun z => F (rep z.1) * G (rep z.2))
    (fun z => congrArg₂ (· * ·) (hf _ _ _ _ (h1 z.1) (h1 z.2))
      (hg _ _ _ _ (h2 z.1) (h2 z.2)))).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

def modulus (S : Finset ℕ) := ∏ p ∈ S, p
lemma mod_pos {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) : 0 < modulus S :=
  Finset.prod_pos fun p h => (hp p h).pos

/-- The complementary primes contribute an average of one. -/
lemma project {S R : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (hr : R ⊆ S)
    {F : Pt → ℝ} (hf : period (modulus R) F) :
    avg (modulus S) F = avg (modulus R) F := by
  have ha := mod_pos (S := S \ R) (fun p h => hp p (Finset.mem_sdiff.mp h).1)
  have hb := mod_pos (S := R) (fun p h => hp p (hr h))
  have hc : (modulus (S \ R)).Coprime (modulus R) := by
    refine Nat.coprime_prod_left_iff.mpr fun p h => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    exact (Nat.coprime_primes (hp p (Finset.mem_sdiff.mp h).1) (hp q (hr hq))).mpr
      (fun he => (Finset.mem_sdiff.mp h).2 (he.symm ▸ hq))
  rw [show modulus S = modulus (S \ R) * modulus R from (Finset.prod_sdiff hr).symm]
  simpa only [one_mul, avg_one ha] using crt ha hb hc (F := fun _ => 1) (by intro _ _ _ _ _ _; rfl) hf

lemma factor (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (F : ℕ → Pt → ℝ) (hf : ∀ p ∈ S, period p (F p)) :
    avg (modulus S) (fun z => ∏ p ∈ S, F p z) = ∏ p ∈ S, avg p (F p) := by
  induction S using Finset.induction_on with
  | empty => simp [modulus, avg_one]
  | @insert p S h ih =>
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hfs : ∀ q ∈ S, period q (F q) := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hpp := hp p (Finset.mem_insert_self ..)
    have hc : p.Coprime (modulus S) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hpp (hs q hq)).mpr (fun e => h (e.symm ▸ hq))
    have hper : period (modulus S) (fun z => ∏ q ∈ S, F q z) := by
      intro x y u v hx hy
      refine Finset.prod_congr rfl fun q hq => ?_
      have hd : (q : ℤ) ∣ modulus S := by
        exact_mod_cast (Finset.dvd_prod_of_mem (fun i => i) hq)
      exact hfs q hq _ _ _ _ (hx.of_dvd hd) (hy.of_dvd hd)
    simp only [Finset.prod_insert h, show modulus (insert p S) = p * modulus S from
      Finset.prod_insert h]
    rw [crt hpp.pos (mod_pos hs) hc (hf p (Finset.mem_insert_self ..)) hper, ih hs hfs]

def hit (p : ℕ) (Q : Polynomial ℤ) (z : Pt) : ℝ :=
  if (p : ℤ) ∣ z.1 + Q.eval z.2 then 1 else 0

lemma hit_eq (p : ℕ) (Q : Polynomial ℤ) (x y : ℤ) :
    hit p Q (x,y) = if (x : ZMod p) = -((Q.map (Int.castRingHom (ZMod p))).eval (y : ZMod p))
      then 1 else 0 := by
  have he := Polynomial.eval_map_apply (p := Q) (Int.castRingHom (ZMod p)) y
  simp only [Int.coe_castRingHom] at he
  simp only [hit, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, he, add_eq_zero_iff_eq_neg]

def X (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (p : ℕ) (z : Pt) :=
  (∑ i, t i * (hit p (P i) z - 1 / p)) / Real.sqrt (L N)

lemma X_period (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (p : ℕ) : period p (X P N t p) := by
  intro x y u v hx hy
  rw [← ZMod.intCast_eq_intCast_iff] at hx hy
  simp only [X,hit_eq,hx,hy]

lemma X_small (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : Fin (k+1) → Polynomial ℤ) t, t ∈ cube k (window k (L N)) →
      ∀ p : ℕ, 0 < p → ∀ z, |X P N t p z| ≤ 1/2 := by
  let d := 1 / (48 * ((k : ℝ) + 4))
  have hd : 0 < 1/2 - d := by
    unfold d
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  filter_upwards [L_grows.eventually_gt_atTop 0,
    L_grows.eventually ((tendsto_rpow_atTop hd).eventually_ge_atTop (2 * ((k:ℝ)+1)))]
    with N hl hw P t ht p hp z
  change 2 * ((k:ℝ)+1) ≤ L N ^ (1/2 - d) at hw
  rw [Real.rpow_sub hl, le_div_iff₀ (by positivity), ← Real.sqrt_eq_rpow] at hw
  change 2 * ((k:ℝ)+1) * window k (L N) ≤ _ at hw
  unfold X
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr hl)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i : Fin (k+1), window k (L N) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have ha : 1 / (p : ℝ) ≤ 1 := div_le_self (by norm_num) hp'
      have hb : |hit p (P i) z - 1 / p| ≤ 1 := by
        unfold hit
        split <;> apply abs_le.mpr <;> constructor <;> linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (abs_le.mpr (ht i (Set.mem_univ i)))
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; linarith

/-- For each second coordinate exactly one first coordinate makes the shift vanish. -/
lemma row_mass (p : ℕ) (hp : 0 < p) (Q : Polynomial ℤ) :
    ∑ z ∈ square p, hit p Q (liftPt z) = (p : ℝ) := by
  let : NeZero p := ⟨hp.ne'⟩
  have ha := avg_z p (hit p Q)
  unfold avg at ha
  apply (div_left_inj₀ (by positivity : (p:ℝ)^2 ≠ 0)).mp
  rw [ha, Fintype.sum_prod_type_right]
  simp [rep,hit_eq,ZMod.card]

lemma centered (p : ℕ) (hp : 0 < p) (Q : Polynomial ℤ) :
    ∑ z ∈ square p, (hit p Q (liftPt z) - 1 / p) = 0 := by
  rw [Finset.sum_sub_distrib, row_mass p hp Q, Finset.sum_const,nsmul_eq_mul]
  simp only [square,Finset.card_product,Finset.card_range,Nat.cast_mul]
  field_simp
  ring

lemma second (p : ℕ) (hp : 0 < p) (Q : Polynomial ℤ) :
    ∑ z ∈ square p, (hit p Q (liftPt z) - 1 / p)^2 ≤ (p : ℝ) := by
  have he (z : Pt) : (hit p Q z - 1 / p)^2 =
      hit p Q z * (1 - 2 / p) + (1 / (p:ℝ))^2 := by
    unfold hit
    split <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, row_mass p hp Q, Finset.sum_const,nsmul_eq_mul]
  simp only [square,Finset.card_product,Finset.card_range,Nat.cast_mul]
  field_simp
  nlinarith

lemma sum_X (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (p : ℕ) (hp : 0 < p) : ∑ z ∈ square p, X P N t p (liftPt z) = 0 := by
  unfold X
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [← Finset.mul_sum, centered p hp, mul_zero, Finset.sum_const_zero, zero_div]

/-- Cauchy–Schwarz across slots allows arbitrary dependence at a single prime. -/
lemma avg_sq (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (hL : 0 < L N)
    (t : Fin (k+1) → ℝ) (ht : t ∈ cube k (window k (L N)))
    (p : ℕ) (hp : 0 < p) :
    avg p (fun z => X P N t p z ^ 2) ≤
      ((k:ℝ)+1)^2 * window k (L N)^2 / L N * (1 / p) := by
  let W := window k (L N)
  have hbound (i : Fin (k+1)) :
      (∑ z ∈ square p, (t i * (hit p (P i) (liftPt z) - 1 / p))^2) ≤ W^2 * p := by
    simp only [mul_pow, ← Finset.mul_sum]
    have hti : |t i| ≤ W := abs_le.mpr (ht i (Set.mem_univ i))
    exact mul_le_mul (sq_le_sq.mpr (hti.trans (le_abs_self _))) (second p hp (P i))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  unfold avg X
  simp only [div_pow, Real.sq_sqrt hL.le, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity), div_le_iff₀ hL]
  refine (Finset.sum_le_sum fun z _ => sq_sum_le_card_mul_sum_sq).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbound i)
    (Nat.cast_nonneg _)).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one, W]
  apply le_of_eq
  field_simp

lemma avg_fin (p : ℕ) (F : Pt → ℝ) :
    ∑ i, wt (square p) i * F (liftPt ((square p).equivFin.symm i).val) = avg p F := by
  rw [as_sum (square p) (fun z => F (liftPt z))]
  simp only [avg, square, Finset.card_product, Finset.card_range, Nat.cast_mul, pow_two]

/-- Absorb the sign into the random variable and use Bernstein with tilt two and bound one. -/
lemma local_mgf (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (hL : 0 < L N)
    (t : Fin (k+1) → ℝ) (ht : t ∈ cube k (window k (L N)))
    (s : ℝ) (hs : |s| = 2) (p : ℕ) (hp : 0 < p)
    (hsmall : ∀ z, |X P N t p z| ≤ 1/2) :
    avg p (fun z => Real.exp (s * X P N t p z)) ≤
      Real.exp (6 * (((k:ℝ)+1)^2 * window k (L N)^2 / L N) * (1 / p)) := by
  let V := square p
  let Y := fun z => (s/2) * X P N t p z
  let Z := fun i => Y (liftPt (V.equivFin.symm i).val)
  have hsign : |s/2| = 1 := by rw [abs_div, hs]; norm_num
  have hv : V.Nonempty := ⟨(0,0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hp, Finset.mem_range.mpr hp⟩⟩
  have hZ (i) : 0 ≤ wt V i ∧ |Z i| ≤ 1 := by
    refine ⟨by unfold wt; positivity, ?_⟩
    unfold Z Y
    rw [abs_mul, hsign, one_mul]
    exact (hsmall _).trans (by norm_num)
  have hc : ∑ i, wt V i * Z i = 0 := by
    rw [show (∑ i, wt V i * Z i) = avg p Y from avg_fin p Y]
    unfold avg Y
    rw [← Finset.mul_sum, sum_X P N t p hp, mul_zero, zero_div]
  have hb := Conjectures.Goldbach.Ms07BernsteinMgfAndEvenTaylorMomentTransfer.1
    V.card (wt V) Z 1 2 (by norm_num) (by norm_num) (by norm_num) hZ (wt_sum hv) hc
  have he : (∑ i, wt V i * Real.exp (2 * Z i)) =
      avg p (fun z => Real.exp (s * X P N t p z)) := by
    rw [← avg_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Z Y V
    congr 2
    ring
  have he2 : (∑ i, wt V i * (Z i)^2) = avg p (fun z => X P N t p z ^ 2) := by
    rw [← avg_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Z Y V
    rw [mul_pow, ← sq_abs (s/2), hsign, one_pow, one_mul]
  rw [← he]
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  rw [he2]
  rw [mul_assoc 6]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_sq P N hL t ht p hp) (by norm_num : (0:ℝ) ≤ 6))
  exact le_of_eq (by ring)

lemma prime_mem {N p : ℕ} (hp : p ∈ primes P N) : Nat.Prime p := (Finset.mem_filter.mp hp).2

lemma mass_le (h : Family P) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ primes P N, (1:ℝ) / p) ≤ 2 * L N := by
  obtain ⟨M, _, C, hc, _, hm⟩ :=
    Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main Nat.decidablePrime
  filter_upwards [eventually_ge_atTop 3, L_grows.eventually_ge_atTop (M+C),
    L_grows.eventually_ge_atTop 1] with N hn hl h1
  have ho : 1 ≤ order N := Nat.le_floor (by
    simpa using Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/8))
  have hd : (1:ℝ) ≤ PolyDeg P := by exact_mod_cast polyDeg_pos h.hk h.zero h.inj h.eval
  have hn' : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (N:ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log (by linarith : (0:ℝ) < N)]
    linarith [Real.exp_one_lt_d9]
  have hz : ⌊(N : ℝ) ^ (1 / (10 * (PolyDeg P : ℝ) * (order N : ℝ)))⌋₊ ≤ N := by
    have ho' : (1:ℝ) ≤ order N := by exact_mod_cast ho
    apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le (by linarith)
      (one_div_le_one_div_of_le (by norm_num) (show 1 ≤ 10 * (PolyDeg P:ℝ) * order N from
        one_le_mul_of_one_le_of_one_le (by linarith) ho') |>.trans (by norm_num))
  have hsub : primes P N ⊆ @Finset.filter ℕ Nat.Prime Nat.decidablePrime
      (Finset.Icc 2 N) := by
    intro p hp
    obtain ⟨hh, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpr.two_le, (Finset.mem_Icc.mp hh).2.trans hz⟩,hpr⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  unfold L at hl ⊢
  linarith only [(abs_le.mp (hm N hn).2.1).2, div_le_self hc.le hlog, hl]

def support {a : ℕ} (u : Fin a → ℕ) := Finset.univ.image u
lemma support_sub {a N : ℕ} {u : Fin a → ℕ} (hu : u ∈ tuples P N a) :
    support u ⊆ primes P N := by
  intro p hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  exact Fintype.mem_piFinset.mp hu j

/-- Both the period and the tuple count are bounded by the cutoff to the power a. -/
lemma period_count (h : Family P) {a N : ℕ} (hn : 1 ≤ N) (ha : 1 ≤ a)
    (hr : a ≤ 2 * order N) {u : Fin a → ℕ} (hu : u ∈ tuples P N a) :
    (modulus (support u) : ℝ) * (tuples P N a).card ≤
      (N : ℝ) ^ (1 / (2 * (PolyDeg P:ℝ))) := by
  let d := 1 / (10 * (PolyDeg P : ℝ) * (order N : ℝ))
  let z := ⌊(N:ℝ)^d⌋₊
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hz : 1 ≤ z := Nat.le_floor (by simpa using Real.one_le_rpow hn' (show 0 ≤ d by
    unfold d; positivity))
  have hs : (support u).card ≤ a := Finset.card_image_le.trans (by simp)
  have hq : modulus (support u) ≤ z ^ a := by
    refine le_trans ?_ (Nat.pow_le_pow_right hz hs)
    exact Finset.prod_le_pow_card _ _ _ fun p hp =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (support_sub hu hp)).1).2
  have hc : (tuples P N a).card ≤ z ^ a := by
    rw [tuples, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,Fintype.card_fin]
    apply Nat.pow_le_pow_left
    apply Finset.card_filter_le _ _ |>.trans
    rw [Nat.card_Icc]
    change z + 1 - 2 ≤ z
    omega
  have hd : (0:ℝ) < PolyDeg P := Nat.cast_pos.mpr (polyDeg_pos h.hk h.zero h.inj h.eval)
  have ho : (0:ℝ) < order N := Nat.cast_pos.mpr (by omega)
  have he : d * ((a + a : ℕ) : ℝ) ≤ 1 / (2 * (PolyDeg P:ℝ)) := by
    have hr' : (a:ℝ) ≤ 2 * order N := by exact_mod_cast hr
    unfold d
    push_cast
    field_simp
    linarith
  calc
    _ ≤ (z:ℝ) ^ (a+a) := by rw [pow_add]; exact_mod_cast Nat.mul_le_mul hq hc
    _ ≤ ((N:ℝ)^d) ^ (a+a) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow_of_exponent_le hn' he

def coeffs (P : Fin (k+1) → Polynomial ℤ) :=
  ∑ i, ∑ j ∈ Finset.range (PolyDeg P + 1), ((P i).coeff j).natAbs

/-- Take absolute values coefficient by coefficient so the monomial differences telescope. -/
lemma variation {Q : Polynomial ℤ} {D M N : ℕ} (hd : Q.natDegree ≤ D)
    (hm : 1 ≤ M) (hmn : M^D ≤ N) :
    (∑ y ∈ Finset.Ico 1 M, |Q.eval ((y+1 : ℕ) : ℤ) - Q.eval (y : ℤ)|) ≤
    ((∑ j ∈ Finset.range (D + 1), (Q.coeff j).natAbs : ℕ) : ℤ) * (N : ℤ) := by
  let a := Finset.range (D + 1)
  calc
    _ ≤ ∑ y ∈ Finset.Ico 1 M, ∑ j ∈ a,
        |Q.coeff j| * ((((y+1 : ℕ) : ℤ)^j) - (y : ℤ)^j) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs ..).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ y) (by omega : (y:ℤ) ≤ ((y+1:ℕ):ℤ)) j))]
    _ ≤ _ := by
      rw [Finset.sum_comm, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hm, Finset.sum_range_sub
        (fun y => (y:ℤ)^j), Finset.sum_range_sub (fun y => (y:ℤ)^j), ← Int.abs_eq_natAbs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hpow := (Nat.pow_le_pow_right hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hmn
      have hpow' : (M:ℤ)^j ≤ (N:ℤ) := by exact_mod_cast hpow
      simp only [Nat.cast_one, one_pow]
      linarith

def height (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) :=
  ⌊(N:ℝ) ^ (1 / (PolyDeg P : ℝ))⌋₊

set_option maxHeartbeats 800000 in
lemma valid_sum_bound (h : Family P) (N : ℕ) (hn : 1 ≤ N)
    (q : ℕ) (hq : 0 < q) (F : Pt → ℝ) (hb : ∀ z, |F z| ≤ 1) (hf : period q F) :
    |(∑ z ∈ polyValid P N, F (liftPt z)) - (polyValid P N).card * avg q F| ≤
      2 * q * ((2 + (coeffs P:ℝ)) * N) := by
  let : NeZero q := ⟨hq.ne'⟩
  let M := height P N
  have hd := polyDeg_pos h.hk h.zero h.inj h.eval
  have hm : 1 ≤ M := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ N)
      (by positivity : (0:ℝ) ≤ 1 / (PolyDeg P : ℝ)))
  have hmn : M ^ PolyDeg P ≤ N := pow_le_of_le_floor_rpow_inv hd le_rfl
  have hmN : M ≤ N := (Nat.le_self_pow (by omega) M).trans hmn
  obtain ⟨hlen,_,htv,hi⟩ := Conjectures.Goldbach.Ms07SignedShiftValidDomainVariationAndCrt
    k N M P h.hk hn hm h.zero
  have htv' := htv.trans (Finset.sum_le_sum fun i _ => variation (Q := P i)
    (D := PolyDeg P) (Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ i)) hm hmn)
  rw [← Finset.sum_mul, ← Nat.cast_sum] at htv'
  have htvR := Int.cast_le (R := ℝ) |>.mpr htv'
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at htvR
  have hmain := hi q (fun z => (F z:ℂ)) 1 (by norm_num)
    (fun z => by simpa using hb z)
    (fun x y u v hx hy => congrArg Complex.ofReal (hf x y u v hx hy))
  dsimp only at hmain hlen htvR
  rw [mul_one, hlen M] at hmain
  have hv : polyValid P N = @Finset.filter (ℕ × ℕ)
      (fun z => ∀ i, 1 ≤ (z.1:ℤ) + (P i).eval (z.2:ℤ)) (fun _ => Classical.propDecidable _)
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 M)) := by
    ext z
    simp only [polyValid,polyBox,polyVal,Finset.mem_filter,Int.lt_iff_add_one_le,zero_add,M,height]
  rw [hv, ← Real.norm_eq_abs, ← Complex.norm_real, avg_z]
  push_cast
  rw [div_eq_inv_mul]
  simp only [one_div, Complex.ofReal_pow, Complex.ofReal_natCast] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hmR : (M:ℝ) ≤ N := by exact_mod_cast hmN
  have hrow (a : ℕ) : ((N - min N a : ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  exact (add_le_add (add_le_add hmR (hrow _)) htvR).trans_eq (by unfold coeffs; ring)

/-- The square root of the row scale absorbs the period and tuple count.
The remaining factor dominates the logarithmic cost. -/
lemma budget (h : Family P) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ a, 1 ≤ a → a ≤ 2 * order N → ∀ u ∈ tuples P N a,
      6 * (2 + (coeffs P:ℝ)) * (L N) ^ (5/12:ℝ) *
        ((modulus (support u):ℝ) * (tuples P N a).card) ≤ c * height P N := by
  let d := 1 / (2 * (PolyDeg P:ℝ))
  let C := 2 + (coeffs P:ℝ)
  have hd : (0:ℝ) < PolyDeg P := Nat.cast_pos.mpr (polyDeg_pos h.hk h.zero h.inj h.eval)
  have hd' : 0 < d := by unfold d; positivity
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [L_grows.eventually_ge_atTop 1, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hd').def
      (show 0 < c / (12*C) by positivity))] with N hl hn hlog a ha hr u hu
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hL : 0 < L N := by linarith
  let x := (N:ℝ)^d
  have hx : 0 < x := by unfold x; positivity
  change ‖Real.log (N:ℝ)‖ ≤ c / (12*C) * ‖x‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hn'), Real.norm_of_nonneg hx.le] at hlog
  have hsmall : L N ^ (5/12:ℝ) ≤ c / (12*C) * x :=
    (Real.rpow_le_self_of_one_le hl (by norm_num)).trans
      ((Real.log_le_self (Real.log_nonneg hn')).trans hlog)
  have hx2 : x * x ≤ 2 * (height P N:ℝ) := by
    have h2 : x * x = (N:ℝ) ^ (1 / (PolyDeg P:ℝ)) := by
      unfold x
      rw [← Real.rpow_add hn0]
      congr 1
      unfold d
      ring
    rw [h2]
    have hm : 1 ≤ height P N := Nat.le_floor (by
      simpa using Real.one_le_rpow hn' (by positivity : (0:ℝ) ≤ 1 / (PolyDeg P : ℝ)))
    have hm' : (1:ℝ) ≤ height P N := by exact_mod_cast hm
    have hf : (N:ℝ) ^ (1 / (PolyDeg P:ℝ)) < (height P N:ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 6*C by positivity))
    (period_count h hn ha hr hu) (by positivity) (by positivity)).trans ?_
  change 6*C * (c / (12*C) * x) * x ≤ _
  calc
    _ = c / 2 * (x*x) := by field_simp; norm_num
    _ ≤ c / 2 * (2 * (height P N:ℝ)) := mul_le_mul_of_nonneg_left hx2 (by positivity)
    _ = _ := by ring

lemma normalize {v w q T C A m N c H : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hT : 0 < T) (hn : 0 ≤ N)
    (hd : c * (N * H) ≤ v) (he : |A - v * m| ≤ 2 * q * (C * N))
    (hb : 6 * C * T * (q * w) ≤ c * H) :
    |A / v - m| ≤ (1 / T / 3) / w := by
  rw [show A/v - m = (A - v*m)/v by field_simp, abs_div, abs_of_pos hv]
  refine (div_le_div_of_nonneg_right he hv.le).trans ?_
  field_simp
  linarith only [hd, mul_le_mul_of_nonneg_right hb hn]

end M4

open M4

/-- Pay once for the squarefree period and once for the number of ordered tuples. -/
theorem tuple_discrepancy (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ cube k (window k (L N)),
    ∀ a, 1 ≤ a → a ≤ 2 * order N → ∀ u ∈ tuples P N a,
      |mixed (polyValid P N) P N t u - mixed (model P N) P N t u| ≤
        (smallErr (L N) / 3) / (tuples P N a).card := by
  obtain ⟨c,hc,hv⟩ := valid_density h
  filter_upwards [hv, budget h hc, X_small k, L_grows.eventually_gt_atTop 0,
    eventually_ge_atTop 1] with N hvN hbudget hx hL hn t ht a ha hr u hu
  let R := support u
  let F : Pt → ℝ := fun z => ∏ j, X P N t (u j) z
  have hp : ∀ p ∈ primes P N, Nat.Prime p := fun _ h' => prime_mem h'
  have hs : R ⊆ primes P N := support_sub hu
  have hq : 0 < modulus R := mod_pos fun p h' => hp p (hs h')
  have hmem (j : Fin a) : u j ∈ R := Finset.mem_image_of_mem u (Finset.mem_univ j)
  have hf : period (modulus R) F := by
    intro x y v w h1 h2
    refine Finset.prod_congr rfl fun j _ => ?_
    have hd : (u j:ℤ) ∣ modulus R := by
      exact_mod_cast (Finset.dvd_prod_of_mem (fun i => i) (hmem j))
    exact X_period P N t (u j) x y v w (h1.of_dvd hd) (h2.of_dvd hd)
  have hb (z : Pt) : |F z| ≤ 1 := by
    unfold F
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ =>
      (hx P t ht (u j) (hp _ (hs (hmem j))).pos z).trans (by norm_num)
  have he (V : Sample) : mixed V P N t u =
      (∑ z ∈ V, F (liftPt z)) / V.card := as_sum V (fun z => F (liftPt z))
  have hmodel : mixed (model P N) P N t u = avg (modulus R) F := by
    rw [he, ← project hp hs hf]
    simp only [model, avg, square, modulus, Finset.card_product, Finset.card_range, Nat.cast_mul,
      pow_two]
  have hd := hvN.1
  simp only [polyBox, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul] at hd
  have hv' : (0:ℝ) < (polyValid P N).card := by exact_mod_cast Finset.card_pos.mpr hvN.2
  have hw : (0:ℝ) < (tuples P N a).card := by exact_mod_cast Finset.card_pos.mpr ⟨u,hu⟩
  rw [hmodel, he]
  exact normalize hv' hw (by positivity : (0:ℝ) < L N ^ (5/12:ℝ)) (Nat.cast_nonneg N)
    hd (valid_sum_bound h N hn _ hq F hb hf) (hbudget a ha hr u hu)

theorem moment_match (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ cube k (window k (L N)),
    ∀ a, 1 ≤ a → a ≤ 2 * order N →
      |moment (polyValid P N) (truncSum P N t) a - moment (model P N) (truncSum P N t) a| ≤
        smallErr (L N) / 3 := by
  filter_upwards [tuple_discrepancy h, L_grows.eventually_gt_atTop 0] with N hd hL t ht a ha hr
  rw [expand_moment, expand_moment, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_sum (hd t ht a ha hr)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hz : (tuples P N a).card = 0
  · rw [hz, Nat.cast_zero, zero_mul]
    unfold smallErr
    positivity
  · exact le_of_eq (mul_div_cancel₀ _ (by exact_mod_cast hz : ((tuples P N a).card : ℝ) ≠ 0))

def mgf (V : Sample) (S : ℕ × ℕ → ℝ) (s : ℝ) :=
  ∑ i, wt V i * Real.exp (s * obs V S i)

/-- A fixed tilt suffices since the order grows faster than the squared window. -/
theorem factorial_le_mgf (V : Sample) (S : ℕ × ℕ → ℝ) (r : ℕ) :
    moment V S (2*r) / (Nat.factorial (2*r) : ℝ) ≤
      (mgf V S 2 + mgf V S (-2)) / 2^(2*r) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2^(2*r))]
  unfold moment mgf
  rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add, mul_div_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold wt; positivity)
  let x := obs V S i
  have hx := Real.pow_div_factorial_le_exp |2*x| (abs_nonneg _) (2*r)
  rw [Even.pow_abs (even_two_mul r), mul_pow] at hx
  rw [div_mul_eq_mul_div, mul_comm (x ^ (2*r))]
  apply hx.trans
  rcases le_total 0 (2*x) with hp | hn
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hn, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem model_mgf (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ cube k (window k (L N)), ∀ s : ℝ, |s| = 2 →
      mgf (model P N) (truncSum P N t) s ≤
      Real.exp (12 * ((k : ℝ)+1)^2 * window k (L N)^2) := by
  filter_upwards [mass_le h, X_small k, L_grows.eventually_gt_atTop 0]
    with N hm hb hl t ht s hs
  let F := fun p z => Real.exp (s * X P N t p z)
  have hf (p) (_ : p ∈ primes P N) : period p (F p) := by
    intro x y u v hx hy
    unfold F
    rw [X_period P N t p x y u v hx hy]
  have he : mgf (model P N) (truncSum P N t) s =
      avg (modulus (primes P N)) (fun z => ∏ p ∈ primes P N, F p z) := by
    unfold mgf obs
    rw [as_sum _ (fun z => Real.exp (s * truncSum P N t z))]
    simp only [avg,model,modulus,square,Finset.card_product,Finset.card_range,Nat.cast_mul,
      pow_two,truncSum,Finset.mul_sum,Real.exp_sum]
    rfl
  rw [he, factor _ (fun _ hp => prime_mem hp) F hf]
  refine (Finset.prod_le_prod₀ (fun _ _ => by unfold avg; positivity)
    (fun p hp => local_mgf P N hl t ht s hs p (prime_mem hp).pos
      (hb P t ht p (prime_mem hp).pos))).trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  field_simp
  ring

theorem tilt_budget (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ order N ∧
      (2 * Real.exp (12 * ((k : ℝ)+1)^2 * window k (L N)^2)) /
        2^(2*order N) ≤ smallErr (L N) := by
  let d := 1 / (48 * ((k : ℝ) + 4))
  have hd : 0 < 1/8 - d*2 := by
    unfold d
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  filter_upwards [L_grows.eventually_ge_atTop 1,
    L_grows.eventually ((tendsto_rpow_atTop hd).eventually_ge_atTop (48 * ((k:ℝ)+1)^2)),
    L_grows.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).eventually_ge_atTop 12),
    L_grows.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).def
      (by norm_num : (0 : ℝ) < 1/2))] with N hl hpow hbig hlog
  have h0 : 0 < L N := by linarith
  have hp : 0 < (L N) ^ (1/8 : ℝ) := by positivity
  change 48 * ((k:ℝ)+1)^2 ≤ L N ^ (1/8 - d*2) at hpow
  rw [Real.rpow_sub h0, le_div_iff₀ (by positivity)] at hpow
  change 12 ≤ L N ^ (1/8 : ℝ) at hbig
  change ‖Real.log (L N)‖ ≤ 1/2 * ‖L N ^ (1/8 : ℝ)‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hl), Real.norm_of_nonneg hp.le] at hlog
  have hw : (window k (L N))^2 = L N ^ (d * 2) := by
    unfold window
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num [d]
  have hf : L N ^ (1/8 : ℝ) < (order N : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.le_floor (by norm_num; linarith), ?_⟩
  unfold smallErr
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_rpow h0, hw]
  push_cast
  have hr : 0 ≤ (order N : ℝ) := by positivity
  linarith only [hpow,hbig,hlog,hf,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hr]

theorem transfer (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ cube k (window k (L N)),
      ‖cf (polyValid P N) (truncSum P N t) - cf (model P N) (truncSum P N t)‖ ≤
        3 * smallErr (L N) := by
  obtain ⟨_,_,hv⟩ := valid_density h
  filter_upwards [moment_match h, model_mgf h, tilt_budget k, hv, L_grows.eventually_gt_atTop 0]
    with N hm hg hb hvN hL t ht
  let V := polyValid P N
  let W := model P N
  let S := truncSum P N t
  have he : 0 ≤ smallErr (L N) := by unfold smallErr; positivity
  have hr : moment W S (2 * order N) / (Nat.factorial (2 * order N) : ℝ) ≤ smallErr (L N) := (factorial_le_mgf W S (order N)).trans
    ((div_le_div_of_nonneg_right (add_le_add (hg t ht 2 (by norm_num))
      (hg t ht (-2) (by norm_num))) (by positivity : (0:ℝ) ≤ 2^(2 * order N))).trans
        (by rw [← two_mul]; exact hb.2))
  have hh := Conjectures.Goldbach.Ms07BernsteinMgfAndEvenTaylorMomentTransfer.2.2
    V.card W.card (order N) (wt V) (obs V S) (wt W) (obs W S) (smallErr (L N) / 3)
    hb.1 (by positivity) (by intro i; unfold wt; positivity) (wt_sum hvN.2)
    (by intro i; unfold wt; positivity) (wt_sum (model_nonempty P N)) (hm t ht)
  refine hh.trans ?_
  change Real.exp 1 * (smallErr (L N) / 3) +
    2 * moment W S (2*order N) / (Nat.factorial (2*order N) : ℝ) ≤ _
  rw [mul_div_assoc 2]
  have hbnd : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  linarith [mul_le_mul_of_nonneg_right hbnd he]

end
end OgpLaw
