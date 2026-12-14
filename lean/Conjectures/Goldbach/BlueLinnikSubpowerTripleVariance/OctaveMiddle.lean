import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitHead
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrderTable
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TableHeadBound
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitControl
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TailOrbit

/- AliasTailMidProjectDefs -/
section

/-! Upper projections with nine decimal digits. One extra integer per division
rounds a nonnegative ratio upwards. -/

namespace GBLin.Alias.Mid

def proj (v j : ℕ) : ℕ :=
  if v == 1 then 10^9
  else if AliasPack.good v then
    let f := AliasPack.ord v
    if f ≤ 160 then
      10^9 * AliasPack.rhs v j / (v * f^(2*j-1)) + 1
    else if AliasPack.tot v == v-1 then
      min (10^9) (10^9 * f / v + 10^9 * v^(j-1) / f^(2*(j-1)) + 2)
    else 10^9
  else 10^9

end GBLin.Alias.Mid

end

/- AliasTailMidCompute -/
section

/-! Finite tree for the moderate orders. A bit stream chooses which branches
to expand and which proper divisor to try for a moment projection. Its
mathematical validity is independent of every choice in the stream. -/

namespace GBLin.Alias.Mid

abbrev Nodes := List (ℕ × ℕ)

def nodes (n : ℕ) : Nodes :=
  ((divs n).flatMap (fun e => (OrderData.bucket e).map fun p => (p,e))).insertionSort
    (fun a b => a.1 ≥ b.1)

def lc (p q : ℕ) := p*q / Nat.gcd p q

def joint (xs : Nodes) := xs.foldr (fun p x => lc p.2 x) 1

def mass (xs : Nodes) := xs.foldr (fun p x =>
  x * ((p.1-1)^2+p.1) / ((p.1-1)^2) + 1) (10^14:ℕ)

def short (q n j : ℕ) : ℕ :=
  let m := q.log2
  min (10^9) (if j == 2 then 10^9 * 2 * n / m^2 + 1 else
    10^9 * 6 * n / (m-1)^3 + 1)

def pivot (q w : ℕ) : ℕ :=
  let v := 2 * ((w >>> 2) &&& 8191) + 1
  if (w &&& 2) == 2 && q % v == 0 && AliasPack.good v then v else 1

def projected (q n v j : ℕ) : ℕ :=
  let m := q * AliasPack.ord v
  min (short q n j - 10^9 * n / q) (proj v j * (m - n * v) / m + 1)

def level (a b : ℕ) := 7 * 10^9 + 4700 * a + 90000 * b

def supLevel (q n v : ℕ) :=
  level (min (short q n 2) (proj v 2)) (min (short q n 3) (proj v 3))

def two (q n v : ℕ) := min (10^9 * q / n^2 + 1) (projected q n v 2)

def young (q n m : ℕ) :=
  let b := m*q/n^2 + 1
  min (b + 250000000) (min (2*b + 125000000) (4*b + 62500000))

def point (q n m : ℕ) := min (10^9 * q / n^2 + 1) (young q n m)

def baseLevel (q n v : ℕ) :=
  let m := two q n v
  level m (min (projected q n v 3) (m * point q n m / 10^9 + 1))

def terminal (n q c d w : ℕ) (xs : Nodes) : ℕ :=
  let v := pivot q w
  let b := if d == n then baseLevel q n v else 0
  q * (b * 10^14 + supLevel q n v * (mass xs - 10^14)) / (n*c^2*20000*10^9) + 1

def width (w : ℕ) := if (w &&& 2) == 2 then 15 else 2

def tree (n q c d w : ℕ) : Nodes → ℕ × ℕ
  | [] =>
    if d == n && Nat.ble 16384 q then
      (terminal n q c d w [], w >>> width w)
    else (0,w)
  | x::xs =>
    if lc d (joint (x::xs)) != n then (0,w)
    else if Nat.ble 16384 q && (w &&& 1) == 1 then
      (terminal n q c d w (x::xs), w >>> width w)
    else
      let l := tree n q c d (if Nat.ble 16384 q then w >>> 1 else w) xs
      let r := tree n (q*x.1) (c*(x.1-1)) (lc d x.2) l.2 xs
      (l.1+r.1, r.2)

def score (n w : ℕ) := (tree n 1 1 1 w (nodes n)).1

end GBLin.Alias.Mid

end

/- AliasTailMidMass -/
section

/-!
A branch has already selected the denominator `q`. The remaining primes
can only contribute squarefree factors of the product of their list.
The auxiliary functions `joint` and `mass` respectively control the order
and the total weight of all possible extensions of the branch.
-/
noncomputable section
namespace GBLin.Alias.Mid
open Finset

def modulus (xs : Nodes) : ℕ := (xs.map Prod.fst).prod

def Fits (q : ℕ) (xs : Nodes) (k : ℕ) := q ∣ k ∧ k ∣ q * modulus xs

structure Valid (n q : ℕ) (xs : Nodes) : Prop where
  distinct : (xs.map Prod.fst).Nodup
  data : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ tailOrder x.1 = x.2 ∧ x.2 ∣ n
  cop : ∀ x ∈ xs, q.Coprime x.1
  odd : Odd q
  order : tailOrder q ∣ n

variable {n q k : ℕ} {x : ℕ × ℕ} {xs : Nodes}

theorem Valid.rest (h : Valid n q (x::xs)) : Valid n q xs :=
  ⟨(List.nodup_cons.mp h.distinct).2, fun y hy => h.data y (List.mem_cons_of_mem _ hy),
    fun y hy => h.cop y (List.mem_cons_of_mem _ hy), h.odd, h.order⟩

theorem Valid.pick (h : Valid n q (x::xs)) : Valid n (q*x.1) xs := by
  obtain ⟨hp,ho,he,hd⟩ := h.data x (by simp)
  refine ⟨h.rest.distinct,h.rest.data,?_,h.odd.mul ho,?_⟩
  · intro y hy
    refine (h.rest.cop y hy).mul_left ((Nat.coprime_primes hp (h.rest.data y hy).1).mpr ?_)
    exact fun e => (List.nodup_cons.mp h.distinct).1 (List.mem_map.mpr ⟨y,hy,e.symm⟩)
  · rw [tailOrder_mul (h.cop x (by simp)),he]
    exact Nat.lcm_dvd h.order hd

theorem Fits.left (h : Fits q (x::xs) k) (hp : x.1.Prime) (hd : ¬ x.1 ∣ k) :
    Fits q xs k := by
  refine ⟨h.1,(hp.coprime_iff_not_dvd.mpr hd).symm.dvd_mul_right.mp ?_⟩
  simpa only [modulus,List.map_cons,List.prod_cons,mul_assoc,mul_comm x.1] using h.2

theorem Fits.right (h : Fits q (x::xs) k) (hc : q.Coprime x.1) (hd : x.1 ∣ k) :
    Fits (q*x.1) xs k := by
  refine ⟨hc.mul_dvd_of_dvd_of_dvd h.1 hd,?_⟩
  simpa only [modulus,List.map_cons,List.prod_cons,mul_assoc] using h.2

theorem Fits.nil (h : Fits q [] k) : k = q :=
  Nat.dvd_antisymm (by simpa [modulus] using h.2) h.1

theorem Valid.joint_dvd (h : Valid n q xs) : joint xs ∣ n := by
  induction xs with
  | nil => exact one_dvd _
  | cons x xs ih => exact Nat.lcm_dvd (h.data x (by simp)).2.2.2 (ih h.rest)

theorem Valid.covers (h : Valid n q xs) (hf : Fits q xs k) :
    tailOrder k ∣ Nat.lcm (tailOrder q) (joint xs) := by
  induction xs generalizing q with
  | nil => rw [hf.nil]; exact Nat.dvd_lcm_left _ _
  | cons x xs ih =>
    obtain ⟨hp,_,he,_⟩ := h.data x (by simp)
    change tailOrder k ∣ Nat.lcm (tailOrder q) (Nat.lcm x.2 (joint xs))
    by_cases hd : x.1 ∣ k
    · have hc := h.cop x (by simp)
      rw [← Nat.lcm_assoc,← he,← tailOrder_mul hc]
      exact ih h.pick (hf.right hc hd)
    · exact (ih h.rest (hf.left hp hd)).trans
        (Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
          ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)))

theorem Valid.closed (h : Valid n q xs) (hf : Fits q xs k) (hk : tailOrder k = n) :
    lc (tailOrder q) (joint xs) = n := by
  have h₁ := h.covers hf
  rw [hk] at h₁
  exact Nat.dvd_antisymm (Nat.lcm_dvd h.order h.joint_dvd) h₁

theorem div_round (a b : ℕ) (hb : 0 < b) :
    (a:ℝ) / b ≤ ((a/b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < b)]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le.trans_eq (Nat.mul_comm _ _)

theorem Valid.mass_step (h : Valid n q (x::xs)) :
    (mass xs:ℝ) * (1 + tailWeight x.1) ≤ mass (x::xs) := by
  have hp := (h.data x (by simp)).1
  have h2 : 0 < x.1 - 1 := by have := hp.two_le; omega
  have hd : 0 < (x.1-1)^2 := by positivity
  refine le_trans ?_ (div_round (mass xs * ((x.1-1)^2+x.1)) _ hd)
  rw [tailWeight,Nat.totient_prime hp]
  push_cast
  have hpos : 0 < ((x.1-1:ℕ):ℝ) := by positivity
  field_simp
  exact le_of_eq (by ring)

theorem Valid.weight (h : Valid n q xs) (S : Finset ℕ) (hf : ∀ k ∈ S, Fits q xs k) :
    (∑ k ∈ S, tailWeight k) ≤ tailWeight q * (mass xs : ℝ) / 10^14 := by
  induction xs generalizing q S with
  | nil =>
    have hs : S ⊆ {q} := fun k hk => mem_singleton.mpr (hf k hk).nil
    refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => tailWeight_nonneg i)).trans_eq ?_
    rw [sum_singleton,show mass [] = 10^14 from rfl,Nat.cast_pow]
    norm_num
  | cons x xs ih =>
    have hc := h.cop x (by simp)
    have hp := (h.data x (by simp)).1
    rw [← sum_filter_add_sum_filter_not S (fun k => x.1 ∣ k)]
    refine (add_le_add (ih h.pick _ ?_) (ih h.rest _ ?_)).trans ?_
    · intro k hk
      exact (hf k (mem_filter.mp hk).1).right hc (mem_filter.mp hk).2
    · intro k hk
      exact (hf k (mem_filter.mp hk).1).left hp (mem_filter.mp hk).2
    · rw [tailWeight_mul hc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_left h.mass_step (tailWeight_nonneg q))

theorem Valid.extra_weight (h : Valid n q xs) (S : Finset ℕ) (hf : ∀ k ∈ S, Fits q xs k) :
    (∑ k ∈ S.erase q, tailWeight k) ≤
      tailWeight q * ((mass xs - 10^14 : ℕ):ℝ) / 10^14 := by
  have hv := h.weight (insert q (S.erase q)) (by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact ⟨dvd_refl _,dvd_mul_right _ _⟩
    exact hf k (mem_erase.mp hk).2)
  rw [sum_insert (notMem_erase _ _)] at hv
  have hh : (mass xs:ℝ) ≤ ((mass xs - 10^14 : ℕ):ℝ) + 10^14 := by
    exact_mod_cast (show mass xs ≤ mass xs - 10^14 + 10^14 by omega)
  have h' := mul_le_mul_of_nonneg_left hh (tailWeight_nonneg q)
  refine le_of_add_le_add_left (a := tailWeight q) (hv.trans ?_)
  exact (div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 10^14)).trans_eq (by ring)

end GBLin.Alias.Mid

end

end

/- AliasTailMidYoung -/
section

/-! Pointwise and sixth-moment bounds from the primitive fourth moment.
The orbit injection adapts the pointwise argument in AliasRam to the
primitive numerator set. The binary period formula uses
GoldbachLiLiuResidueLimits in Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. -/

namespace GBLin.Alias.Mid
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuResidueLimits

private theorem orbit_shift {q n : ℕ} [NeZero q] (ho : Odd q) (hn : tailOrder q = n)
    (a i : ℕ) :
    oddOrbitLimit q ((a : ZMod q) * 2^i).val = oddOrbitLimit q a := by
  let F (x : ZMod q) (k : ℕ) := ZMod.stdAddChar (x * 2^(k+1))
  have step (x : ZMod q) :
      (∑ k ∈ range n, F (x*2) k) = ∑ k ∈ range n, F x k := by
    have he : F x n = F x 0 := by
      unfold F
      rw [← hn, tailOrder, pow_succ, pow_orderOf_eq_one]
      simp
    have hs := sum_range_succ' (F x) n
    rw [sum_range_succ, he] at hs
    rw [add_right_cancel hs]
    exact sum_congr rfl fun k _ => by simp only [F, mul_assoc, ← pow_succ']
  rw [AliasPack.odd_eq_period ho hn, AliasPack.odd_eq_period ho hn, ZMod.natCast_zmod_val]
  congr 1
  change (∑ k ∈ range n, F ((a : ZMod q) * 2^i) k) = ∑ k ∈ range n, F a k
  induction i with
  | zero => rw [pow_zero, mul_one]
  | succ i ih => rw [pow_succ, ← mul_assoc, step, ih]

private theorem prim_fourth_point {q n a : ℕ} (ho : Odd q) (hn : tailOrder q = n)
    (ha : a ∈ openNumerators q) :
    (n:ℝ) * ‖oddOrbitLimit q a‖^4 ≤ AliasPack.prim q 2 := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  let g (i : ℕ) : ℕ := ((a : ZMod q) * 2^i).val
  have hu := (ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2
  have htwo : IsUnit (2 : ZMod q) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr ho)
  have hinj : Set.InjOn g (range n : Finset ℕ) := by
    intro i hi j hj h
    have he := congrArg (fun y : ℕ => (y : ZMod q)) h
    simp only [g, ZMod.natCast_zmod_val] at he
    exact pow_injOn_Iio_orderOf
      (show i < orderOf (2 : ZMod q) from (mem_range.mp hi).trans_eq hn.symm)
      (show j < orderOf (2 : ZMod q) from (mem_range.mp hj).trans_eq hn.symm)
      (hu.mul_left_cancel he)
  have hsub : (range n).image g ⊆ openNumerators q := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), (ZMod.isUnit_iff_coprime _ q).mp ?_⟩
    rw [show g i = ((a : ZMod q) * 2^i).val from rfl, ZMod.natCast_zmod_val]
    exact hu.mul (htwo.pow i)
  calc
    _ = ∑ _i ∈ range n, ‖oddOrbitLimit q a‖ ^ 4 := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ = ∑ b ∈ (range n).image g, ‖oddOrbitLimit q b‖ ^ 4 := by
      rw [sum_image hinj]
      exact sum_congr rfl fun i _ => by rw [show g i = ((a : ZMod q) * 2^i).val from rfl,
        orbit_shift ho hn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

private theorem quot_round (a b : ℕ) (hb : 0 < b) :
    (a:ℝ) / b ≤ ((a / b + 1 : ℕ):ℝ) := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < b)).mpr
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem young_le {q n m : ℕ} {y : ℝ} (hn : 0 < n)
    (hy : y^2 ≤ (m:ℝ) / 10^9 * q / n^2) :
    y ≤ (young q n m : ℝ) / 10^9 := by
  have hb : y^2 ≤ ((m*q/n^2+1:ℕ):ℝ) / 10^9 := calc
    _ ≤ _ := hy
    _ = ((m*q:ℕ):ℝ) / ((n^2:ℕ):ℝ) / 10^9 := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (quot_round _ _ (by positivity)) (by positivity)
  unfold young
  dsimp only
  rw [Nat.cast_min, Nat.cast_min, ← min_div_div_right (show (0:ℝ) ≤ 10^9 by norm_num),
    ← min_div_div_right (show (0:ℝ) ≤ 10^9 by norm_num)]
  push_cast at hb ⊢
  refine le_min ?_ (le_min ?_ ?_)
  · linarith [sq_nonneg (y-1/2)]
  · linarith [sq_nonneg (y-1/4)]
  · linarith [sq_nonneg (y-1/8)]

private theorem point_le {q n m a : ℕ} (ho : Odd q) (hn : tailOrder q = n)
    (h₂ : (n:ℝ) * (AliasPack.prim q 2 / q) ≤ (m:ℝ) / 10^9)
    (ha : a ∈ openNumerators q) :
    ‖oddOrbitLimit q a‖^2 ≤ (point q n m:ℝ) / 10^9 := by
  have hn' := (tailOrder_pos ho).trans_eq hn
  have hq := ho.pos
  unfold point
  rw [Nat.cast_min, ← min_div_div_right (show (0:ℝ) ≤ 10^9 by norm_num)]
  refine le_min ((AliasPack.point_bound ho hn ha).trans ?_) (young_le hn' ?_)
  · calc
      _ = ((10^9*q : ℕ):ℝ) / ((n^2:ℕ):ℝ) / 10^9 := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right (quot_round _ _ (by positivity)) (by positivity)
  · rw [← pow_mul]
    have hp := prim_fourth_point ho hn ha
    have h₂' : (n:ℝ) * AliasPack.prim q 2 ≤ (m:ℝ) / 10^9 * q := by
      rw [← mul_div_assoc] at h₂
      exact (div_le_iff₀ (by positivity : 0 < (q:ℝ))).mp h₂
    rw [le_div_iff₀ (by positivity), mul_comm, pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans h₂'

theorem prim_three {q n m : ℕ} (ho : Odd q) (hn : tailOrder q = n)
    (h₂ : (n:ℝ) * (AliasPack.prim q 2 / q) ≤ (m:ℝ) / 10^9) :
    (n:ℝ) * (AliasPack.prim q 3 / q) ≤ ((m * point q n m / 10^9 + 1 : ℕ):ℝ) / 10^9 := by
  have hs : AliasPack.prim q 3 ≤ AliasPack.prim q 2 * ((point q n m : ℝ) / 10^9) := by
    rw [AliasPack.prim, AliasPack.prim, sum_mul]
    apply sum_le_sum
    intro a ha
    rw [show 2 * 3 = 2 * 2 + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (point_le ho hn h₂ ha) (by positivity)
  calc
    _ ≤ (n:ℝ) * ((AliasPack.prim q 2 * ((point q n m : ℝ) / 10^9)) / q) := by gcongr
    _ = (n:ℝ) * (AliasPack.prim q 2 / q) * ((point q n m : ℝ) / 10^9) := by ring
    _ ≤ (m:ℝ) / 10^9 * ((point q n m : ℝ) / 10^9) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = ((m * point q n m : ℕ):ℝ) / ((10^9:ℕ):ℝ) / 10^9 := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (quot_round _ _ (by positivity)) (by positivity)

end GBLin.Alias.Mid

end

/- AliasTailMidProject -/
section

/-! Divisor projection for the middle range. The exact branch specializes
the divisor identity in AliasPackScaled. The prime estimate extends the
fourth-moment argument of AliasTailGain to the higher even moments. -/

namespace GBLin.Alias.Mid
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuResidueLimits

private theorem raw_scaled {v j : ℕ} (hg : AliasPack.good v = true)
    (hf : AliasPack.ord v ≤ 160) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    AliasPack.raw v j * (AliasPack.ord v:ℝ)^(2*j) = (AliasPack.rhs v j:ℝ) := by
  have hv := ((AliasPack.good_iff v).mp hg).2.1
  rw [AliasPack.raw_eq_sum hv, sum_mul, AliasPack.rhs,
    ← List.sum_toFinset _ (AliasPack.divs_nodup hg), AliasPack.divs_eq hg, Nat.cast_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hg',hd⟩ := AliasPack.good_dvd hg (Nat.mem_divisors.mp ha).1
  have hf' := (Nat.le_of_dvd (AliasPack.ord_positive hg) hd).trans hf
  have he : (AliasPack.ord v:ℝ) =
      ((AliasPack.ord v / AliasPack.ord a : ℕ):ℝ) * (AliasPack.ord a:ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  rw [Nat.cast_mul, Nat.cast_pow, ← AliasPack.prim_scaled hg' hf' (by omega) hj']
  conv => lhs; rw [he, mul_pow]
  ring

private theorem rounded (a b : ℕ) (hb : 0 < b) :
    (a:ℝ) / b ≤ ((10^9 * a / b + 1 : ℕ):ℝ) / 10^9 := by
  apply (div_le_div_iff₀ (by positivity : (0:ℝ) < b) (by norm_num : (0:ℝ) < 10^9)).mpr
  rw [mul_comm, mul_comm _ (b:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ (10^9 * a) hb).le

private theorem trivial_bound {v j : ℕ} (hv : Odd v) (hj : 2 ≤ j) :
    (tailOrder v:ℝ) * (AliasPack.raw v j / v) ≤ ((10^9:ℕ):ℝ) / 10^9 := by
  have hm : AliasPack.raw v j ≤ AliasPack.raw v 1 := by
    refine sum_le_sum fun a _ => ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) (oddOrbitLimit_stationary v a).1
      (by omega)
  have hp : (0:ℝ) < v := by exact_mod_cast hv.pos
  have ht : (0:ℝ) < tailOrder v := by exact_mod_cast tailOrder_pos hv
  rw [AliasPack.raw_one hv (h := tailOrder v) rfl] at hm
  calc
    _ ≤ (tailOrder v:ℝ) * (((v:ℝ)/tailOrder v) / v) := by gcongr
    _ = _ := by push_cast; field_simp; norm_num

private theorem table_bound {v j : ℕ} (hv : Odd v) (hg : AliasPack.good v = true)
    (hf : AliasPack.ord v ≤ 160) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (tailOrder v:ℝ) * (AliasPack.raw v j / v) ≤
      ((10^9 * AliasPack.rhs v j / (v * AliasPack.ord v^(2*j-1)) + 1:ℕ):ℝ) / 10^9 := by
  have h := AliasPack.ord_positive hg
  have hv' := hv.pos
  have hpow : (AliasPack.ord v:ℝ)^(2*j) =
      (AliasPack.ord v:ℝ)^(2*j-1) * AliasPack.ord v := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*j)]
  refine le_trans ?_ (rounded _ _ (by positivity))
  rw [tailOrder, AliasPack.ord_eq hg, ← raw_scaled hg hf hj hj', Nat.cast_mul,
    Nat.cast_pow, hpow]
  field_simp
  exact le_rfl

private theorem prim_one (j : ℕ) : AliasPack.prim 1 j = 1 := by
  have he : openNumerators 1 = {0} := by decide
  simp [AliasPack.prim, he, oddOrbitLimit_one]

private theorem prime_bound {v j : ℕ} (hv : Odd v) (hp : v.Prime) (hj : 2 ≤ j)
    (hg : AliasPack.good v = true) :
    (tailOrder v:ℝ) * (AliasPack.raw v j / v) ≤
      ((10^9 * AliasPack.ord v / v +
        10^9 * v^(j-1) / AliasPack.ord v^(2*(j-1)) + 2 : ℕ):ℝ) / 10^9 := by
  have hv' := hv.pos
  have ht := AliasPack.ord_positive hg
  have hb : AliasPack.prim v j ≤ (v:ℝ) / AliasPack.ord v *
      ((v:ℝ) / (AliasPack.ord v:ℝ)^2)^(j-1) := by
    have h := AliasPack.prim_bound hv (AliasPack.ord_eq hg) (j-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
  rw [AliasPack.raw_eq_sum hv, hp.divisors, sum_pair hp.ne_one.symm, prim_one, tailOrder,
    AliasPack.ord_eq hg]
  calc
    _ ≤ (AliasPack.ord v:ℝ) * ((1 + (v:ℝ) / AliasPack.ord v *
          ((v:ℝ) / (AliasPack.ord v:ℝ)^2)^(j-1)) / v) := by gcongr
    _ = (AliasPack.ord v:ℝ) / v +
        ((v^(j-1):ℕ):ℝ) / ((AliasPack.ord v^(2*(j-1)):ℕ):ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, div_pow, ← pow_mul]
      field_simp
    _ ≤ _ := by
      have hr := add_le_add (rounded (AliasPack.ord v) v hv')
        (rounded (v^(j-1)) (AliasPack.ord v^(2*(j-1))) (by positivity))
      refine hr.trans_eq ?_
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring

theorem proj_bound {v j : ℕ} (hv : Odd v) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (tailOrder v:ℝ) * (AliasPack.raw v j / v) ≤ (proj v j:ℝ) / 10^9 := by
  have h1 := trivial_bound hv hj
  unfold proj
  split
  · exact h1
  split
  · rename_i hg
    dsimp only
    split
    · rename_i hf
      exact table_bound hv hg hf hj hj'
    split
    · rename_i ht
      have hp : v.Prime := (Nat.totient_eq_iff_prime hv.pos).mp
        ((AliasPack.tot_eq hg).trans (beq_iff_eq.mp ht))
      rw [min_def]
      split
      · exact h1
      · exact prime_bound hv hp hj hg
    · exact h1
  · exact h1

private theorem raw_diff {v q : ℕ} (ho : Odd q) (h : v ∣ q) (hvq : v < q) (j : ℕ) :
    AliasPack.prim q j + AliasPack.raw v j ≤ AliasPack.raw q j := by
  have hnot : q ∉ v.divisors :=
    fun he => hvq.not_ge (Nat.le_of_dvd (ho.of_dvd_nat h).pos (Nat.mem_divisors.mp he).1)
  rw [AliasPack.raw_eq_sum ho, AliasPack.raw_eq_sum (ho.of_dvd_nat h), ← sum_insert (f := fun a => AliasPack.prim a j) hnot]
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    refine Nat.mem_divisors.mpr ⟨?_, ho.pos.ne'⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact dvd_refl _
    · exact dvd_trans (Nat.mem_divisors.mp ha).1 h
  · exact fun a _ _ => AliasPack.prim_nonneg a j

theorem proj_prim {v q j : ℕ} (ho : Odd q) (h : v ∣ q) (hvq : v < q)
    (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (tailOrder q:ℝ) * (AliasPack.prim q j / q) ≤
      (proj v j:ℝ) / 10^9 * (1 - (tailOrder q:ℝ) * v / (q*(tailOrder v:ℝ))) := by
  have hv := ho.of_dvd_nat h
  have hv' := hv.pos
  have hq := ho.pos
  have ht := tailOrder_pos hv
  have hr : (tailOrder q:ℝ) * (AliasPack.raw q j / q) ≤
      (tailOrder v:ℝ) * (AliasPack.raw v j / v) := by
    have he := tail_raw_reduction_pow ho h (j-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at he
  have hle : (tailOrder q:ℝ) * (AliasPack.prim q j / q) ≤
      (tailOrder v:ℝ) * (AliasPack.raw v j / v) *
        (1 - (tailOrder q:ℝ) * v / (q*(tailOrder v:ℝ))) := by
    have hdiff := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (raw_diff ho h hvq j) (Nat.cast_nonneg (α:=ℝ) q))
      (Nat.cast_nonneg (α:=ℝ) (tailOrder q))
    rw [add_div, mul_add] at hdiff
    refine (le_sub_iff_add_le.mpr (hdiff.trans hr)).trans_eq ?_
    field_simp
  have hraw : 0 < AliasPack.raw v j := by
    rw [AliasPack.raw_eq_sum hv]
    have hm : 1 ∈ v.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hv'.ne'⟩
    exact lt_of_lt_of_le (by rw [prim_one]; norm_num : 0 < AliasPack.prim 1 j)
      (single_le_sum (f := fun a => AliasPack.prim a j)
        (fun a _ => AliasPack.prim_nonneg a _) hm)
  have hz : 0 ≤ (tailOrder q:ℝ) * (AliasPack.prim q j / q) :=
    mul_nonneg (by positivity) (div_nonneg (AliasPack.prim_nonneg _ _) (by positivity))
  have hfactor := nonneg_of_mul_nonneg_right (hz.trans hle) (by positivity)
  exact hle.trans (mul_le_mul_of_nonneg_right (proj_bound hv hj hj') hfactor)

end GBLin.Alias.Mid

end

/- AliasTailMidLevels -/
section

/-! Upper bounds for both terminal levels in the binary-order tree.
For a strict descendant we keep the complete moments at the pivot. For the
base modulus we sharpen two separate estimates by subtracting the
zero frequency or the contribution of a proper divisor. -/

namespace GBLin.Alias.Mid
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuResidueLimits

private theorem upper (a b : ℕ) (hb : 0 < b) :
    (a:ℝ) / b ≤ ((a / b + 1 : ℕ):ℝ) := by
  apply (div_le_iff₀' (by positivity : (0:ℝ) < b)).mpr
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem sub_bound (a b : ℕ) :
    (a:ℝ) - b ≤ ((a - b : ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : a ≤ a-b+b)

private theorem capped {x : ℝ} {a b : ℕ} (ha : x ≤ (a:ℝ) / 10^9) (hb : x ≤ (b:ℝ) / 10^9) :
    x ≤ (min a b : ℕ) / (10^9:ℝ) := by
  rw [Nat.cast_min, ← min_div_div_right (show (0:ℝ) ≤ 10^9 by norm_num)]
  exact le_min ha hb

private theorem pivot_spec (q w : ℕ) : pivot q w ∣ q ∧ AliasPack.good (pivot q w) = true := by
  unfold pivot
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨Nat.dvd_of_mod_eq_zero h.1.2, h.2⟩
  · exact ⟨one_dvd _, (AliasPack.good_iff 1).mpr ⟨by decide, odd_one, squarefree_one⟩⟩

private theorem prim_raw (k j : ℕ) : AliasPack.prim k j ≤ AliasPack.raw k j :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

private theorem raw_proj {k n v j : ℕ} (ho : Odd k) (hn : tailOrder k = n)
    (hv : v ∣ k) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (n:ℝ) * (AliasPack.raw k j / k) ≤ (proj v j : ℝ) / 10^9 := by
  have he := tail_raw_reduction_pow ho hv (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j), hn] at he
  exact he.trans (proj_bound (ho.of_dvd_nat hv) hj hj')

private theorem scale_short {k n j a b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (hr : AliasPack.raw k j ≤ (k:ℝ) * a / b) :
    (n:ℝ) * (AliasPack.raw k j / k) ≤ ((10^9 * a * n / b + 1 : ℕ):ℝ) / 10^9 := by
  calc
    _ ≤ (n:ℝ) * (((k:ℝ) * a / b) / k) := by gcongr
    _ = ((10^9 * a * n : ℕ):ℝ) / b / 10^9 := by push_cast; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (upper _ _ hb) (by positivity)

private theorem short_bound {k q n j : ℕ} (ho : Odd k) (hn : tailOrder k = n)
    (hq : 16384 ≤ q) (h : q ≤ k) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (n:ℝ) * (AliasPack.raw k j / k) ≤ (short q n j : ℝ) / 10^9 := by
  have hq' : q ≠ 0 := by omega
  have hm := (Nat.le_log2 hq').mpr (show 2^14 ≤ q from hq)
  have hh := (Nat.log2_self_le hq').trans h
  unfold short
  dsimp only
  apply capped
  · have he := raw_proj ho hn (one_dvd k) hj hj'
    have h₁ : proj 1 j = 10^9 := by
      unfold proj
      rw [ite_eq_left (by decide : ((1:ℕ) == 1) = true)]
    rwa [h₁] at he
  rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
  · simp only [beq_self_eq_true, ite_true]
    apply scale_short ho.pos (by positivity)
    push_cast
    exact raw_short_two ho (by omega) hh
  · rw [ite_eq_right (by decide : ¬ ((3:ℕ) == 2) = true)]
    have hm' : 12 ≤ q.log2-1 := by omega
    have he : 2^(q.log2-1) * 2 ≤ k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q.log2)]
      exact hh
    apply scale_short ho.pos (pow_pos (by omega) 3)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact raw_short_three ho hm' he

private theorem prim_plus_one {q : ℕ} (ho : Odd q) (hq : 1 < q) (j : ℕ) :
    AliasPack.prim q j + 1 ≤ AliasPack.raw q j := by
  have h₁ : AliasPack.prim 1 j = 1 := by
    have he : openNumerators 1 = {0} := by decide
    simp [AliasPack.prim, he, oddOrbitLimit_one]
  rw [AliasPack.raw_eq_sum ho, ← h₁, ← sum_pair (f := fun d => AliasPack.prim d j) hq.ne']
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    refine Nat.mem_divisors.mpr ⟨?_,ho.pos.ne'⟩
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp
  · exact fun a _ _ => AliasPack.prim_nonneg _ _

private theorem short_prim {q n j : ℕ} (ho : Odd q) (hn : tailOrder q = n)
    (hq : 16384 ≤ q) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (n:ℝ) * (AliasPack.prim q j / q) ≤ ((short q n j - 10^9 * n / q:ℕ):ℝ) / 10^9 := by
  have hq' := ho.pos
  have h₁ := short_bound ho hn hq le_rfl hj hj'
  have h₂ : (n:ℝ) * (AliasPack.prim q j / q) + (n:ℝ) / q ≤ (short q n j : ℝ) / 10^9 := by
    refine le_trans ?_ h₁
    calc
      _ = (n:ℝ) * ((AliasPack.prim q j + 1) / q) := by ring
      _ ≤ _ := by gcongr; exact prim_plus_one ho (by omega) j
  have h₃ : ((10^9 * n / q : ℕ):ℝ) * q ≤ 10^9 * (n:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (10^9 * n) q
  have h₄ : ((10^9 * n / q : ℕ):ℝ) / 10^9 ≤ (n:ℝ) / q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (n:ℝ)]
    exact h₃
  refine le_trans ?_ (div_le_div_of_nonneg_right (sub_bound _ _) (by positivity))
  rw [sub_div]
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl h₄).trans h₂)

private theorem round_project (p x y : ℕ) (hy : 0 < y) :
    (p:ℝ) / 10^9 * (1 - (x:ℝ)/y) ≤ ((p * (y-x) / y + 1 : ℕ):ℝ) / 10^9 := by
  have he : (1:ℝ) - (x:ℝ)/y ≤ ((y-x:ℕ):ℝ) / y := by
    rw [← div_self (by positivity : (y:ℝ) ≠ 0), ← sub_div]
    exact div_le_div_of_nonneg_right (sub_bound _ _) (by positivity)
  calc
    _ ≤ (p:ℝ) / 10^9 * (((y-x:ℕ):ℝ)/y) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((p * (y-x):ℕ):ℝ) / y / 10^9 := by rw [Nat.cast_mul]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (upper _ _ hy) (by positivity)

private theorem projected_bound {q v n j : ℕ} (ho : Odd q) (hn : tailOrder q = n)
    (hq : 16384 ≤ q) (hv : v ∣ q) (hg : AliasPack.good v = true)
    (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (n:ℝ) * (AliasPack.prim q j / q) ≤ (projected q n v j : ℝ) / 10^9 := by
  have hlt := ((AliasPack.good_iff v).mp hg).1.trans_le hq
  have hb := proj_prim ho hv hlt hj hj'
  rw [hn, show tailOrder v = _ from AliasPack.ord_eq hg,
    ← Nat.cast_mul, ← Nat.cast_mul] at hb
  unfold projected
  dsimp only
  exact capped (short_prim ho hn hq hj hj')
    (hb.trans (round_project _ _ _ (Nat.mul_pos ho.pos (AliasPack.ord_positive hg))))

private theorem two_bound {q v n : ℕ} (ho : Odd q) (hn : tailOrder q = n)
    (hq : 16384 ≤ q) (hv : v ∣ q) (hg : AliasPack.good v = true) :
    (n:ℝ) * (AliasPack.prim q 2 / q) ≤ (two q n v : ℝ) / 10^9 := by
  have hq' := ho.pos
  have hn' := (tailOrder_pos ho).trans_eq hn
  unfold two
  refine capped ?_ (projected_bound ho hn hq hv hg le_rfl (by decide))
  have h₂ : AliasPack.prim q 2 ≤ (q:ℝ) / n * ((q:ℝ)/(n:ℝ)^2) := by
    simpa only [pow_one] using AliasPack.prim_bound ho hn 1
  calc
    _ ≤ (n:ℝ) * (((q:ℝ) / n * ((q:ℝ)/(n:ℝ)^2)) / q) := by gcongr
    _ = ((10^9*q:ℕ):ℝ) / ((n^2:ℕ):ℝ) / 10^9 := by push_cast; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (upper _ _ (by positivity)) (by positivity)

private theorem level_bound {k n a b : ℕ} (ho : Odd k) (hn : tailOrder k = n)
    (ha : (n:ℝ) * (AliasPack.prim k 2 / k) ≤ (a:ℝ) / 10^9)
    (hb : (n:ℝ) * (AliasPack.prim k 3 / k) ≤ (b:ℝ) / 10^9) :
    AliasPack.g k ≤ tailWeight k * ((level a b : ℝ) / ((n:ℝ)*20000*10^9)) := by
  have hn' := (tailOrder_pos ho).trans_eq hn
  have hk := ho.pos
  have h₁ : (n:ℝ) * (AliasPack.prim k 1 / k) ≤ 1 := by
    have hp := prim_raw k 1
    rw [AliasPack.raw_one ho hn] at hp
    calc
      _ ≤ (n:ℝ) * (((k:ℝ)/n)/k) := by gcongr
      _ = 1 := by field_simp
  have hw := tailWeight_nonneg k
  calc
    _ = tailWeight k * ((7 * ((n:ℝ) * (AliasPack.prim k 1 / k)) +
        4700 * ((n:ℝ) * (AliasPack.prim k 2 / k)) + 90000 * ((n:ℝ) * (AliasPack.prim k 3 / k))) /
          ((n:ℝ)*20000)) := by
      rw [AliasPack.g, tailWeight]
      have ht := Nat.totient_pos.mpr hk
      field_simp
    _ ≤ tailWeight k * ((7 * 1 + 4700 * ((a:ℝ) / 10^9) + 90000 * ((b:ℝ) / 10^9)) /
        ((n:ℝ)*20000)) := by gcongr
    _ = _ := by unfold level; push_cast; ring

private theorem sup_moment {n q k j : ℕ} (ho : Odd k) (hn : tailOrder k = n)
    (hq : 16384 ≤ q) (h : q ∣ k) (w : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (n:ℝ) * (AliasPack.prim k j / k) ≤
      ((min (short q n j) (proj (pivot q w) j) : ℕ):ℝ) / 10^9 := by
  have hv := dvd_trans (pivot_spec q w).1 h
  calc
    _ ≤ (n:ℝ) * (AliasPack.raw k j / k) := by gcongr; exact prim_raw k j
    _ ≤ _ := capped (short_bound ho hn hq (Nat.le_of_dvd ho.pos h) hj hj')
      (raw_proj ho hn hv hj hj')

theorem sup_bound {n q k : ℕ} (ho : Odd k) (hn : tailOrder k = n)
    (hq : 16384 ≤ q) (h : q ∣ k) (w : ℕ) :
    AliasPack.g k ≤ tailWeight k *
      ((supLevel q n (pivot q w) : ℝ) / ((n:ℝ)*20000*10^9)) := by
  unfold supLevel
  exact level_bound ho hn (sup_moment ho hn hq h w le_rfl (by decide))
    (sup_moment ho hn hq h w (by decide) le_rfl)

theorem base_bound {n q : ℕ} (ho : Odd q) (hn : tailOrder q = n)
    (hq : 16384 ≤ q) (w : ℕ) :
    AliasPack.g q ≤ tailWeight q *
      ((baseLevel q n (pivot q w) : ℝ) / ((n:ℝ)*20000*10^9)) := by
  obtain ⟨hv,hg⟩ := pivot_spec q w
  have h₂ := two_bound ho hn hq hv hg
  have h₃ := projected_bound ho hn hq hv hg (by decide : 2 ≤ 3) le_rfl
  exact level_bound ho hn h₂ (capped h₃ (prim_three ho hn h₂))

end GBLin.Alias.Mid

end

/- AliasTailMidTree -/
section

/-! The upper bound is valid for every bit stream. At a stop, single out
the current denominator, and charge the remaining ones at the coarser
projection rate. At a split, partition the set by the next prime. -/

namespace GBLin.Alias.Mid
open Finset

variable {n q : ℕ} {xs : Nodes}

private theorem terminal_bound (hn : 0 < n) (h : Valid n q xs)
    (S : Finset ℕ) (hS : ∀ k ∈ S, Odd k ∧ tailOrder k = n ∧ 16384 ≤ k)
    (hf : ∀ k ∈ S, Fits q xs k) (hq : 16384 ≤ q) (w : ℕ) :
    10^14 * (∑ k ∈ S, AliasPack.g k) ≤ terminal n q q.totient (tailOrder q) w xs := by
  let b := if tailOrder q == n then baseLevel q n (pivot q w) else 0
  let s := supLevel q n (pivot q w)
  let r := (n:ℝ)*20000*10^9
  have hd : 0 < q.totient := Nat.totient_pos.mpr h.odd.pos
  have hb : 0 ≤ tailWeight q * ((b:ℝ) / r) :=
    mul_nonneg (tailWeight_nonneg q) (by dsimp [r]; positivity)
  have hbase : (∑ k ∈ S, AliasPack.g k) ≤
      tailWeight q * ((b:ℝ) / r) + ∑ k ∈ S.erase q, AliasPack.g k := by
    by_cases hq' : q ∈ S
    · rw [← add_sum_erase S _ hq']
      have he := (hS q hq').2.1
      simp only [b,he,beq_self_eq_true,ite_true]
      exact add_le_add_left (base_bound h.odd he hq w) _
    · rw [erase_eq_of_notMem hq']
      exact le_add_of_nonneg_left hb
  have hrest : (∑ k ∈ S.erase q, AliasPack.g k) ≤
      tailWeight q * ((mass xs - 10^14:ℕ):ℝ) / 10^14 * (s/r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.extra_weight S hf)
      (by dsimp [r]; positivity : 0 ≤ (s:ℝ)/r))
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    have hk' := (mem_erase.mp hk).2
    exact sup_bound (hS k hk').1 (hS k hk').2.1 hq (hf k hk').1 w
  refine le_trans (mul_le_mul_of_nonneg_left
    (hbase.trans (add_le_add_right hrest _)) (by norm_num : (0:ℝ) ≤ 10^14)) ?_
  refine le_trans ?_ (div_round (q * (b * 10^14 + s * (mass xs - 10^14)))
    (n * q.totient^2 * 20000 * 10^9) (by positivity))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,tailWeight,r]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

theorem tree_bound (hn : 0 < n) (h : Valid n q xs)
    (S : Finset ℕ) (hS : ∀ k ∈ S, Odd k ∧ tailOrder k = n ∧ 16384 ≤ k)
    (hf : ∀ k ∈ S, Fits q xs k) (w : ℕ) :
    10^14 * (∑ k ∈ S, AliasPack.g k) ≤ (tree n q q.totient (tailOrder q) w xs).1 := by
  induction xs generalizing q S w with
  | nil =>
    rcases S.eq_empty_or_nonempty with hs|⟨k,hk⟩
    · simp only [hs,sum_empty,mul_zero,Nat.cast_nonneg]
    have he := (hf k hk).nil
    subst k
    obtain ⟨_,ht,hq⟩ := hS q hk
    have hh : ((tailOrder q == n) && Nat.ble 16384 q) = true :=
      by rw [Bool.and_eq_true,beq_iff_eq,Nat.ble_eq]; exact ⟨ht,hq⟩
    rw [tree,ite_eq_left hh]
    exact terminal_bound hn h S hS hf hq w
  | cons x xs ih =>
    rcases S.eq_empty_or_nonempty with hs|⟨k,hk⟩
    · simp only [hs,sum_empty,mul_zero,Nat.cast_nonneg]
    have he := h.closed (hf k hk) (hS k hk).2.1
    rw [tree,ite_eq_right (by simp only [he,bne_self_eq_false,Bool.false_eq_true,not_false_eq_true])]
    by_cases hh : (Nat.ble 16384 q && (w &&& 1) == 1) = true
    · rw [ite_eq_left hh]
      exact terminal_bound hn h S hS hf
        (by rw [Bool.and_eq_true,Nat.ble_eq] at hh; exact hh.1) w
    rw [ite_eq_right hh]
    dsimp only
    have hc := h.cop x (by simp)
    obtain ⟨hp,_,ho,_⟩ := h.data x (by simp)
    rw [← sum_filter_add_sum_filter_not S (fun k => x.1 ∣ k),add_comm,mul_add,Nat.cast_add]
    apply add_le_add
    · exact ih h.rest _ (fun k hk => hS k (mem_filter.mp hk).1)
        (fun k hk => (hf k (mem_filter.mp hk).1).left hp (mem_filter.mp hk).2) _
    · have hφ : (q * x.1).totient = q.totient * (x.1-1) := by
        rw [Nat.totient_mul hc,Nat.totient_prime hp]
      have hθ : tailOrder (q * x.1) = lc (tailOrder q) x.2 := by
        rw [tailOrder_mul hc,ho]; rfl
      rw [← hφ,← hθ]
      exact ih h.pick _ (fun k hk => hS k (mem_filter.mp hk).1)
        (fun k hk => (hf k (mem_filter.mp hk).1).right hc (mem_filter.mp hk).2) _

end GBLin.Alias.Mid

end

/- AliasTailMidSlice -/
section

/-! Turn an integer computation on an interval of orders into an upper
bound for any real contributions dominated by the choice-independent cost. -/
namespace GBLin.Alias.Mid
open Finset

def word (data n : ℕ) :=
  let y := data >>> (18 * ((n-1) % 16))
  let a := y &&& 262143
  let b := (y >>> 18) &&& 262143
  ((data >>> (306+a)) &&& ((1 <<< (b-a)) - 1))

def sample (data : ℕ → ℕ) (a k : ℕ) :=
  ((List.range k).map fun i => score (a+1+i) (word (data (a+1+i)) (a+1+i))).sum

def Cert (a b c : ℕ) : Prop :=
  ∀ F : ℕ → ℝ, (∀ n ∈ Ioc a b, ∀ w, F n ≤ score n w) → (∑ n ∈ Ioc a b, F n) ≤ c

theorem certify {data : ℕ → ℕ} {a k c : ℕ} (h : sample data a k = c) :
    Cert a (a+k) c := by
  intro F hF
  rw [← h,sample, ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]
  have he : Ioc a (a+k) = (range k).image (fun i => a+1+i) := by
    ext n
    simp only [mem_Ioc,mem_image,mem_range]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨n-(a+1),by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [he,sum_image]
  · exact sum_le_sum fun i hi => hF _ (mem_Ioc.mpr (by have := mem_range.mp hi; omega)) _
  · exact fun _ _ _ _ h => Nat.add_left_cancel h

theorem Cert.join {a b c x y : ℕ} (h : Cert a b x) (g : Cert b c y)
    (hab : a ≤ b := by decide) (hbc : b ≤ c := by decide) :
    Cert a c (x+y) := by
  intro F hF
  have hs : Ioc a c = Ioc a b ∪ Ioc b c := by ext; simp only [mem_Ioc,mem_union]; omega
  have hd : Disjoint (Ioc a b) (Ioc b c) := by
    rw [disjoint_left]
    exact fun _ h₁ h₂ => (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
  rw [hs,sum_union hd,Nat.cast_add]
  refine add_le_add (h F fun n hn => hF n ?_) (g F fun n hn => hF n ?_)
  · exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hbc⟩
  · exact mem_Ioc.mpr ⟨hab.trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩

end GBLin.Alias.Mid

end

/- AliasTailMidComplete -/
section

/-! Group the denominators by order. At the root of each tree take all
known prime factors of the corresponding Mersenne number. -/

namespace GBLin.Alias.Mid
open Finset

private theorem map_self (l : List ℕ) : (l.map (fun x => x)) = l := List.map_id l

private theorem nodes_perm (n : ℕ) :
    ((nodes n).map Prod.fst).Perm ((divs n).flatMap OrderData.bucket) := by
  unfold nodes
  refine (List.Perm.map Prod.fst (List.perm_insertionSort _ _)).trans ?_
  simp only [List.map_flatMap,List.map_map,Function.comp_def,map_self,List.Perm.refl]

private theorem nodes_valid (v : OrderData.Verified) {n : ℕ} (hn : 0 < n) (h : n ≤ 150000) :
    Valid n 1 (nodes n) := by
  refine ⟨(nodes_perm n).nodup_iff.mpr (v.flat_nodup hn h),?_,fun _ _ => Nat.coprime_one_left _,
    odd_one,?_⟩
  · intro x hx
    rw [nodes,List.mem_insertionSort,List.mem_flatMap] at hx
    obtain ⟨d,hd,hx⟩ := hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hd' := List.mem_toFinset.mpr hd
    rw [divs_eq hn h] at hd'
    have hdv := (Nat.mem_divisors.mp hd').1
    obtain ⟨hk,he⟩ := (v.mem (Nat.pos_of_mem_divisors hd') ((Nat.le_of_dvd hn hdv).trans h)).mp hp
    obtain ⟨_,hp',ho⟩ := mem_knownPrimes.mp hk
    exact ⟨hp',ho,he,hdv⟩
  · rw [tailOrder_dvd_iff]
    exact one_dvd _

private theorem fits_root (v : OrderData.Verified) {n : ℕ} (hn : 0 < n) (h : n ≤ 150000)
    {q : ℕ} (hoq : Odd q) (hs : Squarefree q) (he : tailOrder q = n) (hk : tailKnown q) :
    Fits 1 (nodes n) q := by
  refine ⟨one_dvd _,?_⟩
  rw [one_mul,modulus,(nodes_perm n).prod_eq]
  have hp := List.prod_toFinset (fun p : ℕ => p) (v.flat_nodup hn h)
  rw [v.flat_eq hn h,map_self] at hp
  rw [← hp,← Nat.prod_primeFactors_of_squarefree hs]
  apply prod_dvd_prod_of_subset
  intro p hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have ho : Odd p := hoq.of_dvd_nat hd
  exact mem_filter.mpr ⟨mem_knownPrimes.mpr ⟨hk p hq,Nat.prime_of_mem_primeFactors hq,ho⟩,
    (tailOrder_dvd hd).trans (dvd_of_eq he)⟩

theorem low_of_cert (v : OrderData.Verified) (hcert : Cert 0 10000 33794042345)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 16384 ≤ q) (ht : ∀ q ∈ S, tailOrder q ≤ 10000)
    (hk : ∀ q ∈ S, tailKnown q) :
    (∑ q ∈ S, AliasPack.g q) ≤ 0.000338 := by
  have hmap (q : ℕ) (hq : q ∈ S) : tailOrder q ∈ Ioc 0 10000 :=
    mem_Ioc.mpr ⟨tailOrder_pos (hS q hq).1,ht q hq⟩
  let F (n : ℕ) := (10:ℝ)^14 * ∑ q ∈ S.filter (fun q => tailOrder q = n), AliasPack.g q
  have hF (n : ℕ) (hn' : n ∈ Ioc 0 10000) (w : ℕ) : F n ≤ score n w := by
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn'
    have hh : n ≤ 150000 := by omega
    have he := tree_bound hn (nodes_valid v hn hh) (S.filter (fun q => tailOrder q = n))
      (fun q hq => ⟨(hS q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2,
        hmin q (mem_filter.mp hq).1⟩)
      (fun q hq => fits_root v hn hh (hS q (mem_filter.mp hq).1).1 (hS q (mem_filter.mp hq).1).2 (mem_filter.mp hq).2
        (hk q (mem_filter.mp hq).1)) w
    have ht1 : tailOrder 1 = 1 := Nat.eq_one_of_dvd_one ((tailOrder_dvd_iff 1 1).mpr (one_dvd _))
    rwa [ht1,Nat.totient_one] at he
  have hh := hcert F hF
  unfold F at hh
  rw [← mul_sum,sum_fiberwise_of_maps_to hmap] at hh
  exact le_of_mul_le_mul_left (hh.trans (by norm_num)) (by norm_num : (0:ℝ) < 10^14)

end GBLin.Alias.Mid

namespace GBLin.Alias
open Finset

theorem tail_known_of (v : OrderData.Verified) (hcert : Mid.Cert 0 10000 33794042345)
    (hK : (∑ n ∈ Icc 10001 150000, A n / (n:ℝ)) ≤ 0.000078)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 16384 ≤ q) (ht : ∀ q ∈ S, tailOrder q ≤ 150000)
    (hk : ∀ q ∈ S, tailKnown q) :
    (∑ q ∈ S, AliasPack.g q) ≤ 0.000532 := by
  rw [← sum_filter_add_sum_filter_not S (fun q => tailOrder q ≤ 10000)]
  have hlo := Mid.low_of_cert v hcert (S.filter (fun q => tailOrder q ≤ 10000))
    (fun q hq => hS q (mem_filter.mp hq).1) (fun q hq => hmin q (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2) (fun q hq => hk q (mem_filter.mp hq).1)
  have hhi := tail_known_high_of hK (S.filter (fun q => ¬ tailOrder q ≤ 10000))
    (fun q hq => hS q (mem_filter.mp hq).1) (fun q hq => hmin q (mem_filter.mp hq).1)
    (fun q hq => ht q (mem_filter.mp hq).1) (fun q hq => hk q (mem_filter.mp hq).1)
    (fun _ hq => lt_of_not_ge (mem_filter.mp hq).2)
  exact (add_le_add hlo hhi).trans (by norm_num)

end GBLin.Alias

end
