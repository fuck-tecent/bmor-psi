import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Groups
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Bridge
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights

section

/-!
Sparse walls and retained cells for the larger short-product cutoff.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 006, 008, 009 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open private Goldbach.Dyadic2k.HighModulus.r3_cells_mul from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part009

open scoped ArithmeticFunction.zeta

def r7Cut (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (58405/100000 : ℝ)⌋₊

def r7Short (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ r7Cut H then A n else 0, by simp⟩

def r7Long (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ r7Cut H then 0 else A n, by simp⟩

theorem r7Short_add_long (H : ℕ) (A : ArithmeticFunction ℝ) :
    r7Short H A + r7Long H A = A := by
  ext n
  rw [ArithmeticFunction.add_apply]
  change (if n ≤ r7Cut H then A n else 0) + (if n ≤ r7Cut H then 0 else A n) = A n
  by_cases h : n ≤ r7Cut H <;> simp [h]

def r7L (H : ℕ) := r7Short H log
def r7Z (H : ℕ) := r7Short H (ζ : ArithmeticFunction ℝ)
def r7Pair (H : ℕ) := r7L H * r3M H
def r7Quad (H : ℕ) := r7Pair H * (r7Z H * r3M H)
def r7PairClean (H : ℕ) := r3Clean H (r7L H) * r3Clean H (r3M H)
def r7QuadClean (H : ℕ) := r7PairClean H * (r3Clean H (r7Z H) * r3Clean H (r3M H))

theorem r7_pair_near {H : ℕ} (hh : 0 < H) :
    r3Near H (Real.log H) 1 (r7Pair H) (r7PairClean H) := by
  have h₀ := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hh)
  have h : r3Near H (Real.log H) 0 (r7L H) (r3Clean H (r7L H)) := by
    apply r3_clean_near h₀
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    change |if n ≤ r7Cut H then Real.log n else 0| ≤ Real.log H
    split
    · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp))]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    · rwa [abs_zero]
  simpa only [mul_one,r7Pair,r7PairClean] using h.mul (r3_m_near H)

theorem r7_quad_near {H : ℕ} (hh : 0 < H) :
    r3Near H (Real.log H) 3 (r7Quad H) (r7QuadClean H) := by
  have h : r3Near H 1 0 (r7Z H) (r3Clean H (r7Z H)) := by
    apply r3_clean_near zero_le_one
    intro n hn
    have hn' := (mem_Ioc.mp hn).1.ne'
    by_cases hn₀ : n ≤ r7Cut H <;> simp [r7Z,r7Short,hn₀,hn']
  simpa only [mul_one,r7Quad,r7QuadClean] using (r7_pair_near hh).mul (h.mul (r3_m_near H))

def r7Walls (H W : ℕ) : Finset ℕ :=
  r3Wall H W (r7Cut H) ∪ r3Wall H W (Nat.sqrt H)

theorem r7_walls_card (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ((r7Walls H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (abl_eventually_logPower_mul_le_rpow
    (P+2) (C := 2) (by norm_num) (η := 1/2) (by norm_num)), hL.eventually_ge_atTop 6,
    ht.eventually_gt_atTop 1] with H hH h6 hH'
  change 6 ≤ Real.log H at h6
  change 2*(Real.log H)^(P+2) ≤ (H:ℝ)^(1/2:ℝ) at hH
  have h1 : 1 ≤ Real.log H := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hρ : r3Rho H (P+2) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hC (C : ℕ) (hc : (H:ℝ)^(1/2:ℝ) < C + 1) : 1 ≤ r3Rho H (P+2) * C := by
    unfold r3Rho
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    linarith [one_le_pow₀ h1 (n := P+2)]
  have hc₁ := hC (r7Cut H) (lt_of_le_of_lt
    (Real.rpow_le_rpow_of_exponent_le hH'.le (show (1/2:ℝ) ≤ 58405/100000 by norm_num))
    (Nat.lt_floor_add_one _))
  have hc₂ := hC (Nat.sqrt H) (by
    rw [← Real.sqrt_eq_rpow]
    exact Real.real_sqrt_lt_nat_sqrt_succ)
  have hu : ((r7Walls H (P+2)).card:ℝ) ≤
      ((r3Wall H (P+2) (r7Cut H)).card:ℝ) + (r3Wall H (P+2) (Nat.sqrt H)).card := by
    unfold r7Walls
    exact_mod_cast card_union_le _ _
  refine (hu.trans (add_le_add (r3_wall_card_finite _ _ _ hρ hc₁)
    (r3_wall_card_finite _ _ _ hρ hc₂))).trans ?_
  unfold r3Rho
  rw [pow_add]
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H)
    (show 0 ≤ (Real.log H)^2 - 32 by nlinarith)]

variable {α β : Type}

structure Cover (H W b d : ℕ) (M : ℝ) (A : ArithmeticFunction ℝ) (x : R3Tiles α) : Prop where
  pos : 0 ≤ M
  mass : ∀ n ∈ Ico 1 H, ∑ i ∈ x.cells, |x.wt i n| ≤ M*(n.divisors.card:ℝ)^b
  agree : ∀ n ∈ Ico 1 H, n ∉ r7Walls H W → ∑ i ∈ x.cells, x.wt i n = A n
  band : ∀ i ∈ x.cells, ∀ n : ℕ, x.wt i n ≠ 0 → 1 ≤ x.base i ∧ x.base i ≤ n ∧
    (n:ℝ) ≤ (1+r3Rho H W)^d * x.base i

theorem r7_not_walls_dvd {H W n a : ℕ} (hn : n ∈ Ico 1 H)
    (hd : a ∣ n) (h : n ∉ r7Walls H W) : a ∉ r7Walls H W := by
  have hh (C : ℕ) (ha : a ∈ r3Wall H W C) : n ∈ r3Wall H W C := by
    obtain ⟨_,d,h₁,h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hn,d,Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors h₁).trans hd, by have := mem_Ico.mp hn; omega⟩,h₂⟩
  intro ha
  exact h (mem_union.mpr ((mem_union.mp ha).imp (hh _) (hh _)))

theorem Cover.join {H W i j a b : ℕ} {M N : ℝ} {A B : ArithmeticFunction ℝ}
    {x : R3Tiles α} {y : R3Tiles β}
    (hx : Cover H W i a M A x) (hy : Cover H W j b N B y) :
    Cover H W (i+j+1) (a+b) (M*N) (A*B) (x.join y) := by
  have hm := hx.pos
  have hk := hy.pos
  have hρ : 0 ≤ r3Rho H W := by
    have := Real.log_natCast_nonneg H
    unfold r3Rho; positivity
  refine ⟨mul_nonneg hm hk, ?_, ?_, ?_⟩
  · intro n hn
    simp only [R3Tiles.join,ArithmeticFunction.mul_apply]
    apply (sum_le_sum fun p _ => abs_sum_le_sum_abs _ _).trans
    rw [Goldbach.Dyadic2k.HighModulus.r3_cells_mul x y n (fun a => |a|) abs_mul]
    calc
      _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_tile_factors hn hp
        have ht (u k : ℕ) (hu : u ∣ n) : (u.divisors.card:ℝ)^k ≤ (n.divisors.card:ℝ)^k := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by have := mem_Ico.mp hn; omega : n ≠ 0) hu)
        exact mul_le_mul ((hx.mass _ h₃).trans (mul_le_mul_of_nonneg_left (ht _ i h₁) hm))
          ((hy.mass _ h₄).trans (mul_le_mul_of_nonneg_left (ht _ j h₂) hk))
          (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j)),
          sum_const,nsmul_eq_mul,pow_succ,pow_add]
        ring
  · intro n hn hn'
    simp only [R3Tiles.join,ArithmeticFunction.mul_apply]
    refine (Goldbach.Dyadic2k.HighModulus.r3_cells_mul x y n id (fun _ _ => rfl)).trans ?_
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_tile_factors hn hp
    exact congrArg₂ (· * ·) (hx.agree _ h₃ (r7_not_walls_dvd hn h₁ hn'))
      (hy.agree _ h₄ (r7_not_walls_dvd hn h₂ hn'))
  · intro p hp n hn
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    simp only [R3Tiles.join, ArithmeticFunction.mul_apply] at hn
    obtain ⟨t,ht,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨ha,hb,hc⟩ := hx.band _ hp₁ _ (left_ne_zero_of_mul hw)
    obtain ⟨hd,he,hf⟩ := hy.band _ hp₂ _ (right_ne_zero_of_mul hw)
    have ha₀ := zero_lt_one.trans_le ha
    have hd₀ := zero_lt_one.trans_le hd
    simp only [R3Tiles.join, ← (Nat.mem_divisorsAntidiagonal.mp ht).1,Nat.cast_mul]
    refine ⟨one_le_mul_of_one_le_of_one_le ha hd,
      mul_le_mul hb he (by positivity) (by positivity),?_⟩
    exact (mul_le_mul hc hf (by positivity) (by positivity)).trans_eq (by rw [pow_add]; ring)

theorem r7_slot_cover {H W C : ℕ} (hH : 1 < H)
    (hc : C = r7Cut H ∨ C = Nat.sqrt H) {A : ArithmeticFunction ℝ} {M : ℝ}
    (hm : r3Near H M 0 A (r3Clean H A)) (ha : ∀ n : ℕ, C < n → A n = 0) :
    Cover H W 0 2 M (r3Clean H A) (r3Slot H W C A) := by
  let x := r3Slot H W C A
  have hw (n : ℕ) (hn : n ≤ H) (p : ℕ × ℕ) :
      x.wt p n = if p = r3Key H W n then r3Clean H A n else 0 := by
    simp [x,r3Slot,hn,eq_comm]
  refine ⟨hm.1,?_,?_,?_⟩
  · intro n hn
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hn
    have ht := (hm.2 n (mem_Ioc.mpr ⟨h₀,h₁.le⟩)).2.1
    change (∑ p ∈ x.cells, |x.wt p n|) ≤ _
    simp only [hw n h₁.le,apply_ite abs,abs_zero,sum_ite_eq']
    split
    · exact ht
    · exact (abs_nonneg _).trans ht
  · intro n hn hv
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hn
    obtain ⟨hk,_,hl,_⟩ := r3_key_bound hH W (mem_Ioc.mpr ⟨h₀,h₁.le⟩)
    change (∑ p ∈ x.cells, x.wt p n) = _
    simp only [hw n h₁.le,sum_ite_eq']
    split
    · rfl
    next h =>
      by_cases hu : C < n
      · simp [r3Clean,ha n hu]
      have hh : (C:ℝ) < (1+r3Rho H W)^2 * r3Size H W (r3Key H W n) :=
        lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨hk,h'⟩))
      have hρ := r3_rho_nonneg H W
      have hv' : n ∈ r3Wall H W C := by
        refine mem_filter.mpr ⟨hn,n,Nat.mem_divisors_self n (by omega),?_,by omega⟩
        rw [div_lt_iff₀ (by positivity),mul_comm]
        exact hh.trans_le (mul_le_mul_of_nonneg_left hl (by positivity))
      apply False.elim
      apply hv
      rcases hc with rfl|rfl
      · exact mem_union_left _ hv'
      · exact mem_union_right _ hv'
  · intro p _ n hne
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hne)
    have hkey : n ≤ H ∧ r3Key H W n = p := by
      by_contra h
      simp [r3Slot,h] at hne
    rw [← hkey.2]
    exact (r3_key_bound hH W (mem_Ioc.mpr ⟨hn,hkey.1⟩)).2

def r7LogTiles (H W : ℕ) := r3Slot H W (r7Cut H) (r7L H)

def r7OneTiles (H W : ℕ) := r3Slot H W (r7Cut H) (r7Z H)
def r7TwoTiles (H W : ℕ) := (r7LogTiles H W).join (r3MobTiles H W)
def r7FourTiles (H W : ℕ) := (r7TwoTiles H W).join ((r7OneTiles H W).join (r3MobTiles H W))

theorem r7_mob_cover {H : ℕ} (hh : 1 < H) (W : ℕ) :
    Cover H W 0 2 1 (r3Clean H (r3M H)) (r3MobTiles H W) :=
  r7_slot_cover hh (.inr rfl) (r3_m_near H) (fun n hn => by simp [r3M,truncatedMoebius,hn.not_ge])

theorem r7_two_cover {H : ℕ} (hh : 1 < H) (W : ℕ) :
    Cover H W 1 4 (Real.log H) (r7PairClean H) (r7TwoTiles H W) := by
  have h₀ := Real.log_natCast_nonneg H
  have h : r3Near H (Real.log H) 0 (r7L H) (r3Clean H (r7L H)) := by
    apply r3_clean_near h₀
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    change |if n ≤ r7Cut H then Real.log n else 0| ≤ Real.log H
    split
    · rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    · rwa [abs_zero]
  have hl := r7_slot_cover (W := W) hh (.inl rfl) h
    (fun n hn => by simp [r7L,r7Short,hn.not_ge])
  have ht := hl.join (r7_mob_cover hh W)
  rw [mul_one] at ht
  exact ht

theorem r7_four_cover {H : ℕ} (hh : 1 < H) (W : ℕ) :
    Cover H W 3 8 (Real.log H) (r7QuadClean H) (r7FourTiles H W) := by
  have h : r3Near H 1 0 (r7Z H) (r3Clean H (r7Z H)) := by
    apply r3_clean_near zero_le_one
    intro n hn
    have hn' := (mem_Ioc.mp hn).1.ne'
    by_cases hn₀ : n ≤ r7Cut H <;> simp [r7Z,r7Short,hn₀,hn']
  have hz := r7_slot_cover (W := W) hh (.inl rfl) h
    (fun n hn => by simp [r7Z,r7Short,hn.not_ge])
  have ht := (r7_two_cover hh W).join (hz.join (r7_mob_cover hh W))
  rw [mul_one,mul_one] at ht
  exact ht

theorem r7_two_card (H W : ℕ) : (r7TwoTiles H W).cells.card ≤ (r3Count H W)^4 := by
  simp only [r7TwoTiles,R3Tiles.join,card_product]
  exact (Nat.mul_le_mul (r3_slot_card _ _ _ _) (r3_slot_card _ _ _ _)).trans_eq (by ring)

theorem r7_four_card (H W : ℕ) : (r7FourTiles H W).cells.card ≤ (r3Count H W)^8 := by
  simp only [r7FourTiles,R3Tiles.join,card_product]
  exact (Nat.mul_le_mul (r7_two_card H W)
    (Nat.mul_le_mul (r3_slot_card _ _ _ _) (r3_slot_card _ _ _ _))).trans_eq (by ring)

end WangS7
end

/-!
Separation and grouping of the retained products.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 010, 011 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open scoped ArithmeticFunction.zeta

theorem r7_one_separated {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r7OneTiles H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r7OneTiles H W).wt p n = r3Sep H W p r3U r3U n := by
  rw [r3_sep_eval _ _ _ _ _ hn]
  apply r3_slot_eval (C := r7Cut H) (A := r7Z H) (F := fun s t => r3U s * r3U t) hh _ hp hn
  intro m hm h
  simp [r7Z,r7Short,h,(mem_Ioc.mp hm).1.ne',r3U]

theorem r7_log_separated {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r7LogTiles H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r7LogTiles H W).wt p n =
      r3Sep H W p r3Log r3U n + r3Sep H W p r3U r3Log n := by
  rw [r3_sep_eval _ _ _ _ _ hn,r3_sep_eval _ _ _ _ _ hn]
  simp only [r3U,mul_one,one_mul,ite_add_ite,add_zero]
  apply r3_slot_eval (C := r7Cut H) (A := r7L H) (F := fun s t => r3Log s + r3Log t) hh _ hp hn
  intro m hm h
  obtain ⟨_,hs,ht,he,_⟩ := r3_factors H (mem_Ioc.mp hm).1
  have hlog := Real.log_mul (show (r3S H m:ℝ) ≠ 0 by positivity)
    (show (r3T H m:ℝ) ≠ 0 by positivity)
  rw [← Nat.cast_mul, he] at hlog
  simpa [r7L,r7Short,h,r3Log] using hlog

theorem r7_slot_base_bounds {H W C n : ℕ} (hH : 1 < H)
    (hc : C = r7Cut H ∨ C = Nat.sqrt H) {A : ArithmeticFunction ℝ} {p : ℕ × ℕ}
    (hp : p ∈ (r3Slot H W C A).cells) (hn : (r3Slot H W C A).wt p n ≠ 0) :
    r3Base H W p.1 ≤ r3Y H ∧ r3Base H W p.2 ≤ (H:ℝ)^(58405/100000:ℝ) := by
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
  change (if n ≤ H ∧ r3Key H W n = p then A n * ablSmallSmoothFactorMass
    (r3Primes H : Set ℕ) (r3Y H) n else 0) ≠ 0 at hn
  rw [r3_small_mass _ hn₀] at hn
  have hkey : n ≤ H ∧ r3Key H W n = p := by
    by_contra h
    simp [h] at hn
  have hs : (r3S H n:ℝ) ≤ r3Y H := by
    by_contra h
    simp [h] at hn
  constructor
  · obtain ⟨hd,h₀,_⟩ := r3_factors H hn₀
    have hh := mem_Ioc.mpr ⟨h₀,(Nat.le_of_dvd hn₀ hd).trans hkey.1⟩
    rw [← hkey.2]
    exact (r3_grid_point hH W _ hh).2.2.1.trans hs
  · have h₁ := r3_base_ge H W p.1
    have h₂ := zero_le_one.trans (r3_base_ge H W p.2)
    have h₃ : r3Base H W p.2 ≤ r3Size H W p := le_mul_of_one_le_left h₂ h₁
    have hρ := one_le_pow₀ (le_add_of_nonneg_right (r3_rho_nonneg H W)) (n := 2)
    have hu : r3Base H W p.2 ≤ (C:ℝ) :=
      h₃.trans ((le_mul_of_one_le_left (h₂.trans h₃) hρ).trans (mem_filter.mp hp).2)
    refine hu.trans ?_
    rcases hc with rfl|rfl
    · exact Nat.floor_le (by positivity)
    · refine Real.nat_sqrt_le_real_sqrt.trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH.le) (by norm_num)

theorem r7_two_grouping (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ r3Keep H P 4 (r7TwoTiles H (P+2)),
      (∃ n ∈ (Ico 1 H).filter Odd, (r7TwoTiles H (P+2)).wt i n ≠ 0) →
      ∃ t j, Grouping H P univ (r3TwoKeys i) t j := by
  filter_upwards [eventually_gt_atTop 1,r7_grouping (ι := Fin 2) P] with H hH hg i hi hn
  obtain ⟨n,_,hne⟩ := hn
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  change ((r7LogTiles H (P+2)).wt i.1 * (r3MobTiles H (P+2)).wt i.2) n ≠ 0 at hne
  obtain ⟨a,b,_,ha,hb⟩ := r3_mul_ne hne
  have he : (∏ k, r3Size H (P+2) (r3TwoKeys i k)) = (r7TwoTiles H (P+2)).base i := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    rfl
  refine hg _ _ (by simp) ?_ (by rw [he]; exact hl) ?_
  · intro k _
    fin_cases k
    · exact r7_slot_base_bounds hH (.inl rfl) h₁ ha
    · exact r7_slot_base_bounds hH (.inr rfl) h₂ hb
  · rw [he,card_univ,Fintype.card_fin]
    exact hu

theorem r7_four_grouping (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ r3Keep H P 8 (r7FourTiles H (P+2)),
      (∃ n ∈ (Ico 1 H).filter Odd, (r7FourTiles H (P+2)).wt i n ≠ 0) →
      ∃ t j, Grouping H P univ (r3FourKeys i) t j := by
  filter_upwards [eventually_gt_atTop 1,r7_grouping (ι := Fin 4) P] with H hH hg i hi hn
  obtain ⟨n,_,hne⟩ := hn
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi₁
  obtain ⟨h₃,h₄⟩ := mem_product.mp hi₂
  let W := P+2
  change (((r7LogTiles H W).wt i.1.1 * (r3MobTiles H W).wt i.1.2) *
    ((r7OneTiles H W).wt i.2.1 * (r3MobTiles H W).wt i.2.2)) n ≠ 0 at hne
  obtain ⟨a,b,_,ha,hb⟩ := r3_mul_ne hne
  obtain ⟨x,y,_,hx,hy⟩ := r3_mul_ne ha
  obtain ⟨z,w,_,hz,hw⟩ := r3_mul_ne hb
  have he : (∏ k, r3Size H (P+2) (r3FourKeys i k)) = (r7FourTiles H (P+2)).base i := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    rw [← mul_assoc]
    rfl
  refine hg _ _ (by simp) ?_ (by rw [he]; exact hl) ?_
  · intro k _
    fin_cases k
    · exact r7_slot_base_bounds hH (.inl rfl) h₁ hx
    · exact r7_slot_base_bounds hH (.inr rfl) h₂ hy
    · exact r7_slot_base_bounds hH (.inl rfl) h₃ hz
    · exact r7_slot_base_bounds hH (.inr rfl) h₄ hw
  · rw [he,card_univ,Fintype.card_fin]
    exact hu

theorem r7_two_sep {H W : ℕ} (hH : 1 < H)
    {i : (ℕ × ℕ) × (ℕ × ℕ)} (hi : i ∈ (r7TwoTiles H W).cells) :
    R4Eq H ((r7TwoTiles H W).wt i)
      (r4Terms H W (r3TwoKeys i) (r4w₂ r3Log) (r4w₂ r3U) +
       r4Terms H W (r3TwoKeys i) (r4w₂ r3U) (r4w₂ r3Log)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  have hl : R4Eq H ((r7LogTiles H W).wt i.1)
      (r3Sep H W i.1 r3Log r3U + r3Sep H W i.1 r3U r3Log) :=
    fun _ hn => r7_log_separated hH hi₁ hn
  have hm : R4Eq H ((r3MobTiles H W).wt i.2) (r3Sep H W i.2 r3Mu r3Mu) :=
    fun _ hn => r3_mob_separated hH hi₂ hn
  have h := hl.mul hm
  rw [add_mul] at h
  simp only [r4Terms,Fin.prod_univ_two]
  exact h

theorem r7_four_sep {H W : ℕ} (hH : 1 < H)
    {i : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))} (hi : i ∈ (r7FourTiles H W).cells) :
    R4Eq H ((r7FourTiles H W).wt i)
      (r4Terms H W (r3FourKeys i) (r4w₄ r3Log) (r4w₄ r3U) +
       r4Terms H W (r3FourKeys i) (r4w₄ r3U) (r4w₄ r3Log)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨hi₃,hi₄⟩ := mem_product.mp hi₂
  have hz : R4Eq H ((r7OneTiles H W).wt i.2.1) (r3Sep H W i.2.1 r3U r3U) :=
    fun _ hn => r7_one_separated hH hi₃ hn
  have hm : R4Eq H ((r3MobTiles H W).wt i.2.2) (r3Sep H W i.2.2 r3Mu r3Mu) :=
    fun _ hn => r3_mob_separated hH hi₄ hn
  have h := (r7_two_sep hH hi₁).mul (hz.mul hm)
  rw [add_mul] at h
  simp only [r4Terms,Fin.prod_univ_two] at h
  simp only [r4Terms,Fin.prod_univ_four,mul_assoc]
  simp only [mul_assoc] at h
  exact h

end WangS7
end

/-!
The large coordinate has a complementary factor below H^0.41595.
This gives a fixed power saving for all moduli through H^0.58305.
Based on the Wang S4 distribution argument, using the modules
APType of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open scoped ArithmeticFunction.zeta

theorem r7_long_increasing (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    Monotone (r7Long H A) := by
  intro m n h
  change (if m ≤ r7Cut H then 0 else A m) ≤ (if n ≤ r7Cut H then 0 else A n)
  have hn := ha.1 (Nat.zero_le n)
  simp only [ArithmeticFunction.map_zero] at hn
  split <;> split
  · exact le_rfl
  · exact hn
  · omega
  · exact ha.1 h

private lemma long_increasing (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    R3Increasing (r7Long H A) := by
  refine ⟨r7_long_increasing H ha,fun n => ?_⟩
  change (if n ≤ r7Cut H then 0 else A n) ≤ _
  split
  · exact add_nonneg zero_le_one (Real.log_natCast_nonneg n)
  · exact ha.2 n

private lemma long_stable {H L : ℕ} (h : L ≤ H) (A : ArithmeticFunction ℝ) :
    r7Long L (r7Long H A) = r7Long H A := by
  have ht : r7Cut L ≤ r7Cut H :=
    Nat.floor_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by norm_num))
  ext n
  change (if n ≤ r7Cut L then 0 else if n ≤ r7Cut H then 0 else A n) =
    if n ≤ r7Cut H then 0 else A n
  split
  next hn => rw [ite_eq_left (hn.trans ht)]
  next => rfl

private theorem r7_long_interval {H r : ℕ} (hH : Even H) (hr : Odd r) (hc : H.Coprime r)
    (hpos : 0 < H) {u : ℕ} (hu : 0 < u)
    {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    |∑ x ∈ Ioc 0 H, r7Long H A x * hbMask H r (u*x)| ≤ 4 * (1 + Real.log H) := by
  have hcut : r3Cut H ≤ r7Cut H :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (by norm_num))
  have he : r3Long H (r7Long H A) = r7Long H A := by
    ext n
    change (if n ≤ r3Cut H then 0 else if n ≤ r7Cut H then 0 else A n) =
      if n ≤ r7Cut H then 0 else A n
    split
    next hn => rw [ite_eq_left (hn.trans hcut)]
    next => rfl
  simpa only [he] using r3_long_interval hH hr hc hpos hu (long_increasing H ha)

def r7Complement (H : ℕ) := ⌊(H:ℝ)^(41595/100000 : ℝ)⌋₊

theorem r7_long_vanish {H u : ℕ} (hH : 0 < H) (hu : r7Complement H < u)
    (r x : ℕ) (A : ArithmeticFunction ℝ) : r7Long H A x * hbMask H r (u*x) = 0 := by
  change (if x ≤ r7Cut H then 0 else A x) * _ = 0
  split
  · exact zero_mul _
  next h =>
    have h₁ : (H:ℝ)^(41595/100000 : ℝ) < u := Nat.lt_of_floor_lt hu
    have h₂ : (H:ℝ)^(58405/100000 : ℝ) < x := Nat.lt_of_floor_lt (lt_of_not_ge h)
    have ht := (mul_le_mul_of_nonneg_right h₁.le (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans_lt
      (mul_lt_mul_of_pos_left h₂ (lt_trans (by positivity) h₁))
    rw [← Real.rpow_add (by positivity), show (41595/100000 + 58405/100000:ℝ) = 1 by norm_num,
      Real.rpow_one] at ht
    have hx : H < u*x := by exact_mod_cast ht
    simp [hbMask, not_lt.mpr hx.le]

theorem r7_typeI_pointwise {H r : ℕ} (hH : Even H) (hr : Odd r)
    (hc : H.Coprime r) (hpos : 0 < H)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor H B 2) :
    |hbCentered H r (B * r7Long H A)| ≤
      4 * (H:ℝ)^(41595/100000 : ℝ) * (1+Real.log H)^5 := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hpos
  have hE : r7Complement H ≤ H := by
    have h := Nat.floor_mono (Real.rpow_le_self_of_one_le hH' (show (41595/100000:ℝ) ≤ 1 by norm_num))
    simpa [r7Complement] using h
  have hs : Ioc 0 (r7Complement H) ⊆ Ioc 0 H := Ioc_subset_Ioc_right hE
  rw [hb_masked_pair, ← sum_subset hs]
  · have hL := Real.log_natCast_nonneg H
    have ht (u : ℕ) (hu : u ∈ Ioc 0 (r7Complement H)) :
        |∑ x ∈ Ioc 0 H, B u * r7Long H A x * hbMask H r (u*x)| ≤
          (u.divisors.card : ℝ)^2 * (4 * (1 + Real.log H)^2) := by
      obtain ⟨hu,hu'⟩ := mem_Ioc.mp hu
      simp only [mul_assoc, ← mul_sum]
      rw [abs_mul]
      refine (mul_le_mul (hb _ hu (hu'.trans hE))
        (r7_long_interval hH hr hc hpos hu ha) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right
      (r3_divisor_moment hpos 2 (ρ := 41595/100000) (by norm_num) (by norm_num))
      (by positivity)).trans_eq ?_
    norm_num
    ring
  · intro u hu hu'
    have h : r7Complement H < u :=
      lt_of_not_ge fun h => hu' (mem_Ioc.mpr ⟨(mem_Ioc.mp hu).1, h⟩)
    refine sum_eq_zero fun x _ => ?_
    rw [mul_assoc, r7_long_vanish hpos h, mul_zero]

def TypePointwise (k : ℕ) (F : ℕ → ℝ) : Prop :=
  let H : ℕ := 2^k
  ∀ r : ℕ, Odd r → |F r| ≤ 4 * (H:ℝ)^(41595/100000 : ℝ) * (1 + Real.log H)^5

theorem r7_typeI_mass (J k : ℕ) {F : ℕ → ℝ} (hf : TypePointwise k F)
    (S : Finset ℕ) (hs : S ⊆ oddInterval 0 (hbMax k)) (c : ℕ → ℝ)
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    (∑ r ∈ S, |c r| * |F r|) ≤ r3TypeBound J ((2^k : ℕ) : ℝ) := by
  let H : ℕ := 2^k
  let C := 4 * (H:ℝ)^(41595/100000 : ℝ) * (1 + Real.log H)^5
  have hH : 0 < H := by unfold H; positivity
  have hL := Real.log_natCast_nonneg H
  have hC : 0 ≤ C := by unfold C; positivity
  have ht (r : ℕ) (hr : r ∈ S) :
      |c r| * |F r| ≤ (r.divisors.card : ℝ)^J * ((J+1:ℝ)*C) := by
    refine (mul_le_mul (hc r hr) (hf r (mem_filter.mp (hs hr)).2)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    change (J+1:ℝ)*_ * C = _
    ring
  refine (sum_le_sum ht).trans ?_
  rw [← sum_mul]
  have hs' : S ⊆ Ioc 0 (hbMax k) := hs.trans (filter_subset _ _)
  have hm := (sum_le_sum_of_subset_of_nonneg hs'
    (f := fun n => (n.divisors.card : ℝ)^J) (fun _ _ _ => by positivity)).trans
      (r3_divisor_moment hH J (ρ := 58305/100000) (by norm_num) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
  change _ = r3TypeBound J (H:ℝ)
  unfold r3TypeBound C
  rw [show (999/1000 : ℝ) = 58305/100000 + 41595/100000 by norm_num,
    Real.rpow_add (by positivity), pow_add]
  ring

theorem r7_typeI_power (J k : ℕ) {F : ℕ → ℝ} (hf : TypePointwise k F)
    (S : Finset ℕ) (hs : S ⊆ oddInterval 0 (hbMax k)) (c : ℕ → ℝ)
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    |weightedError S c F| ≤ r3TypeBound J ((2^k : ℕ) : ℝ) := by
  unfold weightedError
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  exact r7_typeI_mass J k hf S hs c hc

theorem r7_typeI_log_saving (J A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ F : ℕ → ℝ, TypePointwise k F →
      ∀ S : Finset ℕ, S ⊆ oddInterval 0 (hbMax k) → ∀ c : ℕ → ℝ,
      (∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) →
      |weightedError S c F| ≤ ε * (((2^k : ℕ):ℝ) / (Real.log ((2^k : ℕ):ℝ))^A) := by
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [ht.eventually (r3_power_to_log ((2^J-1)+5) A (C := 4*(J+1:ℝ))
    (by positivity) he)] with k hk F hf S hs c hc
  exact (r7_typeI_power J k hf S hs c hc).trans hk

lemma type_pointwise {H L r : ℕ} (hL : Even L) (hpos : 0 < L)
    (hle : L ≤ H) (hr : Odd r)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor L B 2) :
    |apCentered L r (B * r7Long H A)| ≤
      4 * (H:ℝ)^(41595/100000 : ℝ) * (1+Real.log H)^5 := by
  have hlog := Real.log_natCast_nonneg H
  by_cases hc : L.Coprime r
  · have h := r7_typeI_pointwise hL hr hc hpos (long_increasing H ha) hb
    rw [long_stable hle] at h
    have he : apCentered L r (B * r7Long H A) = hbCentered L r (B * r7Long H A) := by
      simp only [apCentered,hbCentered,apKernel,ite_eq_left hc]
    rw [he]
    refine h.trans ?_
    have hlog' := Real.log_natCast_nonneg L
    have hcast : (L:ℝ) ≤ H := Nat.cast_le.mpr hle
    have hlogle := Real.log_le_log (Nat.cast_pos.mpr hpos) hcast
    gcongr
  · simp [apCentered,apKernel,hc]
    positivity

lemma short_cofactor (H L : ℕ) : R3Cofactor L (r7Pair H * r3M H) 2 := by
  apply r3_cofactor_mul
  apply r3_cofactor_mul
  intro n _ hn
  rw [pow_zero,mul_one]
  change |if n ≤ r7Cut H then log n else 0| ≤ _
  split
  · rw [abs_of_nonneg (show 0 ≤ log n by rw [log_apply];exact Real.log_natCast_nonneg _)]
    exact (r3_log_increasing.1 hn).trans (r3_log_increasing.2 L)
  · rw [abs_zero]
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg L)

end WangS7
end

end

section

/-!
The moving residue estimate, conditional only on the good off-diagonal.
Based on the Wang S4 distribution argument, using the modules
MoveMixed, MovePP, MoveBad, MoveExpansion, MoveFinish of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open private FIGold.moveMixMask from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.moveMixFull from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.move_profile_le from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.move_mix_total from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates

variable {opt : BOptions}

open FIGold.Bad in
theorem adjusted_bad_s : AdaptedBound opt badSCost := by
  intro J P a
  let b := P+8+r5BadSPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r7_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 384]
      with k hu hl H L _ _ hLH M N B A hp hA Q D R hs _ ell hℓ hell _
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hL' : 384 ≤ Real.log H := hl
  refine (bad_s_sum h hp hA hell hLH hℓ ((by norm_num : (6:ℝ) ≤ 384).trans hL')).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hL' hL))
  change 384*((M:ℝ)*N^2/((Q:ℝ)*D))*(Real.log H)^b*((Real.log H)^(b+(a+1)))⁻¹ =
    384*((M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^(a+1)))
  rw [pow_add (Real.log H) b (a+1)]
  field_simp

theorem adjusted_bad : AdaptedBound opt badCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [adjusted_bad_s (opt := opt) J P (a+1),r7_bad_z_bound J P (a+1),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 2]
      with k hs hz hl H L hE hL hLH M N B A hp hA Q D R h hR ell he hell hshape
  have hl' : 2 ≤ Real.log H := hl
  refine (Bad.bad_cost_split _ _ _ _ _ _ _ _ _).trans
    ((add_le_add (hs L hE hL hLH M N B A hp hA Q D R h hR ell he hell hshape)
      (hz M N B A hp Q D R h ell he)).trans ?_)
  rw [← two_mul]
  exact r5_pay M N Q D a hl' (by linarith)

private theorem move_mix_mask_bound {H L P M N Q D R d e : ℕ} {A B : ℕ → ℝ}
    {x y : ℕ × ℕ} {U : ℝ}
    (hp : R4Physical H P M N B A) (h : MixScale H M N Q D R U)
    (hL : 0 < L) (hH : L ≤ H) (hLn : L.Coprime x.1) (hLd : L.Coprime d)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (hx : x ∈ r4ZeroCoords H N R 1 d e) (hy : y ∈ r4ZeroCoords H N R 1 d e) :
    ‖∑ q ∈ Ico Q (2*Q), r5MaskMix L M x.1 d x.2 (L*e*y.1) q‖ ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U) := by
  have hm := hp.short.trans hp.order
  have hm₀ : 0 < M := by omega
  have hmH := (Nat.le_mul_of_pos_right M h.bd.hN).trans hp.upper
  obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hx).1
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hd₀ := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have he₀ := r4_aux_pos he
  have heH := ((r4_zero_aux_mem he).2.trans h.aux).trans
    ((show N ≤ 2*N by omega).trans h.bd.hNH)
  have hyv := (mem_product.mp (mem_filter.mp hy).1).1
  have hvH := (mem_Ioc.mp hyv).2.trans h.bd.hNH
  have hv₀ := h.bd.hN.trans (mem_Ioc.mp hyv).1
  have ha₀ : 0 < L*e*y.1 := by positivity
  have haH : L*e*y.1 ≤ H^3 := (Nat.mul_le_mul (Nat.mul_le_mul hH heH) hvH).trans_eq (by ring)
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have hq := h.qhigh.trans (mem_Ioc.mp hn).1.le
  have hmask : ∀ q : ℕ, q.Coprime (L*e*y.1) → L.Coprime (q*d) := by
    intro q hq
    have hqL := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hq).1).1
    exact Nat.coprime_mul_iff_right.mpr ⟨hqL.symm, hLd⟩
  refine (r5_mix_partial_bound (H := L) hm₀ hn₀ h.bd.hQ (r4_zero_r_range hr).1 hd₀
    hLn hmask ha₀ hq 8000
    (fun _ hq => h.x_bound hm₀ hd hr hq) (pow_pos hU 10)
    (show U^10 * U^(mixB U N) ≤ U^(mixB U N+10) by rw [← pow_add,add_comm])).trans ?_
  refine (add_le_add (r7_mix_tail_num H M N Q D R x.2 U h hm₀ hmH hr)
    (le_trans ?_ (r7_mix_freq_num H M N Q D R x.1 d (L*e*y.1) U h hm₀ hmH hn hd ha₀ haH))).trans_eq (add_halves _)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
  have hw := r5_weil_nn x.1 t
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (FIGold.move_profile_le hH) (by norm_num))
      (sq_nonneg _)) (by unfold r5Prefix; positivity)

private def MoveMixInput : Prop :=
  ∀ P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, 0 < L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, Scale H (r4X H N) Q D R →
    ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N, ∀ x ∈ r4ZeroCoords H N R 1 d e,
    ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖FIGold.moveMixFull L M Q d e A x y‖ ≤ (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ))

private theorem move_mix_input : MoveMixInput := by
  intro P
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r7_mix_scale P)]
    with k hh H L hL hH M N B A hp hA Q D R hq d hd e he x hx y hy
  by_cases ha : A x.1 = 0
  · simp only [FIGold.moveMixFull,FIGold.moveMixMask,ite_eq_left ha,sum_const_zero,norm_zero]
    positivity
  · simp only [FIGold.moveMixFull,FIGold.moveMixMask,ite_eq_right ha]
    exact move_mix_mask_bound hp (hh M N Q D R B A hp hq) hL hH (hA _ ha)
      (mem_filter.mp hd).2 (mem_filter.mp hd).1 he hx hy

theorem adjusted_mix : AdaptedBound opt mixedCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [move_mix_input P,ht.eventually (r7_bad_scale 0),ht.eventually r7_energy_ranges,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5MixPow J+a)
      (C := 1) (η := 1/10000) (by norm_num) (by norm_num))]
      with k hf hb hr hl H L hev hlo hhi M N B A hp hA Q D R hs _ ell hℓ _ _
  have h₀ : R5BadScale H N Q D R 0 := hb P M N Q D R B A hp hs
  have hEN := (hr P M N Q D R B A hp hs).1
  have hQ := hs.qpos
  have hD := hs.dpos
  have hL : 0 < Real.log H := zero_lt_two.trans_le h₀.hL
  change 1 * (Real.log H)^(r5MixPow J+a) ≤ (H:ℝ)^(1/10000:ℝ) at hl
  rw [one_mul,pow_add] at hl
  have hL₀ : 0 < L := by have := h₀.hH; omega
  refine (FIGold.move_mix_total hev hp hℓ h₀ hEN (by positivity)
    (hf L hL₀ hhi M N B A hp hA Q D R hs)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0
  field_simp

private theorem pp_total {J H L P M N Q D R : ℕ} {B A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : R4Physical H P M N B A) (hs : Scale H (r4X H N) Q D R)
    (hℓ : R4Lambda J D R H ell) (hH : 0 < H) (hl : 2 ≤ Real.log H)
    (hrH : 2*R ≤ H) (hEN : 2*r4ZeroE H N ≤ N) (hqd : 4*(Q*D) ≤ H) :
    ppCost H L M N Q D R A ell ≤ (N:ℝ)^2/((Q:ℝ)*D)*(Real.log H)^r5PPPow J := by
  let f (q d : ℕ) := ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2
  let g (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have hY := Nat.mul_pos hs.qpos hs.dpos
  have h₀ := Real.log_natCast_nonneg H
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; positivity
  have hg (e : ℕ) : 0 ≤ g e := sum_nonneg (fun _ _ => sq_nonneg _)
  refine le_trans (b := (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, f q d) *
    (c * ∑ e ∈ r4Aux H N, g e)) ?_ ?_
  · rw [ppCost,moveSum,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Band Q))
      (fun q _ _ => mul_nonneg (sum_nonneg fun d _ => hf q d)
        (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun q hq => ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (hf q d) (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum (a := c),mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun e => f q d * (c * g e))
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => mul_nonneg (hf q d) (mul_nonneg hc (hg e))))
    exact sum_le_sum fun e he => r5_pp_point hℓ hs.rpos hrH hl hM hY
      (mem_filter.mp hq).1 (mem_filter.mp hd).1 (mem_filter.mp he).1
  · refine (mul_le_mul (r5_pp_mod J hs.qpos hs.dpos hqd hl)
      (mul_le_mul_of_nonneg_left (r5_aux_row_energy hp hH hl hEN) hc)
      (mul_nonneg hc (sum_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
    unfold c r5PPPow
    rw [pow_add (Real.log H) ((1+r4EnergyPow (J+2))+(2+2*r4ZeroLoss J)) 530,
      pow_add (Real.log H) (1+r4EnergyPow (J+2)) (2+2*r4ZeroLoss J)]
    ring

theorem adjusted_pp : AdaptedBound opt ppCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r7_energy_ranges,ht.eventually r7_zero_scales,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,ht.eventually_gt_atTop 0,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5PPPow J+a)
      (C := 1) (η := 1/1000000) (by norm_num) (by norm_num))] with k h₁ h₂ h₃ h₄ h₅
  intro H
  change 0 < H at h₄
  change 2 ≤ Real.log H at h₃
  change 1 * (Real.log H)^(r5PPPow J+a) ≤ (H:ℝ)^(1/1000000:ℝ) at h₅
  intro L _ _ _ M N B A hp _ Q D R hs _ ell hℓ _ _
  obtain ⟨hEN,hqd⟩ := h₁ P M N Q D R B A hp hs
  obtain ⟨hu,hrH⟩ := h₂ N Q D R (by have := hp.short; omega) hp.exponent hs
  refine (pp_total (L := L) hp hs hℓ h₄ h₃ hrH hEN hqd).trans ?_
  have hy : 1 ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) (r4_zero_e_pos h₄ N)
  have hq := hs.qpos
  have hd := hs.dpos
  have hL : 0 < Real.log H := by linarith
  rw [one_mul,pow_add (Real.log H)] at h₅
  have hm : (Real.log H)^r5PPPow J * (Real.log H)^a ≤ (M:ℝ) :=
    h₅.trans ((le_mul_of_one_le_left (by positivity) hy).trans
      (hu.trans (by exact_mod_cast hp.order)))
  change _ ≤ (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := ((Real.log H)^r5PPPow J * (Real.log H)^a) * N^2) ?_
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  exact le_of_eq (by field_simp)

theorem adjusted_sum (hj : AdaptedBound opt goodCost) (hb : AdaptedBound opt badCost)
    (hm : AdaptedBound opt mixedCost) (hp : AdaptedBound opt ppCost) : AdaptedBound opt moveRemainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hj J P (a+1),hb J P (a+1),hm J P (a+1),hp J P (a+1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl
  dsimp only
  intro L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape
  have hl' : 5 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [move_expansion _ _ _ _ _ _ _ _ _ hright]
  linarith only [h₁ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₂ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₃ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₄ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape, ht']

theorem adjusted_variance (h : AdaptedBound opt moveRemainder) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → shortBudget J (a+1) H N A →
      ∀ Q D R : ℕ, Scale H (r4X H N) Q D R →
      (R:ℝ) ≤ (H:ℝ)^(limit-r4X H N) →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
    opt H J Q D R (Real.log N / Real.log H) ell →
      moveVariance H L M N Q D R (trim L A) ell ≤ r4V0 H M N Q D a := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [h J P (a+1), ht.eventually (r7_replacement J (a+1)),
    ht.eventually r7_zero_sum,hlog.eventually_ge_atTop (4+2*r5Integral)] with k hb he hz hl
  dsimp only
  intro L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu' hshape
  let H : ℕ := 2^k
  have hI := r5_integral_nonneg
  have hf := trim_physical hp L
  have hpos : 0 < L := by
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  have hu := hb L hL hlo hup M N B (trim L A) hf (trim_units L A) Q D R hs hr ell hℓ hu' hshape
  unfold moveRemainder at hu
  have hm := move_smooth H L M N Q D R (trim L A) ell
  have hv := he _ _ _ _ _ _ _ _ _ hf hs hℓ
  have h₀ := (move_zero_main_le H L N Q D R ell (fun n => (trim L A n : ℂ))).trans
    (hz J (a+1) P M N Q D R B A hp hs ell hℓ _ (ha L hpos hup))
  have h₁ : r5Integral * M * moveZeroMain H L N Q D R ell (fun n => (trim L A n:ℂ)) ≤
      r5Integral * r4V0 H M N Q D (a+1) := by
    exact (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ r5Integral * M by positivity)).trans_eq
      (by unfold r4V0; ring)
  have hl' : 4+2*r5Integral ≤ Real.log H := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  refine (move_split _ _ _ _ _ _ _ _ _).trans ?_
  unfold H at *
  linarith only [hu,hm,hv,h₁,ht']

theorem adjusted_remainder (h : AdaptedBound opt moveRemainder) : MixedMove opt := by
  intro hgrh J P a
  let b := r4CostPow J+2*(a+1)+2
  refine ⟨shortBudget J (b+1),r7_short_available hgrh J (b+1),?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [adjusted_variance h J P b,ht.eventually (r7_outer_bound J),
    ht.eventually (r7_move_replacement J (a+1)),r7_trim_error J P (a+1),
    hlog.eventually_ge_atTop 2] with k hv hc he htrim hl
  intro L hL hlo hup
  dsimp only [MixedMoveAt]
  intro M N B A hp hi ha Q D R hs hr γ ell hg hℓ hu hshape
  have hf := trim_physical hp L
  have hl' : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hl₀ : 0 < Real.log ((2^k:ℕ):ℝ) := by linarith
  have hq := hs.qpos
  have hd := hs.dpos
  have h₁ : ‖moveAverage (2^k) L M N Q D R B (trim L A) γ ell‖ ≤
      (((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(a+1))/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (move_cauchy _ _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
      (hv L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu hshape)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hp.upper) hl' _ _
  have h₂ := he L hL hlo hup P M N Q D R B (trim L A) γ ell hf (trim_inside hi) hs hg hℓ
  have h₃ := norm_sub_le (moveAverage (2^k) L M N Q D R B (trim L A) γ ell)
    (moveAverage (2^k) L M N Q D R B (trim L A) γ ell -
      moveForm (2^k) L Q D R γ ell (r4Rect L M N B (trim L A)))
  rw [sub_sub_cancel] at h₃
  have h₄ := h₃.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))
  have h₅ := htrim L hL hlo hup M N B A hp hi Q D R hs γ ell hg hℓ hu
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₅ h₄).trans ?_)
  rw [← two_mul, pow_succ (Real.log _) a]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hl'
    (show 0 ≤ ((2^k:ℕ):ℝ) * (Real.log ((2^k:ℕ):ℝ))^a by positivity) using 1 <;> ring

theorem adjusted_move (hj : AdaptedBound opt goodCost) : MixedMove opt :=
  adjusted_remainder (adjusted_sum hj adjusted_bad adjusted_mix adjusted_pp)

end WangS7
end

/-!
Transition to dyadic right-hand options on the nonempty rectangles.
Based on the Wang S4 distribution argument, using the modules
APRect, BlockCommonDefs of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open private FIGold.Rect.form_eq from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
open private FIGold.Rect.mask_weight from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
open private FIGold.Rect.mask_units from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
def BlockTest (opt : BOptions) (J k L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor J k x α β →
    Available opt (2^k) J x α β →
    ‖hbTest (r7Pairs k) (r3S (2^k)) (r3T (2^k))
       (fun r => apCentered L r F) α (r3SmallBeta (2^k) β) 1 1‖ ≤ C

def BlockCommonAt (opt : BOptions) (J P A k L : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ (p : Fin d → ℕ × ℕ) (t : Finset (Fin d)) (j : Fin d),
    Grouping H P univ p t j →
    (1 + r3Rho H (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size H (P+2) (p i)) < L →
    ∀ (f g : Fin d → ℕ → ℝ), (∀ i, R4Kind (f i)) → (∀ i, R4Kind (g i)) →
    BlockTest opt J k L (Real.log (r3N H P p t) / Real.log H)
      (r3LongSide H (P+2) p univ t f g * r3ShortSide H (P+2) p t g)
      (((H:ℝ)/(Real.log H)^A)/2)

def BlockCommon (opt : BOptions) : Prop :=
  DirichletGRH → ∀ J P A : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k → BlockCommonAt opt J P A k L


variable {opt : BOptions}

private lemma sum_blocks {J k : ℕ} {x C : ℝ} {piece : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ Q D R : ℕ, Scale (2^k) (hbSplit x) Q D R →
      (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ span x →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        (∀ L : ℕ, opt (2^k) J Q D R x
          (fun d r => if L.Coprime r then ell d r else 0)) →
        ‖r4Form (2^k) Q D R γ ell piece‖ ≤ C)
    (α β : ℕ → ℝ) (hf : APFactor J k x α β) (hb : Available opt (2^k) J x α β) :
    ‖hbTest (r7Pairs k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) 1 1‖ ≤
      ((k:ℝ)+1)^3 * C := by
  have hone (n : ℕ) : ‖(1 : ℕ → ℂ) n‖ ≤ 1 := by simp
  rw [r7_split]
  refine (norm_sum_le _ _).trans ?_
  have hh (t : ℕ × ℕ × ℕ) (_ : t ∈ r4Tags k) : ‖r7Sum k t piece α β 1 1‖ ≤ C := by
    rcases t with ⟨Q,D,R⟩
    by_cases hn : r7Sum k (Q,D,R) piece α β 1 1 = 0
    · rwa [hn, norm_zero]
    have hs := r7_scale_of_ne (hf) hn
    obtain ⟨h₁, h₂⟩ := r7_coefficients (D := D) (R := R) (hf) hone hone
    rw [r7_form_eq (hf) hs]
    unfold r7Sum hbTest at hn
    obtain ⟨p,hsl,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hp,htag⟩ := mem_filter.mp hsl
    have hα : α p.1 ≠ 0 := by intro he; simp [he] at hw
    have hβ : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta,he] at hw
    exact h Q D R hs hs.rmax _ _ (fun q _ d _ => h₁ q d) h₂
      (hb p.1 p.2 hα hβ Q D R htag)
  apply (sum_le_sum hh).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast r4_card_tags k) hc

private lemma collect (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ),
      (∀ Q D R : ℕ, Scale (2^k) (hbSplit x) Q D R →
        (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ span x →
        ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        (∀ Z : ℕ, opt (2^k) J Q D R x (fun d r => if Z.Coprime r then ell d r else 0)) →
        ‖r4Form (2^k) Q D R γ ell (fun h => apCentered L h F)‖ ≤
          ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(A+4)) →
      BlockTest opt J k L x F ((((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A)/2) := by
  filter_upwards [r4_log_budget A] with k hk L x F hf α β hα hbins
  have := Real.log_natCast_nonneg (2^k)
  exact (sum_blocks (by positivity) hf α β hα hbins).trans hk

theorem common_of_mixed (h : MixedMove opt) : BlockCommon opt := by
  intro hgrh J P a
  obtain ⟨Good, hgood, hw⟩ := h hgrh J P (a+4)
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [hw, collect (opt := opt) J a, hp.eventually hgood, hp.eventually r4_two_mem,
    hp.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1] with k hw hc hv h₂ hh hl
  intro L heven hlo hhi
  dsimp only [BlockCommonAt]
  intro d _ p t j hg hcut f g hf hg'
  apply hc
  intro Q D R hs hR γ ell hγ he hbox
  have hphys := hg.physical hh hl hf hg'
  have hi := Grouping.inside_target hg hh hcut f g
  have hshort := hv d P p t j hg g hg'
  rw [FIGold.Rect.form_eq hlo h₂ hphys hi Q D R γ ell]
  exact hw L heven hlo hhi _ _ _ _ hphys hi hshort Q D R hs hR γ _
    hγ (FIGold.Rect.mask_weight L he) (FIGold.Rect.mask_units L ell) (hbox L)

end WangS7
end

end

section

/-!
The grouped common bilinear bound applies uniformly to the retained cells.
Based on the Wang S4 distribution argument, using the modules
APCommon, APRect of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open private FIGold.ap_groupable from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
open private FIGold.ap_cost_pos from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
open private FIGold.ap_sum_pieces from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
open private FIGold.ap_mesh_add from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums

variable {α : Type} {opt : BOptions}

private theorem ap_retained_mass {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : Cover H (P+2) b d (Real.log H) B x) {n : ℕ} (hn : n ∈ Ico 1 H) :
    |apRetained H L P d x n| ≤ Real.log H * (n.divisors.card:ℝ)^b := by
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
      (hc.mass n hn))

/-- Outside the grid walls, the additional distance to L suffices
to keep every nonzero cell in the sum. -/
theorem r7_ap_kept_valid {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hLH : L ≤ H) (hc : Cover H (P+2) b d (Real.log H) B x) (hd : d ≤ 8)
    (hw : ((r7Walls H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hmesh : (1+r3Rho H (P+2))^8 ≤ 2 ∧
      (1+r3Rho H (P+2))^8 ≤ 1+(Real.log H ^ P)⁻¹) :
    APValid H L P b B (apRetained H L P d x) := by
  refine ⟨fun _ hn => ap_retained_mass hc hn,r7Walls H (P+2),hw,?_⟩
  intro n hn _ hcore hu hs
  unfold apRetained
  have hnH : n ∈ Ico 1 H := Ico_subset_Ico_right hLH hn
  rw [← hc.agree n hnH hs]
  refine sum_subset (filter_subset _ _) fun i hi hbad => ?_
  by_contra hne
  obtain ⟨ha,hb,hd'⟩ := hc.band i hi n hne
  have ha₀ := zero_lt_one.trans_le ha
  have hl := Real.log_natCast_nonneg H
  have hr : 0 ≤ r3Rho H (P+2) := by unfold r3Rho; positivity
  have hz := pow_le_pow_right₀ (show 1 ≤ 1+r3Rho H (P+2) by linarith) hd
  have hm := hcore.1
  have hnH' := (mem_Ico.mp hnH).2
  rw [Nat.cast_sub (mem_Ico.mp hn).2.le, div_eq_mul_inv] at hu
  refine hbad (mem_filter.mpr ⟨hi,hm.le.trans (hd'.trans
    (mul_le_mul_of_nonneg_right (hz.trans hmesh.1) ha₀.le)),?_⟩)
  calc
    _ ≤ (1+(Real.log H ^ P)⁻¹)*(n:ℝ) := mul_le_mul (hz.trans hmesh.2) hb ha₀.le (by positivity)
    _ = (n:ℝ) + n*(Real.log H ^ P)⁻¹ := by ring
    _ ≤ (n:ℝ) + H*(Real.log H ^ P)⁻¹ := by gcongr
    _ < L := by linarith only [hu]

def BlockSaving (opt : BOptions) (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      ((∀ r ∈ r7High k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        FlexWindow opt J k c) →
      |weightedError (r7Above (49999/100000) k) c (F (2 ^ k) L)| ≤ ε * scale k

def BlockReduced (opt : BOptions) (b : ℕ) (B : ℕ → ArithmeticFunction ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∃ f : ℕ → ℝ, APValid (2^k) L (r3Power J b) b (B (2^k)) f ∧
      ∀ c : ℕ → ℝ, FlexWindow opt J k c →
        |weightedError (r7Above (49999/100000) k) c (apSum L f)| ≤ ε * scale k


def CellTest (opt : BOptions) (J k : ℕ) (G : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ ν : ℝ, 333/1000 ≤ ν ∧ ν ≤ 1/2 ∧
    ∀ α β : ℕ → ℝ, APFactor J k ν α β → Available opt (2^k) J ν α β →
      ‖hbTest (r7Pairs k) (r3S (2^k)) (r3T (2^k)) G α (r3SmallBeta (2^k) β) 1 1‖ ≤ C


def BlockLocal (opt : BOptions) (b d : ℕ) (X : ℕ → ℕ → R3Tiles α) : Prop :=
  DirichletGRH → ∀ J : ℕ, ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    let P := r3Power J b
    let x := X H (P+2)
    ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
    ∀ i ∈ apKeep H L P d x, (∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0) →
      CellTest opt J k (fun r => apCentered L r (x.wt i))
        ((H:ℝ)/(Real.log H)^r3TestLoss J b d)

theorem reduced_local {b d : ℕ} {B : ℕ → ArithmeticFunction ℝ}
    {X : ℕ → ℕ → R3Tiles α} (hd : d ≤ 8)
    (hc : ∀ {H : ℕ}, 1 < H → ∀ W : ℕ, Cover H W b d (Real.log H) (B H) (X H W))
    (hcount : ∀ H W : ℕ, (X H W).cells.card ≤ (r3Count H W)^d)
    (ht : BlockLocal opt b d X) : BlockReduced opt b B := by
  classical
  intro hg J ε he
  let P := r3Power J b
  let A := r3TestLoss J b d
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [ht hg J,r3_beta_budget_explicit J (r3GridLoss J b d) he,
    hp.eventually (r3_grid_width P),hp.eventually (r7_walls_card P),hp.eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with k htest hsum hwidth hw hH hl L heL hHL hLH
  let H := (2:ℕ)^k
  let x := X H (P+2)
  let W := Real.log H
  have hl' : 3 ≤ W := hl
  have hl₀ : 0 < W := by linarith
  have hcov := hc hH (P+2)
  refine ⟨apRetained H L P d x, r7_ap_kept_valid hLH hcov hd hw hwidth,fun c hsplit => ?_⟩
  let C := (H:ℝ)/W^A
  let G := hbCost J k C + (1+(k:ℝ))^J*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hG : 0 ≤ G := add_nonneg (FIGold.ap_cost_pos J k hC) (by positivity)
  have hbound (i : α) (hi : i ∈ apKeep H L P d x) :
      |weightedError (r7Above (49999/100000) k) c (fun r => apCentered L r (x.wt i))| ≤ G := by
    by_cases hne : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0
    · obtain ⟨ν,h₁,h₂,htest'⟩ := htest L heL hHL hLH i hi hne
      exact (hsplit ν h₁ h₂ _ C hC htest').trans
        (le_add_of_nonneg_left (FIGold.ap_cost_pos J k hC))
    push Not at hne
    have hz (r : ℕ) : apCentered L r (x.wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn,zero_mul]
    simpa only [weightedError,hz,mul_zero,sum_const_zero,abs_zero] using hG
  have hcard : ((apKeep H L P d x).card:ℝ) ≤ W^(r3GridLoss J b d) := by
    have hc₁ : (apKeep H L P d x).card ≤ r3Count H (P+2)^d :=
      (card_filter_le _ _).trans (hcount _ _)
    have hc₂ : ((apKeep H L P d x).card:ℝ) ≤ (r3Count H (P+2):ℝ)^d := by exact_mod_cast hc₁
    exact hc₂.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hl' (P+2)) d).trans_eq
      (pow_mul W (P+2+2) d).symm)
  exact (FIGold.ap_sum_pieces hbound).trans ((mul_le_mul_of_nonneg_right hcard hG).trans hsum)

theorem joint_estimate {J k L : ℕ} {ν C : ℝ} {A B F : ArithmeticFunction ℝ}
    (hLH : L ≤ 2 ^ k) (hν : 333/1000 ≤ ν ∧ ν ≤ 1/2)
    (he : ∀ n ∈ Ioc 0 (2^k), F n = (A + B) n)
    (ha : BlockTest opt J k L ν A (C/2)) (hb : BlockTest opt J k L ν B (C/2)) :
    CellTest opt J k (fun r => apCentered L r F) C := by
  refine ⟨ν,hν.1,hν.2,?_⟩
  intro α β hf hbins
  let T (G : ArithmeticFunction ℝ) := hbTest (r7Pairs k) (r3S (2^k)) (r3T (2^k))
    (fun r => apCentered L r G) α (r3SmallBeta (2^k) β) 1 1
  have hsum (r : ℕ) : apCentered L r F = apCentered L r A + apCentered L r B := by
    rw [← FIGold.ap_mesh_add]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
    rw [he n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)]
  have hT : T F = T A + T B := by
    simp only [T,hbTest,hsum,mul_add,Complex.ofReal_add,add_mul,sum_add_distrib]
  change ‖T F‖ ≤ C
  rw [hT]
  exact (norm_add_le _ _).trans ((add_le_add (ha α β hf hbins)
    (hb α β hf hbins)).trans_eq (add_halves C))

theorem single_test {J P A k L d : ℕ} {p : Fin d → ℕ × ℕ}
    {t : Finset (Fin d)} {j : Fin d}
    (hLH : L ≤ 2 ^ k) (h : BlockCommonAt opt J P A k L) (hd : d = 2 ∨ d = 4)
    (hg : Grouping (2^k) P univ p t j)
    (hi : (1 + r3Rho (2^k) (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size (2^k) (P+2) (p i)) < L)
    {w : (ℕ → ℝ) → Fin d → ℕ → ℝ}
    (hw : ∀ {f}, R4Kind f → ∀ i, R4Kind (w f i))
    {F : ArithmeticFunction ℝ}
    (he : R4Eq (2^k) F
      (r4Terms (2^k) (P+2) p (w r3Log) (w r3U) + r4Terms (2^k) (P+2) p (w r3U) (w r3Log))) :
    CellTest opt J k (fun r => apCentered L r F)
      (((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A) := by
  have hl := hw (f := r3Log) (.inr (.inr rfl))
  have hu := hw (f := r3U) (.inl rfl)
  unfold r4Terms at he
  rw [r3_group_eq hg.sub,r3_group_eq hg.sub] at he
  exact joint_estimate hLH hg.box.exponent he (h d hd p t j hg hi _ _ hl hu) (h d hd p t j hg hi _ _ hu hl)

theorem two_cells (h : BlockCommon opt) : BlockLocal opt 1 4 r7TwoTiles := by
  intro hg J
  let P := r3Power J 1
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 1 4),hp.eventually (r7_two_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := FIGold.ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3TwoKeys i a)) = (r7TwoTiles (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  refine single_test (w := r4w₂) hLH (htest L heL hHL hLH) (.inl rfl) ht ?_ r4_kind₂
    (r7_two_sep hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

theorem four_cells (h : BlockCommon opt) : BlockLocal opt 3 8 r7FourTiles := by
  intro hg J
  let P := r3Power J 3
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 3 8),hp.eventually (r7_four_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := FIGold.ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3FourKeys i a)) = (r7FourTiles (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [← mul_assoc]
    rfl
  refine single_test (w := r4w₄) hLH (htest L heL hHL hLH) (.inr rfl) ht ?_ r4_kind₄
    (r7_four_sep hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

/-- The common bilinear bound suffices for both retained products. -/
theorem reduced_of_blocks (hc : BlockCommon opt) :
    BlockReduced opt 1 r7PairClean ∧ BlockReduced opt 3 r7QuadClean :=
  ⟨reduced_local (by decide) r7_two_cover r7_two_card (two_cells hc),
    reduced_local (by decide) r7_four_cover r7_four_card (four_cells hc)⟩

end WangS7
end

/-!
The full high-modulus estimate, up to the off-diagonal input.
Based on the Wang S4 distribution argument, using the modules
APClosure, APSparse, APType of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open scoped ArithmeticFunction.zeta
open private FIGold.ap_centered_add from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
open private FIGold.mass_saving from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
open private FIGold.weighted_eq_tuples from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums
open private FIGold.block_large from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.ArithmeticSums

def large7 (k L : ℕ) : Finset ℕ := (r7High k).filter (Nat.Coprime L)

private lemma hbMax_le_target {k L : ℕ} (hk : 4 ≤ k) (hl : 2 ^ k ≤ 2 * L) : hbMax k ≤ L := by
  let H : ℝ := (2 ^ k : ℕ)
  have h₁₆ : 16 ≤ H := by dsimp [H]; exact_mod_cast FIGold.block_large hk
  have h₁ : 1 ≤ H := by linarith
  have hH := zero_lt_one.trans_le h₁
  have hroot : 2 ≤ H ^ (1/4 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) hH.le (by norm_num)]
    norm_num
    exact h₁₆
  have hd : (hbMax k : ℝ) ≤ H ^ (3/4 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hH.le (58305/100000))).trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  have hprod : 2 * (hbMax k : ℝ) ≤ H := by
    calc
      _ ≤ H ^ (1/4 : ℝ) * H ^ (3/4 : ℝ) := mul_le_mul hroot hd (by positivity) (by positivity)
      _ = H := by rw [← Real.rpow_add hH, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
  have hprod' : 2 * hbMax k ≤ 2 ^ k := by dsimp [H] at hprod; exact_mod_cast hprod
  omega

private lemma above_eq (k L : ℕ) :
    (large7 k L).filter (fun r => hbT k < r) =
      (r7Above (49999/100000) k).filter (fun r => Nat.Coprime L r) := by
  ext r
  constructor
  · intro h
    obtain ⟨hr, ht⟩ := mem_filter.mp h
    obtain ⟨hh, hc⟩ := mem_filter.mp hr
    obtain ⟨hI, ho⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht, (mem_Ioc.mp hI).2⟩, ho⟩, hc⟩
  · intro h
    obtain ⟨hr, hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(r7_modulus_ranges k).2.2 hr, hc⟩,
      (mem_Ioc.mp (mem_filter.mp hr).1).1⟩

private theorem moduli_below_target :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2^k ≤ 2*L →
      r7Above (49999/100000) k ⊆ Ioc 0 L := by
  filter_upwards [eventually_ge_atTop 4] with k hk L hL r hr
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt h₁,h₂.trans (hbMax_le_target hk hL)⟩

variable {opt : BOptions}

def WindowHigh (opt : BOptions) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ r7High k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        FlexWindow opt J k c →
      |weightedError (large7 k L) c (progressionError L)| ≤ ε * scale k

theorem window_ap_of_reduced {b : ℕ} {A B : ℕ → ArithmeticFunction ℝ}
    (hn : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (A H) (B H))
    (h : BlockReduced opt b B) : BlockSaving opt (fun H L r => apCentered L r (A H)) := by
  intro hg J ε he
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J _ (half_pos he),ht.eventually (ap_eventually_transfer J b (half_pos he)),
    moduli_below_target] with k hk htr hmod L heven hlo hhi c hc
  obtain ⟨f,hf,hw⟩ := hk L heven hlo hhi
  have hL : 0 < L := by
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have h₁ := htr L hL hhi _ c _ _ f (hmod L hlo)
    (fun r hr => hc.1 r ((r7_modulus_ranges k).2.2 hr)) (hn (by positivity)) hf
  have h₂ := hw c hc.2
  have hsum := (abs_sub_le (weightedError (r7Above (49999/100000) k) c
    (fun r => apCentered L r (A (2^k))))
    (weightedError (r7Above (49999/100000) k) c (apSum L f)) 0)
  rw [sub_zero,sub_zero] at hsum
  exact hsum.trans ((add_le_add h₁ h₂).trans_eq (by unfold scale; ring))

private lemma window_ap_long_saving (A : ArithmeticFunction ℝ) (B : ℕ → ArithmeticFunction ℝ)
    (ha : R3Increasing A) (hb : ∀ H L, R3Cofactor L (B H) 2) :
    BlockSaving opt (fun H L r => apCentered L r (B H * r7Long H A)) := by
  intro _ J ε he
  filter_upwards [r7_typeI_log_saving J 1 he] with k hk L hL hlo hle c hc
  have hpos : 0 < L := by
    have h : 0 < (2:ℕ)^k := by positivity
    omega
  have hs : r7Above (49999/100000) k ⊆ oddInterval 0 (hbMax k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  have hf : TypePointwise k (fun r => apCentered L r (B (2^k) * r7Long (2^k) A)) :=
    fun _ hr => type_pointwise hL hpos hle hr ha (hb _ _)
  simpa only [pow_one,scale] using hk _ hf _ hs c
    (fun r hr => hc.1 r ((r7_modulus_ranges k).2.2 hr))

private lemma window_ap_saving_add {F G K : ℕ → ℕ → ℕ → ℝ}
    (he : ∀ H L r, K H L r = F H L r + G H L r)
    (hf : BlockSaving opt F) (hg : BlockSaving opt G) : BlockSaving opt K := by
  intro h J ε hε
  filter_upwards [hf h J _ (half_pos hε), hg h J _ (half_pos hε)] with k hk hk' L hL hlo hle c hc
  let S := r7Above (49999/100000) k
  have he' : weightedError S c (K (2^k) L) =
      weightedError S c (F (2^k) L) + weightedError S c (G (2^k) L) := by
    simp only [weightedError, he, mul_add, sum_add_distrib]
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add (hk L hL hlo hle c hc)
    (hk' L hL hlo hle c hc)).trans_eq (by ring))

theorem window_ap_pair_long (hp : BlockSaving opt (fun H L r => apCentered L r (r7Pair H))) :
    BlockSaving opt apPair := by
  refine window_ap_saving_add ?_ hp (window_ap_long_saving log r3M r3_log_increasing
    (fun _ L => r3_moebius_cofactor L _ _))
  intro H L r
  unfold apPair r7Pair r7L r3M
  rw [← FIGold.ap_centered_add, mul_comm _ (r7Long H log), ← add_mul, r7Short_add_long]

/-- The quadruple has two long cases, separated according to the logarithmic factor. -/
theorem window_ap_quad_long (hq : BlockSaving opt (fun H L r => apCentered L r (r7Quad H))) :
    BlockSaving opt apQuad := by
  have hl := window_ap_long_saving (opt := opt) log (fun H => ((ζ : ArithmeticFunction ℝ) * r3M H) * r3M H)
    r3_log_increasing (fun _ L => r3_triple_cofactor r3_zeta_increasing L _)
  have hz := window_ap_long_saving (opt := opt) (ζ : ArithmeticFunction ℝ) (fun H => r7Pair H * r3M H)
    r3_zeta_increasing short_cofactor
  refine window_ap_saving_add ?_ hq (window_ap_saving_add (fun _ _ _ => rfl) hl hz)
  intro H L r
  let M := r3M H
  change apCentered L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M)) = _
  rw [← FIGold.ap_centered_add, ← FIGold.ap_centered_add]
  congr 1
  unfold r7Quad r7Pair r7L r7Z
  calc
    _ = ((r7Short H log + r7Long H log) * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r7Short_add_long]
    _ = (r7Short H log * M) * ((r7Short H (ζ : ArithmeticFunction ℝ) +
        r7Long H (ζ : ArithmeticFunction ℝ)) * M) +
        (r7Long H log * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r7Short_add_long H (ζ : ArithmeticFunction ℝ), add_mul, add_mul]
    _ = _ := by dsimp [M]; ring

theorem window_high_of_tuples (hp : BlockSaving opt apPair) (hq : BlockSaving opt apQuad) : WindowHigh opt := by
  intro hg J ε hε
  have he : 0 < ε / 5 := by positivity
  filter_upwards [hp hg J _ he, hq hg J _ he, FIGold.mass_saving hg J he, small_error hg J _ he,
    eventually_ge_atTop 4] with k h₂ h₄ hm hlo hk
  intro L hL hl hu c hc
  let H : ℕ := 2 ^ k
  let T := r7Above (49999 / 100000) k
  let S := T.filter (fun r => Nat.Coprime L r)
  let R := (large7 k L).filter (fun r => ¬ hbT k < r)
  have hs : S ⊆ Ioc 0 L := by
    intro r hr
    have hI := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hI.1, hI.2.trans (hbMax_le_target hk hl)⟩
  have hpair : |weightedError T c (apPair H L)| ≤ ε / 5 * scale k := h₂ L hL hl hu c hc
  have hquad : |weightedError T c (apQuad H L)| ≤ ε / 5 * scale k := h₄ L hL hl hu c hc
  have hmass : |weightedError S c (hbMass L)| ≤ ε / 5 * scale k := by
    have hL₂ : 2 ≤ L := by have := FIGold.block_large hk; omega
    exact hm L hL hL₂ hu S c hs
      (fun r hr => hc.1 r ((r7_modulus_ranges k).2.2 (mem_filter.mp hr).1))
  have hlow : |weightedError R c (progressionError L)| ≤ ε / 5 * scale k := by
    refine hlo L hL hl hu R c ?_ ?_
    · intro r hr
      obtain ⟨hlarge, ht⟩ := mem_filter.mp hr
      obtain ⟨hhigh, hcop⟩ := mem_filter.mp hlarge
      obtain ⟨hI, ho⟩ := mem_filter.mp hhigh
      exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hI).1, ho, hcop, le_of_not_gt ht⟩
    · exact fun r hr => hc.1 r (mem_filter.mp (mem_filter.mp hr).1).1
  have hdecomp : weightedError (large7 k L) c (progressionError L) =
      weightedError S c (progressionError L) + weightedError R c (progressionError L) := by
    have h := sum_filter_add_sum_filter_not (large7 k L) (fun r => hbT k < r)
      (fun r => c r * progressionError L r)
    rw [above_eq] at h
    exact h.symm
  dsimp only [S] at hdecomp
  rw [FIGold.weighted_eq_tuples hu T c] at hdecomp
  rw [hdecomp, abs_le]
  rw [abs_le] at hpair hquad hmass hlow
  dsimp only [S, H] at hpair hquad hmass
  constructor <;> linarith only [hpair.1, hpair.2, hquad.1, hquad.2, hmass.1, hmass.2,
    hlow.1, hlow.2]


theorem distribution_of_good (h : AdaptedBound opt goodCost) : WindowHigh opt := by
  obtain ⟨hp,hq⟩ := reduced_of_blocks (common_of_mixed (adjusted_move h))
  exact window_high_of_tuples
    (window_ap_pair_long (window_ap_of_reduced (A := r7Pair) r7_pair_near hp))
    (window_ap_quad_long (window_ap_of_reduced (A := r7Quad) r7_quad_near hq))

end WangS7
end

end

section

/-!
A single estimate independent of the choice of sieve weights.
Based on the Wang S4 distribution argument, using the modules
UpperBlock, SmallModuli of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus

open Dyadic2k.RI hiding progressionError DirichletGRH
open FIGold (smallMods upperSum goodCost)

variable {k N : ℕ}

private theorem upper_split_error (k H : ℕ) (w : ArithmeticFunction ℝ)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime H d) :
    weightedError (oddModuli (hbMax k)) w (progressionError H) =
      weightedError (smallMods k H) w (progressionError H) +
      weightedError (large7 k H) w (progressionError H) := by
  have hlow : lowCutoff k ≤ hbMax k := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le _ (by norm_num [limit])
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by decide))
  have hh (d : ℕ) : d ∈ large7 k H ↔
      (lowCutoff k < d ∧ d ≤ hbMax k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [large7, r7High, oddInterval, lowCutoff, hbMax,
      mem_filter, mem_Ioc, and_assoc]
  have hl (d : ℕ) : d ∈ smallMods k H ↔
      (0 < d ∧ d ≤ lowCutoff k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [smallMods, mem_filter, mem_Ioc, and_assoc]
  have hdis : Disjoint (smallMods k H) (large7 k H) := by
    exact disjoint_left.mpr (fun d hd hd' => (not_lt_of_ge ((hl d).mp hd).1.2) ((hh d).mp hd').1.1)
  have hun (d : ℕ) : d ∈ smallMods k H ∪ large7 k H ↔
      d ∈ oddModuli (hbMax k) ∧ Nat.Coprime H d := by
    rw [mem_union, hl, hh, oddModuli, mem_filter, mem_Icc]
    constructor
    · rintro (⟨⟨hd0, hd⟩, ho, hcop⟩ | ⟨⟨hd0, hd⟩, ho, hcop⟩)
      · exact ⟨⟨⟨hd0, hd.trans hlow⟩, ho⟩, hcop⟩
      · exact ⟨⟨⟨by omega, hd⟩, ho⟩, hcop⟩
    · rintro ⟨⟨⟨hd0, hd⟩, ho⟩, hcop⟩
      rcases le_or_gt d (lowCutoff k) with h|h
      · exact Or.inl ⟨⟨hd0, h⟩, ho, hcop⟩
      · exact Or.inr ⟨⟨h, hd⟩, ho, hcop⟩
  unfold weightedError
  rw [← sum_union hdis]
  symm
  refine sum_subset (fun d hd => ((hun d).mp hd).1) ?_
  intro d hd hnot
  have hw : w d = 0 := by
    by_contra hne
    exact hnot ((hun d).mpr ⟨hd, hc d hne⟩)
  rw [hw, zero_mul]

theorem tau_bound {w : ArithmeticFunction ℝ} {j J : ℕ} (hj : j ≤ J)
    (h : ∀ d, |w d| ≤ (d.divisors.card : ℝ)^j) (d : ℕ) :
    |w d| ≤ ((J:ℝ)+1) * (d.divisors.card : ℝ)^J := by
  by_cases hd : d = 0
  · subst d
    simp only [ArithmeticFunction.map_zero, abs_zero]
    positivity
  have hc : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd⟩
  exact (h d).trans ((pow_le_pow_right₀ hc hj).trans
    (le_mul_of_one_le_left (by positivity) (by simp)))

theorem progression {w : ArithmeticFunction ℝ} (hs : Supported (hbMax k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime N d) :
    upperSum N w = (N:ℝ) * oddTotientMass (hbMax k) w +
      (weightedError (smallMods k N) w (progressionError N) +
        weightedError (large7 k N) w (progressionError N)) := by
  have hsup : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ hbMax k :=
    fun d hd => Classical.byContradiction fun hn => hd (hs d hn)
  rw [← upper_split_error k N _ hc]
  exact FIGold.upper_expansion N _ _ hsup

theorem dyadic_scale (hN : 1 < N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k) :
    scale k ≤ 4 * base N := by
  have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h := mul_le_mul_of_nonneg_right (sing_half N) (Nat.cast_nonneg N (α := ℝ))
  refine (FIGold.upper_scale_le hN hl hu).trans ?_
  unfold base
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hn.le


def SmallDivisors (w : ArithmeticFunction ℝ) : Prop :=
  ∃ j : ℕ, j ≤ 3 ∧ ∀ r, |w r| ≤ (r.divisors.card : ℝ)^j

def cap (k N : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  (N:ℝ) * oddTotientMass (hbMax k) w + 1/100000000 * base N

def UniformAt (ch : Choice) (J k : ℕ) : Prop :=
  ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ w : ArithmeticFunction ℝ, Supported (hbMax k) w →
      (∀ r, w r ≠ 0 → Nat.Coprime N r) → SmallDivisors w →
      FlexSplit ch J k (↑w : ℕ → ℝ) → upperSum N w ≤ cap k N w

theorem eventual_uniform {ch : Choice} {opt : BOptions} (hgrh : DirichletGRH)
    (hgood : AdaptedBound opt goodCost) (hlift : Lift ch opt) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, UniformAt ch J k := by
  obtain ⟨K,hK,hlift'⟩ := hlift J
  have he : (0:ℝ) < 1/1000000000 := by norm_num
  filter_upwards [FIGold.low_estimate hgrh 3 _ he,
    distribution_of_good hgood hgrh K _ he, hlift', eventually_ge_atTop 200]
    with k hlo hhi hw hk
  intro N heven hl hu w hsup hc ht hf
  have hN : 1 < N := by
    have h : 4 ≤ (2:ℕ)^k := by
      exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  obtain ⟨j,hj,hb⟩ := ht
  have hl' := hlo N heven hl hu w (fun r _ => tau_bound hj hb r)
  have hh' := hhi N heven hl hu w ⟨(fun r _ => tau_bound (by omega : j ≤ K) hb r),
    hw _ hf⟩
  rw [progression hsup hc, cap]
  linarith only [dyadic_scale hN hl hu, (abs_le.mp hl').2, (abs_le.mp hh').2,
    base_pos universal_half hN]

def LowerAt (ch : Choice) (J k : ℕ) (δ : ℝ) : Prop :=
  ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ w : ArithmeticFunction ℝ, Supported (hbMax k) w →
      (∀ r, w r ≠ 0 → Nat.Coprime N r) → SmallDivisors w →
      FlexSplit ch J k (↑w : ℕ → ℝ) →
        (N:ℝ) * oddTotientMass (hbMax k) w ≤ upperSum N w + δ * base N

theorem eventual_lower {ch : Choice} {opt : BOptions} (hgrh : DirichletGRH)
    (hgood : AdaptedBound opt goodCost) (hlift : Lift ch opt) (J : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, LowerAt ch J k δ := by
  obtain ⟨K,hK,hlift'⟩ := hlift J
  have he : 0 < δ / 8 := by positivity
  filter_upwards [FIGold.low_estimate hgrh 3 _ he,
    distribution_of_good hgood hgrh K _ he, hlift', eventually_ge_atTop 200]
    with k hlo hhi hw hk
  intro N heven hl hu w hsup hc ht hf
  have hN : 1 < N := by
    have h : 4 ≤ (2:ℕ)^k := by
      exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  obtain ⟨j,hj,hb⟩ := ht
  have hl' := hlo N heven hl hu w (fun r _ => tau_bound hj hb r)
  have hh' := hhi N heven hl hu w ⟨(fun r _ => tau_bound (by omega : j ≤ K) hb r),
    hw _ hf⟩
  rw [progression hsup hc]
  linarith only [mul_le_mul_of_nonneg_left (dyadic_scale hN hl hu) hδ.le,
    (abs_le.mp hl').1, (abs_le.mp hh').1]

end WangS7
end

/-!
Uniform bound for weights admitting stable splitting.
Based on the Wang S4 distribution argument, using the modules
MoveBranch and UpperBound of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

theorem uniform_of_stable {shape : Shape} (hgrh : DirichletGRH)
    (hgood : AdaptedBound (BoxOptions shape) goodCost)
    (hs : Stable shape) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, UniformAt (FourChoice shape) J k :=
  eventual_uniform hgrh hgood (lift_of_stable (shape := shape) hs) J

theorem uniform_of_square {shape : Shape} (hgrh : DirichletGRH)
    (h : SquareTest shape) (hs : Stable shape) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, UniformAt (FourChoice shape) J k :=
  uniform_of_stable hgrh (good_of_square h) hs J

theorem uniform_lower_of_square {shape : Shape} (hgrh : DirichletGRH)
    (h : SquareTest shape) (hs : Stable shape) (J : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, LowerAt (FourChoice shape) J k δ :=
  eventual_lower hgrh (good_of_square h) (lift_of_stable (shape := shape) hs) J δ hδ

end WangS7
end

end
