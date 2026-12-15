import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Wide

section

/-! Small boxes for an arbitrary fixed number of factors. Based on
@gfhdhytghd, PortWangRefinedExcludedSemiprimeUpper/BrickAuxTile*.lean,
Goldbach-Proofs b2a343c18a578b18e8350e71caf5dbe8dd171e4b (Apache-2.0). -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open EXBrick (Brick val brPrice segment)
open BB.Blocks (Site)
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {k L r H i : ℕ}

structure Side (L : ℕ) (S : Finset ℕ) : Prop where
  mem : ∀ p ∈ S, Nat.Prime p ∧ L.Coprime p ∧ (L:ℝ)^(0.00004:ℝ) ≤ p ∧ p ≤ L
  between : ∀ a ∈ S, ∀ b ∈ S, ∀ p : ℕ, p.Prime → L.Coprime p → a ≤ p → p ≤ b → p ∈ S

def MediumSide (L : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, (L:ℝ)^(0.0801:ℝ) ≤ p ∧ (p:ℝ) ≤ (L:ℝ)^(0.24:ℝ)

structure Box (L : ℕ) (S : Fin r → Finset ℕ) : Prop where
  sides : ∀ j, Side L (S j)
  mid : ∃ j, MediumSide L (S j)

def Meets (L v : ℕ) := v < L ∧ (L-v).Prime ∧ (L:ℝ)^(0.7:ℝ) ≤ (L-v:ℕ)

namespace Micro
variable {n : ℕ} {S : Fin r → Finset ℕ} {t q : Fin r → ℕ}

def slot (n p : ℕ) := Nat.log 2 (p^n)
def labels (r k n : ℕ) := Fintype.piFinset (fun _ : Fin r => range (k*n+1))
def row (n : ℕ) (T : Finset ℕ) (t : ℕ) := T.filter (fun p => slot n p = t)
def bot (T : Finset ℕ) := if h : T.Nonempty then T.min' h - 1 else 0
def top (T : Finset ℕ) := if h : T.Nonempty then T.max' h else 0
def tile (n : ℕ) (S : Fin r → Finset ℕ) (t : Fin r → ℕ) : Brick r :=
  ⟨fun j => bot (row n (S j) (t j)), fun j => top (row n (S j) (t j))⟩

lemma slot_mono : Monotone (slot n) :=
  fun _ _ hp => Nat.log_mono_right (Nat.pow_le_pow_left hp n)

lemma mem_segment_row {T : Finset ℕ} {j p : ℕ} (hT : Side L T) :
    p ∈ segment L (bot (row n T j)) (top (row n T j)) ↔ p ∈ row n T j := by
  by_cases hs : (row n T j).Nonempty
  · rw [bot,top,dite_eq_left hs,dite_eq_left hs]
    constructor
    · intro hp
      obtain ⟨hm,hpr,hcp⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
      have hmin : (row n T j).min' hs ≤ p := by omega
      obtain ⟨h₁,e₁⟩ := mem_filter.mp ((row n T j).min'_mem hs)
      obtain ⟨h₂,e₂⟩ := mem_filter.mp ((row n T j).max'_mem hs)
      refine mem_filter.mpr ⟨hT.between _ h₁ _ h₂ _ hpr hcp hmin hu,?_⟩
      exact le_antisymm ((slot_mono hu).trans_eq e₂) (e₁.symm.trans_le (slot_mono hmin))
    · intro hp
      have h₁ := (row n T j).min'_le _ hp
      obtain ⟨hpr,hcp,_,_⟩ := hT.mem p (mem_filter.mp hp).1
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,(row n T j).le_max' _ hp⟩, hpr,hcp⟩
      have := hpr.pos
      omega
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [bot,top,EXBrick.segment]
    omega

lemma mem_tile (hb : Box L S) :
    q ∈ (tile n S t).points L ↔ q ∈ Fintype.piFinset S ∧ (fun j => slot n (q j)) = t := by
  simp only [EXBrick.Brick.points,EXBrick.Brick.side,tile,Fintype.mem_piFinset,
    mem_segment_row (hb.sides _)]
  simp only [row,mem_filter,forall_and,funext_iff]

lemma cover (n : ℕ) (hb : Box L S) (s : Site k L) (hq : q ∈ Fintype.piFinset S) :
    (fun j => slot n (q j)) ∈ labels r k n := by
  refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.lt_succ_of_le ?_)
  have hu := ((hb.sides j).mem _ (Fintype.mem_piFinset.mp hq j)).2.2.2
  refine (slot_mono (n:=n) (hu.trans s.high)).trans_eq ?_
  rw [slot, ← pow_mul, Nat.log_pow (by decide : 1 < 2)]

lemma log_ratio {a b : ℕ} {δ : ℝ} (hd : 0 < δ) (ha : 0 < a) (hn : 0 < n)
    (hscale : 2 ≤ 1 + (n:ℝ) * δ)
    (he : slot n b = slot n a) :
    (b:ℝ) ≤ (1+δ) * (a:ℝ) := by
  have hh : b^n < 2 * a^n := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b^n)
    unfold slot at he
    rw [he, pow_succ'] at h
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (pow_ne_zero _ ha.ne')))
  have hb : (2:ℝ) ≤ (1+δ) ^ n :=
    hscale.trans (one_add_mul_le_pow (by linarith) n)
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow]
  exact (show (b:ℝ)^n < 2*(a:ℝ)^n by exact_mod_cast hh).le.trans
    (mul_le_mul_of_nonneg_right hb (by positivity))

open scoped Topology

lemma widths (r : ℕ) :
    ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ δ < 1/2 ∧ 0 < n ∧
      2 ≤ 1 + (n:ℝ)*δ ∧ (1+2*δ)^r ≤ 1.00001 := by
  have ht : Tendsto (fun x : ℝ => (1+2*x)^r) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    simpa using ((show Continuous (fun x : ℝ => (1+2*x)^r) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi (0:ℝ))).tendsto
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h₂ : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/2 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδ',hr⟩ := (h₁.and (h₂.and
    (ht.eventually (eventually_le_nhds (by norm_num : (1:ℝ)<1.00001))))).exists
  change 0 < δ at hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  exact ⟨δ,n,hδ,hδ', Nat.cast_pos.mp (lt_trans (by positivity) hn),
    by linarith [(div_lt_iff₀ hδ).mp hn],hr⟩

end Micro
end Compressed.Switch

end
end

section

/-! Small boxes for an arbitrary fixed number of factors. Based on
@gfhdhytghd, PortWangRefinedExcludedSemiprimeUpper/BrickAuxTile*.lean,
Goldbach-Proofs b2a343c18a578b18e8350e71caf5dbe8dd171e4b (Apache-2.0). -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open EXBrick (Brick val brPrice segment)
open BB.Blocks (Site)
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {k L r H i : ℕ}

namespace Micro
variable {n : ℕ} {S : Fin r → Finset ℕ} {t q : Fin r → ℕ} {δ : ℝ}

lemma lower {x : ℝ} {a : ℕ} (s : Site k L)
    (hlarge : 4 ≤ (L:ℝ)^(0.00002:ℝ)) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : (L:ℝ)^(x+0.00002) ≤ a) :
    ((2^k:ℕ):ℝ)^x ≤ ((a-1:ℕ):ℝ) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast s.pos
  have h0 : (0:ℝ) < L := zero_lt_one.trans_le h1
  have hgap := mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ (L:ℝ)^x)
  rw [← Real.rpow_add h0] at hgap
  have hbase := Real.one_le_rpow h1 hx
  have hpow : ((2^k:ℕ):ℝ)^x ≤ 2*(L:ℝ)^x := by
    refine (Real.rpow_le_rpow (by positivity) (show ((2^k:ℕ):ℝ) ≤ 2*L by exact_mod_cast s.low)
      hx).trans ?_
    rw [Real.mul_rpow (by norm_num) h0.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      hx').trans_eq (Real.rpow_one _)
  have h1a : 1 ≤ a := Nat.one_le_cast.mp (by linarith : (1:ℝ) ≤ a)
  rw [Nat.cast_sub h1a, Nat.cast_one]
  linarith

structure Small (H : ℕ) (b : Brick r) : Prop where
  ge : ∀ j, (H:ℝ)^(0.00002:ℝ) ≤ b.lo j
  ord : ∀ j, b.lo j ≤ b.hi j
  twice : ∀ j, b.hi j ≤ 2*b.lo j
  le : ∀ j, b.hi j ≤ H
  med : Medium H b
  ratio : (val b.hi : ℝ) ≤ 1.00001 * (val b.lo:ℝ)

lemma fine (hd : 0 < δ) (hd' : δ < 1/2) (hn : 0 < n)
    (hscale : 2 ≤ 1 + (n:ℝ) * δ) (hp : (1+2*δ)^r ≤ 1.00001) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ S : Fin r → Finset ℕ, Box L S → ∀ t : Fin r → ℕ,
      ((tile n S t).points L).Nonempty → Small (2^k) (tile n S t) := by
  have hlarge : ∀ᶠ L : ℕ in atTop, 4+2/δ ≤ (L:ℝ)^(0.00002:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00002)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  filter_upwards [WangSieve.eventually_on_block hlarge, BB.Blocks.logs.eventually_ge_atTop 1]
    with k hk hlog L s S hs t hne
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast s.pos
  have hr := hk L s.low
  have h4 : 4 ≤ (L:ℝ)^(0.00002:ℝ) := by linarith [show 0 < 2/δ by positivity]
  have hH : 0 < ((2^k:ℕ):ℝ) := by positivity
  obtain ⟨q,hq⟩ := hne
  let T (j : Fin r) := row n (S j) (t j)
  have he (j : Fin r) : (T j).Nonempty :=
    ⟨q j,(mem_segment_row (hs.sides j)).mp (Fintype.mem_piFinset.mp hq j)⟩
  let a (j : Fin r) := (T j).min' (he j)
  let b (j : Fin r) := (T j).max' (he j)
  have ha (j : Fin r) : a j ∈ S j ∧ slot n (a j) = t j :=
    mem_filter.mp ((T j).min'_mem (he j))
  have hb (j : Fin r) : b j ∈ S j ∧ slot n (b j) = t j :=
    mem_filter.mp ((T j).max'_mem (he j))
  have ha' (j : Fin r) := (hs.sides j).mem _ (ha j).1
  have hb' (j : Fin r) := (hs.sides j).mem _ (hb j).1
  have hlo (j : Fin r) : (tile n S t).lo j = a j - 1 :=
    dite_eq_left (he j)
  have hhi (j : Fin r) : (tile n S t).hi j = b j :=
    dite_eq_left (he j)
  have hh (j : Fin r) :
      ((tile n S t).hi j:ℝ) ≤ (1+2*δ) * ((tile n S t).lo j:ℝ) := by
    have hraw := log_ratio hd (ha' j).1.pos hn hscale ((hb j).2.trans (ha j).2.symm)
    have haL : 4+2/δ ≤ (a j:ℝ) :=
      hr.trans ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num :
       (0.00002:ℝ) ≤ 0.00004)).trans (ha' j).2.2.1)
    have hpay := (div_le_iff₀ hd).mp (by linarith only [haL] : 2/δ ≤ (a j:ℝ)-4)
    rw [hhi,hlo,Nat.cast_sub (ha' j).1.pos,Nat.cast_one]
    linarith only [hraw,hpay,hd]
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_,?_,?_⟩
  · rw [hlo]
    apply lower s h4 (by norm_num) (by norm_num)
    rw [show (0.00002:ℝ)+0.00002 = 0.00004 by norm_num]
    exact (ha' j).2.2.1
  · rw [hlo,hhi]
    exact (Nat.sub_le _ _).trans (min'_le (T j) _ ((T j).max'_mem (he j)))
  · have hu := (hh j).trans (mul_le_mul_of_nonneg_right (by linarith : 1+2*δ ≤ 2)
      (Nat.cast_nonneg _))
    exact_mod_cast hu
  · rw [hhi]
    exact (hb' j).2.2.2.trans s.high
  · obtain ⟨j,hj⟩ := hs.mid
    obtain ⟨h₁,h₂⟩ := hj _ (ha j).1
    have h₃ := lower (a:=a j) (x:=0.08) s h4 (by norm_num) (by norm_num)
      ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.08:ℝ)+0.00002 ≤ 0.0801)).trans h₁)
    have h₄ : (((a j)-1:ℕ):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.33334:ℝ) := by
      refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (h₂.trans ?_)
      exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.24:ℝ)≤0.33334)).trans
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr s.high) (by norm_num))
    have hlog' : 0 < Real.log ((2^k:ℕ):ℝ) := zero_lt_one.trans_le hlog
    refine ⟨j,?_⟩
    rw [hlo]
    constructor
    · apply (le_div_iff₀ hlog').mpr
      have h := Real.log_le_log (Real.rpow_pos_of_pos hH _) h₃
      rwa [Real.log_rpow hH] at h
    · apply (div_le_iff₀ hlog').mpr
      have h := Real.log_le_log ((Real.rpow_pos_of_pos hH _).trans_le h₃) h₄
      rwa [Real.log_rpow hH] at h
  · unfold EXBrick.val
    rw [Nat.cast_prod,Nat.cast_prod]
    have hh' := prod_le_prod₀ (s:=univ) (fun j _ => Nat.cast_nonneg (α:=ℝ) ((tile n S t).hi j))
      (fun j _ => hh j)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right hp (by positivity))

end Micro
end Compressed.Switch

end
end

section

/-! Small boxes for an arbitrary fixed number of factors. Based on
@gfhdhytghd, PortWangRefinedExcludedSemiprimeUpper/BrickAuxTile*.lean,
Goldbach-Proofs b2a343c18a578b18e8350e71caf5dbe8dd171e4b (Apache-2.0). -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open EXBrick (Brick val brPrice segment)
open BB.Blocks (Site)
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {k L r H i : ℕ}

open BB.Blocks WangSieve
namespace Micro

private lemma labels_card {r k n : ℕ}
    (ht : (2*(n:ℝ)+2) ≤ Real.log ((2^k : ℕ):ℝ)) :
    ((labels r k n).card : ℝ) ≤ Real.log ((2^k : ℕ):ℝ)^(2*r) := by
  let X := Real.log ((2^k : ℕ):ℝ)
  have hX : (2*(n:ℝ)+2) ≤ X := ht
  have hk : (k:ℝ) ≤ 2*X := by
    unfold X
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2) (Nat.cast_nonneg k)]
  have hbase : (↑(k*n+1:ℕ):ℝ) ≤ X^2 := by
    push_cast
    have h2 : 2 ≤ X := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith only [h2,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right hX (show 0 ≤ X by linarith)]
  rw [labels,Fintype.card_piFinset_const,card_range,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) hbase r).trans
    (pow_mul X 2 r).symm.le

private lemma price_compare {k L : ℕ} (s : Site k L) :
    save (2^k) 2 ≤ 4 * WangSieve.H L := by
  have h : (1:ℝ) < L := by exact_mod_cast (show 1 < L by have := s.big; omega)
  have hlog := Real.log_pos h
  have hs := Real.log_le_log (zero_lt_one.trans h) (Nat.cast_le.mpr s.high)
  have hu : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast s.low
  have hl : ((2^k:ℕ):ℝ) ≤ 4*(sing L * L) := by
    linarith only [hu,mul_le_mul_of_nonneg_right (sing_half L) (Nat.cast_nonneg L)]
  rw [WangSieve.H, ← mul_div_assoc]
  exact div_le_div₀ ((Nat.cast_nonneg _).trans hl) hl (by positivity)
    (pow_le_pow_left₀ hlog.le hs 2)

theorem labels_error (r n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ((labels r k n).card:ℝ) * save (2^k) (3+2*r) ≤ ε * WangSieve.H L := by
  filter_upwards [logs.eventually_ge_atTop (2*(n:ℝ)+2),logs.eventually_ge_atTop (4/ε)]
    with k ht he' L s
  have hp : 0 < Real.log ((2^k:ℕ):ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine le_trans (mul_le_mul_of_nonneg_right (labels_card (r:=r) (n:=n) ht) (save_nonneg _ _)) ?_
  rw [save_scale hp 3 (2*r)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  calc
    _ ≤ (Real.log ((2^k:ℕ):ℝ)*ε) * save (2^k) 3 :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp he') (save_nonneg _ _)
    _ = ε * save (2^k) 2 := by
      rw [mul_comm _ ε,mul_assoc,← save_scale hp 2 1,pow_one]
    _ ≤ ε * (4 * WangSieve.H L) := mul_le_mul_of_nonneg_left (price_compare s) he.le
    _ = _ := by ring

def Narrow (A B a b C : ℝ) : Prop :=
  0.5 ≤ A ∧ B ≤ 1 ∧ a*1.00001 < A ∧ 1.00001*B ≤ b ∧
    (9 ≤ C ∨ (6.7771 ≤ C ∧ B ≤ 0.99898))

lemma band {b : Brick r} {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    (val b.lo : ℝ) ≤ val q ∧ (val q : ℝ) ≤ val b.hi := by
  have hs (j : Fin r) : b.lo j < q j ∧ q j ≤ b.hi j :=
    mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).1
  exact ⟨Nat.cast_le.mpr (prod_le_prod fun j _ => (hs j).1.le),
    Nat.cast_le.mpr (prod_le_prod fun j _ => (hs j).2)⟩

lemma local_bound {A B a b C : ℝ} (w : Narrow A B a b C) (s : Site k L)
    {T : Brick r} (ht : Small (2^k) T) {q : Fin r → ℕ}
    (hq : q ∈ T.points L) (hq' : A*L ≤ val q ∧ (val q:ℝ) ≤ B*L) :
    T.WideValid (2^k) ∧ (9 ≤ C ∨ (6.7771 ≤ C ∧ T.Central (2^k) L ∧ Medium (2^k) T)) ∧
    ∀ p ∈ T.points L, a*L < val p ∧ (val p:ℝ) ≤ b*L := by
  obtain ⟨hA,hB,ha,hb,hC⟩ := w
  have hl : (0:ℝ) < L := by exact_mod_cast s.pos
  have hs : (L:ℝ) ≤ ((2^k:ℕ):ℝ) := Nat.cast_le.mpr s.high
  have ht' : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast s.low
  obtain ⟨h₁,h₂⟩ := band hq
  obtain ⟨hq₁,hq₂⟩ := hq'
  have h₃ := ht.ratio
  have h₄ := mul_le_mul_of_nonneg_right hB hl.le
  refine ⟨⟨ht.ge,ht.ord,ht.twice,ht.le,?_⟩,?_,?_⟩
  · have h : (val T.hi:ℝ) ≤ 2*((2^k:ℕ):ℝ) := by
      linarith only [h₃,h₁,hq₂,h₄,hs,hl]
    exact_mod_cast h
  · rcases hC with h|⟨hc,he⟩
    · exact Or.inl h
    refine Or.inr ⟨hc,⟨?_,?_⟩,ht.med⟩
    · have h : ((2^k:ℕ):ℝ) ≤ 400000 * (val T.lo:ℝ) := by
        linarith only [h₂,h₃,hq₁,hl,mul_le_mul_of_nonneg_right hA hl.le,ht']
      exact_mod_cast h
    · have h : 1000 * (val T.hi:ℝ) ≤ 999*(L:ℝ) := by
        linarith only [h₃,h₁,hq₂,mul_le_mul_of_nonneg_right he hl.le,hl]
      exact_mod_cast h
  · intro p hp
    obtain ⟨hp₁,hp₂⟩ := band hp
    constructor
    · linarith only [hp₁,h₂,h₃,hq₁,mul_lt_mul_of_pos_right ha hl]
    · linarith only [hp₂,h₁,h₃,hq₂,mul_le_mul_of_nonneg_right hb hl.le]

end Micro
end Compressed.Switch

end
end

section

/-! Small boxes for an arbitrary fixed number of factors. Based on
@gfhdhytghd, PortWangRefinedExcludedSemiprimeUpper/BrickAuxTile*.lean,
Goldbach-Proofs b2a343c18a578b18e8350e71caf5dbe8dd171e4b (Apache-2.0). -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open EXBrick (Brick val brPrice segment)
open BB.Blocks (Site)
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {k L r H i : ℕ}

open Micro

def rect (L : ℕ) (S : Fin r → Finset ℕ) (A B : ℝ) :=
  (Fintype.piFinset S).filter fun q =>
    A*L ≤ EXBrick.val q ∧ (EXBrick.val q:ℝ) ≤ B*L ∧ Meets L (EXBrick.val q)

def spread (L : ℕ) (S : Fin r → Finset ℕ) (a b : ℝ) :=
  (Fintype.piFinset S).filter fun q => a*L < EXBrick.val q ∧ (EXBrick.val q:ℝ) ≤ b*L

theorem rectangles (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L → ∀ S : Fin r → Finset ℕ, Box L S →
    ∀ {A B a b C : ℝ}, Narrow A B a b C →
    ((rect L S A B).card:ℝ) ≤
      C * brPrice L * ((spread L S a b).card:ℝ) + ε * WangSieve.H L := by
  obtain ⟨δ,n,hd,hd',hn,hsc,hp⟩ := widths r
  apply WangSieve.eventually_of_block
  filter_upwards [fine hd hd' hn hsc hp, per_box r (3+2*r), labels_error r n he,
    WangSieve.eventually_on_block (eventually_ge_atTop 8)] with k hf hper hpay hbig L hl hu hev
    S hs A B a b C w
  have s : Site k L := ⟨hev,hl,hu,hbig L hl⟩
  let T := (labels r k n).filter fun t =>
    ∃ q ∈ rect L S A B, q ∈ (tile n S t).points L
  have hsub : rect L S A B ⊆ T.biUnion (fun t => (tile n S t).candidates L) := by
    intro q hq
    obtain ⟨hq',_,_,hm⟩ := mem_filter.mp hq
    let t := fun j => Micro.slot n (q j)
    have hm' : q ∈ (tile n S t).points L := (mem_tile hs).mpr ⟨hq',rfl⟩
    have ht : t ∈ T := mem_filter.mpr ⟨cover n hs s hq',q,hq,hm'⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hm',hm⟩⟩
  have hd : (T : Set (Fin r → ℕ)).PairwiseDisjoint (fun t => (tile n S t).points L) := by
    intro t _ u _ htu
    exact disjoint_left.mpr fun _ ht hu =>
      htu (((mem_tile hs).mp ht).2.symm.trans ((mem_tile hs).mp hu).2)
  have hlocal (t) (ht : t ∈ T) :
      ((tile n S t).candidates L).card ≤
      C * brPrice L * (((tile n S t).points L).card:ℝ) + save (2^k) (3+2*r) ∧
      (tile n S t).points L ⊆ spread L S a b := by
    obtain ⟨_,q,hq,hq'⟩ := mem_filter.mp ht
    obtain ⟨_,ha,hb,_⟩ := mem_filter.mp hq
    obtain ⟨hv,hc,hh⟩ := local_bound w s (hf L s S hs t ⟨q,hq'⟩) hq' ⟨ha,hb⟩
    exact ⟨hper L s _ hv C hc,fun p h => mem_filter.mpr ⟨((mem_tile hs).mp h).1,hh p h⟩⟩
  have hvol : (∑ t ∈ T, (((tile n S t).points L).card:ℝ)) ≤ (spread L S a b).card := by
    have hc := card_le_card (biUnion_subset.mpr fun t ht => (hlocal t ht).2)
    rw [card_biUnion hd] at hc
    exact_mod_cast hc
  have hc : 0 ≤ C := by
    rcases w.2.2.2.2 with h|⟨h,_⟩ <;> linarith
  calc
    _ ≤ ∑ t ∈ T, (((tile n S t).candidates L).card:ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ t ∈ T, (C * brPrice L * (((tile n S t).points L).card:ℝ) +
        save (2^k) (3+2*r)) := sum_le_sum fun t ht => (hlocal t ht).1
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hvol (mul_nonneg hc (price_nn _)))
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
          (show T ⊆ labels r k n from filter_subset _ _)))
          (BB.Blocks.save_nonneg _ _)).trans (hpay L s))

lemma centre : Narrow 0.5 0.99898 0.49999 0.998995 6.7771 := by norm_num [Narrow]
lemma edge : Narrow 0.99898 1 0.99896 1.00002 9 := by norm_num [Narrow]

end Compressed.Switch

end
end
