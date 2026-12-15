import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Complement
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Weights

section

/-! Passing between marked paths and products of prime intervals. -/

open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open BB.WinCount (pool)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}
variable {p m : ℕ} {u₀ c y : ℝ}
open WuChen.Leaf (prefixMass)

def box (n L : ℕ) (xs : List ℕ) : Fin xs.length → Finset ℕ :=
  fun j => cellPrimes n L (xs.get j)

def cost (n : ℕ) (xs : List ℕ) := (xs.map (top n)).sum

structure Marked (n : ℕ) (xs : List ℕ) : Prop where
  hn : xs.Nodup
  hx : ∀ i ∈ xs, bottom ≤ bot n i
  ht : ∀ i ∈ xs, top n i ≤ 0.24
  mid : ∃ i ∈ xs, 0.0801 ≤ bot n i

lemma Marked.one (h : Marked n xs) (i) (hi : i ∈ xs) : top n i ≤ 1 :=
  (h.ht i hi).trans (by norm_num)

lemma Marked.boxed (h : Marked n xs) (hL : 1 ≤ L) : Box L (box n L xs) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  constructor
  · intro j
    constructor
    · intro p hp
      obtain ⟨hp,_,hd,h₁,h₂⟩ := band_mem.mp hp
      have hbot := h.hx _ (xs.get_mem j)
      refine ⟨hp,(hp.coprime_iff_not_dvd.mpr hd).symm,
        (Real.rpow_le_rpow_of_exponent_le hl ?_).trans h₁.le,?_⟩
      · exact (by norm_num [bottom] : (0.00004:ℝ) ≤ bottom).trans hbot
      · exact Nat.cast_le.mp (h₂.trans ((Real.rpow_le_rpow_of_exponent_le hl
          (h.one _ (xs.get_mem j))).trans_eq (Real.rpow_one _)))
    · intro a ha b hb p hp hc h₁ h₂
      have hp' := (band_gt ha).2.trans_le h₁
      exact band_mem.mpr ⟨hp,hp.odd_of_ne_two hp'.ne',hp.coprime_iff_not_dvd.mp hc.symm,
        (band_mem.mp ha).2.2.2.1.trans_le (Nat.cast_le.mpr h₁),
        (Nat.cast_le.mpr h₂).trans (band_mem.mp hb).2.2.2.2⟩
  · obtain ⟨i,hi,hb⟩ := h.mid
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    refine ⟨j,?_⟩
    intro p hp
    obtain ⟨_,_,_,h₁,h₂⟩ := band_mem.mp hp
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hl hb).trans h₁.le,
      h₂.trans (Real.rpow_le_rpow_of_exponent_le hl (h.ht _ (xs.get_mem j)))⟩

lemma list_prod (xs : List ℕ) (f : ℕ → ℝ) : (xs.map f).prod = ∏ j, f (xs.get j) := by
  have h := List.map_ofFn (g:=f) (f:=xs.get)
  rw [List.ofFn_get] at h
  rw [h,Fin.prod_ofFn]
  rfl

lemma capped (hL : 1 ≤ L) : Capped L (box n L xs) (cost n xs) := by
  intro x hx
  have h := List.map_ofFn (g:=top n) (f:=xs.get)
  rw [List.ofFn_get] at h
  rw [cost,h,Fin.sum_ofFn,Real.rpow_sum_of_pos (by positivity : 0 < (L:ℝ)),
    EXBrick.val,Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
    (band_mem.mp (Fintype.mem_piFinset.mp hx j)).2.2.2.2

lemma fee_le (n L : ℕ) (xs : List ℕ) : fee (box n L xs) ≤ prefixMass n L xs := by
  rw [WuChen.Leaf.prefixMass,list_prod]
  refine le_trans (b:=∏ j, ∑ p ∈ box n L xs j, 1 / (p:ℝ)) ?_ ?_
  · rw [prod_univ_sum]
    refine (le_of_eq (sum_congr rfl fun x _ => ?_))
    rw [EXBrick.val,Nat.cast_prod,prod_div_distrib,prod_const_one]
  · refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun j _ => ?_
    refine sum_le_sum fun p hp => one_div_le_one_div_of_le ?_ (by linarith)
    have hp' : 2 < (p:ℝ) := by exact_mod_cast (band_gt hp).2
    linarith

def select (n L m : ℕ) (xs : List ℕ) :=
  Fintype.piFinset fun j => (box n L xs j).filter (fun p => p ∣ m)

lemma selections (n L m : ℕ) (xs : List ℕ) :
    path n L xs m = ((select n L m xs).card:ℝ) := by
  rw [path,list_prod,select,Fintype.card_piFinset,Nat.cast_prod]
  rfl

lemma choose_dvd (hn : xs.Nodup) (hL : 1 ≤ L) (hm : 0 < m) {x : Fin xs.length → ℕ}
    (hx : x ∈ select n L m xs) : x ∈ Fintype.piFinset (box n L xs) ∧ EXBrick.val x ∣ m := by
  have h (i : Fin xs.length) := mem_filter.mp (Fintype.mem_piFinset.mp hx i)
  have hi : Set.InjOn x ↑(univ : Finset (Fin xs.length)) := by
    intro i _ j _ e
    by_contra hne
    have hne' : xs.get i ≠ xs.get j := fun he => hne (List.nodup_iff_injective_get.mp hn he)
    exact (disjoint_left.mp (cellPrimes_disjoint n hL hne')) (h i).1 (e.symm ▸ (h j).1)
  have hs : univ.image x ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(band_info (h i).1).1,(h i).2,hm.ne'⟩
  refine ⟨Fintype.mem_piFinset.mpr fun i => (h i).1,?_⟩
  have hd := (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd m)
  rw [prod_image hi] at hd
  exact hd

end Compressed.Switch

end
end

section

/-! Marked points with a rough complementary factor. -/

open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open BB.WinCount (pool)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}
variable {p m : ℕ} {u₀ c y : ℝ}
open WuChen.Leaf (prefixMass)

def samples (n L : ℕ) (xs : List ℕ) (y : ℝ) (m : ℕ) :=
  (select n L m xs).filter fun x => unsieved ((L:ℝ)^y) (m / EXBrick.val x)

def sampled (n L : ℕ) (xs : List ℕ) (y : ℝ) :=
  weigh L fun m => ((samples n L xs y m).card:ℝ)

lemma pool_coprime (hp : p ∈ pool L) : L.Coprime (L-p) :=
  ((Nat.coprime_self_sub_left (BB.WinCount.pool_lt hp).le).mpr
    (BB.WinCount.mem_pool.mp hp).2.2.symm).symm

lemma pool_size : ∀ᶠ L : ℕ in atTop, ∀ p ∈ pool L, (L:ℝ)^(0.7:ℝ) ≤ p := by
  have h : ∀ᶠ L : ℕ in atTop, 100000 ≤ (L:ℝ)^(0.3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.3)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [h,eventually_gt_atTop 0] with L h hL p hp
  have hv : (L:ℝ) ≤ 100000*p := by exact_mod_cast (BB.WinCount.mem_pool.mp hp).1.1.le
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L:ℝ)^(0.7:ℝ))
  rw [← Real.rpow_add (by positivity : 0 < (L:ℝ)),show (0.3:ℝ)+0.7 = 1 by norm_num,
    Real.rpow_one] at h'
  linarith

lemma pool_meets (hp : p ∈ pool L) (hb : (L:ℝ)^(0.7:ℝ) ≤ p) :
    0.5*L ≤ ((L-p:ℕ):ℝ) ∧ ((L-p:ℕ):ℝ) ≤ 1*L ∧ Meets L (L-p) := by
  obtain ⟨⟨_,hu⟩,hpr,_⟩ := BB.WinCount.mem_pool.mp hp
  have hl : (L:ℝ) ≤ 2*((L-p:ℕ):ℝ) := by exact_mod_cast (show L ≤ 2*(L-p) by omega)
  refine ⟨by linarith,by simp,
    (pool_range hp).2,?_⟩
  rwa [Nat.sub_sub_self (BB.WinCount.pool_lt hp).le, and_iff_right hpr]

lemma fiber (h : Marked n xs) (hp : p ∈ pool L) (hb : (L:ℝ)^(0.7:ℝ) ≤ p) :
    (samples n L xs y (L-p)).card ≤
      ((counted L (box n L xs) ((L:ℝ)^y) 0.5 1).filter fun q =>
        L - weight q = p).card := by
  have hL : 1 ≤ L := (BB.WinCount.mem_pool.mp hp).2.1.pos.trans (BB.WinCount.pool_lt hp)
  have hm := pool_range hp
  let f (x : Fin xs.length → ℕ) : Point xs.length := (x,(L-p) / EXBrick.val x)
  refine card_le_card_of_injOn f ?_ (fun _ _ _ _ he => congrArg Prod.fst he)
  intro x hx
  obtain ⟨hs,hu⟩ := mem_filter.mp hx
  obtain ⟨hx',hd⟩ := choose_dvd h.hn hL hm.1 hs
  have hv := val_pos (h.boxed hL) hx'
  have hn := Nat.div_pos (Nat.le_of_dvd hm.1 hd) hv
  have hw : weight (f x) = L-p := Nat.mul_div_cancel' hd
  have hc : L.Coprime (f x).2 := (pool_coprime hp).of_dvd_right
    (dvd_of_mul_left_dvd (show EXBrick.val x * (f x).2 ∣ L-p from
      dvd_of_eq hw))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hx',mem_Icc.mpr ⟨hn,(Nat.div_le_self ..).trans hm.2.le⟩⟩,hu,hc,?_⟩,?_⟩
  · rw [hw]
    exact pool_meets hp hb
  · rw [hw,Nat.sub_sub_self (BB.WinCount.pool_lt hp).le]

lemma counted_le (h : Marked n xs) (y : ℝ) :
    ∀ᶠ L : ℕ in atTop, sampled n L xs y ≤
      2.00005 * Real.log L * ((counted L (box n L xs) ((L:ℝ)^y) 0.5 1).card:ℝ) := by
  filter_upwards [pool_size,ratio_bounds] with L hp hr
  let V := counted L (box n L xs) ((L:ℝ)^y) 0.5 1
  let f : Point xs.length → ℕ := fun q => L-weight q
  have hc : ∑ p ∈ pool L, ((V.filter fun q => f q = p).card:ℝ) ≤ V.card := by
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hl := Real.log_natCast_nonneg L
  unfold sampled weigh
  calc
    _ ≤ ratio L * ∑ p ∈ pool L, Real.log L * ((V.filter fun q => f q = p).card:ℝ) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p h' => ?_) (ratio_nn L)
      have hpr := (BB.WinCount.mem_pool.mp h').2.1
      exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
        (Nat.cast_le.mpr (BB.WinCount.pool_lt h').le)) (Nat.cast_le.mpr (fiber h h' (hp p h')))
          (Nat.cast_nonneg _) hl
    _ ≤ _ := by
      rw [← mul_sum,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hr.2.1 hl) hc
        (sum_nonneg fun _ _ => by positivity) (by positivity)

lemma sieve_rough (he : Even L) (hc : L.Coprime m)
    (hs : ∀ q ∈ primeSet y L, ¬ q ∣ m) : unsieved ((L:ℝ)^y) m := by
  intro q hq hle hd
  have hn : ¬q ∣ L := hq.coprime_iff_not_dvd.mp (hc.of_dvd_right hd).symm
  have ho := hq.odd_of_ne_two (fun eq => hn (eq.symm ▸ even_iff_two_dvd.mp he))
  exact hs q (primeSet_mem.mpr ⟨hq,ho,hn,hle⟩) hd

lemma target_le (h : Marked n xs) (he : Even L) :
    target n L xs y ≤ sampled n L xs y := by
  apply weigh_mono
  intro p hp
  unfold I sieveSetIndicator
  split
  · rename_i hs
    have hu := sieve_rough he (pool_coprime hp) hs
    have hL : 1 ≤ L := (BB.WinCount.mem_pool.mp hp).2.1.pos.trans (BB.WinCount.pool_lt hp)
    rw [mul_one,selections]
    apply Nat.cast_le.mpr
    refine card_le_card fun x hx => mem_filter.mpr ⟨hx,?_⟩
    have hd := (choose_dvd h.hn hL (pool_range hp).1 hx).2
    intro q hq hle hdiv
    exact hu q hq hle (hdiv.trans (dvd_of_mul_left_dvd (dvd_of_eq (Nat.mul_div_cancel' hd))))
  · rw [mul_zero]
    exact Nat.cast_nonneg _

end Compressed.Switch

end
end

section

/-! Switch prices for a marked path and for an isolated small factor. -/

open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open BB.WinCount (pool)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}
variable {p m : ℕ} {u₀ c y : ℝ}
open WuChen.Leaf (prefixMass)

theorem Marked.sample_bound (h : Marked n xs) (hr : Residual (cost n xs) y u₀ c)
    (hM : 2.00005 * (3.392*c) ≤ M) :
    Below (fun L => sampled n L xs y) (fun L => M/y * massPath n xs * base L) := by
  intro ε hε
  have hc : 0 ≤ c := by linarith [hr.hc]
  have hy := hr.yp
  have ht := WuChen.Leaf.prefixMass_tendsto bottom_pos h.hx h.one
  have hmain : ∀ᶠ L : ℕ in atTop, 2.00005 * (3.392*c/y * prefixMass n L xs + ε/8) ≤
      M/y * massPath n xs + ε := by
    have hlim := ((ht.const_mul (3.392*c/y)).add_const (ε/8)).const_mul 2.00005
    refine hlim.eventually_le_const ?_
    have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM hy.le) (mass_nn h.hx)
    change 2.00005 * (3.392*c/y * massPath n xs + ε/8) < _
    simp only [div_eq_mul_inv] at hm ⊢
    linarith
  filter_upwards [hr.count_le xs.length (by positivity : 0 < ε/8),counted_le h y,hmain,
    eventually_gt_atTop 1] with L hct hle hm hL he
  have hs := h.boxed hL.le
  have h₁ := hct he _ hs (capped hL.le)
  have hl := Real.log_natCast_nonneg L
  have hH := scale_nn L
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fee_le n L xs)
    (by positivity : 0 ≤ 3.392*c/y)) hH
  refine hle.trans ?_
  calc
    _ ≤ 2.00005 * Real.log L * (3.392*c/y * prefixMass n L xs * WangSieve.H L +
        ε/8 * WangSieve.H L) :=
      mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left h₂ _)) (by positivity)
    _ = 2.00005 * (3.392*c/y * prefixMass n L xs + ε/8) * base L := by
      rw [base_eq hL]
      ring
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hm (base_pos universal_half hL).le

theorem Marked.switch (h : Marked n xs) (hy : bottom ≤ y) (hgap : cost n xs + 2*y < 1) :
    Bound n xs true y 0 (3.861/y) := by
  have hr : Residual (cost n xs) y 2 0.569 :=
    ⟨(by norm_num [bottom] : (0.00004:ℝ) ≤ bottom).trans hy, by norm_num,by norm_num,
      by linarith,omega_two⟩
  refine Below.transfer (h.sample_bound hr (by norm_num : (2.00005:ℝ)*(3.392*0.569) ≤ 3.861))
    (fun L _ he => target_le h he) fun L _ _ => ?_
  simp

theorem skew_bound (hi : 0.21 ≤ bot n i) (hi' : top n i ≤ 0.23)
    (hy : y = 1 - top n i - 0.00001) :
    Below (fun L => sampled n L [i] y) (fun L => 6.785/y * wt n i * base L) := by
  have h : Marked n [i] := by
    refine ⟨by simp,?_,?_,⟨i,by simp,by linarith⟩⟩
    · simpa using ((by norm_num [bottom] : bottom ≤ (0.21:ℝ)).trans hi)
    · simpa using (hi'.trans (by norm_num : (0.23:ℝ) ≤ 0.24))
  have hr : Residual (cost n [i]) y 1 1 := by
    refine ⟨by linarith,le_rfl,by norm_num,?_,omega_one⟩
    simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    linarith
  simpa [massPath] using
    h.sample_bound hr (by norm_num : (2.00005:ℝ)*(3.392*1) ≤ 6.785)

end Compressed.Switch

end
end

section

/-! The cost of the thin band of skew semiprimes. A rational shift of
the endpoint absorbs the mesh error, including the coarsest mesh. -/

open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open BB.WinCount (pool)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}
variable {p m : ℕ} {u₀ c y : ℝ}
open WuChen.Leaf (prefixMass)

theorem edge_low (n : ℕ) : Edge n 0.21 := by
  refine ⟨4200*(n+1),?_⟩
  unfold top step WuChen.Mesh.scale
  push_cast
  field_simp
  ring

theorem edge_high (n : ℕ) : Edge n 0.23 := by
  refine ⟨4600*(n+1),?_⟩
  unfold top step WuChen.Mesh.scale
  push_cast
  field_simp
  ring

theorem edge_start (n : ℕ) : Edge n 0.0801 := by
  refine ⟨1602*(n+1),?_⟩
  unfold top step WuChen.Mesh.scale
  push_cast
  field_simp
  ring

def skewExponent (n i : ℕ) := 1 - top n i - 0.00001

def skewPotential (x : ℝ) := Real.log x - Real.log (0.9999-x)

lemma skew_cell {a b : ℝ} (ha : 0.21 ≤ a) (hb : b ≤ 0.23) (hab : a < b)
    (he : b - a ≤ 1/20000) :
    6.785/(1-b-0.00001) * (Real.log b - Real.log a) ≤
      (6.785/0.9999) * (skewPotential b - skewPotential a) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have ha₁ : 0 < 0.9999-a := by linarith
  have hb₁ : 0 < 0.9999-b := by linarith
  have hc : 0 < 1-b-0.00001 := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb₁ ha₁)
  rw [Real.log_div hb₁.ne' ha₁.ne'] at h₂
  have h₃ : (b-0.00009)*(b/a-1) ≤ (1-b-0.00001)*(1-(0.9999-b)/(0.9999-a)) := by
    have h₄ : (b-0.00009)*(0.9999-a) ≤ (1-b-0.00001)*a := by linarith
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr hab.le)]
  unfold skewPotential
  field_simp
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ b-0.00009),
    mul_le_mul_of_nonneg_left h₂ hc.le]

lemma skew_integral : (6.785/0.9999)*(skewPotential 0.23 - skewPotential 0.21) ≤ 0.7914 := by
  have h : Real.log ((0.23/(0.9999-0.23))/(0.21/(0.9999-0.21))) ≤ 0.11662 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.11662) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)] at h
  unfold skewPotential
  linarith

lemma skew_price (n : ℕ) :
    ∑ i ∈ cells n 0.21 0.23, 6.785 / skewExponent n i * wt n i ≤ 0.7914 := by
  refine le_trans ?_ skew_integral
  rw [← WuChen.Peel.telescope (edge_low n) (edge_high n) (by norm_num) (by norm_num)
    (by norm_num), Finset.mul_sum]
  refine sum_le_sum fun i hi =>
    skew_cell (bot_ge (edge_low n) hi) (mem_cells.mp hi).2.2.2 (bot_lt n i) ?_
  unfold bot
  linarith only [step_le n]

end Compressed.Switch

end
end

section

/-! Separating the skew semiprimes from the compressed window. -/

open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open BB.WinCount (pool)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}
variable {p m : ℕ} {u₀ c y : ℝ}
open WuChen.Leaf (prefixMass)

def skew (L m : ℕ) : ℝ :=
  if ∃ q ∈ band 0.21 0.23 L, ∃ r : ℕ, r.Prime ∧ m = q*r then 1 else 0

lemma skew_nn (L m : ℕ) : 0 ≤ skew L m := by unfold skew; split <;> norm_num

lemma cell_of_band (n : ℕ) (hL : 1 ≤ L) {q : ℕ} (hq : q ∈ band 0.21 0.23 L) :
    ∃ i ∈ cells n 0.21 0.23, q ∈ cellPrimes n L i := by
  have h := WuChen.Peel.sum_X hL (edge_low n) (edge_high n) (by norm_num) (by norm_num)
    (by norm_num) q
  have hp : 0 < WuChen.hits (band 0.21 0.23 L) q :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,dvd_refl _⟩⟩)
  by_contra! hn
  apply hp.ne'
  rw [← h]
  refine sum_eq_zero fun i hi => ?_
  have he : ((cellPrimes n L i).filter fun p => p ∣ q) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp'
    obtain ⟨hm,hd⟩ := mem_filter.mp hp'
    have hx := (Nat.prime_dvd_prime_iff_eq (band_info hm).1 (band_info hq).1).mp hd
    exact hn i hi (hx ▸ hm)
  change ((((cellPrimes n L i).filter fun p => p ∣ q).card:ℕ):ℝ) = 0
  rw [he,card_empty,Nat.cast_zero]

lemma skew_point (n : ℕ) (hL : 1 ≤ L) (ht : 2 < (L:ℝ)^(0.00001:ℝ))
    (hm : L ≤ 2*m) :
    skew L m ≤ ∑ i ∈ cells n 0.21 0.23, ((samples n L [i] (skewExponent n i) m).card:ℝ) := by
  unfold skew
  split
  · rename_i h
    obtain ⟨q,hq,r,hr,rfl⟩ := h
    obtain ⟨i,hi,hqi⟩ := cell_of_band n hL hq
    refine le_trans ?_ (single_le_sum (f:=fun i =>
      ((samples n L [i] (skewExponent n i) (q*r)).card:ℝ))
      (fun _ _ => Nat.cast_nonneg _) hi)
    have hq' := (band_info hq).1
    have hl : 0 < (L:ℝ) := by exact_mod_cast hL
    have hu : (q:ℝ) ≤ (L:ℝ)^(top n i) := (band_mem.mp hqi).2.2.2.2
    have hv : (L:ℝ)^skewExponent n i < (r:ℝ) := by
      by_contra! hc
      have h₁ := mul_le_mul hu hc (Nat.cast_nonneg r) (by positivity)
      have h₂ := mul_lt_mul_of_pos_right ht (by positivity : 0 < (L:ℝ)^(top n i) *
        (L:ℝ)^skewExponent n i)
      rw [← Real.rpow_add hl,← Real.rpow_add hl,show
        (0.00001:ℝ)+(top n i+skewExponent n i) = 1 by unfold skewExponent; ring,
        Real.rpow_one] at h₂
      rw [← Real.rpow_add hl] at h₁
      linarith only [h₁,h₂,show (L:ℝ) ≤ 2*(q*r:ℝ) by exact_mod_cast hm]
    let x : Fin [i].length → ℕ := fun _ => q
    have hx : EXBrick.val x = q := by simp [EXBrick.val,x]
    apply Nat.one_le_cast.mpr
    refine card_pos.mpr ⟨x,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩⟩
    · intro j
      refine mem_filter.mpr ⟨?_,dvd_mul_right q r⟩
      have he : [i].get j = i := by simp
      rw [box,he]
      exact hqi
    · rw [hx,Nat.mul_div_cancel_left _ hq'.pos]
      intro p hp hle hd
      exact hv.not_ge (((Nat.prime_dvd_prime_iff_eq hp hr).mp hd) ▸ hle)
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem skew_total :
    Below (fun L => weigh L (skew L)) (fun L => 0.7914 * base L) := by
  let n := 0
  have hsum := Below.sum (cells n 0.21 0.23)
    (fun i L => sampled n L [i] (skewExponent n i))
    (fun i L => 6.785 / skewExponent n i * wt n i * base L)
    (fun i hi => skew_bound (bot_ge (edge_low n) hi) (mem_cells.mp hi).2.2.2 rfl)
  have hlarge : ∀ᶠ L : ℕ in atTop, 2 < (L:ℝ)^(0.00001:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00001)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop _
  intro ε hε
  filter_upwards [hsum ε hε,hlarge,eventually_gt_atTop 1] with L ht h hL he
  have h₁ := weigh_mono (L:=L) (f:=skew L) (g:=fun m => ∑ i ∈ cells n 0.21 0.23,
    ((samples n L [i] (skewExponent n i) m).card:ℝ)) fun p hp =>
    skew_point n hL.le h (by have := (BB.WinCount.mem_pool.mp hp).1.2; omega)
  rw [weigh_sum] at h₁
  refine h₁.trans ((ht he).trans (add_le_add_left ?_ _))
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (skew_price n) (base_pos universal_half hL).le

end Compressed.Switch

end
end
