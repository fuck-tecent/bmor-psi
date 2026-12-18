import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.SourcePriceCore
import Mathlib.Data.Rat.Floor

section
/-! Sum block receipts only after aligning output labels and signed weights. -/

open Polynomial Finset
namespace Physical186.SourceCertificate.Symbols
noncomputable section

variable {b : Block} {P : Table} {A : ℕ → ℝ[X]} {atom : ℕ → Stored}
  {pack : Pack} {W : ℕ → ℕ → ℝ} {c stop : ℕ}

theorem list_bound {α : Type*} {xs : List α} (f : α → ℝ) (g : α → ℤ) (s : ℕ)
    (h : ∀ x ∈ xs, f x ≤ (g x:ℝ)/2^s) :
    (xs.map f).sum ≤ ((xs.map g).sum:ℝ)/2^s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.cast_add,add_div]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem Block.upper (hf : b.fits stop = true)
    (hs : ∀ i, Holds P (input b.atoms i) (A i))
    (hr : ∀ i, Realizes lanes precision (atom i) (A i))
    (hp : b.ValidPrice W pack c) {z : ℤ} (h : b.check atom pack z = true) :
    actual P stop W b ≤ (z:ℝ)/2^(precision+c) := by
  simp only [check,execute_eq,Bool.true_and,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at h
  rw [actual_eq]
  apply le_trans _ (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2) (by positivity))
  apply list_bound
  exact fun u hu => b.single_upper hf hs hr hp h.1.1 hu (h.1.2 _ hu)

theorem row_upper {labels : List ℕ} {target : ℕ → Poly} {bs : List Block}
    (h : validRow stop labels target bs = true)
    (z : Block → ℤ)
    (hz : ∀ b ∈ bs, b.fits stop=true → actual P stop W b ≤ (z b:ℝ)/2^(precision+c)) :
    required P stop W labels target ≤ ((bs.map z).sum:ℝ) / 2^(precision+c) := by
  rw [row_total P stop W h]
  exact list_bound _ _ _ fun b hb =>
    hz b hb (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 _ hb)

theorem Block.jet_upper {f : Jets.Family} (hf : f.Bounded)
    (hl : f.layoutCheck b.atoms=true) (ho : f.offsets b.atoms=true)
    (hp : b.ValidPrice W pack c) {z : ℤ}
    (h : b.check (f.storage b.atoms) pack z = true) (hc : b.fits stop=true) :
    actual (f.views N) stop W b ≤ (z:ℝ)/2^(precision+c) :=
  b.upper hc (f.holds hf hl ho) (f.storage_sound hf hl) hp h

theorem rank_realizes {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1) {as : List RankAtom} (hc : p.atomLayoutCheck as=true)
    (i : ℕ) : Realizes lanes precision (p.packedAtoms as i) (p.terms as i) := by
  cases hi : as[i]? with
  | none =>
    simp only [RankData.terms,RankData.packedAtoms,RankData.packedAtomList,
      List.getD_eq_getElem?_getD,List.getElem?_map,hi,Option.map_none,Option.getD_none]
    exact get_realizes_public (w:=lanes) (b:=precision) (s:=[]) (P:=[]) List.Forall₂.nil 0
  | some a =>
    simp only [RankData.terms,hi]
    exact RankData.atomList_sound h hp hb ha hc hi

theorem Block.palm_upper {p : RankData} {B : RankBand} (hr : p.Ready B) (h₁ : 1<p.order)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1) (hl : p.atomLayoutCheck b.atoms=true)
    (ho : RankData.sameStarts b.atoms=true) (hu : b.atoms.all p.supportOK=true)
    (hp : b.ValidPrice W pack c) {z : ℤ}
    (h : b.check (p.packedAtoms b.atoms) pack z = true) (hc : b.fits stop=true) :
    actual p.fullFeed stop W b ≤ (z:ℝ)/2^(precision+c) :=
  b.upper hc (p.full_symbolic_input hr h₁ hl ho hu)
    (rank_realizes hr h₁ hb ha hl) hp h

end
end Physical186.SourceCertificate.Symbols
end

section
/-! A symbolic row with all 53 signatures evaluates the same angular
moments as the source integral. Distinct channels share the radial table. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
namespace Physical186.SourceCertificate.Symbols
noncomputable section

abbrev Price := Multiset ℕ → ℕ → ℕ → ℝ
abbrev Moment := Multiset ℕ → ℕ → ℕ → ℝ

def price (F : Price) (y r : ℕ) := F (sig (y/4)) (y % 4) r
def momentRow (stop : ℕ) (F : Price) (X : Moment) (chs : List ℕ) :=
  ∑ σ ∈ trialMergedSignatures, ∑ k ∈ chs.toFinset, ∑ r ∈ range stop, F σ k r * X σ k r

def Covers (P : Table) (target : ℕ → Poly) (stop : ℕ) (X : Moment) :=
  ∀ i < 53, ∀ k < 4, ∀ r < stop,
    (eval P (target (4*i+k))).coeff r = X (sig i) k r

theorem price_label (F : Price) (i k : ℕ) (hk : k<4) (r : ℕ) :
    price F (4*i+k) r = F (sig i) k r := by
  rw [price,show (4*i+k)/4=i by omega,show (4*i+k) % 4=k by omega]

theorem required_eq {P : Table} {target : ℕ → Poly} {stop : ℕ} {X : Moment}
    (h : Covers P target stop X) (F : Price) {chs : List ℕ} (hc : ∀ k ∈ chs, k<4) :
    required P stop (price F) (labels chs) target = momentRow stop F X chs := by
  rw [required,sum_labels hc,momentRow,← sig_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => sum_congr rfl fun r hr => ?_
  have hb := hc k (List.mem_toFinset.mp hk)
  rw [price_label F i k hb,h i (mem_range.mp hi) k hb r (mem_range.mp hr)]

def jetMoment (f : Jets.Family) (d : ℕ) : Moment := fun σ k r =>
  ((channel N d f.kernel σ).coeff r).coeff k

theorem jet_covers (f : Jets.Family) {d : ℕ} (hd : 9 ≤ d) (stop : ℕ) :
    Covers (f.views N) (jetTarget d) stop (jetMoment f d) := by
  intro i hi k hk r _
  obtain ⟨hs,hc,_⟩ := key_props.1 i hi
  rw [jetTarget,show (4*i+k)/4=i by omega,show (4*i+k) % 4=k by omega,←hs,jetMoment]
  exact eval_signature_coeff f N (by omega) (by omega) r

def palmMoment (p : RankData) (d : ℕ) : Moment := fun σ k r =>
  (((channel N d p.kernel σ).coeff r).coeff (k % 2)).coeff (k/2)

theorem palm_covers (p : RankData) {d stop : ℕ} (hd : 9 ≤ d) (hn : stop≤N) :
    Covers p.fullFeed (palmTarget d) stop (palmMoment p d) := by
  intro i hi k hk r hr
  obtain ⟨hs,hc,_⟩ := key_props.1 i hi
  rw [palmTarget,show (4*i+k)/4=i by omega,show (4*i+k) % 4=k by omega,
    show (4*i+k) % 2=k % 2 by omega,←hs,palmMoment]
  exact PalmSymbols.eval_signature_coeff (K:=p.kernel) (n:=N) (A:=p.fullFeed)
    p.coefficient_agree (by omega) (by omega) (by omega) (hr.trans_le hn)

theorem required_jets (f : Jets.Family) {d : ℕ} (hd : 9 ≤ d) (stop : ℕ)
    (F : Price) {chs : List ℕ} (hc : ∀ k ∈ chs, k<4) :
    required (f.views N) stop (price F) (labels chs) (jetTarget d) =
      momentRow stop F (jetMoment f d) chs :=
  required_eq (jet_covers f hd stop) F hc

theorem required_palm (p : RankData) {d stop : ℕ} (hd : 9 ≤ d) (hn : stop≤N)
    (F : Price) {chs : List ℕ} (hc : ∀ k ∈ chs, k<4) :
    required p.fullFeed stop (price F) (labels chs) (palmTarget d) =
      momentRow stop F (palmMoment p d) chs :=
  required_eq (palm_covers p hd hn) F hc

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Present root and inner contractions with one label per signature.
The cutoff follows from the exact mask support. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Polynomial Finset
namespace Physical186.SourceCertificate.Symbols
noncomputable section

def plainPrice (W : ℕ → ℝ) (A : ℕ → Physical186.Table) : Price :=
  fun σ _ r => W r * mergedWeight (A r) σ

def faceA (s : Fin 3) (r : ℕ) := squareForm (prefixCoeff s r)
def faceV (W : ℕ → ℝ) (s : Fin 3) : Price := fun σ _ r => W r * faceMerged s σ r

def Support (stop : ℕ) (W : ℕ → ℝ) : Prop := ∀ r, stop ≤ r → r < N → W r = 0

theorem trim (σ : Multiset ℕ) (A : ℕ → Physical186.Table)
    {stop : ℕ} {W : ℕ → ℝ} (hn : stop≤N) (hw : Support stop W) (Y : ℕ → ℝ) :
    (∑ r ∈ range N, W r * mergedWeight (A r) σ * Y r) =
      ∑ r ∈ range stop, W r * mergedWeight (A r) σ * Y r := by
  symm
  apply sum_subset (range_mono hn)
  intro r hr hs
  rw [hw r (le_of_not_gt (fun h => hs (mem_range.mpr h))) (mem_range.mp hr),zero_mul,zero_mul]

theorem single_channel {R : Type*} [CommSemiring R] [Algebra ℝ R]
    {K : ℕ → R} {φ : R →ₗ[ℝ] ℝ} {X : Moment} {d k : ℕ}
    (h : ∀ σ r, φ ((channel N d K σ).coeff r) = X σ k r)
    (A : ℕ → Physical186.Table) {stop : ℕ} {W : ℕ → ℝ} (hn : stop≤N) (hw : Support stop W) :
    contraction N d K (readWeighted W φ) A =
      momentRow stop (plainPrice W A) X [k] := by
  rw [contraction,sum_comm,momentRow]
  refine sum_congr rfl fun σ _ => ?_
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,sum_singleton,plainPrice]
  rw [← trim σ A hn hw]
  apply sum_congr rfl
  intro r _
  simp only [readWeighted,LinearMap.smul_apply,smul_eq_mul,h]
  ring

theorem faceA_eq (s : Fin 3) (σ : Multiset ℕ) (r : ℕ) :
    mergedWeight (faceA s r) σ = (trialMesh:ℝ)^2 * faceMerged s σ r := by
  unfold faceA faceMerged mergedWeight
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  split_ifs
  · simp only [squareForm]
    field_simp [mesh_pos.ne']
  · simp

theorem inner_channel {R : Type*} [CommSemiring R] [Algebra ℝ R]
    {K : ℕ → R} {φ : R →ₗ[ℝ] ℝ} {X : Moment} {k : ℕ}
    (h : ∀ σ r, φ ((channel N 39 K σ).coeff r) = X σ k r)
    (b : Fin 6) (hb : 2 ≤ b.val) {stop : ℕ} {W : ℕ → ℝ} (hn : stop≤N) (hw : Support stop W) :
    faceContraction N K (readWeighted W φ) b =
      (trialMesh:ℝ)^2 * momentRow stop (faceV W 2) X [k] := by
  have h0 : b ≠ 0 := by intro he; subst b; simp at hb
  simp only [faceContraction,ite_eq_right h0,add_zero]
  change contraction N 39 K (readWeighted W φ) (faceA 2) = _
  rw [single_channel h (faceA 2) hn hw]
  simp only [momentRow,plainPrice,faceV,faceA_eq,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem mask_supported (b : Fin 6) (q d : ℕ) {stop : ℕ}
    (ht : min ((if b.val < 2 then 98263 else if b.val < 4 then 89524 else 89914)+1)
      (⌊(physicalSourceGroup b).upperRadius/trialMesh⌋+1).toNat ≤ stop) :
    Support stop (physicalSourceRadialMask b q d) := by
  intro r hr _
  simp only [physicalSourceRadialMask]
  cases h : (if physicalSourceComponentKind b q = 0 then
      physicalSourceLowClipping b (physicalSourceComponentEndpoints b q).2
    else some (physicalSourceGroup b).lowerRadius) with
  | none => rfl
  | some z =>
    simp only
    refine ite_eq_right ?_
    rintro ⟨_,hu,_,hl⟩
    have hg : r < min ((if b.val < 2 then 98263 else if b.val < 4 then 89524 else 89914)+1)
        (⌊(physicalSourceGroup b).upperRadius/trialMesh⌋+1).toNat :=
      lt_min (Nat.lt_succ_of_le hu) (by omega)
    exact (not_le.mpr hg) (ht.trans hr)

theorem low_supported (b : Fin 6) (q d : ℕ) {stop : ℕ}
    (hr : Jets.radialCheck b q d = true) (ht : Jets.endRadial b q ≤ stop) :
    Support stop (Jets.lowW b q d) := by
  intro r h _
  rw [Jets.lowW,Jets.radialWeight,Jets.radial_get hr,
    ite_eq_right (by omega),Nat.cast_zero,zero_div,Rat.cast_zero]

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Erasing one coordinate extracts the complementary marking degree.
Only the angular coefficient of each retained row is signed. -/

open Polynomial Finset PrimeGap186 PrimeGap186.PhysicalIntegralBridge
namespace Physical186.SourceCertificate.Symbols
noncomputable section

def erasedV (A : ℕ → ℕ → ℝ) (s : Fin 3) : Price :=
  fun σ k r => facePrice r * A k r * faceMerged s σ r

def removed (K : ℕ → ℝ) (W : ℕ → ℝ) (r : ℕ) :=
  ∑ j ∈ range N, if r+j<N then W (r+j) * K j else 0

def complement (h : ℕ) (raw : ℕ → ℕ → ℕ) (W : ℕ → ℝ) (m k : ℕ) :=
  removed (fun j => (raw (m-k) j:ℝ)/h) W

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]

theorem removed_support (K : ℕ → ℝ) {W : ℕ → ℝ} {stop : ℕ} (hw : Support stop W) :
    Support stop (removed K W) := by
  intro r hr _
  refine sum_eq_zero ?_
  intro j _
  split_ifs with h
  · rw [hw _ (by omega) h,zero_mul]
  · rfl

theorem removed_linear (φ : R →ₗ[ℝ] ℝ) (K : ℕ → R) {B : ℕ → ℝ}
    (h : ∀ j, φ (erasedMesh K j) = B j) (W : ℕ → ℝ) (r : ℕ) :
    φ (reverseSum N (erasedMesh K) W r) = removed B W r := by
  rw [reverseSum,map_sum,removed,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  split
  · rw [map_smul,smul_eq_mul,h]
  · rw [map_zero]

theorem erased_channel {K : ℕ → R} {f : R →ₗ[ℝ] ℝ} {V : ℕ → R} {X : Moment}
    {C : ℕ → ℕ → ℝ} {W : ℕ → ℝ} {stop : ℕ} {chs : List ℕ}
    (h : ∀ σ r, erasedRead K W f r ((channel N 39 V σ).coeff r) =
      ∑ k ∈ chs.toFinset, (facePrice r * C k r) * X σ k r)
    (s : Fin 3) (hn : stop≤N) (hc : ∀ k, Support stop (C k)) :
    contraction N 39 V (erasedRead K W f) (faceA s) =
      (trialMesh:ℝ)^2 * momentRow stop (erasedV C s) X chs := by
  rw [contraction,sum_comm,momentRow,mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [h,faceA_eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_subset (range_mono hn) (f:=fun r => (trialMesh:ℝ)^2 * (erasedV C s σ k r * X σ k r))]
  · exact sum_congr rfl fun _ _ => by unfold erasedV; ring
  · intro r hr hr'
    simp only [erasedV,hc k r (le_of_not_gt (fun h => hr' (mem_range.mpr h))) (mem_range.mp hr),
      mul_zero,zero_mul]

theorem erased_total {K : ℕ → R} {f : R →ₗ[ℝ] ℝ} {V : ℕ → R} {X : Moment}
    {C : ℕ → ℕ → ℝ} {W : ℕ → ℝ} {stop : ℕ} {chs : List ℕ}
    (h : ∀ σ r, erasedRead K W f r ((channel N 39 V σ).coeff r) =
      ∑ k ∈ chs.toFinset, (facePrice r * C k r) * X σ k r)
    (b : Fin 6) (hn : stop≤N) (hc : ∀ k, Support stop (C k)) :
    faceContraction N V (erasedRead K W f) b =
      (trialMesh:ℝ)^2 * (momentRow stop (erasedV C 2) X chs +
        if b=0 then momentRow stop (erasedV C 1) X chs else 0) := by
  change contraction N 39 V (erasedRead K W f) (faceA 2) +
    (if b = 0 then contraction N 39 V (erasedRead K W f) (faceA 1) else 0) = _
  rw [erased_channel h 2 hn hc,erased_channel h 1 hn hc,mul_add]
  split_ifs <;> simp only [mul_zero]

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Map erased low, high and Palm rows to complementary channels. -/

open Polynomial Finset PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets PackedNat
noncomputable section


def jetDensity (f : Family) (W : ℕ → ℝ) :=
  complement SourceCertificate.scale (fun k => get lanes (f.raw k)) W f.channels

set_option maxRecDepth 8192 in
private theorem remove_scale (k : ℕ) (a : ℕ) :
    ((trialMesh:ℝ)⁻¹ * ((trialMesh:ℝ) / SourceCertificate.scale * (get lanes k a:ℝ))) =
      (get lanes k a:ℝ) / SourceCertificate.scale := by
  rw [← mul_assoc,← mul_div_assoc,inv_mul_cancel₀ mesh_pos.ne',one_div,div_eq_inv_mul]

set_option maxRecDepth 8192 in
private theorem jet_density_coeff (f : Family) (W : ℕ → ℝ) (r k : ℕ) :
    (reverseSum N (erasedMesh f.mark) W r).coeff (f.channels-k) = jetDensity f W k r := by
  have hk : f.channels-k ≤ f.channels := Nat.sub_le _ _
  rw [←lcoeff_apply]
  exact removed_linear (lcoeff ℝ (f.channels-k)) f.mark
    (B:=fun j => (get lanes (f.raw (f.channels-k)) j:ℝ)/SourceCertificate.scale)
    (fun a => by
      rw [lcoeff_apply,erasedMesh,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
        Family.mark_coeff f hk,weight,remove_scale]) W r

set_option maxRecDepth 8192 in
private theorem readErased_coeff (n : ℕ) (K : ℕ → ℝ[X]) (W : ℕ → ℝ) (m r : ℕ) (y : ℝ[X]) :
    readErased n K W (lcoeff ℝ m) r y =
      ∑ k ∈ (List.range (m+1)).toFinset,
        (facePrice r * (reverseSum n K W r).coeff (m-k)) * y.coeff k := by
  change facePrice r * (reverseSum n K W r * y).coeff m = _
  rw [mul_comm _ y,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum,List.toFinset_range]
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [mul_comm (y.coeff k),mul_assoc]

set_option maxRecDepth 8192 in
theorem jet_read (f : Family) (W : ℕ → ℝ) (r : ℕ) (y : ℝ[X]) :
    erasedRead f.mark W f.read r y =
      ∑ k ∈ (List.range (f.channels+1)).toFinset,
        (facePrice r * jetDensity f W k r) * y.coeff k := by
  rw [erasedRead,Family.read,readErased_coeff]
  simp only [jet_density_coeff]
  
set_option maxRecDepth 8192 in
theorem palm_read (p : RankData) (W : ℕ → ℝ) (σ : Multiset ℕ) (r : ℕ) :
    erasedRead p.fullPalm.poly W bothTags r ((channel N 39 p.kernel σ).coeff r) =
      ∑ k ∈ (List.range 4).toFinset, (facePrice r * p.erasedDensity W (3-k) r) *
        palmMoment p 39 σ k r := by
  rw [p.readErased_weights,List.toFinset_range]
  rfl

set_option maxRecDepth 8192 in
theorem palm_density_zero (p : RankData) {W : ℕ → ℝ} {stop : ℕ}
    (hw : Support stop W) (k : ℕ) : Support stop (p.erasedDensity W k) := by
  intro r hr _
  apply sum_eq_zero
  intro j _
  split_ifs with h
  · rw [hw _ (by omega) h,zero_mul,zero_div]
  · rfl

set_option maxRecDepth 8192 in
theorem jet_erased (f : Family) {W : ℕ → ℝ} {stop : ℕ} (b : Fin 6)
    (hn : stop≤N) (hw : Support stop W) :
    faceContraction N f.kernel (erasedRead f.mark W f.read) b =
      (trialMesh:ℝ)^2 * (momentRow stop (erasedV (jetDensity f W) 2) (jetMoment f 39)
        (List.range (f.channels+1)) + if b=0 then
        momentRow stop (erasedV (jetDensity f W) 1) (jetMoment f 39)
          (List.range (f.channels+1)) else 0) :=
  by
  refine erased_total (X:=jetMoment f 39) (C:=jetDensity f W)
    (V:=f.kernel) (K:=f.mark) (W:=W) (f:=f.read) (chs:=List.range (f.channels+1))
    ?_ b hn ?_
  · intro σ r
    rw [jet_read]
    rfl
  · intro k
    rw [jetDensity,complement]
    exact removed_support _ hw

set_option maxRecDepth 8192 in
theorem palm_erased (p : RankData) {W : ℕ → ℝ} {stop : ℕ} (b : Fin 6)
    (hn : stop≤N) (hw : Support stop W) :
    faceContraction N p.kernel (erasedRead p.fullPalm.poly W bothTags) b =
      (trialMesh:ℝ)^2 * (momentRow stop (p.outerRadial W 2) (palmMoment p 39) (List.range 4) +
        if b=0 then momentRow stop (p.outerRadial W 1) (palmMoment p 39) (List.range 4) else 0) :=
  erased_total (palm_read p W) b hn (fun _ => palm_density_zero p hw _)

end
end Physical186.SourceCertificate.Symbols
end

section
/-! The physical functionals after the profile bound are the symbolic rows
appearing in the integer checks. The sole coefficients outside each row
are the dimension, mesh and profile normalizer. -/

open PrimeGap186 Polynomial Finset
namespace Physical186.SourceCertificate.Symbols
open Jets
noncomputable section

variable {stop : ℕ} {W : ℕ → ℝ}

theorem required_scale (P : Table) (n : ℕ) (F : ℕ → ℕ → ℝ)
    (ys : List ℕ) (t : ℕ → Poly) (a : ℝ) :
    required P n (fun k r => a*F k r) ys t = a*required P n F ys t := by
  simp only [required,dot,mul_sum,mul_assoc]

theorem required_add (P : Table) (n : ℕ) (F G : ℕ → ℕ → ℝ)
    (ys : List ℕ) (t : ℕ → Poly) :
    required P n (fun k r => F k r+G k r) ys t =
      required P n F ys t + required P n G ys t := by
  simp only [required,dot,add_mul,sum_add_distrib]

def combined (F : Fin 3 → Price) (b : Fin 6) : Price := fun σ k r =>
  F 2 σ k r + if b=0 then F 1 σ k r else 0

theorem moment_combined (stop : ℕ) (F : Fin 3 → Price) (b : Fin 6)
    (X : Moment) (chs : List ℕ) :
    momentRow stop (combined F b) X chs =
      momentRow stop (F 2) X chs + if b=0 then momentRow stop (F 1) X chs else 0 := by
  by_cases hb : b=0 <;> simp [momentRow,combined,hb,add_mul,sum_add_distrib]

private theorem read_jet (f : Family) (d : ℕ) (σ : Multiset ℕ) (r : ℕ) :
    f.read ((channel N d f.kernel σ).coeff r) = jetMoment f d σ f.channels r := by
  rw [Family.read,lcoeff_apply,jetMoment]

private theorem read_palm (p : RankData) (d : ℕ) (σ : Multiset ℕ) (r : ℕ) :
    bothTags ((channel N d p.kernel σ).coeff r) = palmMoment p d σ 3 r := by
  rw [bothTags,LinearMap.comp_apply,LinearMap.restrictScalars_apply,lcoeff_apply,
    lcoeff_apply,palmMoment]

private theorem one_channel {k : ℕ} (h : k < 4) : ∀ i ∈ [k], i < 4 := by
  simpa using h

private theorem all_channels {k : ℕ} (h : k < 4) : ∀ i ∈ List.range (k+1), i < 4 := by
  intro i hi
  rw [List.mem_range] at hi
  omega

theorem jet_root_eq (f : Family) (hk : f.channels<4) (hn : stop≤N) (hw : Support stop W) :
    f.root W =
      40 * required (f.views N) stop (price (plainPrice W outerTable))
        (labels [f.channels]) (jetTarget 40) := by
  rw [Family.root,required_jets f (d:=40) (by decide) stop _ (one_channel hk),
    single_channel (read_jet f 40) outerTable hn hw]

theorem jet_inner_eq (f : Family) (hk : f.channels<4) (b : Fin 6) (hb : 2≤b.val)
    (hn : stop≤N) (hw : Support stop W) :
    f.inner W b = (40/((trialMesh:ℝ)*zLower)) * ((trialMesh:ℝ)^2 *
      required (f.views N) stop (price (faceV W 2)) (labels [f.channels]) (jetTarget 39)) := by
  rw [Family.inner,required_jets f (d:=39) (by decide) stop _ (one_channel hk),
    inner_channel (read_jet f 39) b hb hn hw]

theorem jet_outer_eq (f : Family) (hk : f.channels<4) (b : Fin 6)
    (hn : stop≤N) (hw : Support stop W) :
    f.outer W b = (40/zLower) * ((trialMesh:ℝ)^2 *
      required (f.views N) stop (price (combined (erasedV (jetDensity f W)) b))
        (labels (List.range (f.channels+1))) (jetTarget 39)) := by
  rw [Family.outer,required_jets f (d:=39) (by decide) stop _ (all_channels hk),
    moment_combined,jet_erased f b hn hw]

theorem palm_root_eq (p : RankData) (hn : stop≤N) (hw : Support stop W) :
    contraction N 40 p.kernel (readWeighted W bothTags) outerTable =
      required p.fullFeed stop (price (plainPrice W outerTable)) (labels [3])
        (palmTarget 40) := by
  rw [required_palm p (d:=40) (by decide) hn _ (one_channel (k:=3) (by decide)),
    single_channel (read_palm p 40) outerTable hn hw]

theorem palm_inner_eq (p : RankData) (b : Fin 6) (hb : 2≤b.val)
    (hn : stop≤N) (hw : Support stop W) :
    faceContraction N p.kernel (readWeighted W bothTags) b = (trialMesh:ℝ)^2 *
      required p.fullFeed stop (price (faceV W 2)) (labels [3]) (palmTarget 39) := by
  rw [required_palm p (d:=39) (by decide) hn _ (one_channel (k:=3) (by decide)),
    inner_channel (read_palm p 39) b hb hn hw]

theorem palm_outer_eq (p : RankData) (b : Fin 6)
    (hn : stop≤N) (hw : Support stop W) :
    faceContraction N p.kernel (erasedRead p.fullPalm.poly W bothTags) b =
      (trialMesh:ℝ)^2 * required p.fullFeed stop
        (price (combined (p.outerRadial W) b)) (labels (List.range 4)) (palmTarget 39) := by
  rw [required_palm p (d:=39) (by decide) hn _ (all_channels (k:=3) (by decide)),
    moment_combined,palm_erased p b hn hw]

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Check the triangular schedule of retained coefficient pairs independently
of each row. The two orders of every off-diagonal entry share a product. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols

abbrev Pair := Basis × Basis

def stride (u : Pair) : ℕ := if u.1 = u.2 then 1 else 2

theorem stride_le (u : Pair) : stride u ≤ 2 := by unfold stride; split <;> decide

def pairTable : List (List Pair) :=
  [[(0,0)],[(0,1)],[(0,6),(1,1)],[(0,10),(1,6)],[(1,10),(6,6)],
   [(6,10)],[(10,10)],[(7,10)],[(8,10)],[(2,10),(6,7)],
   [(9,10)],[(3,10),(6,8)],[(4,10)],[(5,10)],[(1,7),(2,6)],
   [(6,9),(7,7)],[(7,8)],[(1,8),(3,6)],[(8,8)],[(4,6)],
   [(5,6)],[(0,7),(1,2)],[(1,9),(2,7)],[(7,9)],[(8,9)],
   [(2,8),(3,7)],[(4,7)],[(5,7)],[(0,8),(1,3)],[(3,8)],
   [(4,8)],[(5,8)],[(1,4)],[(1,5)],[(0,2)],
   [(0,9),(2,2)],[(2,9)],[(9,9)],[(3,9)],[(4,9)],
   [(5,9)],[(2,3)],[(2,4)],[(2,5)],[(0,3)],
   [(3,3)],[(3,4)],[(3,5)],[(0,4)],[(4,4)],
   [(4,5)],[(0,5)],[(5,5)]]

def pairs (i : ℕ) := pairTable.getD i [(0,0)]

def pairTest : Bool :=
  (List.range 53).all fun i =>
    decide ((pairs i).Nodup ∧ ∀ x : Pair,
      x ∈ pairs i ↔ x.1 ≤ x.2 ∧ Physical186.merge x = sig i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem pairs_ok : pairTest = true := by decide +kernel

theorem pairs_spec (i : ℕ) :
    (pairs i).Nodup ∧ ∀ x : Pair,
      x ∈ pairs i ↔ x.1 ≤ x.2 ∧ Physical186.merge x = sig i := by
  have h : ∀ i<53, (pairs i).Nodup ∧ ∀ x : Pair,
      x ∈ pairs i ↔ x.1 ≤ x.2 ∧ Physical186.merge x = sig i := by
    simpa only [pairTest,List.all_eq_true,List.mem_range,decide_eq_true_eq] using pairs_ok
  by_cases hi : i<53
  · exact h _ hi
  · have hs : sig i = sig 0 := by
      rw [sig,key,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by
        rw [show keys.length=53 by decide]; omega)]
      rfl
    have hp : pairs i = pairs 0 := by
      rw [pairs,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by
        rw [show pairTable.length=53 by decide]; omega)]
      rfl
    rw [hp,hs]
    exact h _ (by decide)

theorem pairs_eval (i : ℕ) (w : Basis → ℝ) :
    ((pairs i).map (fun u => (stride u:ℝ) * (w u.1 * w u.2))).sum =
      mergedWeight (squareForm w) (sig i) := by
  have h := pairs_spec i
  have ht : (pairs i).toFinset =
      univ.filter (fun x : Pair => x.1 ≤ x.2 ∧ Physical186.merge x = sig i) := by
    ext x
    simp [h.2]
  let X (x : Pair) := if Physical186.merge x = sig i then w x.1 * w x.2 else 0
  let A (x : Pair) := if x.1 ≤ x.2 then X x else 0
  let B (x : Pair) := if x.1 < x.2 then X x else 0
  have he (x : Pair) : (if x.1 ≤ x.2 ∧ Physical186.merge x = sig i then
      (stride x:ℝ)*(w x.1*w x.2) else 0) = A x+B x := by
    unfold A B X stride
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · by_cases hm : Physical186.merge x = sig i <;> simp [h,h.le,h.ne,hm,two_mul]
    · simp [h]
    · simp [h.not_ge,h.not_gt]
  have hswap : (∑ x, B x) = ∑ x : Pair, B x.swap := ((Equiv.prodComm Basis Basis).sum_comp B).symm
  rw [← List.sum_toFinset _ h.1,ht,sum_filter]
  simp only [he,sum_add_distrib]
  rw [hswap,← sum_add_distrib,mergedWeight]
  refine sum_congr rfl fun x _ => ?_
  have hm : Physical186.merge x.swap = Physical186.merge x := by
    simp [Physical186.merge,add_comm]
  simp only [A,B,X,hm,Prod.fst_swap,Prod.snd_swap,squareForm,mul_comm (w x.2)]
  by_cases hxy : x.1 ≤ x.2
  · simp only [hxy,ite_true,ite_eq_right (not_lt.mpr hxy),add_zero]
  · simp only [hxy,ite_false,lt_of_not_ge hxy,ite_true,zero_add]

def combineWeight {α : Type*} (f : α → SignedWeight) : List α → SignedWeight
  | [] => zeroWeight
  | u::us => mergeWeight (f u) (combineWeight f us)

def massFits (z : SignedWeight) (w : ℕ) : Prop :=
  z.positiveMass < 2^w ∧ z.negativeMass < 2^w

instance (z : SignedWeight) (w : ℕ) : Decidable (massFits z w) := by unfold massFits; infer_instance

theorem combineWeight_sound {α : Type*} {w c n : ℕ} {f : α → SignedWeight}
    (W : α → Fin n → ℝ) (xs : List α)
    (hf : ∀ x ∈ xs, massFits (f x) w → WeightSound w c n (W x) (f x))
    (hm : massFits (combineWeight f xs) w) :
    WeightSound w c n (fun i => (xs.map (fun x => W x i)).sum) (combineWeight f xs) := by
  induction xs with
  | nil =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact pow_pos (Nat.two_pow_pos _) _
    · exact pow_pos (Nat.two_pow_pos _) _
    · simp [PackedNat.get,combineWeight,zeroWeight]
    · simp [PackedNat.get,combineWeight,zeroWeight]
    · simp [weightAt,PackedNat.get,combineWeight,zeroWeight]
    · simp [combineWeight,zeroWeight]
  | cons x xs ih =>
    have hp : massFits (f x) w :=
      ⟨(Nat.le_add_right ..).trans_lt hm.1,(Nat.le_add_right ..).trans_lt hm.2⟩
    have hn : massFits (combineWeight f xs) w :=
      ⟨(Nat.le_add_left ..).trans_lt hm.1,(Nat.le_add_left ..).trans_lt hm.2⟩
    exact mergeWeight_sound (hf x (by simp) hp) (ih (fun y hy => hf y (by simp [hy])) hn) hm.1 hm.2

end Physical186.SourceCertificate.Symbols
end

section
/-! A packed sum for each angular signature, followed by the sum across
all reused symbolic labels on the same numerical output. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols

theorem packPairs_sound {n c w : ℕ} {f : Pair → SignedWeight}
    (j : ℕ) (radial : Fin n → ℝ) (a : Fin n → Basis → ℝ)
    (h : ∀ u ∈ pairs j, WeightSound w c n
      (fun i => radial i * (stride u * (a i u.1 * a i u.2))) (f u))
    (hm : massFits (combineWeight f (pairs j)) w) :
    WeightSound w c n (fun i => radial i * mergedWeight (squareForm (a i)) (sig j))
      (combineWeight f (pairs j)) := by
  have h₁ := combineWeight_sound
    (fun u i => radial i * (stride u * (a i u.1 * a i u.2))) (pairs j) (fun u hu _ => h u hu) hm
  convert h₁ using 1
  funext i
  rw [← pairs_eval]
  generalize pairs j = xs
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,mul_add,ih,List.map_cons,List.sum_cons]

abbrev OnePack := ℕ → ℕ → ℕ → SignedWeight

def group (f : OnePack) : Pack := fun ys start len =>
  combineWeight (fun y => f y start len) ys

theorem group_sound {n c w : ℕ} {f : OnePack} {W : ℕ → ℕ → ℝ}
    (ys : List ℕ) (start : ℕ)
    (h : ∀ y ∈ ys, massFits (f y start n) w →
      WeightSound w c n (fun i => W y (start+i.val)) (f y start n))
    (hm : massFits (group f ys start n) w) :
    WeightSound w c n (fun i => groupPrice W ys (start+i.val)) (group f ys start n) :=
  combineWeight_sound (fun y i => W y (start+i.val)) ys h hm

def Block.fitsPack (b : Block) (w : ℕ) (pack : Pack) : Bool :=
  b.outs.all fun u => decide (massFits (Pages.cost b pack u) w)

theorem Block.fitsPack_spec {b : Block} {pack : Pack} {w : ℕ} (h : b.fitsPack w pack=true)
    {u : Use} (hu : u ∈ b.outs) :
    massFits (b.price pack u) w := by
  have ht := of_decide_eq_true (List.all_eq_true.mp h u hu)
  simpa only [Pages.cost,Pages.get_eq,Block.price] using ht

theorem Block.fitsPack_mono {b : Block} {pack : Pack} {u v : ℕ} (huv : u≤v)
    (h : b.fitsPack u pack=true) : b.fitsPack v pack=true := by
  simp only [fitsPack,List.all_eq_true,decide_eq_true_eq,massFits] at *
  intro x hx
  have hz := Nat.pow_le_pow_right (by decide : 0<2) huv
  exact ⟨(h x hx).1.trans_le hz,(h x hx).2.trans_le hz⟩

theorem Block.group_valid {b : Block} {W : ℕ → ℕ → ℝ} {f : OnePack} {c stop : ℕ}
    (hf : b.fits stop=true) (hp : b.fitsPack lanes (group f)=true)
    (h : ∀ y start n, start+n=stop → 0<n → massFits (f y start n) lanes →
      WeightSound lanes c n (fun i => W y (start+i.val)) (f y start n)) :
    b.ValidPrice W (group f) c := by
  intro u hu
  have hm := fitsPack_spec hp hu
  have hx := (Block.matches hf hu).2
  exact group_sound u.labels _ (fun y _ => h y _ _ hx.1 hx.2) hm

theorem mergeWeight_mass {a b : SignedWeight} {w : ℕ} (h : massFits (mergeWeight a b) w) :
    massFits a w ∧ massFits b w :=
  ⟨⟨(Nat.le_add_right ..).trans_lt h.1,(Nat.le_add_right ..).trans_lt h.2⟩,
    ⟨(Nat.le_add_left ..).trans_lt h.1,(Nat.le_add_left ..).trans_lt h.2⟩⟩

def combineCases (b : Fin 6) (f : Fin 3 → SignedWeight) :=
  if b=0 then mergeWeight (f 2) (f 1) else f 2

theorem combineCases_sound {w c n : ℕ} {f : Fin 3 → SignedWeight} {V : Fin 3 → Fin n → ℝ}
    (b : Fin 6)
    (h : ∀ s, massFits (f s) w → WeightSound w c n (V s) (f s))
    (hm : massFits (combineCases b f) w) :
    WeightSound w c n (fun i => V 2 i + if b=0 then V 1 i else 0) (combineCases b f) := by
  unfold combineCases at *
  split_ifs at *
  · exact mergeWeight_sound (h 2 (mergeWeight_mass hm).1) (h 1 (mergeWeight_mass hm).2) hm.1 hm.2
  · simp only [add_zero]
    exact h 2 hm

end Physical186.SourceCertificate.Symbols
end

section
/-! Check numerical blocks independently. A symbolic cover may be supplied
once for the whole row. No block identifier or numerical label is trusted. -/

open Polynomial
namespace Physical186.SourceCertificate.Symbols
noncomputable section

abbrev Radial := ℕ → ℕ → ℝ
abbrev Piece := Block × ℤ

def Certified (P : Table) (stop : ℕ) (W : Radial) (c : ℕ) (x : Piece) : Prop :=
  x.1.fits stop=true → actual P stop W x.1 ≤ (x.2:ℝ)/2^(precision+c)

def blockList (xs : List Piece) := xs.map Prod.fst
def totalBound (xs : List Piece) := (xs.map Prod.snd).sum

def Schedule (stop : ℕ) (chs : List ℕ) (t : ℕ → Poly) (xs : List Piece) : Prop :=
  Pages.agree stop (labels chs) t (blockList xs)=true

def Receipts (P : Table) (stop : ℕ) (W : Radial) (c : ℕ) (xs : List Piece) : Prop :=
  ∀ x ∈ xs, Certified P stop W c x

variable {P : Table} {stop c : ℕ} {W : Radial} {xs : List Piece} {t : ℕ → Poly}
  {chs : List ℕ} {x : Piece} {pack : Pack}

theorem Receipts.nil : Receipts P stop W c [] := by simp [Receipts]

theorem Receipts.cons (h : Certified P stop W c x) (ht : Receipts P stop W c xs) :
    Receipts P stop W c (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact h
  exact ht y hy

theorem Receipts.bound (h : Receipts P stop W c xs)
    (hs : Schedule stop chs t xs) :
    required P stop W (labels chs) t ≤ (totalBound xs:ℝ)/2^(precision+c) := by
  rw [Schedule,Pages.agree_eq] at hs
  rw [row_total P stop W hs,blockList,List.map_map,totalBound]
  apply list_bound
  intro y hy
  have hf := (Bool.and_eq_true_iff.mp hs).1
  exact h y hy (List.all_eq_true.mp hf y.1 (List.mem_map_of_mem hy))

def JetCheck (f : Jets.Family) (pack : Pack) (x : Piece) : Bool :=
  let a := x.1
  f.layoutCheck a.atoms && f.offsets a.atoms &&
    Pages.combinedCheck a (f.storage a.atoms) pack x.2

def PalmCheck (p : RankData) (pack : Pack) (x : Piece) : Bool :=
  let a := x.1
  p.atomLayoutCheck a.atoms && RankData.sameStarts a.atoms && a.atoms.all p.supportOK &&
    Pages.combinedCheck a (p.packedAtoms a.atoms) pack x.2

theorem Pages.combinedCheck_eq (b : Block) (atom : ℕ → Stored) (pack : Pack) (z : ℤ) :
    Pages.combinedCheck b atom pack z = (b.fitsPack lanes pack && Pages.checked b atom pack z) := by
  unfold Pages.combinedCheck Pages.checked Block.fitsPack massFits
  rw [Pages.readStream_eq]
  cases hc : Pages.compute atom b.gates [] true
  simp only [Pages.sumCharges_spec]
  ac_rfl

theorem jet_certified {f : Jets.Family} (hf : f.Bounded)
    (hP : x.1.fits stop=true → x.1.fitsPack lanes pack=true → x.1.ValidPrice W pack c)
    (h : JetCheck f pack x=true) : Certified (f.views N) stop W c x := by
  intro hc
  simp only [JetCheck,Pages.combinedCheck_eq,Bool.and_eq_true,Pages.checked_eq] at h
  exact Block.jet_upper hf h.1.1 h.1.2 (hP hc h.2.1) h.2.2 hc

theorem palm_certified {p : RankData} {B : RankBand} (hr : p.Ready B) (ho : 1<p.order)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1)
    (hP : x.1.fits stop=true → x.1.fitsPack lanes pack=true → x.1.ValidPrice W pack c)
    (h : PalmCheck p pack x=true) : Certified p.fullFeed stop W c x := by
  intro hc
  simp only [PalmCheck,Pages.combinedCheck_eq,Bool.and_eq_true,Pages.checked_eq] at h
  exact Block.palm_upper hr ho hb ha h.1.1.1 h.1.1.2 h.1.2
    (hP hc h.2.1) h.2.2 hc

theorem required_descaled {z : ℤ} {y : List ℕ}
    (h : required P stop (fun i r => 10^10 * W i r) y t ≤ (z:ℝ)/2^(precision+c)) :
    required P stop W y t ≤ (z:ℝ)/(10^10*2^(precision+c)) := by
  rw [required_scale] at h
  rw [mul_comm ((10:ℝ)^10),← div_div,le_div_iff₀ (by positivity),mul_comm]
  exact h

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Compute a root signature with one or two coefficient pairs, Horner's
rule, and a single signed division by the common integer denominator. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat DickmanNat

def rootBasisInt (u : Basis) (r : ℕ) : ℤ :=
  let x := radiusNum r
  let D : ℤ := meshDen
  let c := trialCoefficientInteger u
  c 0 * D^6 + x * (c 1 * D^5 + x * (c 2 * D^4 + x * (c 3 * D^3 +
    x * (c 4 * D^2 + x * (c 5 * D + x * c 6)))))

theorem rootBasisInt_eq (u : Basis) (r : ℕ) : rootBasisInt u r = baseNum u r := by
  simp [baseNum,Fin.sum_univ_succ,rootBasisInt]
  ring

def rootNum (j r : ℕ) : ℤ :=
  ((pairs j).map fun u => (stride u : ℤ) * (rootBasisInt u.1 r * rootBasisInt u.2 r)).sum

theorem rootNum_eq (j r : ℕ) :
    rootWeight (fun _ => 1) (sig j) r = (rootNum j r:ℚ) / ((baseDen^2:ℕ):ℚ) := by
  apply (Rat.cast_injective (α:=ℝ))
  rw [rootWeight_eq,Rat.cast_one,one_mul,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_natCast,Nat.cast_pow,outerTable,← pairs_eval]
  simp only [rootNum,Int.cast_list_sum,List.map_map,baseNum_correct,rootBasisInt_eq]
  generalize pairs j = xs
  induction xs with
  | nil => simp
  | cons u xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,add_div]
    rw [div_mul_div_comm,← sq,← mul_div_assoc]
    simp only [Function.comp_apply,Int.cast_mul,Int.cast_natCast]

def rootDigitInt (bits j r : ℕ) :=
  ceilInt (baseDen^2) ((2^bits:ℤ)*rootNum j r)

theorem rootDigitInt_eq (bits j r : ℕ) :
    weightNumerator bits (rootWeight (fun _ => 1) (sig j) r) = rootDigitInt bits j r := by
  rw [weightNumerator,rootNum_eq,← mul_div_assoc]
  have h : ((2^bits:ℕ):ℚ) * (rootNum j r:ℚ) = (((2^bits:ℤ)*rootNum j r:ℤ):ℚ) := by
    push_cast
    rfl
  rw [h,Rat.ceil_intCast_div_natCast]
  rfl

def rootDigits (bits first len cap j : ℕ) :=
  signedIntWeight lanes first len cap (rootDigitInt bits j)

theorem rootDigits_eq (bits first len cap j : ℕ) :
    rootDigits bits first len cap j =
    packedWeight lanes bits first len cap (rootWeight (fun _ => 1) (sig j)) := by
  simp only [rootDigits,signedIntWeight,packedWeight,positiveDigit,negativeDigit,
    positiveInt,negativeInt,rootDigitInt_eq]

end Physical186.SourceCertificate.Symbols
end

section
/-! Reconstruct all the integer numerators of a radial polynomial from
thirteen initial samples via Newton's forward differences. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat DickmanNat

def rootWidth : ℕ := 1664
def rootDen : ℕ := baseDen^2

theorem rootNum_real (j r : ℕ) :
    singleRadial (sig j) r = (rootNum j r:ℝ) / rootDen := by
  have h := rootWeight_eq (fun _ => 1) (sig j) r
  rw [rootNum_eq,Rat.cast_one,one_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at h
  rw [singleRadial,← outer_merged]
  exact h.symm

theorem root_difference (j off i : ℕ) :
    rootNum j (off+i) =
      ∑ k ∈ range 13, difference (fun r => rootNum j (off+r)) k * (i.choose k:ℤ) := by
  have h := newton_eval (radialPoly_degree (sig j) off) i
  have hf (t : ℕ) (_ : t≤12) :
      (radialPoly (sig j) off).eval (t:ℝ) = (rootNum j (off+t):ℝ) / rootDen :=
    (radialPoly_eval _ _ _).trans (rootNum_real j _)
  rw [radialPoly_eval,rootNum_real] at h
  have hc : (rootNum j (off+i):ℝ) / rootDen =
      (∑ k ∈ range 13, (difference (fun r => rootNum j (off+r)) k:ℝ) *
        (i.choose k:ℝ)) / rootDen := by
    rw [h,sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [difference_correct hf (by have := mem_range.mp hk;omega),mul_comm,div_mul_eq_mul_div]
  have hD : (rootDen:ℝ) ≠ 0 := by exact_mod_cast (show rootDen ≠ 0 by decide +kernel)
  exact_mod_cast (div_left_inj₀ hD).mp hc

def rootChoose (n : ℕ) : ℕ → ℕ
  | 0 => DickmanNat.rep rootWidth n
  | k+1 => rootChoose n k / ((1 <<< rootWidth)-1)

private def revChoose (n k : ℕ) := mirror rootWidth n (fun i => i.choose k)

private theorem revChoose_succ (n k : ℕ) :
    revChoose (n+1) k = n.choose k+revChoose n k*2^rootWidth := by
  rw [revChoose,mirror_add,append,Nat.shiftLeft_eq,mul_one,revChoose]
  simp [mirror,PackedNat.pack]

private theorem revChoose_recurrence (n k : ℕ) :
    revChoose n k = n.choose (k+1)+(2^rootWidth-1)*revChoose n (k+1) := by
  induction n with
  | zero => simp [revChoose,mirror,PackedNat.pack]
  | succ n ih =>
    rw [revChoose_succ,revChoose_succ,Nat.choose_succ_succ',ih]
    generalize revChoose n (k+1) = r
    have hb : 1 ≤ (2:ℕ)^rootWidth := Nat.two_pow_pos _
    set q := (2:ℕ)^rootWidth-1
    have hq : 2^rootWidth = q+1 := (Nat.sub_add_cancel hb).symm
    rw [hq]
    ring

theorem rootChoose_eq {n k : ℕ} (hn : n≤N) (hk : k≤12) :
    rootChoose n k = PackedNat.pack (2^rootWidth) n (fun i => (n-1-i).choose k) := by
  change rootChoose n k = revChoose n k
  induction k with
  | zero =>
    have h := DickmanNat.rep_eq_pack (show 0 < rootWidth by decide) n 1
    rw [DickmanNat.pack_eq_packedNat,mul_one] at h
    simpa only [rootChoose,revChoose,mirror,Nat.choose_zero_right] using h
  | succ k ih =>
    have hc : n.choose (k+1) < 2^rootWidth-1 :=
      (Nat.choose_le_pow _ _).trans_lt
        (((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (by decide) hk)).trans_lt
          (by decide +kernel))
    rw [rootChoose,ih (by omega),Nat.shiftLeft_eq,one_mul,revChoose_recurrence,
      Nat.add_mul_div_left _ _ (by decide +kernel),Nat.div_eq_of_lt hc,zero_add]

def rootIntRow (j off n : ℕ) : ℤ :=
  ∑ k ∈ range 13, difference (fun r => rootNum j (off+r)) k * (rootChoose n k:ℤ)

theorem rootIntRow_eq (j off : ℕ) {n : ℕ} (hn : n≤N) :
    rootIntRow j off n =
      ∑ i ∈ range n, rootNum j (off+(n-1-i)) * ((2^rootWidth:ℕ):ℤ)^i := by
  conv_rhs =>
    arg 2
    ext i
    rw [root_difference j off (n-1-i),sum_mul]
  rw [rootIntRow]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [rootChoose_eq hn (by have := mem_range.mp hk; omega),PackedNat.pack]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,mul_sum,mul_assoc]

end Physical186.SourceCertificate.Symbols
end

section
/-! A fixed reciprocal implements the signed ceiling exactly. Its rounding
error is smaller than the safety margin by construction. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols

def rootDrop : ℕ := 1408
def rootOffset : ℕ := 2^224
def rootScale : ℤ := (2^rootDrop:ℕ)
def rootSlack : ℤ := 2^800
def rootRecip : ℤ := rootScale / rootDen
def rootAdjust : ℤ := ((rootOffset:ℤ)+1)*rootScale-rootSlack
def rootLimit : ℤ := 2^220

private theorem reciprocal_interval (D B C S A X Q q : ℤ)
    (hC : 0 ≤ C) (hE : 0 ≤ B-D*C)
    (hs : (Q+1)*(B-D*C) < S) (hl : S+(Q+1)*(B-D*C) ≤ C)
    (hu : q≤Q) (hd : -q≤Q) (hx : (q-1)*D < X ∧ X ≤ q*D) :
    (A+q)*B ≤ (A+1)*B-S+X*C ∧ (A+1)*B-S+X*C < (A+q)*B+B := by
  have hp := mul_le_mul_of_nonneg_right (show (q-1)*D+1 ≤ X by omega) hC
  have hm := mul_le_mul_of_nonneg_right hx.2 hC
  have hu' := mul_le_mul_of_nonneg_right (show q-1 ≤ Q+1 by omega) hE
  have hd' := mul_le_mul_of_nonneg_right (show -q ≤ Q+1 by omega) hE
  constructor
  · linarith only [hp,hu',hl]
  · linarith only [hm,hd',hs]

theorem rootDigit_limit {bits r : ℕ} (hb : bits≤144) (hr : r<N) (j : ℕ) :
    rootDigitInt bits j r ≤ rootLimit ∧ -rootDigitInt bits j r ≤ rootLimit := by
  have h := rounded_root_bound bits (sig j) hr
  simp only [positiveDigit,negativeDigit,rootDigitInt_eq] at h
  have hw : ((2^(bits+76):ℕ):ℤ) ≤ rootLimit := by
    unfold rootLimit
    exact_mod_cast (Nat.pow_le_pow_right (show 0<2 by decide) (show bits+76≤220 by omega))
  exact ⟨(Int.toNat_le.mp h.1).trans hw,(Int.toNat_le.mp h.2).trans hw⟩

def rootBias (bits j r : ℕ) :=
  rootAdjust+((2:ℤ)^bits*rootNum j r)*rootRecip

def rootCentered (bits j r : ℕ) :=
  ((rootOffset:ℤ)+rootDigitInt bits j r).toNat

private theorem rootInterval {bits r : ℕ} (hb : bits≤144) (hr : r<N) (j : ℕ) :
    ((rootOffset:ℤ)+rootDigitInt bits j r)*rootScale ≤ rootBias bits j r ∧
    rootBias bits j r < ((rootOffset:ℤ)+rootDigitInt bits j r)*rootScale +rootScale := by
  let x := (2:ℤ)^bits*rootNum j r
  have hq := rootDigit_limit hb hr j
  apply reciprocal_interval rootDen rootScale rootRecip rootSlack rootOffset x rootLimit
    _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hq.1 hq.2
  have hh := (Int.ediv_eq_iff_of_pos (show 0 < (rootDen:ℤ) by decide +kernel)).mp
    (show -x / (rootDen:ℤ) = -rootDigitInt bits j r by
      change -x / (rootDen:ℤ) = - -(-x / (rootDen:ℤ))
      rw [neg_neg])
  constructor <;> linarith only [hh.1,hh.2]

theorem rootCentered_limits {bits r : ℕ} (hb : bits≤144) (hr : r<N) (j : ℕ) :
    0 ≤ (rootOffset:ℤ)+rootDigitInt bits j r ∧ rootCentered bits j r < 2^479 := by
  have h := rootDigit_limit hb hr j
  have h₀ : rootLimit ≤ (rootOffset:ℤ) := by decide +kernel
  have h₁ : (rootOffset:ℤ)+rootLimit < ((2^479:ℕ):ℤ) := by decide +kernel
  unfold rootCentered
  omega

theorem rootBias_limits {bits r : ℕ} (hb : bits≤144) (hr : r<N) (j : ℕ) :
    0 ≤ rootBias bits j r ∧ (rootBias bits j r).toNat < 2^rootWidth := by
  have h := rootInterval hb hr j
  have h₀ := (rootCentered_limits hb hr j).1
  have hp : 0 ≤ rootScale := by decide +kernel
  have hx := (mul_nonneg h₀ hp).trans h.1
  have hu := mul_le_mul_of_nonneg_right
    (add_le_add_right (rootDigit_limit hb hr j).1 (rootOffset:ℤ)) hp
  have hw : ((rootOffset:ℤ)+rootLimit)*rootScale+rootScale ≤ ((2^rootWidth:ℕ):ℤ) :=
    by decide +kernel
  have hh := h.2.trans_le ((add_le_add_left hu rootScale).trans hw)
  exact ⟨hx,by omega⟩

theorem rootBias_div {bits r : ℕ} (hb : bits≤144) (hr : r<N) (j : ℕ) :
    (rootBias bits j r).toNat / 2^rootDrop = rootCentered bits j r := by
  have h := (Int.ediv_eq_iff_of_pos (show 0 < rootScale by decide +kernel)).mpr
    (rootInterval hb hr j)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_ediv,Int.toNat_of_nonneg (rootBias_limits hb hr j).1,
    rootCentered,Int.toNat_of_nonneg (rootCentered_limits hb hr j).1]
  exact h

end Physical186.SourceCertificate.Symbols
end

section
/-! Build the two signs of the root weight by a single vector operation.
The result agrees with direct evaluation on each radial cell. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat

def rootVector (bits off n j : ℕ) : ℕ :=
  ((DickmanNat.rep rootWidth n:ℤ)*rootAdjust+
    rootIntRow j off n*(2:ℤ)^bits*rootRecip).toNat

theorem rootVector_eq {bits off n : ℕ} (hb : bits≤144) (hn : off+n≤N) (j : ℕ) :
    rootVector bits off n j =
      pack (2^rootWidth) n (fun i => (rootBias bits j (off+(n-1-i))).toNat) := by
  unfold rootVector
  rw [← Int.toNat_natCast (pack _ _ _)]
  apply congrArg Int.toNat
  have h := DickmanNat.rep_eq_pack (show 0 < rootWidth by decide) n 1
  rw [DickmanNat.pack_eq_packedNat,mul_one] at h
  rw [h,rootIntRow_eq _ _ (by omega : n≤N)]
  simp only [pack,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,one_mul,sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hr : off+(n-1-i)<N := by have := mem_range.mp hi; omega
  rw [Int.toNat_of_nonneg (rootBias_limits hb hr j).1,rootBias]
  ring

def centerRow (bits off n j : ℕ) :=
  resize rootWidth lanes (n.log2+1) n
    (floorPacked rootDrop (rootVector bits off n j) (highMask rootWidth rootDrop n))

theorem centerRow_eq {bits off n : ℕ} (hb : bits≤144) (hn : off+n≤N) (j : ℕ) :
    centerRow bits off n j =
      pack (2^lanes) n (fun i => rootCentered bits j (off+(n-1-i))) := by
  let a := floorPacked rootDrop (rootVector bits off n j) (highMask rootWidth rootDrop n)
  have ha (i : ℕ) (hi : i < n) : get rootWidth a i = rootCentered bits j (off+(n-1-i)) := by
    unfold a
    rw [get_rounded (by decide) (by decide) hi,rootVector_eq hb hn,get_pack hi _ (fun i hi =>
      (rootBias_limits hb (by omega : off+(n-1-i)<N) j).2),rootBias_div hb (by omega)]
  have hw (i : ℕ) (hi : i < n) : get rootWidth a i < 2^lanes := by
    rw [ha i hi]
    exact (rootCentered_limits hb (by omega : off+(n-1-i)<N) j).2.trans_le (by decide +kernel)
  rw [centerRow,resize_eq (by decide) (Nat.lt_log2_self.le) hw,pack,pack]
  exact sum_congr rfl fun i hi => congrArg (· * _) (ha i (mem_range.mp hi))

def fastRootDigits (bits off n cap j : ℕ) : SignedWeight :=
  let a := centerRow bits off n j
  let m := DickmanNat.rep lanes n * rootOffset
  let p := clipDiff 479 n a m
  let q := clipDiff 479 n m a
  ⟨p,q,digitSum lanes p,digitSum lanes q,cap⟩

theorem fastRootDigits_eq {bits off n : ℕ} (hb : bits≤144) (hn : off+n≤N) (cap j : ℕ) :
    fastRootDigits bits off n cap j = rootDigits bits off n cap j := by
  have h := DickmanNat.rep_eq_pack (show 0<lanes by decide) n rootOffset
  rw [DickmanNat.pack_eq_packedNat] at h
  have hw (i : ℕ) (hi : i<n) : rootCentered bits j (off+(n-1-i)) < 2^479 :=
    (rootCentered_limits hb (by omega) j).2
  have h₀ : rootOffset < 2^479 := by decide +kernel
  have hp : pack (2^(479+1)) n (fun i => rootCentered bits j (off+(n-1-i))-rootOffset) =
      packTree lanes (fun i => positiveInt (rootDigitInt bits j (off+(n-1-i)))) 0 n := by
    simp only [packTree_eq,zero_add,pack]
    refine sum_congr rfl fun i hi => ?_
    have hr : off+(n-1-i)<N := by have := mem_range.mp hi; omega
    have ht := (rootCentered_limits hb hr j).1
    apply congrArg (· * (2^lanes)^i)
    unfold rootCentered positiveInt
    omega
  have hm : pack (2^(479+1)) n (fun i => rootOffset-rootCentered bits j (off+(n-1-i))) =
      packTree lanes (fun i => negativeInt (rootDigitInt bits j (off+(n-1-i)))) 0 n := by
    simp only [packTree_eq,zero_add,pack]
    refine sum_congr rfl fun i hi => ?_
    have hr : off+(n-1-i)<N := by have := mem_range.mp hi; omega
    have ht := (rootCentered_limits hb hr j).1
    apply congrArg (· * (2^lanes)^i)
    unfold rootCentered negativeInt
    omega
  dsimp only [fastRootDigits,rootDigits,signedIntWeight]
  rw [centerRow_eq hb hn,h,show lanes=479+1 by rfl,clipDiff_eq (b:=479) _ _ hw (fun _ _ => h₀),
    clipDiff_eq (b:=479) _ _ (fun _ _ => h₀) hw,hp,hm]
  rfl

end Physical186.SourceCertificate.Symbols
end

section
/-! Binary windows for root moments of both non-low source families. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
noncomputable section

def binaryRoot (b : Fin 6) : OnePack := fun y first len =>
  let lo := max first (rankMaskFirst b 40)
  let hi := min (first+len) (rankMaskEnd b)
  padWeight (first+len-hi) lanes (fastRootDigits 144 lo (hi-lo) (2^219) (y/4))

theorem binaryRoot_eq (b : Fin 6) (y first len : ℕ) (hf : first+len≤N) (hb : rankMaskFirst b 40≤N) :
    binaryRoot b y first len = rankRootPairWeight b (sig (y/4)) 144 first len (2^219) := by
  have hn : max first (rankMaskFirst b 40) +
      (min (first+len) (rankMaskEnd b)-max first (rankMaskFirst b 40)) ≤ N := by omega
  simp only [binaryRoot,rankRootPairWeight,fastRootDigits_eq (by decide : 144≤144) hn,rootDigits_eq]

theorem binaryRoot_valid {b : Fin 6} {q : ℕ} (hq : q < physicalSourceRowCount b)
    (hk : physicalSourceComponentKind b q ≠ 0)
    (hb : rankMaskEnd b≤N) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    {a : Block} (hf : a.fits (rankMaskEnd b)=true)
    (hm : a.fitsPack lanes (group (binaryRoot b))=true) :
    a.ValidPrice (price (plainPrice (physicalSourceRadialMask b q 40) outerTable))
      (group (binaryRoot b)) 144 := by
  apply a.group_valid hf hm
  intro y l n hn _ _
  rw [binaryRoot_eq b y l n (hn.le.trans hb) (hl.trans hb)]
  exact rankRootWeight_sound hq hk (sig (y/4)) (hn.le.trans hb) (by omega)

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Full face weight for each inner high or Palm output. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
noncomputable section

def binaryFace (b : Fin 6) : OnePack := fun y first len =>
  combineWeight (fun u =>
    rankInnerPair first len (rankMaskFirst b 39) (rankMaskEnd b)
      (stride u*2^194) (stride u) 2 u.1 u.2) (pairs (y/4))

variable {b : Fin 6} {q : ℕ}

theorem binaryFace_sound (hq : q < physicalSourceRowCount b)
    (hk : physicalSourceComponentKind b q ≠ 0)
    (y first len : ℕ) (hn : first+len=rankMaskEnd b)
    (hb : rankMaskEnd b≤N) (hl : rankMaskFirst b 39≤rankMaskEnd b)
    (hm : massFits (binaryFace b y first len) lanes) :
    WeightSound lanes 108 len
      (fun i => price (faceV (physicalSourceRadialMask b q 39) 2) y (first+i.val))
      (binaryFace b y first len) := by
  have hr : max first (rankMaskFirst b 39) ≤ min (first+len) (rankMaskEnd b) := by omega
  apply packPairs_sound (y/4) (fun i => physicalSourceRadialMask b q 39 (first+i.val))
    (fun i u => prefixCoeff 2 (first+i.val) u/(trialMesh:ℝ)) _ hm
  intro u _
  have h := binaryInnerPair_sound hq hk 2 u.1 u.2 (hn.le.trans hb) (le_refl (stride u*2^194))
    ((stride_le u).trans (by decide)) hr
  simpa only [maskedInnerWeight,mul_assoc] using h

theorem binaryFace_valid (hq : q < physicalSourceRowCount b)
    (hk : physicalSourceComponentKind b q ≠ 0)
    (hb : rankMaskEnd b≤N) (hl : rankMaskFirst b 39≤rankMaskEnd b)
    {a : Block} (hf : a.fits (rankMaskEnd b)=true)
    (hm : a.fitsPack lanes (group (binaryFace b))=true) :
    a.ValidPrice (price (faceV (physicalSourceRadialMask b q 39) 2))
      (group (binaryFace b)) 108 :=
  a.group_valid hf hm (fun y l n hn _ => binaryFace_sound hq hk y l n hn hb hl)

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Multiplication by the already directed low radial array. Its 224
fractional bits are exact for the current physical upper bound. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat Jets

noncomputable section

variable {b : Fin 6} {q d len first : ℕ}

theorem lowDigit_bound (h : radialCheck b q d=true) (r : ℕ) :
    get lanes (radialInput b q d) r < 2^245 := by
  rw [radial_get h]
  split_ifs with h₀
  · obtain ⟨hn,_,_,hr,hmax⟩ := of_decide_eq_true h
    have ht : 0<radialLength b q d := by unfold radialLength; omega
    rw [radialSeries,powerRun_eq ht hn] at hmax
    exact (powerU_mono hr _ (show r-firstRadial b q d ≤ radialLength b q d by
      unfold radialLength; omega)).trans_lt hmax
  · exact Nat.two_pow_pos _

theorem lowW_eq (b : Fin 6) (q d r : ℕ) :
    lowW b q d r = (get lanes (radialInput b q d) r:ℝ)/2^224 := by
  simp only [lowW,radialWeight,Rat.cast_div,Rat.cast_natCast,SourceCertificate.scale,
    SourceCertificate.precision,Nat.cast_pow,Nat.cast_ofNat]
  norm_num

def lowFactor (b : Fin 6) (q d first len : ℕ) :=
  revResize lanes lanes 17 len ((radialInput b q d) >>> (lanes*first))

theorem lowFactor_get (b : Fin 6) (q d : ℕ) (hn : first+len ≤ N) {i : ℕ} (hi : i<len) :
    get lanes (lowFactor b q d first len) i =
      get lanes (radialInput b q d) (first+(len-1-i)) := by
  have hl : len ≤ 2^17 := (Nat.le_add_left len first).trans (hn.trans (by decide))
  rw [lowFactor,get_revResize le_rfl hl (fun _ _ => get_lt ..) hi,get_shiftRight]

def lowTimes (b : Fin 6) (q d first len shift : ℕ) (z : SignedWeight) :=
  roundedWeight lanes len shift
    (multiplyWeight lanes len (lowFactor b q d first len) (2^245) z)

theorem round_mass_sound {c shift : ℕ} {W : Fin len → ℝ} {z : SignedWeight}
    (hz : WeightSound lanes (c+shift) len W z) (hn : len ≤ 2^17)
    (hs : shift ≤ 224) (hm : massFits z 479) :
    WeightSound lanes c len W (roundedWeight lanes len shift z) := by
  apply roundedWeight_sound (by decide) (hs.trans (by decide)) hz
  · intro i hi
    have hm' := ((single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hi)).trans hz.positiveMass).trans_lt hm.1
    exact (Nat.add_lt_add_of_lt_of_le hm'
      ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) hs))).trans_le (by decide +kernel)
  · exact (Nat.add_lt_add_of_lt_of_le hm.1 hn).trans_le (by decide +kernel)
  · exact hm.2.trans_le (by decide +kernel)

theorem lowTimes_sound {c c' shift : ℕ} {W : Fin len → ℝ} {z : SignedWeight}
    (hz : WeightSound lanes c len W z) (hn : first+len≤N) (h : radialCheck b q d=true)
    (hP : ∀ i<len, get lanes z.positiveReversed i < 2^208)
    (hM : ∀ i<len, get lanes z.negativeReversed i < 2^208)
    (hs : shift ≤ 224) (hc : c+224 = c'+shift) :
    WeightSound lanes c' len (fun i => lowW b q d (first+i.val)*W i)
      (lowTimes b q d first len shift z) := by
  have hl : len ≤ 2^17 := (Nat.le_add_left len first).trans (hn.trans (by decide))
  have hf (i : ℕ) (hi : i<len) : get lanes (lowFactor b q d first len) i ≤ 2^245 := by
    rw [lowFactor_get b q d hn hi]
    exact (lowDigit_bound h _).le
  have hf' (i : ℕ) (hi : i<len) : get lanes (lowFactor b q d first len) i < 2^251 :=
    (hf i hi).trans_lt (by decide +kernel)
  have hm : massFits (multiplyWeight lanes len (lowFactor b q d first len) (2^245) z) 479 :=
    ⟨digitSum_mul_lt hl hP hf',digitSum_mul_lt hl hM hf'⟩
  have hv := multiplyWeight_sound (d:=224) hz hl _ hP hM hf (by decide +kernel)
  rw [hc] at hv
  have hv' := round_mass_sound hv hl hs hm
  unfold lowTimes
  convert hv' using 1
  funext i
  have hi : len-1-i.val<len := by have := i.isLt; omega
  rw [lowFactor_get _ _ _ hn hi,lowW_eq,
    show len-1-(len-1-i.val)=i.val by have := i.isLt; omega,mul_comm]

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Clip a directed low weight to its support before evaluating its digits. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets PackedNat
noncomputable section

def lowWindowed (b : Fin 6) (q d first len : ℕ) (f : ℕ → ℕ → SignedWeight) : SignedWeight :=
  let a := min (first+len) (max first (firstRadial b q d))
  let z := max a (min (first+len) (endRadial b q))
  padWeight (first+len-z) lanes (f a (z-a))

set_option maxRecDepth 8192 in
theorem lowWindowed_sound {b : Fin 6} {q d first len c : ℕ}
    (h : radialCheck b q d = true) (hn : first+len≤N)
    (W : ℕ → ℝ) (f : ℕ → ℕ → SignedWeight)
    (hf : ∀ l n, l+n≤N → WeightSound lanes c n
      (fun i => lowW b q d (l+i.val) * W (l+i.val)) (f l n)) :
    WeightSound lanes c len (fun i => lowW b q d (first+i.val) * W (first+i.val))
      (lowWindowed b q d first len f) := by
  let a := min (first+len) (max first (firstRadial b q d))
  let z := max a (min (first+len) (endRadial b q))
  have ha : first ≤ a := by unfold a; omega
  have hz : z ≤ first+len := by unfold z a; omega
  have haz : a ≤ z := le_max_left ..
  have he : a-first+(z-a)+(first+len-z)=len := by omega
  have hN : a+(z-a) ≤ N := by omega
  have padded : WeightSound lanes c (a-first+(z-a)+(first+len-z))
      (fun i => lowW b q d (first+i.val) * W (first+i.val))
      (padWeight (first+len-z) lanes (f a (z-a))) := by
    apply padWeight_sound (hf a (z-a) hN)
    · intro i
      rw [show first+(a-first+i.val)=a+i.val by omega]
    · intro i hi
      have hi' := i.isLt
      have hzero : ¬(firstRadial b q d ≤ first+i.val ∧ first+i.val < endRadial b q) := by
        intro hh
        unfold z a at hi hi'
        omega
      rw [lowW_eq,radial_get h,ite_eq_right hzero,Nat.cast_zero,zero_div,zero_mul]
  rw [he] at padded
  exact padded

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Outward root weights for a low row. The common angular polynomial
uses 128 fractional bits before multiplication by the directed exponential. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets PackedNat

noncomputable section

def lowRootInside (b : Fin 6) (q : ℕ) : OnePack := fun y first len =>
  lowTimes b q 40 first len 208
    (fastRootDigits 128 first len (2^203) (y/4))

theorem root_room (σ : Multiset ℕ) {first len i : ℕ} (hn : first+len≤N) (hi : i<len) :
    let z := packedWeight lanes 128 first len (2^203) (rootWeight (fun _ => 1) σ)
    get lanes z.positiveReversed i < 2^208 ∧ get lanes z.negativeReversed i < 2^208 := by
  let f := rootWeight (fun _ => 1) σ
  have he (g : ℕ → ℕ) : packTree lanes g 0 len = pack (2^lanes) len g := by simp [packTree_eq]
  have ha (j : ℕ) (hj : j<len) : positiveDigit 128 (f (first+(len-1-j))) < 2^208 :=
    (rounded_root_bound 128 σ (by omega : first+(len-1-j)<N)).1.trans_lt (by decide)
  have hb (j : ℕ) (hj : j<len) : negativeDigit 128 (f (first+(len-1-j))) < 2^208 :=
    (rounded_root_bound 128 σ (by omega : first+(len-1-j)<N)).2.trans_lt (by decide)
  dsimp only [packedWeight]
  rw [he,he,get_pack hi _ (fun j hj => (ha j hj).trans (by decide : 2^208<2^lanes)),
    get_pack hi _ (fun j hj => (hb j hj).trans (by decide : 2^208<2^lanes))]
  exact ⟨ha i hi,hb i hi⟩

theorem lowRootInside_sound {b : Fin 6} {q first len : ℕ} (y : ℕ)
    (hn : first+len≤N) (h : radialCheck b q 40=true) :
    WeightSound lanes 144 len
      (fun i => price (plainPrice (lowW b q 40) outerTable) y (first+i.val))
      (lowRootInside b q y first len) := by
  have hz := rootSmallWeight_sound 128 (by decide) (sig (y/4)) hn
  have hr (i : ℕ) (hi : i<len) := root_room (sig (y/4)) hn hi
  have hv := lowTimes_sound (c':=144) hz hn h (fun i hi => (hr i hi).1)
    (fun i hi => (hr i hi).2) (by decide : 208≤224) (by decide)
  simp only [rootWeight_eq,Rat.cast_one,one_mul] at hv
  rw [lowRootInside,fastRootDigits_eq (by decide) hn,rootDigits_eq]
  exact hv

def lowRoot (b : Fin 6) (q : ℕ) : OnePack := fun y first len =>
  lowWindowed b q 40 first len (lowRootInside b q y)

theorem lowRoot_sound {b : Fin 6} {q first len : ℕ} (y : ℕ)
    (hn : first+len≤N) (h : radialCheck b q 40=true) :
    WeightSound lanes 144 len
      (fun i => price (plainPrice (lowW b q 40) outerTable) y (first+i.val))
      (lowRoot b q y first len) :=
  lowWindowed_sound h hn (fun r => mergedWeight (outerTable r) (sig (y/4)))
    (lowRootInside b q y) (fun _ _ he => lowRootInside_sound y he h)

theorem lowRoot_valid {b : Fin 6} {q stop : ℕ} (h : radialCheck b q 40=true)
    (hn : stop≤N) {a : Block} (hf : a.fits stop=true)
    (hm : a.fitsPack lanes (group (lowRoot b q))=true) :
    a.ValidPrice (price (plainPrice (lowW b q 40) outerTable)) (group (lowRoot b q)) 144 :=
  a.group_valid hf hm (fun y _ _ he _ _ => lowRoot_sound y (he.le.trans hn) h)

end
end Physical186.SourceCertificate.Symbols
end

section
/-! The low inner face uses the same pair weights with the nonnegative
exponential array at the physical radial mesh points. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets PackedNat
noncomputable section

def lowFaceInside (b : Fin 6) (q first len : ℕ) (u : Pair) :=
  lowTimes b q 39 first len 224
    (rawFaceWeight first len (stride u*2^194) (stride u) 2 u.1 u.2)

def lowFacePair (b : Fin 6) (q first len : ℕ) (u : Pair) :=
  lowWindowed b q 39 first len (fun l n => lowFaceInside b q l n u)

def lowFace (b : Fin 6) (q : ℕ) : OnePack := fun y first len =>
  combineWeight (lowFacePair b q first len) (pairs (y/4))

variable {b : Fin 6} {q first len : ℕ}

theorem lowFaceInside_sound (hn : first+len≤N) (h : radialCheck b q 39=true) (u : Pair) :
    WeightSound lanes 108 len
      (fun i => lowW b q 39 (first+i.val) *
        (stride u * ((prefixCoeff 2 (first+i.val) u.1/(trialMesh:ℝ)) *
          (prefixCoeff 2 (first+i.val) u.2/(trialMesh:ℝ)))))
      (lowFaceInside b q first len u) := by
  have ht := (stride_le u).trans (by decide : 2≤2^10)
  have hl : len ≤ 2^17 := (Nat.le_add_left len first).trans (hn.trans (by decide))
  have h₀ := rawFaceWeight_room (cap:=stride u*2^194) 2 u.1 u.2 hn ht
  exact lowTimes_sound (rawFaceWeight_sound 2 u.1 u.2 hn le_rfl
    (ht.trans (by decide))) hn h (fun i hi => (h₀ i hi).1)
    (fun i hi => (h₀ i hi).2) (le_refl 224) rfl

theorem lowFacePair_sound (hn : first+len≤N) (h : radialCheck b q 39=true) (u : Pair) :
    WeightSound lanes 108 len
      (fun i => lowW b q 39 (first+i.val) *
        (stride u * ((prefixCoeff 2 (first+i.val) u.1/(trialMesh:ℝ)) *
          (prefixCoeff 2 (first+i.val) u.2/(trialMesh:ℝ)))))
      (lowFacePair b q first len u) :=
  lowWindowed_sound h hn (fun r => (stride u:ℝ) * ((prefixCoeff 2 r u.1/(trialMesh:ℝ)) *
    (prefixCoeff 2 r u.2/(trialMesh:ℝ)))) (fun l n => lowFaceInside b q l n u)
    (fun _ _ he => lowFaceInside_sound he h u)

theorem lowFace_valid {stop : ℕ} (h : radialCheck b q 39=true)
    (hn : stop≤N) {a : Block} (hf : a.fits stop=true)
    (hm : a.fitsPack lanes (group (lowFace b q))=true) :
    a.ValidPrice (price (faceV (lowW b q 39) 2)) (group (lowFace b q)) 108 := by
  apply a.group_valid hf hm
  intro y l n he _ ht
  exact packPairs_sound (f:=lowFacePair b q l n) (y/4)
    (fun i => lowW b q 39 (l+i.val))
    (fun i u => prefixCoeff 2 (l+i.val) u/(trialMesh:ℝ))
    (fun u _ => lowFacePair_sound (he.le.trans hn) h u) ht

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Apply the same frozen integer units to the directed factorial rows. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets
noncomputable section

private theorem Imin_positive : 0 < Imin := by norm_num [Imin]

set_option maxRecDepth 8192 in
theorem jetInnerUnits {x : ℝ} {z : ℤ} {limit : ℕ}
    (h₁ : x ≤ (40/((trialMesh:ℝ)*zLower))*((trialMesh:ℝ)^2*((z:ℝ)/2^(precision+108))))
    (hc : rankInnerUnit z ≤ limit) : x/Imin ≤ (limit:ℝ)/10^18 := by
  apply (div_le_div_of_nonneg_right h₁ Imin_positive.le).trans
  have hh : (rankInnerUnit z:ℝ) ≤ limit := by exact_mod_cast hc
  have hcast : ((ProfileInt.S:ℕ):ℝ) = 2^208 := by norm_num [ProfileInt.S]
  simp only [rankInnerUnit,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_pow,
    Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hh
  unfold Imin zLower
  rw [hcast]
  have he : 0 < (zBase:ℝ) := Nat.cast_pos.mpr zBase_pos
  have ht := mesh_pos.ne'
  have hEq : (40/((trialMesh:ℝ)*((zBase:ℝ)/2^208))*
      ((trialMesh:ℝ)^2*((z:ℝ)/2^(precision+108))))/(23685317816 / (10:ℝ)^24) =
      ((40*(trialMesh:ℝ)*2^208*z)/((zBase:ℝ)*2^(precision+108)*23685317816/10^42))/10^18 := by
    field_simp [he.ne',ht]
  rw [hEq]
  exact div_le_div_of_nonneg_right hh (by positivity)

set_option maxRecDepth 8192 in
theorem jetRootUnits {x : ℝ} {z : ℤ} {limit : ℕ}
    (h₁ : x ≤ 40*((z:ℝ)/2^(precision+144)))
    (hc : rankRootUnit z ≤ limit) : x/Imin ≤ (limit:ℝ)/10^18 := by
  apply (div_le_div_of_nonneg_right h₁ Imin_positive.le).trans
  have hh : (rankRootUnit z:ℝ) ≤ limit := by exact_mod_cast hc
  simp only [rankRootUnit,Rat.cast_div,Rat.cast_mul,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat] at hh
  unfold Imin
  have he : 40*((z:ℝ)/2^(precision+144))/(23685317816 / (10:ℝ)^24) =
      ((40*z)/((2:ℝ)^(precision+144)*23685317816/10^42))/10^18 := by
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right hh (by positivity)

set_option maxRecDepth 8192 in
theorem jetOuterUnits {x : ℝ} {z : ℤ} {limit : ℕ}
    (h₁ : x ≤ (40/zLower)*((trialMesh:ℝ)^2*((z:ℝ)/(10^10*2^(precision+164)))))
    (hc : rankOuterUnit z ≤ limit) : x/Imin ≤ (limit:ℝ)/10^18 := by
  apply (div_le_div_of_nonneg_right h₁ Imin_positive.le).trans
  have hh : (rankOuterUnit z:ℝ) ≤ limit := by exact_mod_cast hc
  simp only [rankOuterUnit,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_pow,
    Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hh
  unfold Imin zLower
  have hcast : ((ProfileInt.S:ℕ):ℝ) = 2^208 := by norm_num [ProfileInt.S]
  rw [hcast]
  have hZ : 0 < (zBase:ℝ) := Nat.cast_pos.mpr zBase_pos
  have he : (40/((zBase:ℝ)/2^208))*
      ((trialMesh:ℝ)^2*((z:ℝ)/(10^10*2^(precision+164))))/(23685317816 / (10:ℝ)^24) =
      ((40*(trialMesh:ℝ)^2*2^208*z)/((zBase:ℝ)*10^10*2^(precision+164)*23685317816/10^42))/10^18 := by
    field_simp [hZ.ne']
  rw [he]
  exact div_le_div_of_nonneg_right hh (by positivity)

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Full erased Palm weight for each retained angular label, including
the extra face when the index of the physical group is zero. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open PackedNat
noncomputable section


variable {b : Fin 6} {q : ℕ} {p : RankData} {B : RankBand}

theorem rankOuter_mass (h : p.Ready B) (hp : 1<p.order)
    (k : ℕ) (s : Fin 3) (u v : Basis) {lo hi first len cap stride : ℕ}
    (hl : lo≤hi) (hh : hi≤N) (hN : first+len≤N) (ht : stride≤2^10) :
    massFits (p.outerPair k lo hi first len cap stride s u v) 479 := by
  have hf (i : ℕ) (hj : i<len) :
      get lanes (p.outerFactor (3-k) lo hi first len) i < 2^251 := by
    rw [p.outerFactor_get h hp _ hl hh hN hj]
    exact (Nat.mul_le_mul (priceNum_le _)
      (erasedPacked_bound h hp _ hl hh (by omega))).trans_lt (by decide +kernel)
  exact multiplyWeight_mass (cap:=cap) s u v hN ht hf _

def erasedPalmPiece (p : RankData) (b : Fin 6) (y first len : ℕ) (s : Fin 3) :=
  combineWeight (fun u => p.outerWeight (y % 4) (rankMaskFirst b 40) (rankMaskEnd b) first len
    (stride u*2^194) (stride u) s u.1 u.2) (pairs (y/4))

def erasedPalm (p : RankData) (b : Fin 6) : OnePack := fun y first len =>
  combineCases b (erasedPalmPiece p b y first len)

def palmWindow (b : Fin 6) (r : ℕ) : ℝ :=
  if rankMaskFirst b 40 ≤ r ∧ r < rankMaskEnd b then 1 else 0

theorem window_eq (hq : q < physicalSourceRowCount b) (hk : physicalSourceComponentKind b q ≠ 0) :
    physicalSourceRadialMask b q 40 = palmWindow b := funext fun r => binaryMask_eq hq hk r

theorem erasedPalmAtom_sound (h : p.Ready B) (hp : 1<p.order)
    (k first len : ℕ) (hn : first+len=rankMaskEnd b)
    (hb : rankMaskEnd b≤N) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (s : Fin 3) (u : Pair) :
    WeightSound lanes 164 len
      (fun i => 10^10 * facePrice (first+i.val) * p.erasedDensity (palmWindow b) (3-k) (first+i.val) *
        (stride u * ((prefixCoeff s (first+i.val) u.1/(trialMesh:ℝ)) *
          (prefixCoeff s (first+i.val) u.2/(trialMesh:ℝ)))))
      (p.outerWeight k (rankMaskFirst b 40) (rankMaskEnd b) first len
        (stride u*2^194) (stride u) s u.1 u.2) := by
  have ht := (stride_le u).trans (by decide : 2≤2^10)
  have h₀ := rankOuter_mass (cap:=stride u*2^194) h hp k s u.1 u.2 hl hb (hn.le.trans hb) ht
  exact p.outerWeight_sound h hp k s u.1 u.2 hl hb (hn.le.trans hb) le_rfl ht h₀.1 h₀.2

theorem erase_scale (C : ℕ → ℕ → ℝ) (s : Fin 3) (y r : ℕ) :
    10^10 * price (erasedV C s) y r =
      10^10 * facePrice r * C (y % 4) r *
      mergedWeight (squareForm (fun u => prefixCoeff s r u/(trialMesh:ℝ))) (sig (y/4)) := by
  simp only [price,erasedV,faceMerged,mul_assoc]

private theorem outerRadial_scale (p : RankData) (W : ℕ → ℝ) (s : Fin 3) (y r : ℕ) :
    10^10 * price (p.outerRadial W s) y r =
      10^10 * facePrice r * p.erasedDensity W (3-y % 4) r *
      mergedWeight (squareForm (fun u => prefixCoeff s r u/(trialMesh:ℝ))) (sig (y/4)) :=
  erase_scale (fun k => p.erasedDensity W (3-k)) s y r

theorem erasedPalmPiece_sound (h : p.Ready B) (hp : 1<p.order)
    (hq : q < physicalSourceRowCount b) (hk : physicalSourceComponentKind b q ≠ 0)
    (y first len : ℕ) (hn : first+len=rankMaskEnd b)
    (hb : rankMaskEnd b≤N) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (s : Fin 3) (hm : massFits (erasedPalmPiece p b y first len s) lanes) :
    WeightSound lanes 164 len
      (fun i => 10^10 * price (p.outerRadial (physicalSourceRadialMask b q 40) s) y (first+i.val))
      (erasedPalmPiece p b y first len s) := by
  rw [window_eq hq hk]
  simp only [outerRadial_scale]
  exact packPairs_sound (f:=fun u => p.outerWeight (y % 4) (rankMaskFirst b 40) (rankMaskEnd b)
    first len (stride u*2^194) (stride u) s u.1 u.2) (w:=lanes) (c:=164) (y/4)
    (fun i : Fin len => 10^10 * facePrice (first+i.val) *
      p.erasedDensity (palmWindow b) (3-y % 4) (first+i.val))
    (fun i u => prefixCoeff s (first+i.val) u/(trialMesh:ℝ))
    (fun u _ => erasedPalmAtom_sound h hp (y % 4) first len hn hb hl s u) hm

theorem cases_scaled {len : ℕ} (f : Fin 3 → SignedWeight) (F : Fin 3 → Price)
    (b : Fin 6) (y first : ℕ)
    (h : ∀ s, massFits (f s) lanes → WeightSound lanes 164 len
      (fun i => 10^10 * price (F s) y (first+i.val)) (f s))
    (hm : massFits (combineCases b f) lanes) :
    WeightSound lanes 164 len (fun i => 10^10 * price (combined F b) y (first+i.val))
      (combineCases b f) := by
  have hv := combineCases_sound b h hm
  simpa only [price,combined,mul_add,mul_ite,mul_zero] using hv

theorem erasedPalm_sound (h : p.Ready B) (hp : 1<p.order)
    (hq : q < physicalSourceRowCount b) (hk : physicalSourceComponentKind b q ≠ 0)
    (y first len : ℕ) (hn : first+len=rankMaskEnd b)
    (hb : rankMaskEnd b≤N) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hm : massFits (erasedPalm p b y first len) lanes) :
    WeightSound lanes 164 len
      (fun i => 10^10 * price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b)
        y (first+i.val)) (erasedPalm p b y first len) := by
  exact cases_scaled (erasedPalmPiece p b y first len) (p.outerRadial (physicalSourceRadialMask b q 40))
    b y first (erasedPalmPiece_sound h hp hq hk y first len hn hb hl) hm

theorem erasedPalm_valid (h : p.Ready B) (hp : 1<p.order)
    (hq : q < physicalSourceRowCount b) (hk : physicalSourceComponentKind b q ≠ 0)
    (hb : rankMaskEnd b≤N) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    {a : Block} (hf : a.fits (rankMaskEnd b)=true)
    (hm : a.fitsPack lanes (group (erasedPalm p b))=true) :
    a.ValidPrice (fun y r => 10^10 * price
      (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r)
      (group (erasedPalm p b)) 164 :=
  a.group_valid hf hm (fun y l n hn _ => erasedPalm_sound h hp hq hk y l n hn hb hl)

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Exact 224-bit directed radial correlation. The temporary fields are
wide enough to apply the integer decimal price before discarding bits. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat Jets

noncomputable section

abbrev Wide := 544

def lifted (x : ℕ) := widen lanes Wide 17 N x
def flipped (y : ℕ) := revResize Wide Wide 17 N (lifted y)
def pairCorr (x y : ℕ) := correlate Wide N (lifted x) (flipped y)

theorem lifted_eq (x : ℕ) : lifted x = pack (2^Wide) N (get lanes x) :=
  widen_eq (by decide) (by decide) (by decide)

theorem lifted_get (x : ℕ) {i : ℕ} (hi : i<N) : get Wide (lifted x) i = get lanes x i :=
  get_widen (by decide) (by decide) (by decide) hi

theorem flipped_eq (y : ℕ) :
    flipped y = mirror Wide N (get Wide (lifted y)) :=
  revResize_eq le_rfl (by decide) (fun _ _ => get_lt ..)

theorem flipped_get (y : ℕ) {i : ℕ} (hi : i<N) :
    get Wide (flipped y) i = get lanes y (N-1-i) := by
  rw [flipped,get_revResize le_rfl (by decide) (fun _ _ => get_lt ..) hi,lifted_get y (by omega)]

variable {x y : ℕ}

theorem pairCorr_get (hx : ∀ i<N, get lanes x i < 2^245)
    (hy : ∀ i<N, get lanes y i ≤ 2^225) {r : ℕ} (hr : r<N) :
    get Wide (pairCorr x y) r =
      ∑ i ∈ range N, if r+i<N then get lanes x (r+i)*get lanes y i else 0 := by
  have hfit : lifted x < (2^Wide)^N := by
    rw [lifted_eq]
    exact pack_lt _ fun i hi => (hx i hi).trans (by decide +kernel)
  have hrev : flipped y < (2^Wide)^N := by
    rw [flipped_eq,mirror]
    exact pack_lt _ fun i _ => get_lt ..
  have hA : ∑ i ∈ range N, get Wide (lifted x) i ≤ N*2^245 := by
    calc
      _ ≤ ∑ _ ∈ range N, 2^245 := sum_le_sum fun i hi => by
        rw [lifted_get _ (mem_range.mp hi)]
        exact (hx i (mem_range.mp hi)).le
      _ = _ := by simp
  have hB : ∑ i ∈ range N, get Wide (flipped y) i ≤ N*2^225 := by
    calc
      _ ≤ ∑ _ ∈ range N, 2^225 := sum_le_sum fun i hi => by
        have hi' := mem_range.mp hi
        rw [flipped_get _ hi']
        exact hy _ (by omega)
      _ = _ := by simp
  rw [pairCorr,correlate_get (by decide) hr hfit hrev
    ((Nat.mul_le_mul hA hB).trans_lt (by decide +kernel))]
  refine sum_congr rfl fun i hi => ?_
  split_ifs with h
  · rw [lifted_get _ h,flipped_get _ (by omega),show N-1-(N-1-i)=i by omega]
  · rfl

theorem pairCorr_bound (hx : ∀ i<N, get lanes x i < 2^245)
    (hy : ∀ i<N, get lanes y i ≤ 2^225) {r : ℕ} (hr : r<N) :
    get Wide (pairCorr x y) r < 2^487 := by
  rw [pairCorr_get hx hy hr]
  calc
    _ ≤ ∑ _ ∈ range N, 2^470 := by
      refine sum_le_sum fun i hi => ?_
      split_ifs with h
      · exact (Nat.mul_le_mul (hx _ h).le (hy i (mem_range.mp hi))).trans (by decide +kernel)
      · exact Nat.zero_le _
    _ = N*2^470 := by simp
    _ < _ := by decide +kernel

structure RadialTable (W : ℕ → ℝ) (x : ℕ) : Prop where
  cap : ∀ i<N, get lanes x i < 2^245
  eq : ∀ i<N, W i = (get lanes x i:ℝ)/2^224

theorem lowTable {b : Fin 6} {q d : ℕ} (h : radialCheck b q d=true) :
    RadialTable (lowW b q d) (radialInput b q d) :=
  ⟨fun i _ => lowDigit_bound h i,fun i _ => lowW_eq b q d i⟩

theorem pairCorr_real {W : ℕ → ℝ} (hx : RadialTable W x)
    (hy : ∀ i<N, get lanes y i ≤ 2^225) {r : ℕ} (hr : r<N) :
    (get Wide (pairCorr x y) r:ℝ)/2^448 =
      removed (fun j => (get lanes y j:ℝ)/SourceCertificate.scale) W r := by
  rw [pairCorr_get hx.cap hy hr,removed,Nat.cast_sum,sum_div]
  have hs : (SourceCertificate.scale:ℝ) = 2^224 := by
    norm_num [SourceCertificate.scale,SourceCertificate.precision]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [hx.eq _ h,hs,Nat.cast_mul,div_mul_div_comm,←pow_add]
  · simp

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Three prices with a shared denominator. The numerator is applied to
whole intervals by integer scalar multiplications on disjoint fields. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat

noncomputable section

def priceCorr := pricedFields Wide

theorem priceCorr_eq (x : ℕ) :
    priceCorr x = pack (2^Wide) N (fun i => priceNum i * get Wide x i) :=
  pricedFields_eq Wide x

variable {x y : ℕ}

theorem priced_get (hx : ∀ i<N, get lanes x i < 2^245)
    (hy : ∀ i<N, get lanes y i ≤ 2^225) {r : ℕ} (hr : r<N) :
    get Wide (priceCorr (pairCorr x y)) r =
      priceNum r*get Wide (pairCorr x y) r := by
  rw [priceCorr_eq,get_pack hr]
  intro j hj
  exact (Nat.mul_le_mul (priceNum_le j) (pairCorr_bound hx hy hj).le).trans_lt
    (by decide +kernel)

theorem priced_lt (hx : ∀ i<N, get lanes x i < 2^245)
    (hy : ∀ i<N, get lanes y i ≤ 2^225) {r : ℕ} (hr : r<N) :
    get Wide (priceCorr (pairCorr x y)) r < 2^521 := by
  rw [priced_get hx hy hr]
  exact (Nat.mul_le_mul (priceNum_le r) (pairCorr_bound hx hy hr).le).trans_lt
    (by decide +kernel)

theorem priced_real {W : ℕ → ℝ} (hx : RadialTable W x)
    (hy : ∀ i<N, get lanes y i ≤ 2^225) {r : ℕ} (hr : r<N) :
    (get Wide (priceCorr (pairCorr x y)) r:ℝ)/2^448 =
      10^10 * facePrice r * removed (fun j => (get lanes y j:ℝ)/SourceCertificate.scale) W r := by
  rw [priced_get hx.cap hy hr,Nat.cast_mul,priceNum_eq,mul_div_assoc,pairCorr_real hx hy hr]

end
end Physical186.SourceCertificate.Symbols
end

section
/-! The integer price uses 448 fractional bits. The two projections to
176 fractional bits are paired with the negative and positive signs. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat

noncomputable section

def shiftPrice (z : ℕ) (up : Bool) :=
  if up then lowField Wide N z + DickmanNat.rep Wide N * (2^272-1) else z

def priceDigit (z : ℕ) (up : Bool) : ℕ :=
  (if up then z + (2^272-1) else z) / 2^272

def priceField (z : ℕ) (up : Bool) :=
  floorPacked 272 (shiftPrice z up) (highMask Wide 272 N)

def dirFactor (z first len : ℕ) (up : Bool) :=
  revResize Wide lanes 17 len (priceField z up >>> (Wide*first))

theorem priceShift_get {z i : ℕ} (hz : ∀ i<N, get Wide z i < 2^521) (hi : i<N) (up : Bool) :
    get Wide (shiftPrice z up) i = if up then get Wide z i + (2^272-1) else get Wide z i := by
  cases up
  · rfl
  · rw [shiftPrice,ite_eq_left rfl,ite_eq_left rfl,lowField_pack,
      DickmanNat.rep_eq_pack (by decide : 0<Wide),DickmanNat.pack_eq_packedNat]
    have he (f g : ℕ → ℕ) : pack (2^Wide) N f + pack (2^Wide) N g =
        pack (2^Wide) N (fun j => f j+g j) := by
      simp only [pack,←sum_add_distrib,add_mul]
    rw [he,get_pack hi]
    intro j hj
    exact (Nat.add_lt_add_right (hz _ hj) _).trans_le (by decide +kernel)

theorem priceField_get {z i : ℕ} (hz : ∀ i<N, get Wide z i < 2^521) (hi : i<N) (up : Bool) :
    get Wide (priceField z up) i = priceDigit (get Wide z i) up := by
  rw [priceField,get_rounded (by decide) (by decide) hi,priceShift_get hz hi,priceDigit]

theorem priceDigit_lt {z : ℕ} (hz : z < 2^521) (up : Bool) : priceDigit z up < 2^250 := by
  rw [priceDigit,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  split_ifs
  · exact (Nat.add_lt_add_right hz _).trans_le (by decide +kernel)
  · exact hz.trans_le (by decide +kernel)

theorem dirFactor_get {z first len i : ℕ} (hz : ∀ j<N, get Wide z j < 2^521)
    (hn : first+len≤N) (hi : i<len) (up : Bool) :
    get lanes (dirFactor z first len up) i =
      priceDigit (get Wide z (first+(len-1-i))) up := by
  have hl : len ≤ 2^17 := (Nat.le_add_left len first).trans (hn.trans (by decide))
  rw [dirFactor,get_revResize (by decide) hl _ hi,get_shiftRight,priceField_get hz (by omega)]
  intro j hj
  rw [get_shiftRight,priceField_get hz (by omega)]
  exact (priceDigit_lt (hz _ (by omega)) _).trans (by decide +kernel)

theorem dirFactor_lt {z first len i : ℕ} (hz : ∀ j<N, get Wide z j < 2^521)
    (hn : first+len≤N) (hi : i<len) (up : Bool) :
    get lanes (dirFactor z first len up) i < 2^250 := by
  rw [dirFactor_get hz hn hi]
  exact priceDigit_lt (hz _ (by omega)) _

private theorem floor_bounds (z t d : ℕ) :
    ((z/2^t:ℕ):ℝ)/2^d ≤ (z:ℝ)/2^(t+d) ∧
    (z:ℝ)/2^(t+d) ≤ (( (z+(2^t-1))/2^t:ℕ):ℝ)/2^d := by
  have h₁ : ((z/2^t:ℕ):ℝ) ≤ (z:ℝ)/2^t := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_div_le (α:=ℝ) (m:=z) (n:=2^t))
  have h₂ := DickmanNat.le_up z (2^t) (Nat.two_pow_pos t)
  simp only [DickmanNat.up,Nat.add_sub_assoc (Nat.two_pow_pos t),
    Nat.cast_pow,Nat.cast_ofNat] at h₂
  rw [pow_add,←div_div]
  exact ⟨div_le_div_of_nonneg_right h₁ (by positivity),
    div_le_div_of_nonneg_right h₂ (by positivity)⟩

theorem priceDigit_bounds (z : ℕ) :
    (priceDigit z false:ℝ)/2^176 ≤ (z:ℝ)/2^448 ∧
    (z:ℝ)/2^448 ≤ (priceDigit z true:ℝ)/2^176 :=
  floor_bounds z 272 176

end
end Physical186.SourceCertificate.Symbols
end

section
/-! The positive and negative columns of a signed face use different
roundings of the nonnegative scalar. This covers either sign of the
physical coefficient. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat

noncomputable section

def dualProduct (n x y : ℕ) (z : SignedWeight) : SignedWeight :=
  let a := multiplyWeight lanes n x (2^250) z
  let b := multiplyWeight lanes n y (2^250) z
  ⟨a.positiveReversed,b.negativeReversed,a.positiveMass,b.negativeMass,a.errorWeight⟩

private theorem mixed_get {x y i n : ℕ} (hx : ∀ i<n, get lanes x i < 2^208)
    (hy : ∀ i<n, get lanes y i < 2^250) (hi : i<n) :
    get lanes (mixedHadamard lanes n 208 251 x y) i = get lanes x i * get lanes y i := by
  rw [mixedHadamard_eq (by decide) (by decide) hx
    (fun i hi => (hy i hi).trans (by decide : 2^250<2^251)),get_pack hi]
  exact fun j hj => (Nat.mul_le_mul (hx j hj).le (hy j hj).le).trans_lt (by decide +kernel)

theorem dualProduct_sound {z : SignedWeight} {n x y : ℕ} {V W : Fin n → ℝ}
    (hz : WeightSound lanes 108 n W z) (hn : n≤2^17)
    (hpos : ∀ i<n, get lanes z.positiveReversed i < 2^208)
    (hneg : ∀ i<n, get lanes z.negativeReversed i < 2^208)
    (hx : ∀ i<n, get lanes x i < 2^250) (hy : ∀ i<n, get lanes y i < 2^250)
    (hf : ∀ i, (get lanes y (n-1-i.val):ℝ)/2^176 ≤ V i ∧
      V i ≤ (get lanes x (n-1-i.val):ℝ)/2^176) :
    WeightSound lanes 284 n (fun i => V i * W i) (dualProduct n x y z) := by
  have ha := multiplyWeight_sound (d:=176) hz hn x hpos hneg (fun i hi => (hx i hi).le) (by decide)
  have hb := multiplyWeight_sound (d:=176) hz hn y hpos hneg (fun i hi => (hy i hi).le) (by decide)
  refine ⟨ha.positiveFit,hb.negativeFit,ha.positiveMass,hb.negativeMass,?_,?_⟩
  · intro i
    have hi : n-1-i.val < n := by have := i.isLt; omega
    have hxy := (div_le_div_iff_of_pos_right (by positivity : 0<(2:ℝ)^176)).mp
      ((hf i).1.trans (hf i).2)
    have hxy' := Nat.cast_le.mp hxy
    rw [mul_comm]
    rcases le_total 0 (W i) with h|h
    · refine ((mul_le_mul_of_nonneg_left (hf i).2 h).trans (ha.above i)).trans ?_
      simp only [weightAt,multiplyWeight,dualProduct,mixed_get hneg hx hi,mixed_get hneg hy hi]
      exact div_le_div_of_nonneg_right (sub_le_sub (le_refl _)
        (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hxy'))) (by positivity)
    · refine ((mul_le_mul_of_nonpos_left (hf i).1 h).trans (hb.above i)).trans ?_
      simp only [weightAt,multiplyWeight,dualProduct,mixed_get hpos hx hi,mixed_get hpos hy hi]
      exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr
        (Nat.mul_le_mul_left _ hxy')) (le_refl _)) (by positivity)
  · intro i
    rw [mul_comm]
    rcases le_total 0 (W i) with h|h
    · exact (mul_le_mul_of_nonneg_left (hf i).2 h).trans (ha.upper i)
    · exact (mul_le_mul_of_nonpos_left (hf i).1 h).trans (hb.upper i)

def dualFace (z first len : ℕ) (w : SignedWeight) :=
  roundedWeight lanes len 120 (dualProduct len
    (dirFactor z first len true) (dirFactor z first len false) w)

theorem dualFace_sound {z first len : ℕ} {w : SignedWeight} {W : Fin len → ℝ}
    (hw : WeightSound lanes 108 len W w)
    (hp : ∀ i<len, get lanes w.positiveReversed i < 2^208)
    (hm : ∀ i<len, get lanes w.negativeReversed i < 2^208)
    (hz : ∀ i<N, get Wide z i < 2^521) (hn : first+len≤N) :
    WeightSound lanes 164 len
      (fun i => (get Wide z (first+i.val):ℝ)/2^448*W i) (dualFace z first len w) := by
  have hl : len ≤ 2^17 := (Nat.le_add_left len first).trans (hn.trans (by decide))
  have hd (u : Bool) (i : ℕ) (hi : i<len) := dirFactor_lt hz hn hi u
  have ht (u : Bool) (i : ℕ) (hi : i<len) := (hd u i hi).trans (by decide : 2^250<2^251)
  have ha : massFits (dualProduct len (dirFactor z first len true)
      (dirFactor z first len false) w) 479 :=
    ⟨digitSum_mul_lt hl hp (ht true),digitSum_mul_lt hl hm (ht false)⟩
  apply round_mass_sound _ hl (by decide : 120≤224) ha
  apply dualProduct_sound hw hl hp hm (hd true) (hd false)
  intro i
  have hi : len-1-i.val<len := by have := i.isLt; omega
  rw [dirFactor_get hz hn hi,dirFactor_get hz hn hi,
    show len-1-(len-1-i.val)=i.val by have := i.isLt; omega]
  exact priceDigit_bounds _

end
end Physical186.SourceCertificate.Symbols
end

section
/-! One exact wide correlation per complementary mark, shared among all
outputs. The positive and negative weight columns use directed bounds. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets PackedNat

noncomputable section

def highWindow (b : Fin 6) :=
  (DickmanNat.rep lanes (rankMaskEnd b - rankMaskFirst b 40) * (2^224)) <<< (lanes*rankMaskFirst b 40)

theorem highWindow_get (b : Fin 6) (i : ℕ) :
    get lanes (highWindow b) i =
      if rankMaskFirst b 40 ≤ i ∧ i < rankMaskEnd b then 2^224 else 0 := by
  rw [highWindow,get_shifted,DickmanNat.rep_eq_pack (by decide : 0<lanes),
    DickmanNat.pack_eq_packedNat]
  split_ifs with h h'
  · exact get_pack (by omega) _ (fun _ _ => by decide)
  · have hn : rankMaskEnd b - rankMaskFirst b 40 ≤ i-rankMaskFirst b 40 := by omega
    rw [get_eq_div_mod,Nat.div_eq_of_lt ((pack_lt _ (fun _ _ => by decide)).trans_le
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) hn)),Nat.zero_mod]
  · omega
  · rfl

theorem highTable {b : Fin 6} {q : ℕ} (hq : q < physicalSourceRowCount b)
    (hk : physicalSourceComponentKind b q ≠ 0) :
    RadialTable (physicalSourceRadialMask b q 40) (highWindow b) := by
  constructor
  · intro i _
    rw [highWindow_get]
    split <;> decide
  · intro i _
    rw [binaryMask_eq hq hk,highWindow_get]
    split <;> norm_num

def jetPair (f : Family) (x k first len : ℕ) (s : Fin 3) (u : Pair) :=
  let z := memoMark (fun i => priceCorr (pairCorr x (f.raw i))) (f.channels-k)
  dualFace z first len (rawFaceWeight first len (stride u*2^194) (stride u) s u.1 u.2)

def jetPiece (f : Family) (x y first len : ℕ) (s : Fin 3) :=
  combineWeight (jetPair f x (y % 4) first len s) (pairs (y/4))

def erasedJets (f : Family) (b : Fin 6) (x : ℕ) : OnePack := fun y first len =>
  combineCases b (jetPiece f x y first len)

variable {f : Family} {x first len stop : ℕ} {W : ℕ → ℝ}

theorem jetPair_sound (hf : f.Bounded) (hx : RadialTable W x) (k : ℕ) (s : Fin 3)
    (u : Pair) (hn : first+len≤N) :
    WeightSound lanes 164 len
      (fun i => 10^10 * facePrice (first+i.val) * jetDensity f W k (first+i.val) *
        (stride u * ((prefixCoeff s (first+i.val) u.1/(trialMesh:ℝ)) *
          (prefixCoeff s (first+i.val) u.2/(trialMesh:ℝ)))))
      (jetPair f x k first len s u) := by
  have hy : ∀ i<N, get lanes (f.raw (f.channels-k)) i ≤ 2^225 :=
    (hf _ (Nat.sub_le ..)).1
  have hl : len≤2^17 := (Nat.le_add_left len first).trans (hn.trans (by decide))
  have ht := (stride_le u).trans (by decide : 2≤2^10)
  have hd := rawFaceWeight_room (cap:=stride u*2^194) s u.1 u.2 hn ht
  have hv := dualFace_sound (rawFaceWeight_sound s u.1 u.2 hn
    (le_refl (stride u*2^194)) (ht.trans (by decide))) (fun i hi => (hd i hi).1)
    (fun i hi => (hd i hi).2) (fun _ hi => priced_lt hx.cap hy hi) hn
  unfold jetPair
  rw [memoMark_eq]
  convert hv using 1
  funext i
  rw [priced_real hx hy (by have := i.isLt; omega)]
  rfl

theorem jetPiece_sound (hf : f.Bounded) (hx : RadialTable W x)
    (y : ℕ) (hn : first+len≤N) (s : Fin 3)
    (hm : massFits (jetPiece f x y first len s) lanes) :
    WeightSound lanes 164 len (fun i =>
      10^10 * price (erasedV (jetDensity f W) s) y (first+i.val)) (jetPiece f x y first len s) := by
  simp only [erase_scale]
  exact packPairs_sound (f:=jetPair f x (y % 4) first len s) (y/4)
    (fun i : Fin len => 10^10*facePrice (first+i.val)*jetDensity f W (y % 4) (first+i.val))
    (fun i u => prefixCoeff s (first+i.val) u/(trialMesh:ℝ))
    (fun u _ => jetPair_sound hf hx (y % 4) s u hn) hm

theorem erasedJets_valid (hf : f.Bounded) (hx : RadialTable W x)
    (b : Fin 6) (hn : stop≤N) {a : Block} (hs : a.fits stop=true)
    (hm : a.fitsPack lanes (group (erasedJets f b x))=true) :
    a.ValidPrice (fun y r => 10^10 * price (combined (erasedV (jetDensity f W)) b) y r)
      (group (erasedJets f b x)) 164 :=
  a.group_valid hs hm (fun y l n he _ => cases_scaled (jetPiece f x y l n)
    (erasedV (jetDensity f W)) b y l (jetPiece_sound hf hx y (he.le.trans hn)))

end
end Physical186.SourceCertificate.Symbols
end

section
/-! All six final directed factorial rows. A numerical block may be
verified in a separate file, and all signatures share the same setup. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets
noncomputable section

variable {b : Fin 6} {q : ℕ} {xs : List Piece} {limit : ℕ}

structure LowSetup (b : Fin 6) (q : ℕ) : Prop where
  hk : physicalSourceComponentKind b q=0
  he : ∀ e, Jets.check (lowEval b q e) = true
  hn : endRadial b q≤N

structure HighSetup (b : Fin 6) (q : ℕ) : Prop where
  hk : physicalSourceComponentKind b q=2
  hq : q<physicalSourceRowCount b
  he : ∀ k≤3, Jets.check (highEval b k) = true
  hn : rankMaskEnd b≤N

theorem HighSetup.nonlow (ctx : HighSetup b q) : physicalSourceComponentKind b q≠0 :=
  by rw [ctx.hk]; decide

theorem LowSetup.rad39 (ctx : LowSetup b q) (hi : 2≤b.val) : radialCheck b q 39=true := by
  simpa only [radialTest,ite_eq_right (not_lt.mpr hi)] using all_radial b q ctx.hk

theorem LowSetup.rad40 (ctx : LowSetup b q) (hi : b.val<2) : radialCheck b q 40=true := by
  simpa only [radialTest,ite_eq_left hi] using all_radial b q ctx.hk

theorem low_inner_row (ctx : LowSetup b q) (hi : 2≤b.val)
    (hs : Schedule (endRadial b q) [1] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, JetCheck (lowFamily b q) (group (lowFace b q)) x=true)
    (hc : rankInnerUnit (totalBound xs) ≤ limit) :
    innerAmount b q/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((lowFamily b q).views N) (endRadial b q)
      (price (faceV (lowW b q 39) 2)) 108 xs :=
    fun x h => jet_certified (low_bounded ctx.hk ctx.he)
      (lowFace_valid (ctx.rad39 hi) ctx.hn) (hx x h)
  refine jetInnerUnits ((low_inner_bound ctx.hk hi ctx.he).trans ?_) hc
  rw [jet_inner_eq (lowFamily b q) (by decide : 1<4) b hi ctx.hn (low_supported b q 39 (ctx.rad39 hi) le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht.bound hs) (sq_nonneg _))
    (div_nonneg (by norm_num) (mul_nonneg mesh_pos.le zLower_pos.le))

theorem low_root_row (ctx : LowSetup b q) (ho : b.val<2)
    (hs : Schedule (endRadial b q) [1] (jetTarget 40) xs)
    (hx : ∀ x ∈ xs, JetCheck (lowFamily b q) (group (lowRoot b q)) x=true)
    (hc : rankRootUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).1/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((lowFamily b q).views N) (endRadial b q)
      (price (plainPrice (lowW b q 40) outerTable)) 144 xs :=
    fun x h => jet_certified (low_bounded ctx.hk ctx.he)
      (lowRoot_valid (ctx.rad40 ho) ctx.hn) (hx x h)
  refine jetRootUnits ((low_outer_bound ctx.hk ho ctx.he).1.trans ?_) hc
  rw [jet_root_eq (lowFamily b q) (by decide : 1<4) ctx.hn (low_supported b q 40 (ctx.rad40 ho) le_rfl)]
  exact mul_le_mul_of_nonneg_left (ht.bound hs) (by norm_num)

theorem low_outer_row (ctx : LowSetup b q) (ho : b.val<2)
    (hs : Schedule (endRadial b q) [0,1] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, JetCheck (lowFamily b q)
      (group (erasedJets (lowFamily b q) b (radialInput b q 40))) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have hf := low_bounded ctx.hk ctx.he
  have ht : Receipts ((lowFamily b q).views N) (endRadial b q)
      (fun y r => 10^10*price
        (combined (erasedV (jetDensity (lowFamily b q) (lowW b q 40))) b) y r) 164 xs :=
    fun x h => jet_certified hf
      (erasedJets_valid hf (lowTable (ctx.rad40 ho)) b ctx.hn) (hx x h)
  refine jetOuterUnits ((low_outer_bound ctx.hk ho ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (lowFamily b q) (by decide : 1<4) b ctx.hn (low_supported b q 40 (ctx.rad40 ho) le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

theorem high_inner_row (ctx : HighSetup b q) (hi : 2≤b.val)
    (hl : rankMaskFirst b 39≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [3] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, JetCheck (highFamily b) (group (binaryFace b)) x=true)
    (hc : rankInnerUnit (totalBound xs) ≤ limit) :
    innerAmount b q/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (price (faceV (physicalSourceRadialMask b q 39) 2)) 108 xs :=
    fun x h => jet_certified (high_bounded b ctx.he)
      (binaryFace_valid ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine jetInnerUnits ((high_inner_bound ctx.hk ctx.he).trans ?_) hc
  rw [jet_inner_eq (highFamily b) (by decide : 3<4) b hi ctx.hn (mask_supported b q 39 le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht.bound hs) (sq_nonneg _))
    (div_nonneg (by norm_num) (mul_nonneg mesh_pos.le zLower_pos.le))

theorem high_root_row (ctx : HighSetup b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [3] (jetTarget 40) xs)
    (hx : ∀ x ∈ xs, JetCheck (highFamily b) (group (binaryRoot b)) x=true)
    (hc : rankRootUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).1/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (price (plainPrice (physicalSourceRadialMask b q 40) outerTable)) 144 xs :=
    fun x h => jet_certified (high_bounded b ctx.he)
      (binaryRoot_valid ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine jetRootUnits ((high_outer_bound ctx.hk ctx.he).1.trans ?_) hc
  rw [jet_root_eq (highFamily b) (by decide : 3<4) ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (ht.bound hs) (by norm_num)

theorem high_outer_row (ctx : HighSetup b q)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, JetCheck (highFamily b)
      (group (erasedJets (highFamily b) b (highWindow b))) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have hf := high_bounded b ctx.he
  have ht : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (highFamily b)
        (physicalSourceRadialMask b q 40))) b) y r) 164 xs :=
    fun x h => jet_certified hf
      (erasedJets_valid hf (highTable ctx.hq ctx.nonlow) b ctx.hn) (hx x h)
  refine jetOuterUnits ((high_outer_bound ctx.hk ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (highFamily b) (by decide : 3<4) b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

end
end Physical186.SourceCertificate.Symbols
end

section
/-! The three Palm source checks use the same directed atom table. Each
row is closed by one exact comparison with the published integer. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
noncomputable section

variable {p : RankData} {b : Fin 6} {q : ℕ} {xs : List Piece} {limit : ℕ}

structure PalmSetup (p : RankData) (b : Fin 6) (q : ℕ) : Prop where
  hk : physicalSourceComponentKind b q=1
  hq : q < physicalSourceRowCount b
  hr : p.Ready (rankBand hk)
  ho : 1 < p.order
  ha : p.aDown≤N+1
  hn : rankMaskEnd b≤N

theorem PalmSetup.hb (ctx : PalmSetup p b q) : p.bUp ≤ N :=
  ctx.hr.bSmall.2.trans (by decide)

theorem PalmSetup.nonlow (ctx : PalmSetup p b q) : physicalSourceComponentKind b q≠0 :=
  by rw [ctx.hk]; decide

theorem palm_inner_row (ctx : PalmSetup p b q)
    (hi : 2≤b.val) (hl : rankMaskFirst b 39≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [3] (palmTarget 39) xs)
    (hx : ∀ x ∈ xs, PalmCheck p (group (binaryFace b)) x=true)
    (hc : rankInnerUnit (totalBound xs) ≤ limit) :
    innerAmount b q/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts p.fullFeed (rankMaskEnd b)
      (price (faceV (physicalSourceRadialMask b q 39) 2)) 108 xs :=
    fun x h => palm_certified ctx.hr ctx.ho ctx.hb ctx.ha
      (binaryFace_valid ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine rankInnerUnits ctx.hk ctx.hr ctx.ho ?_ hc
  rw [palm_inner_eq p b hi ctx.hn (mask_supported b q 39 le_rfl)]
  exact mul_le_mul_of_nonneg_left (ht.bound hs) (sq_nonneg _)

theorem palm_root_row (ctx : PalmSetup p b q)
    (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [3] (palmTarget 40) xs)
    (hx : ∀ x ∈ xs, PalmCheck p (group (binaryRoot b)) x=true)
    (hc : rankRootUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).1/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts p.fullFeed (rankMaskEnd b)
      (price (plainPrice (physicalSourceRadialMask b q 40) outerTable)) 144 xs :=
    fun x h => palm_certified ctx.hr ctx.ho ctx.hb ctx.ha
      (binaryRoot_valid ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine rankRootUnits ctx.hk ctx.hr ctx.ho ?_ hc
  rw [palm_root_eq p ctx.hn (mask_supported b q 40 le_rfl)]
  exact ht.bound hs

theorem palm_outer_row (ctx : PalmSetup p b q)
    (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (palmTarget 39) xs)
    (hx : ∀ x ∈ xs, PalmCheck p (group (erasedPalm p b)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts p.fullFeed (rankMaskEnd b)
      (fun y r => 10^10*price
        (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r) 164 xs :=
    fun x h => palm_certified ctx.hr ctx.ho ctx.hb ctx.ha
      (erasedPalm_valid ctx.hr ctx.ho ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine rankOuterUnits ctx.hk ctx.hr ctx.ho ?_ hc
  rw [palm_outer_eq p b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (required_descaled (ht.bound hs)) (sq_nonneg _)

end
end Physical186.SourceCertificate.Symbols
end

section
namespace Physical186.SourceCertificate.Symbols

def sharedPair (x y : Piece) (atom : ℕ → Stored) (px py : Pack) : Bool :=
  let (good,r) := Pages.compute atom x.1.gates [] true
  let dims := Pages.dimensions x.1
  let (hx,zx) := Pages.sumCharges px dims r x.1.outs
  let (hy,zy) := Pages.sumCharges py dims r y.1.outs
  good && (hx && decide (zx ≤ x.2)) && (hy && decide (zy ≤ y.2))

def JetJoint (f : Jets.Family) (px py : Pack) (x y : Piece) : Bool :=
  f.layoutCheck x.1.atoms && f.offsets x.1.atoms &&
    sharedPair x y (f.storage x.1.atoms) px py

noncomputable def PalmJoint (p : RankData) (px py : Pack) (x y : Piece) : Bool :=
  p.atomLayoutCheck x.1.atoms && RankData.sameStarts x.1.atoms && x.1.atoms.all p.supportOK &&
    sharedPair x y (p.packedAtoms x.1.atoms) px py

variable {x y : Piece} {px py : Pack}

theorem sharedPair_spec {atom : ℕ → Stored} (ha : x.1.atoms = y.1.atoms)
    (hg : x.1.gates = y.1.gates) (h : sharedPair x y atom px py = true) :
    Pages.combinedCheck x.1 atom px x.2 = true ∧ Pages.combinedCheck y.1 atom py y.2 = true := by
  unfold sharedPair Pages.dimensions at h
  unfold Pages.combinedCheck
  simp only [Pages.readStream_eq,Pages.dimensions]
  rw [← ha,← hg]
  cases hc : Pages.compute atom x.1.gates [] true with
  | mk good regs =>
    rw [hc] at h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2⟩,⟨⟨h.1.1,h.2.1⟩,h.2.2⟩⟩

theorem JetJoint.spec {f : Jets.Family} (x y : Piece) (ha : x.1.atoms = y.1.atoms)
    (hg : x.1.gates = y.1.gates) (h : JetJoint f px py x y = true) :
    JetCheck f px x = true ∧ JetCheck f py y = true := by
  unfold JetJoint at h
  have p := Bool.and_eq_true_iff.mp h
  have u := sharedPair_spec ha hg p.2
  unfold JetCheck
  simp only [← ha]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨p.1,u.1⟩, Bool.and_eq_true_iff.mpr ⟨p.1,u.2⟩⟩

theorem PalmJoint.spec {p : RankData} (x y : Piece) (ha : x.1.atoms = y.1.atoms)
    (hg : x.1.gates = y.1.gates) (h : PalmJoint p px py x y = true) :
    PalmCheck p px x = true ∧ PalmCheck p py y = true := by
  unfold PalmJoint at h
  have a := Bool.and_eq_true_iff.mp h
  have u := sharedPair_spec ha hg a.2
  unfold PalmCheck
  simp only [← ha]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨a.1,u.1⟩, Bool.and_eq_true_iff.mpr ⟨a.1,u.2⟩⟩

end Physical186.SourceCertificate.Symbols
end

open PrimeGap186

namespace Physical186.SourceCertificate.Rows.R00
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 0

end
end Physical186.SourceCertificate.Rows.R00

namespace Physical186.SourceCertificate.Rows.R01
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 1

end
end Physical186.SourceCertificate.Rows.R01

namespace Physical186.SourceCertificate.Rows.R02
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 2

end
end Physical186.SourceCertificate.Rows.R02

namespace Physical186.SourceCertificate.Rows.R03
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 3

end
end Physical186.SourceCertificate.Rows.R03

namespace Physical186.SourceCertificate.Rows.R04
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 4

end
end Physical186.SourceCertificate.Rows.R04

namespace Physical186.SourceCertificate.Rows.R05
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 5

end
end Physical186.SourceCertificate.Rows.R05

namespace Physical186.SourceCertificate.Rows.R06
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 6

end
end Physical186.SourceCertificate.Rows.R06

namespace Physical186.SourceCertificate.Rows.R07
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 7

end
end Physical186.SourceCertificate.Rows.R07

namespace Physical186.SourceCertificate.Rows.R08
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 8

end
end Physical186.SourceCertificate.Rows.R08

namespace Physical186.SourceCertificate.Rows.R09
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 9

end
end Physical186.SourceCertificate.Rows.R09

namespace Physical186.SourceCertificate.Rows.R10
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 10

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R10

namespace Physical186.SourceCertificate.Rows.R11
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 11

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R11

namespace Physical186.SourceCertificate.Rows.R12
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 12

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R12

namespace Physical186.SourceCertificate.Rows.R13
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 13

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R13

namespace Physical186.SourceCertificate.Rows.R14
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 14

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R14

namespace Physical186.SourceCertificate.Rows.R15
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 15

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R15

namespace Physical186.SourceCertificate.Rows.R16
noncomputable section
open Jets Symbols

def b : Fin 6 := 0
def q : ℕ := 16

end
end Physical186.SourceCertificate.Rows.R16

namespace Physical186.SourceCertificate.Rows.R17
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 0

end
end Physical186.SourceCertificate.Rows.R17

namespace Physical186.SourceCertificate.Rows.R18
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 1

end
end Physical186.SourceCertificate.Rows.R18

namespace Physical186.SourceCertificate.Rows.R19
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 2

end
end Physical186.SourceCertificate.Rows.R19

namespace Physical186.SourceCertificate.Rows.R20
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 3

end
end Physical186.SourceCertificate.Rows.R20

namespace Physical186.SourceCertificate.Rows.R21
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 4

end
end Physical186.SourceCertificate.Rows.R21

namespace Physical186.SourceCertificate.Rows.R22
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 5

end
end Physical186.SourceCertificate.Rows.R22

namespace Physical186.SourceCertificate.Rows.R23
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 6

end
end Physical186.SourceCertificate.Rows.R23

namespace Physical186.SourceCertificate.Rows.R24
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 7

end
end Physical186.SourceCertificate.Rows.R24

namespace Physical186.SourceCertificate.Rows.R25
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 8

end
end Physical186.SourceCertificate.Rows.R25

namespace Physical186.SourceCertificate.Rows.R26
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 9

end
end Physical186.SourceCertificate.Rows.R26

namespace Physical186.SourceCertificate.Rows.R27
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 10

end
end Physical186.SourceCertificate.Rows.R27

namespace Physical186.SourceCertificate.Rows.R28
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 11

end
end Physical186.SourceCertificate.Rows.R28

namespace Physical186.SourceCertificate.Rows.R29
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 12

end
end Physical186.SourceCertificate.Rows.R29

namespace Physical186.SourceCertificate.Rows.R30
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 13

end
end Physical186.SourceCertificate.Rows.R30

namespace Physical186.SourceCertificate.Rows.R31
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 14

end
end Physical186.SourceCertificate.Rows.R31

namespace Physical186.SourceCertificate.Rows.R32
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 15

end
end Physical186.SourceCertificate.Rows.R32

namespace Physical186.SourceCertificate.Rows.R33
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 16

end
end Physical186.SourceCertificate.Rows.R33

namespace Physical186.SourceCertificate.Rows.R34
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 17

end
end Physical186.SourceCertificate.Rows.R34

namespace Physical186.SourceCertificate.Rows.R35
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 18

end
end Physical186.SourceCertificate.Rows.R35

namespace Physical186.SourceCertificate.Rows.R36
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 19

end
end Physical186.SourceCertificate.Rows.R36

namespace Physical186.SourceCertificate.Rows.R37
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 20

end
end Physical186.SourceCertificate.Rows.R37

namespace Physical186.SourceCertificate.Rows.R38
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 21

end
end Physical186.SourceCertificate.Rows.R38

namespace Physical186.SourceCertificate.Rows.R39
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 22

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R39

namespace Physical186.SourceCertificate.Rows.R40
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 23

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R40

namespace Physical186.SourceCertificate.Rows.R41
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 24

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R41

namespace Physical186.SourceCertificate.Rows.R42
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 25

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R42

namespace Physical186.SourceCertificate.Rows.R43
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 26

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R43

namespace Physical186.SourceCertificate.Rows.R44
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 27

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R44

namespace Physical186.SourceCertificate.Rows.R45
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 28

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R45

namespace Physical186.SourceCertificate.Rows.R46
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 29

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R46

namespace Physical186.SourceCertificate.Rows.R47
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 30

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R47

namespace Physical186.SourceCertificate.Rows.R48
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 31

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R48

namespace Physical186.SourceCertificate.Rows.R49
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 32

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R49

namespace Physical186.SourceCertificate.Rows.R50
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 33

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R50

namespace Physical186.SourceCertificate.Rows.R51
noncomputable section
open Jets Symbols

def b : Fin 6 := 1
def q : ℕ := 34

end
end Physical186.SourceCertificate.Rows.R51

namespace Physical186.SourceCertificate.Rows.R52
noncomputable section
open Jets Symbols

def b : Fin 6 := 2
def q : ℕ := 0

end
end Physical186.SourceCertificate.Rows.R52

namespace Physical186.SourceCertificate.Rows.R53
noncomputable section
open Jets Symbols

def b : Fin 6 := 2
def q : ℕ := 1

end
end Physical186.SourceCertificate.Rows.R53

namespace Physical186.SourceCertificate.Rows.R54
noncomputable section
open Jets Symbols

def b : Fin 6 := 2
def q : ℕ := 2

end
end Physical186.SourceCertificate.Rows.R54

namespace Physical186.SourceCertificate.Rows.R55
noncomputable section
open Jets Symbols

def b : Fin 6 := 2
def q : ℕ := 3

end
end Physical186.SourceCertificate.Rows.R55

namespace Physical186.SourceCertificate.Rows.R56
noncomputable section
open Jets Symbols

def b : Fin 6 := 2
def q : ℕ := 4

end
end Physical186.SourceCertificate.Rows.R56

namespace Physical186.SourceCertificate.Rows.R57
noncomputable section
open Jets Symbols

def b : Fin 6 := 2
def q : ℕ := 5

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R57

namespace Physical186.SourceCertificate.Rows.R58
noncomputable section
open Jets Symbols

def b : Fin 6 := 2
def q : ℕ := 6

end
end Physical186.SourceCertificate.Rows.R58

namespace Physical186.SourceCertificate.Rows.R59
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 0

end
end Physical186.SourceCertificate.Rows.R59

namespace Physical186.SourceCertificate.Rows.R60
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 1

end
end Physical186.SourceCertificate.Rows.R60

namespace Physical186.SourceCertificate.Rows.R61
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 2

end
end Physical186.SourceCertificate.Rows.R61

namespace Physical186.SourceCertificate.Rows.R62
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 3

end
end Physical186.SourceCertificate.Rows.R62

namespace Physical186.SourceCertificate.Rows.R63
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 4

end
end Physical186.SourceCertificate.Rows.R63

namespace Physical186.SourceCertificate.Rows.R64
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 5

end
end Physical186.SourceCertificate.Rows.R64

namespace Physical186.SourceCertificate.Rows.R65
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 6

end
end Physical186.SourceCertificate.Rows.R65

namespace Physical186.SourceCertificate.Rows.R66
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 7

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R66

namespace Physical186.SourceCertificate.Rows.R67
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 8

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R67

namespace Physical186.SourceCertificate.Rows.R68
noncomputable section
open Jets Symbols

def b : Fin 6 := 3
def q : ℕ := 9

end
end Physical186.SourceCertificate.Rows.R68

namespace Physical186.SourceCertificate.Rows.R69
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 0

end
end Physical186.SourceCertificate.Rows.R69

namespace Physical186.SourceCertificate.Rows.R70
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 1

end
end Physical186.SourceCertificate.Rows.R70

namespace Physical186.SourceCertificate.Rows.R71
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 2

end
end Physical186.SourceCertificate.Rows.R71

namespace Physical186.SourceCertificate.Rows.R72
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 3

end
end Physical186.SourceCertificate.Rows.R72

namespace Physical186.SourceCertificate.Rows.R73
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 4

end
end Physical186.SourceCertificate.Rows.R73

namespace Physical186.SourceCertificate.Rows.R74
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 5

end
end Physical186.SourceCertificate.Rows.R74

namespace Physical186.SourceCertificate.Rows.R75
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 6

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R75

namespace Physical186.SourceCertificate.Rows.R76
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 7

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R76

namespace Physical186.SourceCertificate.Rows.R77
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 8

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R77

namespace Physical186.SourceCertificate.Rows.R78
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 9

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R78

namespace Physical186.SourceCertificate.Rows.R79
noncomputable section
open Jets Symbols

def b : Fin 6 := 4
def q : ℕ := 10

end
end Physical186.SourceCertificate.Rows.R79

namespace Physical186.SourceCertificate.Rows.R80
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 0

end
end Physical186.SourceCertificate.Rows.R80

namespace Physical186.SourceCertificate.Rows.R81
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 1

end
end Physical186.SourceCertificate.Rows.R81

namespace Physical186.SourceCertificate.Rows.R82
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 2

end
end Physical186.SourceCertificate.Rows.R82

namespace Physical186.SourceCertificate.Rows.R83
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 3

end
end Physical186.SourceCertificate.Rows.R83

namespace Physical186.SourceCertificate.Rows.R84
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 4

end
end Physical186.SourceCertificate.Rows.R84

namespace Physical186.SourceCertificate.Rows.R85
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 5

end
end Physical186.SourceCertificate.Rows.R85

namespace Physical186.SourceCertificate.Rows.R86
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 6

end
end Physical186.SourceCertificate.Rows.R86

namespace Physical186.SourceCertificate.Rows.R87
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 7

end
end Physical186.SourceCertificate.Rows.R87

namespace Physical186.SourceCertificate.Rows.R88
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 8

end
end Physical186.SourceCertificate.Rows.R88

namespace Physical186.SourceCertificate.Rows.R89
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 9

end
end Physical186.SourceCertificate.Rows.R89

namespace Physical186.SourceCertificate.Rows.R90
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 10

end
end Physical186.SourceCertificate.Rows.R90

namespace Physical186.SourceCertificate.Rows.R91
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 11

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R91

namespace Physical186.SourceCertificate.Rows.R92
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 12

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R92

namespace Physical186.SourceCertificate.Rows.R93
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 13

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R93

namespace Physical186.SourceCertificate.Rows.R94
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 14

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R94

namespace Physical186.SourceCertificate.Rows.R95
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 15

def p := RankData.ofRow b q

end
end Physical186.SourceCertificate.Rows.R95

namespace Physical186.SourceCertificate.Rows.R96
noncomputable section
open Jets Symbols

def b : Fin 6 := 5
def q : ℕ := 16

end
end Physical186.SourceCertificate.Rows.R96
