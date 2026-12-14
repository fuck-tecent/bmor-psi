import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part051

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open Erdos287.KuznetsovRadial Erdos287.MaassPoincare
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 650000 in
theorem signedKl_neg_pair (q : ℕ) [NeZero q] (p n : ℤ) : signedKl q (-p) (-n) = signedKl q p n := by
  unfold signedKl
  apply Fintype.sum_equiv (Equiv.neg ((ZMod q)ˣ))
  intro a
  apply DISoft.klPsi_congr_zmod
  simp [Equiv.neg_apply,Units.inv_neg]

set_option maxHeartbeats 650000 in
theorem modeAt_beyond_modulus {M x : ℝ} (hm : 0 < M) (hx : x ∈ Icc (M/2) (4*M))
    (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g a : ℕ) (hg : 0 < g) (ha : weilDivisorLimit M h g < a)
    (k l : ℤ) (R : ℝ) : modeAt W h g a k l R x = 0 := by
  obtain ⟨hn,hd⟩ := longitudinal_beyond_modulus hm hx W hW h g a hg ha
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha
  simp [modeAt,ha0.ne',dualMode,radialBoundary,hd,hn]

set_option maxHeartbeats 650000 in
/-- Replace the exact original finite natural-modulus sum by the spectral
modulus sum when both differ only at zero terms. -/
theorem modulus_sum_transfer {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (L : ℕ) (F : ℕ → ℂ) (G : Modulus 1 → ℂ) (eq : ∀ q : Modulus 1, F q.val = G q)
    (tail : ∀ a, L < a → F a=0)
    (low : ∀ q : Modulus 1, ordinaryPhysicalArgument n m q < τ → G q=0) :
    ∑ a ∈ Finset.Icc 1 L,F a = ∑ q ∈ ordinaryPhysicalModuli 1 hn hm hτ,G q := by
  classical
  let X := Finset.Icc 1 L
  let S := ordinaryPhysicalModuli 1 hn hm hτ
  let Y := S.image (fun q : Modulus 1 => q.val)
  have left : ∑ a ∈ X,F a = ∑ a ∈ X ∪ Y,F a := by
    apply Finset.sum_subset (Finset.subset_union_left ..)
    intro a ha hx
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp ((Finset.mem_union.mp ha).resolve_left hx)
    have hpos : 1 ≤ a := hq ▸ q.property.1
    exact tail a (lt_of_not_ge (fun h => hx (Finset.mem_Icc.mpr ⟨hpos,h⟩)))
  have right : ∑ a ∈ Y,F a = ∑ a ∈ X ∪ Y,F a := by
    apply Finset.sum_subset (Finset.subset_union_right ..)
    intro a ha hy
    have hpos := (Finset.mem_Icc.mp ((Finset.mem_union.mp ha).resolve_right hy)).1
    let q : Modulus 1 := ⟨a,hpos,one_dvd _⟩
    have ho : q ∉ S := fun hq => hy (Finset.mem_image_of_mem _ hq)
    exact (eq q).trans (low q (lt_of_not_ge (fun hz => ho ((mem_ordinaryPhysicalModuli_iff hn hm hτ q).mpr hz))))
  change ∑ a ∈ X,F a = ∑ q ∈ S,G q
  rw [left,←right]
  dsimp only [Y]
  have inj (a : Modulus 1) (_ : a ∈ S) (b : Modulus 1) (_ : b ∈ S) (e : a.val=b.val) : a=b := Subtype.ext e
  calc _ = ∑ q ∈ S,F q.val := Finset.sum_image (f:=F) inj
       _ = _ := Finset.sum_congr rfl (fun q _ => eq q)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open Erdos287.KuznetsovRadial Erdos287.MaassPoincare
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 650000 in
/-- At either orientation, the original finite modulus sum at x is precisely
the physical spectral sum, with its normalized smooth amplitude and its true cutoff. -/
theorem actual_modulus_raw_sum (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W)
    (h g i u b : ℕ) {M R x σ H K : ℝ} (hm : 0 < M) (hx : x ∈ Icc (M/2) (4*M)) (hR : 0 < R)
    (hH : 0 < H) (hK : 0 < K) (hg : 0 < g) (hd : 0 < h/g) (hu : 0 < u) (hb : 0 < b)
    (hU : (u:ℝ)/H ∈ Icc (1:ℝ) 2) (hB : (b:ℝ)/K ∈ Icc (1:ℝ) 2)
    (k l : ℤ) (sgn : (k= -(u:ℤ) ∧ l=(b:ℤ) ∧ σ=1) ∨ (k=(u:ℤ) ∧ l= -(b:ℤ) ∧ σ= -1)) :
    let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
    let v := σ*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
    let r₀ := Real.sqrt ((u:ℝ)*x/((g:ℝ)*b))/R
    let n := (b:ℤ)
    let m := -(u:ℤ)*((h/g:ℕ):ℤ)
    let hn : n ≠ 0 := by dsimp [n];exact_mod_cast hb.ne'
    let hn' : m ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hu.ne')) (by exact_mod_cast hd.ne')
    (∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g), (radialWeight i a:ℂ)*modeAt W h g a k l R x) =
      rawPhysicalSum (a:=τ) (by dsimp [τ];positivity) v n m hn hn'
        (fun t => divisorSpectralWindow W h g i R x r₀ (v*τ/2) ((b:ℝ)/K) ((u:ℝ)/H) (t/τ)) := by
  let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
  let v := σ*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
  let r₀ := Real.sqrt ((u:ℝ)*x/((g:ℝ)*b))/R
  have hτ : 0 < τ := by dsimp only [τ];positivity
  have hx0 : 0 < x := by linarith [hx.1]
  have Hσ : σ ≠ 0 ∧ -(k:ℝ) = σ*u ∧ (l:ℝ)=σ*b := by
    rcases sgn with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp
  have sKl (q : Modulus 1) : signedKl q.val (k*((h/g:ℕ):ℤ)) l = signedKl q.val (-(u:ℤ)*((h/g:ℕ):ℤ)) b := by
    rcases sgn with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · rfl
    · simpa only [neg_mul,neg_neg] using signedKl_neg_pair q.val (-(u:ℤ)*((h/g:ℕ):ℤ)) (b:ℤ)
  dsimp only [rawPhysicalSum]
  apply modulus_sum_transfer
  · intro q;rw [actual_weight_at_argument W hW h g i u b q hR hx0 Hσ.1 hH hK hg hd hu hb k l Hσ.2.1 Hσ.2.2,sKl]
  · intro a ha;rw [modeAt_beyond_modulus hm hx W hW h g a hg ha k l R,mul_zero]
  · intro q hbad
    have off : ordinaryPhysicalArgument (b:ℤ) (-(u:ℤ)*((h/g:ℕ):ℤ)) q/τ ∉ Icc (1:ℝ) 8 := by
      intro inc;exact hbad.not_ge (by simpa using (le_div_iff₀ hτ).mp inc.1)
    rw [divisorSpectralWindow_support W h g i R x r₀ (v*τ/2) hB hU off]
    simp
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open Erdos287.KuznetsovRadial Erdos287.MaassPoincare
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 750000 in
def rawAt {τ : ℝ} (hτ : 0 < τ) (v : ℝ) (n m : ℤ) (f : ℝ → ℂ) : ℂ :=
  if hn : n=0 then 0 else if hm : m=0 then 0 else rawPhysicalSum hτ v n m hn hm f

set_option maxHeartbeats 750000 in
theorem joint_as_rectangle {τ : ℝ} (hτ : 0 < τ) (v : ℝ) (J M : Finset ℤ) (c d : ℤ → ℂ)
    (hn : ∀ n ∈ J,0 < n) (hm : ∀ m ∈ M,m < 0) (F : ℕ → ℕ → ℝ → ℂ) :
    jointModulatedSum hτ v J M c d hn hm F =
      ∑ m ∈ M,conj (d m)*∑ n ∈ J,c n*rawAt hτ v n m (F n.natAbs m.natAbs) := by
  unfold jointModulatedSum
  rw [← Finset.sum_attach M]
  apply Finset.sum_congr rfl;intro m _
  apply congrArg (fun z : ℂ => conj (d m)*z)
  rw [← Finset.sum_attach J]
  apply Finset.sum_congr rfl;intro n _
  simp only [rawAt,dif_neg (hn n n.2).ne',dif_neg (hm m m.2).ne]

set_option maxHeartbeats 750000 in
def spectralIndices (d : ℕ) (U : Finset ℕ) := U.image (fun u : ℕ => -(u:ℤ)*(d:ℤ))
set_option maxHeartbeats 750000 in
def transverseIndices (B : Finset ℕ) := B.image (fun b : ℕ => (b:ℤ))

set_option maxHeartbeats 750000 in
theorem spectralIndices_neg {d : ℕ} (hd : 0 < d) {U : Finset ℕ} (hu : ∀ u ∈ U,0 < u) :
    ∀ m ∈ spectralIndices d U,m < 0 := by
  intro m hm;obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hm
  have hp : (0:ℤ)<u := by exact_mod_cast hu u hu'
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (by exact_mod_cast hd)

set_option maxHeartbeats 750000 in
theorem transverseIndices_pos {B : Finset ℕ} (hb : ∀ b ∈ B,0 < b) : ∀ n ∈ transverseIndices B,0 < n := by
  intro n hn;obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hn;exact_mod_cast hb b hb'

set_option maxHeartbeats 750000 in
def orientedK (flip : Bool) (u : ℕ) : ℤ := if flip then (u:ℤ) else -(u:ℤ)
set_option maxHeartbeats 750000 in
def orientedL (flip : Bool) (b : ℕ) : ℤ := if flip then -(b:ℤ) else (b:ℤ)
set_option maxHeartbeats 750000 in
def orientation (flip : Bool) : ℝ := if flip then -1 else 1

set_option maxHeartbeats 750000 in
def frequencyCoeff (flip : Bool) (u : ℕ) := (2*(Real.pi:ℂ)*I*(orientedK flip u:ℤ))⁻¹

set_option maxHeartbeats 750000 in
/-- Exact two-frequency rectangular identity with the image m=-du. The
longitudinal 1/k belongs to the coefficient and the transverse one is constant. -/
theorem original_frequency_rectangle (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g i : ℕ)
    {M R x H K : ℝ} (hM : 0 < M) (hx : x ∈ Icc (M/2) (4*M)) (hR : 0 < R)
    (hH : 0 < H) (hK : 0 < K) (hg : 0 < g) (hd : 0 < h/g) (U B : Finset ℕ)
    (hu : ∀ u ∈ U,0 < u) (hb : ∀ b ∈ B,0 < b) (flip : Bool)
    (hU : ∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) 2) (hB : ∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) 2) :
    let d := h/g
    let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/(2:ℝ)^i
    let v := orientation flip *Real.sqrt (x/((g:ℝ)*d))
    let weight (n m : ℕ) (t : ℝ) :=
      let u := m/d
      let r₀ := Real.sqrt ((u:ℝ)*x/((g:ℝ)*n))/R
      divisorSpectralWindow W h g i R x r₀ (v*τ/2) ((n:ℝ)/K) ((u:ℝ)/H) (t/τ)
    (∑ u ∈ U,frequencyCoeff flip u* ∑ b ∈ B, ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      (radialWeight i a:ℂ)*modeAt W h g a (orientedK flip u) (orientedL flip b) R x) =
      jointModulatedSum (τ:=τ) (by dsimp [τ,d];positivity) v (transverseIndices B) (spectralIndices d U)
        (fun _ => 1) (fun m => conj (frequencyCoeff flip (m.natAbs/d))) (transverseIndices_pos hb) (spectralIndices_neg hd hu) weight := by
  dsimp only
  rw [joint_as_rectangle]
  have inj {u v : ℕ} (he : -(u:ℤ)*(h/g:ℕ)= -(v:ℤ)*(h/g:ℕ)) : u=v := by
    have hd' : ((h/g:ℕ):ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact_mod_cast neg_injective ((mul_left_inj' hd').mp he)
  unfold spectralIndices transverseIndices
  rw [Finset.sum_image (fun _ _ _ _ eq => inj eq)]
  apply Finset.sum_congr rfl;intro u hu'
  simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,Nat.mul_div_cancel _ hd,starRingEnd_apply,star_star]
  rw [Finset.sum_image (fun a _ b _ e => (Int.natCast_inj.mp e))]
  congr 1
  apply Finset.sum_congr rfl;intro b hb'
  have hn : (b:ℤ) ≠ 0 := by exact_mod_cast (hb b hb').ne'
  have hm : -(u:ℤ)*((h/g:ℕ):ℤ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast (hu u hu').ne')) (by exact_mod_cast hd.ne')
  simp only [one_mul,Int.natAbs_natCast,rawAt,dif_neg hn,dif_neg hm]
  apply actual_modulus_raw_sum W hW h g i u b hM hx hR hH hK hg hd (hu u hu') (hb b hb') (hU u hu') (hB b hb')
  cases flip <;> simp [orientedK,orientedL,orientation]
end
end DiAdditiveResearch.Arithmetic
end
