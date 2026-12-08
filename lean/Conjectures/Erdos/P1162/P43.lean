import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M1042
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem additive_short_orbit_comparison_forward_row {w v : ℕ}
    (hv : v+2 ≤ w) (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v)))
    (D a : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/4 ≤ ((w/2:ℕ):ℝ)/4-a)
    (hcomp : ∀ b (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      D*(2:ℝ)^(a*b) + Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨A,hA,hleft⟩ := shifted_short_orbit_pointing_budget (v := 0) (Nat.zero_le w)
    D a (1/8) hD ha (by norm_num) (by simpa only [Nat.sub_zero, show (2:ℝ)*(1/8)=1/4 by norm_num] using hmargin)
  have hgap : 1 ≤ (w-v)/2 := by omega
  have hgapR : (1:ℝ) ≤ ((w-v)/2:ℕ) := by exact_mod_cast hgap
  obtain ⟨B,hB,hright⟩ := shifted_short_orbit_pointing_budget (show v ≤ w by omega)
    1 0 (1/8) (by norm_num) le_rfl (by norm_num) (by linarith)
  simp only [show (1/8:ℝ)/2=1/16 by norm_num] at hleft hright
  have hrow : ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        (A+B)*(2:ℝ)^(-(1/16:ℝ)*b)*((fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v)) := by
    classical
    filter_upwards [hleft,hright] with b hb hc
    simp only [zero_mul,Real.rpow_zero,mul_one] at hc
    have hs := Finset.sum_le_sum (fun J (_ : J ∈ (Finset.univ : Finset (Subgroup (Perm (Fin b))))) => hcomp b J)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at hs
    have htail : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤ (fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v) := by
      have h := orbitQuotientMap_tail_le b v 0 0 V
      rw [show b+(0+1)*v=b+v by norm_num] at h
      simp only [pow_zero,one_mul,zero_le,ite_true] at h
      exact_mod_cast h
    have hpre : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b+(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v)) := by
      apply (show _ ≤ ((b+w).descFactorial w:ℝ)*
        ∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U):ℝ) by
        exact_mod_cast card_subgroups_with_local_action_le_sum b w U).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_comm (D*(2:ℝ)^(a*b))]
      exact hs.trans (add_le_add le_rfl htail)
    rw [subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hpre (subgroupCountBenchmark_pos _).le).trans
    rw [mul_add,add_div]
    have hb' : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) /
        subgroupCountBenchmark (b+w) ≤ A*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
      simpa only [Nat.add_zero,mul_assoc] using hb
    apply (add_le_add hb' hc).trans
    rw [mul_add,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))
  refine ⟨2*(A+B),by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hrow, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)] with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  have hnb : b+w=n := by dsimp [b]; omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sum_le (m : ℕ) (hm : m < n) : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m ≤ ∑ j ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) j :=
    Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun j _ => familyRatio_nonneg j _) (Finset.mem_range.mpr hm)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) ≤ 2*(∑ j ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) j) := by
    rw [two_mul]
    exact add_le_add (sum_le b (by omega)) (sum_le (b+v) (by omega))
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hnpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) (add_nonneg hA hB)) hsum
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)).trans_eq
  ring

end Erdos1162
end M1042

section M127
namespace Erdos1162

open Equiv WreathProduct
open scoped IsMulCommutative

private theorem elementary_compression_count_le_character_product
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D]
    [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (N : Subgroup D) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ L : Subgroup D, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (g : A) {r : ℕ} (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ → ℕ),
      (∀ p (F : Subgroup (Perm (Fin b))), p.Prime → F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) →
      Nat.card (OrbitQuotientMap J A) ≤ C*((Nat.card N).primeFactorsList.map (fun p => M p ^ r)).prod*
        Nat.card (OrbitQuotientMap J ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range) := by
  obtain ⟨p,hp,_,hpN⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  let : Fact p.Prime := ⟨hp⟩
  let φ := QuotientGroup.mk' N
  have hφ : φ.ker = N := QuotientGroup.ker_mk' N
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hLocal : ∀ x : φ.ker, x^p = 1 := by
    rw [hφ]
    exact fun a => Subtype.ext (by simpa using hpN a a.2)
  let := zmodModule hLocal
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod p) (Additive φ.ker) := Module.Finite.of_finite
  let d := Module.finrank (ZMod p) (Additive φ.ker)
  have hN : Nat.card N = p^d := by
    rw [← hφ,← Nat.card_congr (α := Additive φ.ker) Additive.toMul,
      Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  let K := ((WreathProduct.map φ).comp ρ).ker
  let R := A ⧸ K
  let π := QuotientGroup.mk' K
  obtain ⟨hComm,hPower⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let : IsMulCommutative K := hComm
  let : IsMulCommutative π.ker := by rw [QuotientGroup.ker_mk']; exact hComm
  let := zmodModule hPower
  let e : π.ker ≃* Multiplicative (Additive K) := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  have hgen := elementary_compression_dual_uniform_of_cycle_cover ρ hρ φ hLocal hPower g seeds hcover
  have hsep := separates_of_dual_generators p π e (conjRepresentation K p) id
    (fun g x => by rw [conjRepresentation_apply_eq_ofMul]; rfl) hgen
  let f := (WreathProduct.map φ).comp ρ
  let C := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  refine ⟨C,fun b J M hM => ?_⟩
  have hchar (T : OrbitFibre J R) : Nat.card (T.exteriorKernel →* Multiplicative (ZMod p)) ≤ M p := by
    obtain ⟨hF,hi⟩ := exteriorKernel_index_le T
    exact hM p _ hp hF (hi.trans (Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)))
  have h := quotient_maps_le_of_exterior_character_bound π (QuotientGroup.mk'_surjective K) J hsep hchar
  have ef : R ≃* f.range := QuotientGroup.quotientKerEquivRange f
  rw [orbit_quotient_maps_congr J ef] at h
  rw [hN,hp.primeFactorsList_pow,List.map_replicate,List.prod_replicate,← pow_mul]
  exact h

private theorem semisimple_compression_count_le_polynomial
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D]
    [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (N : Subgroup D) [N.Normal]
    (hmin : ∀ L : Subgroup D, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (hnc : ¬ IsMulCommutative N) :
    ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J A) ≤
        C*(b+1)^k*Nat.card (OrbitQuotientMap J ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range) := by
  let φ := QuotientGroup.mk' N
  let B := Nat.card D
  let m := B*Nat.card I
  obtain ⟨C⟩ := nonempty_directPowerDecomposition_of_minimal N hnc hmin
  let C' : DirectPowerDecomposition φ.ker :=
    { n := C.n
      n_pos := C.n_pos
      T := C.T
      equiv := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).trans C.equiv }
  refine ⟨2^m*(1+B^B)^m,2*m,fun b J => ?_⟩
  have h := bounded_wreath_semisimple_compression_maps_le ρ φ hρ hfull C'
    (show Nat.card φ.ker ≤ B from φ.ker.card_le_card_group) J
  apply h.trans
  apply Nat.mul_le_mul_right
  have hb : b*(b+1) ≤ (b+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right (b+1) (Nat.le_succ b)
  have hpos : 1 ≤ (b+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos b))
  have hh : 1+b*(b+1)*B^B ≤ (1+B^B)*(b+1)^2 := by
    calc
      _ ≤ (b+1)^2+(b+1)^2*B^B := Nat.add_le_add hpos (Nat.mul_le_mul_right _ hb)
      _ = _ := by ring
  calc
    _ ≤ 2^m*((1+B^B)*(b+1)^2)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh m)
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]

set_option maxHeartbeats 700000 in

theorem symbolic_wreath_top_comparison_of_cycle_cover
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D]
    [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (htop : Function.Surjective (rightHom.comp ρ)) (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ)
    (g : A) {r : ℕ} (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ → ℕ),
      (∀ p, 1 ≤ M p) →
      (∀ p (F : Subgroup (Perm (Fin b))), p.Prime → F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) →
      Nat.card (OrbitQuotientMap J A) ≤ C*(b+1)^k*((Nat.card D).primeFactorsList.map (fun p => M p ^ r)).prod*
        Nat.card (OrbitQuotientMap J Q) := by
  classical
  let P := fun n : ℕ => ∀ (A D : Type) [Group A] [Finite A] [Group D] [Finite D],
    Nat.card D = n → ∀ (ρ : A →* WreathProduct D Q I), Function.Injective ρ →
    Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
    ∀ (g : A), (∀ i, ∃ j : Fin r, ∃ m : ℕ, (ρ g).right^m • seeds j = i) →
    ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ → ℕ),
      (∀ p, 1 ≤ M p) →
      (∀ p (F : Subgroup (Perm (Fin b))), p.Prime → F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) →
      Nat.card (OrbitQuotientMap J A) ≤ C*(b+1)^k*((Nat.card D).primeFactorsList.map (fun p => M p ^ r)).prod*
        Nat.card (OrbitQuotientMap J Q)
  have main (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A D _ _ _ _ hD ρ hρ htop hfull g hcover
      rcases subsingleton_or_nontrivial D with hsub | hnon
      · let := hsub
        let f := rightHom.comp ρ
        have hf : Function.Injective f := fun _ _ h =>
          hρ (SemidirectProduct.ext (Subsingleton.elim _ _) h)
        refine ⟨1,0,fun b J M _ _ => ?_⟩
        rw [orbit_quotient_maps_congr J (MulEquiv.ofBijective f ⟨hf,htop⟩),
          Nat.card_unique (α := D),Nat.primeFactorsList_one]
        simp
      · let := hnon
        obtain ⟨N,hN,hne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup D
        let := hN
        let φ := QuotientGroup.mk' N
        let f := (WreathProduct.map φ).comp ρ
        let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
        have hsize : Nat.card (D ⧸ N)*Nat.card N = Nat.card D := by
          rw [← N.index_eq_card,N.index_mul_card]
        have hlt : Nat.card (D ⧸ N) < n := by
          rw [← hD,← hsize]
          exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hne)
        have hNextTop : Function.Surjective (rightHom.comp f.range.subtype) := by
          intro q
          obtain ⟨a,ha⟩ := htop q
          exact ⟨f.rangeRestrict a,ha⟩
        have hNextFull : WreathProduct.SurjectiveOnBlockStabilizers f.range.subtype :=
          (hfull.map_comp (QuotientGroup.mk'_surjective N)).range_subtype
        obtain ⟨C₁,k₁,hnext⟩ := ih (Nat.card (D ⧸ N)) hlt f.range (D ⧸ N) rfl
          f.range.subtype Subtype.val_injective hNextTop hNextFull (f.rangeRestrict g) hcover
        have hs : ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ → ℕ),
            (∀ p, 1 ≤ M p) →
            (∀ p (F : Subgroup (Perm (Fin b))), p.Prime → F ≤ J → F.relIndex J ≤ Nat.card A →
              Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) →
            Nat.card (OrbitQuotientMap J A) ≤ C*(b+1)^k*((Nat.card N).primeFactorsList.map (fun p => M p ^ r)).prod*
              Nat.card (OrbitQuotientMap J f.range) := by
          by_cases hab : IsMulCommutative N
          · let := hab
            obtain ⟨C,hcount⟩ := elementary_compression_count_le_character_product ρ hρ N hne hmin g seeds hcover
            exact ⟨C,0,fun b J M _ hM => by simpa only [pow_zero,mul_one] using hcount b J M hM⟩
          · obtain ⟨C,k,hcount⟩ := semisimple_compression_count_le_polynomial ρ hρ hfull N hmin hab
            refine ⟨C,k,fun b J M hM _ => (hcount b J).trans ?_⟩
            apply Nat.mul_le_mul_right
            apply le_mul_of_one_le_right'
            apply List.one_le_prod_of_one_le
            intro t ht
            obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
            exact Nat.one_le_pow r _ (hM p)
        obtain ⟨C₂,k₂,hstep⟩ := hs
        refine ⟨C₂*C₁,k₂+k₁,fun b J M hM hchar => ?_⟩
        have hcard : Nat.card f.range ≤ Nat.card A :=
          Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
        have hnext' := hnext b J M hM (fun p F hp hF hidx => hchar p F hp hF (hidx.trans hcard))
        apply (hstep b J M hM hchar).trans
        apply (Nat.mul_le_mul_left _ hnext').trans_eq
        have hp := Nat.perm_primeFactorsList_mul
          (show Nat.card (D ⧸ N) ≠ 0 from Nat.card_pos.ne') (show Nat.card N ≠ 0 from Nat.card_pos.ne')
        rw [← hsize, (hp.map (fun p => M p ^ r)).prod_eq,List.map_append,List.prod_append,pow_add]
        ac_rfl
  exact main (Nat.card D) A D rfl ρ hρ htop hfull g hcover

end Erdos1162
end M127

section M199
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock TreeSylowEight

def carryFixedCodes (k a : Fin 15) : List (BitVec 8) :=
  List.filter
    (fun c => List.all (List.finRange 4) fun i =>
      inMask (moduleMask a) (actWord (carryGenerator i) c ^^^ c))
    (codedSpan (moduleBasis k))

def wordFixesAxisMod (k a : Fin 15) (w : Fin 128) : Bool :=
  List.all (moduleBasis k) fun c => inMask (moduleMask a) (actWord w c ^^^ c)

def axisTrivialWords (k a : Fin 15) : List (Fin 128) :=
  List.filter (wordFixesAxisMod k a) actionWords

def axisTrivialCentralWords (k a : Fin 15) : List (Fin 128) :=
  List.filter (fun x => x == 0 || x == 120) (axisTrivialWords k a)

def axisAugmentationCodes (k a : Fin 15) : List (BitVec 8) :=
  List.filter (fun c => inMask (augmentationMask k) c) (codedSpan (moduleBasis a))

def axisCodeCount (k : Fin 15) : ℕ := List.length (codedSpan (moduleBasis k))

def axisAugmentationCount (k : Fin 15) : ℕ := List.length (codedSpan (augmentationBasis k))

theorem exists_axis_exponents (k a : Fin 15) : axisCodeCount k = 4 * axisAugmentationCount k →
    moduleMask a ||| moduleMask k = moduleMask k →
    ∃ d z : Fin 7,
      2 * axisAugmentationCount k ≤ (axisAugmentationCodes k a).length * 2 ^ d.val ∧
      (carryFixedCodes k a).length * (axisTrivialCentralWords k a).length ≤
        axisCodeCount a * 2 ^ z.val ∧
      4 * d.val + 5 * z.val ≤ 32 ∧ z.val ≤ 4 ∧
      (augmentationMask k ||| moduleMask a = moduleMask a ∨
        ∃ zn : Fin 5,
          (carryFixedCodes k a).length * (axisTrivialWords k a).length ≤
            2 * axisCodeCount a * 2 ^ zn.val ∧
          4 * d.val + 5 * zn.val ≤ 32) := by
  revert k a
  decide +kernel

theorem axis_codedSpan_nodup (k : Fin 15) :
    (codedSpan (moduleBasis k)).Nodup ∧ (codedSpan (augmentationBasis k)).Nodup := by
  revert k
  decide +kernel

private theorem eq_zero_or_eq_120_of_commute_carry (w : Fin 128) :
    blockWordMask.testBit w.val = true →
      ((List.finRange 4).all fun i =>
        product w (carryGenerator i) == product (carryGenerator i) w) = true →
      w = 0 ∨ w = 120 := by
  revert w
  decide +kernel

private theorem carryGenerator_action_mem (i : Fin 4) :
    action (word (carryGenerator i)) ∈ finBlock :=
  mem_finBlock_iff_exists_masked_word.mpr
    ⟨carryGenerator i, (by decide +kernel : ∀ j : Fin 4,
      blockWordMask.testBit (carryGenerator j).val = true) i, rfl⟩

theorem eq_zero_or_eq_120_of_mem_center {w : Fin 128} (hw : w ∈ actionWords)
    (hcen : (⟨action (word w), (mem_actionWords _).mp hw⟩ : finBlock) ∈
      Subgroup.center finBlock) :
    w = 0 ∨ w = 120 := by
  have hbit : blockWordMask.testBit w.val = true := by
    simpa [actionWords] using hw
  refine eq_zero_or_eq_120_of_commute_carry w hbit (List.all_eq_true.mpr fun i _ => ?_)
  have hcomm := Subgroup.mem_center_iff.mp hcen ⟨_, carryGenerator_action_mem i⟩
  have hperm : action (word (carryGenerator i)) * action (word w) =
      action (word w) * action (word (carryGenerator i)) := congrArg Subtype.val hcomm
  rw [← map_mul, ← map_mul, ← word_product, ← word_product] at hperm
  have hprod := congrArg (fun π : Equiv.Perm (Fin 8) => decode ⇑π) hperm
  simp only [decode_word] at hprod
  exact beq_iff_eq.mpr hprod.symm

end Erdos1162.ExtraspecialBinaryModule
end M199

section M230
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

theorem normalGen_le_one_of_full_eight_kernel
    (hfull : F.normalSpace F.blockKernel le_rfl = ⊤) :
    normalGenerationNumber F.blockKernel ≤ 1 := by
  apply F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
  let seed : Fin 1 → F.normalSpace F.blockKernel le_rfl :=
    fun _ => ⟨Pi.single (0 : Fin 8) 1,by rw [hfull]; exact Submodule.mem_top⟩
  let S := Submodule.span (ZMod 2)
    (Set.range fun p : F.blockPerm.range × Fin 1 => shift p.1 (seed p.2).val)
  refine ⟨seed,?_⟩
  change S = F.normalSpace F.blockKernel le_rfl
  rw [hfull]
  apply top_unique
  have hb (i : Fin 8) : (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) ∈ S := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq F.blockPerm.range (0 : Fin 8) i
    apply Submodule.subset_span
    refine ⟨⟨g,0⟩,?_⟩
    funext j
    simp only [seed,shift_apply,Pi.single_apply,inv_smul_eq_iff,hg]
  intro v _
  rw [← LinearMap.sum_single_apply (φ := fun _ : Fin 8 => ZMod 2) v]
  apply Submodule.sum_mem
  intro i _
  simpa only [← Pi.single_smul',smul_eq_mul,mul_one] using S.smul_mem (v i) (hb i)

theorem rank_le_four_of_full_regular_eight_kernel [Finite X]
    (e : Fin 8 ≃ BitVec 3) (hU : IsPGroup 2 U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (hfull : (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap = ⊤) :
    Group.rank U ≤ 4 := by
  let E := elementaryEightLabelMap e
  have hfull' : F.normalSpace F.blockKernel le_rfl = ⊤ := by
    apply Submodule.map_injective_of_injective (f := E.toLinearMap) E.injective
    rw [hfull,Submodule.map_top,LinearMap.range_eq_top_of_surjective _ E.surjective]
  let : Group.IsNilpotent U := hU.isNilpotent
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hk : normalGenerationNumber f.ker ≤ 1 := by
    change normalGenerationNumber F.blockPerm.rangeRestrict.ker ≤ 1
    rw [F.blockPerm.ker_rangeRestrict]
    exact F.normalGen_le_one_of_full_eight_kernel hfull'
  have ht : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ 3 := by
    apply normalGen_le_of_binary_card_le_pow (hU.of_surjective f hf)
    rw [Subgroup.card_top,F.card_top_eq_eight_of_elementary hsq]
    decide
  have h := normalGenerationNumber_le_add_of_le f hf (⊤ : Subgroup U) (a := 1) (b := 3)
    (by rwa [top_inf_eq])
    (by rwa [Subgroup.map_top_of_surjective f hf])
  rwa [normalGenerationNumber_top_eq_rank] at h

end Erdos1162.CyclicBlockCoordinates
end M230

section M231
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem elementaryEight_quotient_center_card_mul_le
    (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (L : Subgroup U) [L.Normal] (hL : L ≤ F.blockKernel) :
    let E := elementaryEightLabelMap e
    let KSpace := (F.normalSpace F.blockKernel le_rfl).map E.toLinearMap
    let LSpace := (F.normalSpace L hL).map E.toLinearMap
    Nat.card (Subgroup.center (U ⧸ L)) * Nat.card LSpace ≤
      Nat.card {a : BitVec 3 // ∀ v ∈ KSpace, (fun x => v (a ^^^ x) + v x) ∈ LSpace} *
      Nat.card {v : BitVec 3 → ZMod 2 // v ∈ KSpace ∧
        ∀ a : BitVec 3, (fun x => v (a ^^^ x) + v x) ∈ LSpace} := by
  let E := elementaryEightLabelMap e
  let KSpace := (F.normalSpace F.blockKernel le_rfl).map E.toLinearMap
  let LSpace := (F.normalSpace L hL).map E.toLinearMap
  let A := {a : BitVec 3 // ∀ v ∈ KSpace, (fun x => v (a ^^^ x) + v x) ∈ LSpace}
  let V := {v : BitVec 3 → ZMod 2 // v ∈ KSpace ∧
    ∀ a : BitVec 3, (fun x => v (a ^^^ x) + v x) ∈ LSpace}
  change Nat.card (Subgroup.center (U ⧸ L)) * Nat.card LSpace ≤ Nat.card A * Nat.card V
  let q := QuotientGroup.mk' L
  let P := (Subgroup.center (U ⧸ L)).comap q
  let p : P →* Subgroup.center (U ⧸ L) := (q.comp P.subtype).codRestrict _ (fun u => u.property)
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective L z.val
    refine ⟨⟨u,?_⟩,Subtype.ext hu⟩
    change q u ∈ Subgroup.center (U ⧸ L)
    rw [hu]
    exact z.property
  have hpker : p.ker = L.subgroupOf P := by
    ext u
    change p u = 1 ↔ u.val ∈ L
    rw [← QuotientGroup.eq_one_iff]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have hLP : L ≤ P := by
    intro u hu
    change q u ∈ Subgroup.center (U ⧸ L)
    rw [show q u = 1 from (QuotientGroup.eq_one_iff u).mpr hu]
    exact Subgroup.one_mem _
  have hP := Subgroup.card_ker_mul_card_of_surjective hp
  rw [hpker,Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLP).toEquiv] at hP
  have hLSpace : Nat.card LSpace = Nat.card L := by
    have h := Nat.card_congr
      (Submodule.equivMapOfInjective E.toLinearMap E.injective (F.normalSpace L hL)).toEquiv
    exact h.symm.trans (F.card_normalSpace_eq L hL)
  have hci : Function.Injective c := by
    intro g h hh
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply e.injective
    change e (g • i) = e (h • i)
    simp only [he,hh]
  have hdisp (u : U) (k : F.blockKernel) (hz : u ∈ P ∨ (k : U) ∈ P) :
      (fun x => E (F.displacement k) (c (F.blockPerm.rangeRestrict u)⁻¹ ^^^ x) + E (F.displacement k) x) ∈ LSpace := by
    let l : F.blockKernel := MulAut.conjNormal u k * k⁻¹
    have hl : l.val ∈ L := by
      rw [← QuotientGroup.eq_one_iff]
      change q ⁅u,(k : U)⁆ = 1
      rw [map_commutatorElement]
      apply commutatorElement_eq_one_iff_mul_comm.mpr
      rcases hz with hu | hk
      · exact (Subgroup.mem_center_iff.mp hu (q k.val)).symm
      · exact Subgroup.mem_center_iff.mp hk (q u)
    refine Submodule.mem_map.mpr ⟨F.displacement l,⟨⟨l.val,hl⟩,rfl⟩,?_⟩
    change E (F.displacement (↑(MulAut.conjNormal u k * k⁻¹) : U)) = _
    rw [F.bits_commutator_eq_top_difference,map_add,elementaryEightLabelMap_shift e c he]
    rfl
  let f : P →* F.blockPerm.range := F.blockPerm.rangeRestrict.comp P.subtype
  let actor (t : f.range) : A := ⟨c t.val⁻¹, by
    intro v hv
    obtain ⟨u,hu⟩ := t.property
    change F.blockPerm.rangeRestrict u.val = t.val at hu
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    change ∃ k : F.blockKernel, F.displacement k = w at hw
    obtain ⟨k,rfl⟩ := hw
    rw [← hu]
    exact hdisp u.val k (Or.inl u.property)⟩
  have hai : Function.Injective actor := by
    intro t s h
    apply Subtype.ext
    apply inv_injective
    apply hci
    exact congrArg (fun x : A => x.val) h
  let toKernel (x : f.ker) : F.blockKernel := ⟨x.val.val, by
    have hx : f x.val = 1 := x.property
    exact congrArg (fun t : F.blockPerm.range => t.val) hx⟩
  let fixed (x : f.ker) : V := ⟨E (F.displacement (toKernel x)), by
    refine ⟨Submodule.mem_map.mpr ⟨_,⟨toKernel x,rfl⟩,rfl⟩,?_⟩
    intro a
    obtain ⟨t,ht⟩ := hc a
    obtain ⟨u,hu⟩ := F.blockPerm.rangeRestrict_surjective t⁻¹
    have ha : c (F.blockPerm.rangeRestrict u)⁻¹ = a := by rw [hu,inv_inv,ht]
    rw [← ha]
    exact hdisp u (toKernel x) (Or.inr x.val.property)⟩
  have hvi : Function.Injective fixed := by
    intro x y h
    have hb := E.injective (congrArg (fun v : V => v.val) h)
    have hk := F.displacementVector_injective (congrArg Multiplicative.ofAdd hb)
    exact Subtype.ext (Subtype.ext (congrArg (fun a : F.blockKernel => a.val) hk))
  let : Finite (BitVec 3) := Finite.of_surjective c hc
  let : Finite (BitVec 3 → ZMod 2) := Finite.of_injective E.symm E.symm.injective
  have ha := Nat.card_le_card_of_injective actor hai
  have hv := Nat.card_le_card_of_injective fixed hvi
  have hf := Subgroup.card_ker_mul_card_range f
  rw [Nat.mul_comm] at hf
  rw [hLSpace,Nat.mul_comm,hP,← hf]
  exact Nat.mul_le_mul ha hv

end Erdos1162.CyclicBlockCoordinates
end M231

section M241
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ElementaryEightCarry

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

variable (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)

include he in
private theorem top_apply_symm_label (u : U) (i : BitVec 3) :
    F.blockPerm u (e.symm i) = e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i) := by
  apply e.injective
  change e ((F.blockPerm.rangeRestrict u) • e.symm i) = _
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

include he in

theorem bits_square_eq_delta (u : U) (hu : u^2 ∈ F.blockKernel) :
    elementaryEightLabelMap e (F.displacement (⟨u^2,hu⟩ : F.blockKernel)) =
      delta (c (F.blockPerm.rangeRestrict u)) (elementaryEightLabelMap e (F.displacement u)) := by
  funext i
  change F.displacement (u^2) (e.symm i) =
    F.displacement u (e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i)) + F.displacement u (e.symm i)
  rw [pow_two,F.displacement_mul, F.top_apply_symm_label e c he,add_comm]

private theorem mixed_offset_eq_commutator (u v : U) (i : Fin 8) :
    (F.displacement u (F.blockPerm v i) + F.displacement u i) +
      (F.displacement v (F.blockPerm u i) + F.displacement v i) = F.displacement ⁅u,v⁆ (F.blockPerm (v*u) i) := by
  have hmul : ⁅u,v⁆*(v*u)=u*v := by
    rw [commutatorElement_def]
    group
  calc
    _ = F.displacement (u*v) i + F.displacement (v*u) i := by
      rw [F.displacement_mul u v,F.displacement_mul v u]
      ac_rfl
    _ = _ := by
      rw [← hmul,F.displacement_mul ⁅u,v⁆]
      exact (show ∀ a b : ZMod 2, a+b+a=b by decide +kernel) _ _

include he in

theorem mixed_delta_mem_of_commutator_mem (D : Subgroup U) [D.Normal] (hD : D ≤ F.blockKernel)
    (u v : U) (hcomm : ⁅u,v⁆ ∈ D) :
    delta (c (F.blockPerm.rangeRestrict v)) (elementaryEightLabelMap e (F.displacement u)) +
      delta (c (F.blockPerm.rangeRestrict u)) (elementaryEightLabelMap e (F.displacement v)) ∈
        (F.normalSpace D hD).map (elementaryEightLabelMap e).toLinearMap := by
  let k : F.blockKernel := ⟨⁅u,v⁆,hD hcomm⟩
  have hk : F.displacement k ∈ F.normalSpace D hD := ⟨⟨⁅u,v⁆,hcomm⟩,rfl⟩
  let t := (F.blockPerm.rangeRestrict (v*u))⁻¹
  refine Submodule.mem_map.mpr ⟨shift t (F.displacement k), F.normalSpace_stable D hD t _ hk,?_⟩
  funext i
  change F.displacement k (t⁻¹ • e.symm i) =
    (F.displacement u (e.symm (c (F.blockPerm.rangeRestrict v) ^^^ i)) + F.displacement u (e.symm i)) +
      (F.displacement v (e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i)) + F.displacement v (e.symm i))
  rw [← F.top_apply_symm_label e c he v,← F.top_apply_symm_label e c he u]
  change F.displacement k (((F.blockPerm.rangeRestrict (v*u))⁻¹)⁻¹ • e.symm i) = _
  rw [inv_inv]
  exact (F.mixed_offset_eq_commutator u v (e.symm i)).symm

end Erdos1162.CyclicBlockCoordinates
end M241

section M254
open Equiv
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem kernel_le_of_extraspecial_augmentation
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hrank : normalGenerationNumber (N ⊓ F.blockKernel) = 2)
    (hlarge : 8 < Nat.card (N.map F.blockPerm))
    (hcomm : ⁅F.blockKernel,N⁆ ≤ relativeBurnsideDenominator (N ⊓ F.blockKernel)) :
    F.blockKernel ≤ N := by
  let B := N ⊓ F.blockKernel
  let D := relativeBurnsideDenominator B
  let hBker : B ≤ F.blockKernel := inf_le_right
  let hDker : D ≤ F.blockKernel := (relativeBurnsideDenominator_le B).trans hBker
  let M := F.normalSpace B hBker
  let A := binaryAugmentation ExtraspecialBlock.finBlock M
  have hstable : Stable ExtraspecialBlock.finBlock M := by
    rw [← htop]
    exact F.normalSpace_stable B hBker
  have hA : F.normalSpace D hDker = A := by
    change F.normalSpace D hDker = binaryAugmentation ExtraspecialBlock.finBlock M
    rw [← htop]
    exact F.normalSpace_relativeDenominator_eq_augmentation B hBker
  have hcard : Nat.card M = 4 * Nat.card A := by
    change Nat.card (F.normalSpace B hBker) = _
    rw [← hA,F.card_normalSpace_eq,F.card_normalSpace_eq]
    have h := D.relIndex_mul_card (K := B)
    rw [inf_eq_left.mpr (relativeBurnsideDenominator_le B)] at h
    change (relativeBurnsideDenominator B).relIndex B * Nat.card D = Nat.card B at h
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hrank] at h
    exact h.symm
  let H := N.map F.blockPerm
  have hH : H ≤ ExtraspecialBlock.finBlock := by
    rw [← htop]
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have hspaces : F.normalSpace F.blockKernel le_rfl ≤ M := by
    rintro _ ⟨k,rfl⟩
    let x : F.blockKernel := ⟨k.val,k.property⟩
    apply ExtraspecialBinaryModule.mem_of_large_fixing_group M hstable hcard H hH hlarge
    intro g
    have hg := (g⁻¹ : H).property
    obtain ⟨u,hu,hug⟩ := hg
    have hmem : ⁅u,k.val⁆ ∈ D := by
      rw [Subgroup.commutator_comm] at hcomm
      exact hcomm (Subgroup.commutator_mem_commutator hu k.property)
    let y : D := ⟨⁅u,k.val⁆,hmem⟩
    have hy : (⟨y.val,hDker y.property⟩ : F.blockKernel) = MulAut.conjNormal u x * x⁻¹ :=
      Subtype.ext rfl
    have hbits : F.displacement (↑(MulAut.conjNormal u x * x⁻¹) : U) ∈ A := by
      rw [← hA,← hy]
      exact ⟨y,rfl⟩
    have hforward : (fun i => F.displacement x (g.val i) + F.displacement x i) =
        shift (F.blockPerm.rangeRestrict u) (F.displacement x) + F.displacement x := by
      funext i
      apply congrArg (· + F.displacement x i)
      change F.displacement x (g.val i) = F.displacement x ((F.blockPerm u)⁻¹ i)
      rw [hug]
      rfl
    change (fun i => F.displacement x (g.val i) + F.displacement x i) ∈ A
    rw [hforward,← F.bits_commutator_eq_top_difference]
    exact hbits
  exact (F.le_of_normalSpace_le le_rfl hBker hspaces).trans inf_le_left

variable [MulAction.IsPretransitive F.blockPerm.range (Fin 8)]

theorem proper_rank_five_extraspecial_top_contains_kernel
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) : F.blockKernel ≤ N := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  obtain ⟨_,hker,himage,hindex⟩ := F.proper_rank_five_extraspecial_top_profile
    hU e hrank N hN hfive
  let f := F.blockPerm.rangeRestrict
  have hfk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hk : normalGenerationNumber (N ⊓ f.ker) ≤ 2 := by rw [hfk,hker]
  have hi : normalGenerationNumber (N.map f) ≤ 3 := himage.le
  have hs := relativeBurnside_saturation_of_intersection_image f F.blockPerm.rangeRestrict_surjective
    hU N 2 3 (by omega) hk hi
  have hlarge : 8 < Nat.card (N.map F.blockPerm) := by
    let Y := N.map f
    let eY := Subgroup.equivMapOfInjective Y F.blockPerm.range.subtype Subtype.val_injective
    have hcard := Nat.card_congr eY.toEquiv
    rw [Subgroup.map_map] at hcard
    change Nat.card Y = Nat.card (N.map F.blockPerm) at hcard
    have h := Y.index_mul_card
    change Y.index * Nat.card Y = Nat.card F.blockPerm.range at h
    rw [hindex,Nat.card_congr e.toEquiv,ExtraspecialBlock.card_finBlock,hcard] at h
    omega
  apply F.kernel_le_of_extraspecial_augmentation hU htop N hker hlarge
  simpa only [hfk] using hs.2.2.2

end Erdos1162.CyclicBlockCoordinates
end M254

section M259
open Equiv

namespace Erdos1162.BinaryNormalF

def ExcessClassificationAtDegree (n : ℕ) : Prop :=
  ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
    (∀ x y : Fin n, ∃ g : G, g.val x = y) →
    (∃ N : Subgroup G, N.Normal ∧ (n : ℝ) / 4 < normalGenerationNumber N) →
    ∃ i : ℕ, (i = 1 ∨ i = 2) ∧ HasExcess G n i ∧ n ≤ 32 ∧
      (i = 1 → ∀ V : Subgroup G, V.Normal → (n : ℝ) / 4 < normalGenerationNumber V → V = ⊤) ∧
      (i = 2 → n = 8 ∨ n = 16 ∨ n = 32)

def QuotientLogBoundAtDegree (n : ℕ) : Prop :=
  ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
    (∀ x y : Fin n, ∃ g : G, g.val x = y) →
    ∀ i : ℕ, (i = 1 ∨ i = 2) → HasExcess G n i →
      ∀ (N : Subgroup G) [N.Normal],
        (¬ ∀ x y : G ⧸ N, x * y = y * x) →
        (i = 1 → Group.rank (G ⧸ N) = Group.rank G) →
        ∃ (F : Subgroup (G ⧸ N)) (e : ℝ), F.Normal ∧
          ((i = 2 ∧ n = 8 ∧ N = ⊥ ∧ F = ⊤ ∧ e = 3) ∨
            (i = 1 ∧ e = 1) ∨ (i = 2 ∧ e = 5 / 4)) ∧
          commutatorLog F + e * centralizerLog F ≤ (n : ℝ) / 2 ∧
          centralizerLog F ≤ (n : ℝ) / 4

theorem binary_degree_eq_four_eight_sixteen_or_thirtyTwo {n : ℕ}
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    (htrans : ∀ x y : Fin n, ∃ g : G, g.val x = y) (hn : 2 < n) (hsmall : n < 64) :
    n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 := by
  let : MulAction.IsPretransitive G (Fin n) := ⟨htrans⟩
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨m,hm⟩ := hG.exists_card_eq
  have hd := (MulAction.stabilizer G x).index_dvd_card
  rw [MulAction.index_stabilizer_of_transitive G x,Nat.card_fin,hm] at hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hlo : 2 ≤ k := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
    rw [← hk] at hp
    norm_num at hp
    omega
  have hhi : k ≤ 5 := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [← hk] at hp
    norm_num at hp
    omega
  have hc : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> norm_num at hk <;> omega

theorem excessProfile_of_remaining_degrees
    (h16 : ExcessClassificationAtDegree 16) (h32 : ExcessClassificationAtDegree 32)
    (hlarge : ∀ n : ℕ, 64 ≤ n → ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
      (∀ x y : Fin n, ∃ g : G, g.val x = y) →
      ∀ N : Subgroup G, N.Normal → normalGenerationNumber N ≤ n/4) :
    ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n := by
  intro n hn G hG htrans hhigh
  by_cases hb : 64 ≤ n
  · obtain ⟨N,hN,hNbig⟩ := hhigh
    have h := hlarge n hb G hG htrans N hN
    have hmul : normalGenerationNumber N * 4 ≤ n := (Nat.le_div_iff_mul_le (by decide)).mp h
    have hreal : (normalGenerationNumber N : ℝ) * 4 ≤ n := by exact_mod_cast hmul
    linarith
  · rcases binary_degree_eq_four_eight_sixteen_or_thirtyTwo G hG htrans hn (by omega)
      with rfl | rfl | rfl | rfl
    · let : MulAction.IsPretransitive G (Fin 4) := ⟨htrans⟩
      obtain ⟨hEx,hwhole⟩ := hasExcess_one_and_eq_top_of_degree_four G hG (by simpa using hhigh)
      exact ⟨1,Or.inl rfl,hEx,by decide,fun _ => by simpa using hwhole,by intro h; omega⟩
    · have htrans' (x y : Fin 8) : ∃ g ∈ G, g x = y := by
        obtain ⟨g,hg⟩ := htrans x y
        exact ⟨g.val,g.property,hg⟩
      obtain ⟨N,hN,hNbig⟩ := hhigh
      have htwo : ((8 : ℕ) : ℝ) / 4 = 2 := by norm_num
      rw [htwo] at hNbig
      have hNbig' : 2 < normalGenerationNumber N := by exact_mod_cast hNbig
      rcases hasExcess_one_or_hasExcess_two_of_degree_eight hG htrans' N hNbig' with hEx | hEx
      · refine ⟨1,Or.inl rfl,hEx,by decide,fun _ V hV hVbig => ?_,by intro h; omega⟩
        apply eq_top_of_hasExcess_one_of_degree_eight hG htrans' hEx
        rw [htwo] at hVbig
        exact_mod_cast hVbig
      · exact ⟨2,Or.inr rfl,hEx,by decide,by intro h; omega,fun _ => Or.inl rfl⟩
    · exact h16 G hG htrans hhigh
    · exact h32 G hG htrans hhigh

theorem normalFTarget_degree_four : QuotientLogBoundAtDegree 4 := by
  intro G hG htrans i hi hexcess N hN hnonab _
  let : N.Normal := hN
  rcases hi with rfl | rfl
  · obtain ⟨hc,hz⟩ := degreeFour_quotient_top_logs G hG N hnonab
    exact ⟨⊤,1,inferInstance,Or.inr (Or.inl ⟨rfl,rfl⟩),by rw [hc,hz]; norm_num,by rw [hz]; norm_num⟩
  · let : MulAction.IsPretransitive G (Fin 4) := ⟨htrans⟩
    obtain ⟨V,hV,hval⟩ := hexcess.1
    let : V.Normal := hV
    have hsmall := degreeFour_normalGen_le_two G hG V
    norm_num at hval
    have : normalGenerationNumber V = 3 := by exact_mod_cast hval
    omega

theorem normalFTarget_degree_eight_of_excess_one
    (hOne : ∀ (G : Subgroup (Perm (Fin 8))), IsPGroup 2 G →
      (∀ x y : Fin 8, ∃ g : G, g.val x = y) → HasExcess G 8 1 →
      ∀ (N : Subgroup G) [N.Normal], (¬ ∀ x y : G ⧸ N, x*y = y*x) →
      Group.rank (G ⧸ N) = Group.rank G →
      ∃ F : Subgroup (G ⧸ N), F.Normal ∧ commutatorLog F + centralizerLog F ≤ 4 ∧ centralizerLog F ≤ 2) :
    QuotientLogBoundAtDegree 8 := by
  intro G hG htrans i hi hexcess N hN hnonab hrank
  let : N.Normal := hN
  rcases hi with rfl | rfl
  · obtain ⟨F,hF,hc,hz⟩ := hOne G hG htrans hexcess N hnonab (hrank rfl)
    exact ⟨F,1,hF,Or.inr (Or.inl ⟨rfl,rfl⟩),by norm_num; exact hc,by norm_num; exact hz⟩
  · have htrans' (x y : Fin 8) : ∃ g ∈ G, g x = y := by
      obtain ⟨g,hg⟩ := htrans x y
      exact ⟨g.val,g.property,hg⟩
    have hQ : ¬ IsMulCommutative (G ⧸ N) := fun h => hnonab h.is_comm.comm
    obtain ⟨hbot,-,-⟩ := eq_bot_and_card_center_eq_two_of_hasExcess_two hG htrans' hexcess N hQ
    obtain ⟨hc,hz⟩ := commutatorLog_add_three_mul_centralizerLog_of_hasExcess_two hG htrans'
      hexcess N hQ
    refine ⟨⊤,3,inferInstance,Or.inl ⟨rfl,rfl,hbot,rfl,rfl⟩,?_,?_⟩
    · norm_num at hc ⊢
      exact hc.le
    · norm_num at hz ⊢
      exact hz

theorem normalFTarget_of_degree_cells
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (h8 : QuotientLogBoundAtDegree 8) (h16 : QuotientLogBoundAtDegree 16) (h32 : QuotientLogBoundAtDegree 32) :
    ∀ n : ℕ, 2 < n → QuotientLogBoundAtDegree n := by
  intro n hn G hG htrans i hi hexcess N hN hnonab hrank
  obtain ⟨V,hV,hval⟩ := hexcess.1
  have hi_pos : (0 : ℝ) < i := by rcases hi with rfl | rfl <;> norm_num
  have hVbig : (n : ℝ)/4 < normalGenerationNumber V := by linarith
  obtain ⟨_,_,_,hn32,_,_⟩ := hprofile n hn G hG htrans ⟨V,hV,hVbig⟩
  let : N.Normal := hN
  rcases binary_degree_eq_four_eight_sixteen_or_thirtyTwo G hG htrans hn (by omega)
    with rfl | rfl | rfl | rfl
  · exact normalFTarget_degree_four G hG htrans i hi hexcess N hnonab hrank
  · exact h8 G hG htrans i hi hexcess N hnonab hrank
  · exact h16 G hG htrans i hi hexcess N hnonab hrank
  · exact h32 G hG htrans i hi hexcess N hnonab hrank

end Erdos1162.BinaryNormalF
end M259

section M262
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

open BinaryPermutationGeneration

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

theorem elementary_top_kernel_le_of_rank_five_proper_image
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    F.blockKernel ≤ N ∧ N.index = 2 ∧ normalGenerationNumber F.blockKernel = 3 ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator N ⊓ F.blockKernel := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  let K := F.blockKernel
  let B := N ⊓ K
  let P := N.map f
  let D := relativeBurnsideDenominator B
  let : P.Normal := Subgroup.Normal.map inferInstance _ hf
  let : B.Normal := inferInstanceAs ((N ⊓ F.blockKernel).Normal)
  let hBK : B ≤ K := inf_le_right
  let hDK : D ≤ K := (relativeBurnsideDenominator_le B).trans hBK
  obtain ⟨hB,hP,hPidx⟩ := F.elementary_top_rank_five_saturates_of_proper_image
    ElementaryEightModule.regular_three_seeds hU hsq N hproper hfive
  have hB' : normalGenerationNumber (N ⊓ f.ker) ≤ 3 := by rw [hk]; exact hB.le
  obtain ⟨_,_,hDen,hcomm⟩ := relativeBurnside_saturation_of_intersection_image f hf hU N 3 2 hfive hB' hP.le
  rw [hk] at hDen hcomm
  change ⁅K,N⁆ ≤ D at hcomm
  have hcomm' : ⁅N,K⁆ ≤ D := Subgroup.commutator_comm N K ▸ hcomm
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g,rfl⟩ := hf t
    exact Subtype.ext (hsq g)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  have hci : Function.Injective c := by
    intro g h hgh
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply e.injective
    change e (g • i) = e (h • i)
    rw [he,he,hgh]
  let L := elementaryEightLabelMap e
  let M := F.normalSpace B hBK
  let W := M.map L.toLinearMap
  let E := F.normalSpace K le_rfl
  let V := E.map L.toLinearMap
  have hW : ElementaryEightModule.Stable W :=
    elementaryEightLabelMap_stable e c hc he (F.normalSpace_stable B hBK)
  have hV : ElementaryEightModule.Stable V :=
    elementaryEightLabelMap_stable e c hc he (F.normalSpace_stable K le_rfl)
  have hWV : W ≤ V := Submodule.map_mono (F.normalSpace_mono hBK le_rfl hBK)
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = ElementaryEightModule.augmentation W := by
    change (F.normalSpace (relativeBurnsideDenominator B) hDK).map L.toLinearMap = _
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hBK]
    exact elementaryEightLabelMap_augmentation e c hc he M
  have hHead : Nat.card W = 8*Nat.card (ElementaryEightModule.augmentation W) := by
    have hIdx := relativeBurnside_relIndex_eq_pow_normalGen hU B
    rw [show normalGenerationNumber B = 3 from hB] at hIdx
    change D.relIndex B = 8 at hIdx
    have hSize := D.relIndex_mul_card B
    rw [hIdx,inf_of_le_left (relativeBurnsideDenominator_le B)] at hSize
    rw [← hAug, ← Nat.card_congr (L.submoduleMap M).toEquiv,
      ← Nat.card_congr (L.submoduleMap (F.normalSpace D hDK)).toEquiv,
      F.card_normalSpace_eq B hBK,F.card_normalSpace_eq D hDK]
    exact hSize.symm
  let a : P → BitVec 3 := fun t => c (t.val⁻¹)
  have hai : Function.Injective a := by
    intro g h hgh
    apply Subtype.ext
    exact inv_injective (hci hgh)
  have hFour : 4 ≤ Nat.card (Set.range a) := by
    rw [Nat.card_range_of_injective hai]
    have hSize := P.index_mul_card
    rw [show P.index = 2 from hPidx,F.card_top_eq_eight_of_elementary hsq] at hSize
    omega
  have hAct (b : BitVec 3) (hb : b ∈ Set.range a) (v : BitVec 3 → ZMod 2) (hv : v ∈ V) :
      (fun i => v (b ^^^ i) + v i) ∈ ElementaryEightModule.augmentation W := by
    obtain ⟨t,rfl⟩ := hb
    obtain ⟨u,hu,htu⟩ := t.property
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    change ∃ k : K, F.displacement k = w at hw
    obtain ⟨k,rfl⟩ := hw
    let d : D := ⟨⁅u,k.val⁆,hcomm' (Subgroup.commutator_mem_commutator hu k.property)⟩
    let dk : K := ⟨d.val,hDK d.property⟩
    have dk_eq : dk = MulAut.conjNormal u k*k⁻¹ := by
      apply Subtype.ext
      rfl
    have hm : F.displacement dk ∈ F.normalSpace D hDK := ⟨d,rfl⟩
    rw [← hAug]
    refine Submodule.mem_map.mpr ⟨F.displacement dk,hm,?_⟩
    change L (F.displacement dk) = fun i => L (F.displacement k) (a t ^^^ i) + L (F.displacement k) i
    rw [dk_eq,F.bits_commutator_eq_top_difference,map_add,elementaryEightLabelMap_shift e c he]
    change f u = t.val at htu
    change (fun i => L (F.displacement k) (c (f u)⁻¹ ^^^ i)) + L (F.displacement k) = _
    rw [htu]
    rfl
  have hEq := ElementaryEightModule.regular_saturation hW hV hWV hHead (Set.range a) hFour hAct
  have hEV : E ≤ M := by
    exact (Submodule.map_le_map_iff_of_injective L.injective E M).mp hEq.ge
  have hKB := F.le_of_normalSpace_le le_rfl hBK hEV
  have hKN : K ≤ N := hKB.trans inf_le_left
  have hNindex : N.index = 2 := by
    rw [← N.index_map_eq hf (hk.symm ▸ hKN)]
    exact hPidx
  change normalGenerationNumber B = 3 at hB
  change relativeBurnsideDenominator B = relativeBurnsideDenominator N ⊓ B at hDen
  rw [show B = K from inf_of_le_right hKN] at hB hDen
  exact ⟨hKN,hNindex,hB,hDen⟩

theorem elementary_top_kernel_le_of_proper_rank_five
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    F.blockKernel ≤ N ∧ N.index = 2 ∧ normalGenerationNumber F.blockKernel = 3 ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator N ⊓ F.blockKernel := by
  have hnot : N.map F.blockPerm.rangeRestrict ≠ ⊤ := by
    intro hfull
    let : Group.IsNilpotent U := hU.isNilpotent
    have h := F.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hproper
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  exact F.elementary_top_kernel_le_of_rank_five_proper_image hU hsq N hnot hfive

end CyclicBlockCoordinates

end Erdos1162
end M262

section M317
namespace Erdos1162.ExtraspecialBinaryModule

open BinaryPermutationGeneration ExtraspecialBlock

private def headMask (i : Fin 3) : BitVec 256 :=
  (headTwoMasks[i.val]'(by exact i.isLt)).1

private def p317_productPairs (i j : Fin 3) : List (BitVec 8 × BitVec 8) :=
  ![![[], [], []],
    ![[(3,15), (12,15), (48,51), (85,15), (85,51), (85,195), (149,195)],
      [(3,3), (12,12), (12,85), (48,48), (48,85), (85,85), (149,149)],
      [(3,3), (12,5), (12,9), (48,17), (48,33), (85,65), (149,129)]],
    ![[(3,15), (5,15), (9,15), (17,51), (33,51), (65,195), (129,195)],
      [(3,3), (5,12), (9,12), (17,48), (33,48), (65,85), (129,149)],
      [(3,3), (5,5), (9,9), (17,17), (33,33), (65,65), (129,129)]]] i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem productPairs_check : ∀ i j : Fin 3, i ≠ 0 →
    ((p317_productPairs i j).all fun (k,s) => inMask (headMask i) k && inMask (headMask j) s) = true ∧
    spanMask (1 :: (p317_productPairs i j).map (fun (k,s) => k &&& s)) = BitVec.allOnes 256 := by
  decide +kernel

theorem vector_and (k s : BitVec 8) : vector (k &&& s) = vector k * vector s := by
  funext i
  change (if (k &&& s).getLsbD i.val then 1 else 0 : ZMod 2) =
    (if k.getLsbD i.val then 1 else 0) * (if s.getLsbD i.val then 1 else 0)
  rw [BitVec.getLsbD_and]
  cases k.getLsbD i.val <;> cases s.getLsbD i.val <;> decide +kernel

private theorem eq_top_of_productPairs
    (K S P : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (i j : Fin 3) (hi : i ≠ 0)
    (hK : ∀ a : BitVec 8, vector a ∈ K ↔ inMask (headMask i) a = true)
    (hS : ∀ a : BitVec 8, vector a ∈ S ↔ inMask (headMask j) a = true)
    (hP : ∀ k ∈ K, ∀ s ∈ S, k*s ∈ P) :
    P ⊔ Submodule.span (ZMod 2) {vector (1 : BitVec 8)} = ⊤ := by
  let M := P ⊔ Submodule.span (ZMod 2) {vector (1 : BitVec 8)}
  apply top_unique
  intro v _
  obtain ⟨a,rfl⟩ := vector_surjective v
  obtain ⟨hp,hspan⟩ := productPairs_check i j hi
  have ha : inMask (spanMask (1 :: (p317_productPairs i j).map (fun (k,s) => k &&& s))) a = true := by
    rw [hspan]
    change (BitVec.allOnes 256).getLsbD a.toNat = true
    rw [BitVec.getLsbD_allOnes,decide_eq_true_eq]
    exact a.isLt
  apply codedSpan_mem M _ ?_ a ((inMask_span _ _).mp ha)
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  · obtain ⟨⟨k,s⟩,hks,rfl⟩ := List.mem_map.mp hb
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp (k,s) hks)
    rw [vector_and]
    exact Submodule.mem_sup_left (hP _ ((hK k).mpr h.1) _ ((hS s).mpr h.2))

private theorem exists_headMask (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M)
    (hcard : Nat.card M = 4 * Nat.card (binaryAugmentation finBlock M)) :
    ∃ i : Fin 3, ∀ a : BitVec 8, vector a ∈ M ↔ inMask (headMask i) a = true := by
  obtain ⟨row,hrow,hm,_⟩ := exists_headTwoMasks M hM hcard
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hrow
  have hi' : i < 3 := hi
  refine ⟨⟨i,hi'⟩,fun a => ?_⟩
  change vector a ∈ M ↔ inMask (headTwoMasks[i]'hi).1 a = true
  rw [he]
  exact hm a

private theorem card_eq_eight_of_headMask_zero (K : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hK : ∀ a : BitVec 8, vector a ∈ K ↔ inMask (headMask 0) a = true) : Nat.card K = 8 := by
  have he : headMask 0 = spanMask [15,51,195] := by decide +kernel
  have hc : (codedSpan [15,51,195]).Nodup := by decide +kernel
  have hm (a : BitVec 8) : vector a ∈ K ↔ a ∈ codedSpan [15,51,195] := by
    rw [hK a,he,inMask_span]
  exact card_of_codedSpan K [15,51,195] hc hm

theorem sup_span_word_one_eq_top_of_large_head_two
    (K S P : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hK : Stable finBlock K) (hS : Stable finBlock S)
    (hKhead : Nat.card K = 4 * Nat.card (binaryAugmentation finBlock K))
    (hShead : Nat.card S = 4 * Nat.card (binaryAugmentation finBlock S))
    (hlarge : 8 < Nat.card K)
    (hP : ∀ k ∈ K, ∀ s ∈ S, k*s ∈ P) :
    P ⊔ Submodule.span (ZMod 2) {vector (1 : BitVec 8)} = ⊤ := by
  obtain ⟨i,hi⟩ := exists_headMask K hK hKhead
  obtain ⟨j,hj⟩ := exists_headMask S hS hShead
  have hne : i ≠ 0 := by
    rintro rfl
    rw [card_eq_eight_of_headMask_zero K hi] at hlarge
    omega
  exact eq_top_of_productPairs K S P i j hne hi hj hP

end Erdos1162.ExtraspecialBinaryModule
end M317

section M322
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {I : Type} [Finite I] {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

omit [Finite I] in
private theorem pairSum_shift_aug (t : T) (v : I → ZMod 2) :
    E.pairSum (shift t v) = shift (E.blockPerm.rangeRestrict t) (E.pairSum v) := by
  funext j
  have h := congrFun (E.pairCoordinates_shift t (E.blockPerm t⁻¹) (E.displacement t⁻¹) rfl rfl v) (Fin.natAdd 8 j)
  rw [E.pairCoordinates_right] at h
  simp only [binaryPairAffineRow,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,
    E.pairCoordinates_right,map_inv] at h
  exact h

omit [Finite I] in
private theorem pairConstant_shift_aug (t : T) (v : BinaryEightRows) :
    E.pairConstant (shift (E.blockPerm.rangeRestrict t) v) = shift t (E.pairConstant v) := by
  funext x
  obtain ⟨⟨j,a⟩,rfl⟩ := E.coordinateEquiv.surjective x
  change v ((E.blockPerm t)⁻¹ (E.coordinateEquiv.symm (E.coordinateEquiv (j,a))).1) =
    v (E.coordinateEquiv.symm (t⁻¹.val (E.coordinateEquiv (j,a)))).1
  rw [E.coordinateEquiv.symm_apply_apply, E.apply_coordinateEquiv, E.coordinateEquiv.symm_apply_apply, map_inv]

omit [Finite I] in

theorem pairSumLayer_augmentation (W : Submodule (ZMod 2) (I → ZMod 2)) :
    E.pairSumLayer (binaryAugmentation T W) = binaryAugmentation E.blockPerm.range (E.pairSumLayer W) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,v⟩,rfl⟩
    change E.pairSum (shift g v.val + v.val) ∈ binaryAugmentation E.blockPerm.range (E.pairSumLayer W)
    rw [map_add, E.pairSum_shift_aug]
    have hv : E.pairSum v.val ∈ E.pairSumLayer W := Submodule.mem_map.mpr ⟨v.val,v.property,rfl⟩
    exact Submodule.subset_span ⟨(E.blockPerm.rangeRestrict g,⟨E.pairSum v.val,hv⟩),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,v⟩,rfl⟩
    obtain ⟨g,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp v.property
    refine Submodule.mem_map.mpr ⟨shift g w + w, Submodule.subset_span ⟨(g,⟨w,hw⟩),rfl⟩,?_⟩
    rw [map_add, E.pairSum_shift_aug, he]

omit [Finite I] in

theorem augmentation_pairConstantLayer_le (W : Submodule (ZMod 2) (I → ZMod 2)) :
    binaryAugmentation E.blockPerm.range (E.pairConstantLayer W) ≤
      E.pairConstantLayer (binaryAugmentation T W) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,v⟩,rfl⟩
  obtain ⟨g,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
  change E.pairConstant (shift (E.blockPerm.rangeRestrict g) v.val + v.val) ∈ binaryAugmentation T W
  rw [map_add,E.pairConstant_shift_aug]
  exact Submodule.subset_span ⟨(g,⟨E.pairConstant v.val,v.property⟩),rfl⟩

omit [Finite I] in

theorem pair_product_mem_constant_augmentation (W : Submodule (ZMod 2) (I → ZMod 2))
    {a b : BinaryEightRows} (ha : a ∈ E.normalSpace E.blockKernel le_rfl)
    (hb : b ∈ E.pairSumLayer W) : a*b ∈ E.pairConstantLayer (binaryAugmentation T W) := by
  change ∃ k : E.blockKernel, E.displacement k = a at ha
  obtain ⟨k,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hb
  change E.pairConstant (fun i => E.displacement k i * E.pairSum v i) ∈ binaryAugmentation T W
  rw [← E.shift_sub_eq_pair_product k v]
  have he : shift k.val⁻¹ v - v = shift k.val⁻¹ v + v := by
    funext i
    exact CharTwo.sub_eq_add _ _
  rw [he]
  exact Submodule.subset_span ⟨(k.val⁻¹,⟨v,hv⟩),rfl⟩

omit [Finite I] in
theorem pairProducts_span_le_constant_augmentation (W : Submodule (ZMod 2) (I → ZMod 2)) :
    Submodule.span (ZMod 2) (E.pairProducts W) ≤ E.pairConstantLayer (binaryAugmentation T W) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact E.pair_product_mem_constant_augmentation W ha hb

theorem finrank_eq_pairSumLayer_add_pairConstantLayer
    {P : Type} (C : CyclicBlockCoordinates T 2 P) (W : Submodule (ZMod 2) (I → ZMod 2)) :
    Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) (C.pairSumLayer W) +
        Module.finrank (ZMod 2) (C.pairConstantLayer W) := by
  let S := C.pairSum.domRestrict W
  let L : C.pairConstantLayer W →ₗ[ZMod 2] S.ker :=
    (C.pairConstant.restrict (q := W) fun _ hx => hx).codRestrict S.ker fun v => by
      apply LinearMap.mem_ker.mpr
      change C.pairSum (C.pairConstant v.val) = 0
      apply LinearMap.mem_ker.mp
      rw [C.pairSum_ker_eq_range_pairConstant]
      exact ⟨v.val, rfl⟩
  have hL : Function.Bijective L := by
    constructor
    · intro v w h
      apply Subtype.ext
      funext j
      have h' : C.pairConstant v.val = C.pairConstant w.val :=
        congrArg (fun x : S.ker => x.val.val) h
      have hj := congrFun h' (C.coordinateEquiv (j, 0))
      change v.val (C.coordinateEquiv.symm (C.coordinateEquiv (j, 0))).1 =
        w.val (C.coordinateEquiv.symm (C.coordinateEquiv (j, 0))).1 at hj
      simpa only [Equiv.symm_apply_apply] using hj
    · intro v
      have hv : v.val.val ∈ C.pairSum.ker := by
        exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp v.property)
      rw [C.pairSum_ker_eq_range_pairConstant] at hv
      obtain ⟨w, hw⟩ := hv
      have hwW : w ∈ C.pairConstantLayer W := by
        change C.pairConstant w ∈ W
        rw [hw]
        exact v.val.property
      exact ⟨⟨w, hwW⟩, Subtype.ext (Subtype.ext hw)⟩
  have hrank := S.finrank_range_add_finrank_ker
  rw [show S.range = C.pairSumLayer W from LinearMap.range_domRestrict _ _,
    ← (LinearEquiv.ofBijective L hL).finrank_eq] at hrank
  exact hrank.symm

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem normalGen_add_pair_augmentation_finrank (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    let W := F.normalSpace B hB
    let S := E.pairSumLayer W
    let L := E.pairConstantLayer W
    let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
    normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L := by
  dsimp only
  have h := F.normalGen_add_finrank_augmentation hU B hB
  rw [E.finrank_eq_pairSumLayer_add_pairConstantLayer (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)),
    E.pairSumLayer_augmentation, E.finrank_eq_pairSumLayer_add_pairConstantLayer (F.normalSpace B hB)] at h
  simpa only [Nat.add_assoc] using h

end Erdos1162.CyclicBlockCoordinates
end M322

section M332
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem normalGen_le_one_of_transitive_cyclic_top [Finite I] [Nonempty I]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    (t : F.blockPerm.range) (ht : IsPretransitive (Subgroup.zpowers t) I) : normalGenerationNumber N ≤ 1 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
  let T := F.shiftOn N hN g
  let D := T - 1
  have hD : IsNilpotent D := by
    rcases subsingleton_or_nontrivial (F.normalSpace N hN) with hV | hV
    · let : Subsingleton (F.normalSpace N hN) := hV
      exact ⟨1,Subsingleton.elim _ _⟩
    · let : Nontrivial (F.normalSpace N hN) := hV
      let : CharP (Module.End (ZMod 2) (F.normalSpace N hN)) 2 :=
        charP_of_injective_ringHom
          (FaithfulSMul.algebraMap_injective (ZMod 2) (Module.End (ZMod 2) (F.normalSpace N hN))) 2
      obtain ⟨k,hk⟩ := hU g
      have hT : T ^ ((2 : ℕ) ^ k) = 1 := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        funext i
        rw [show ((T ^ (2 ^ k)) v).val i = v.val (((F.blockPerm g) ^ (2 ^ k))⁻¹ i) from
          F.shiftOn_pow_apply N hN g (2 ^ k) v i,← map_pow,hk,map_one]
        rfl
      exact ⟨2 ^ k, by
        change (T - 1) ^ ((2 : ℕ) ^ k) = 0
        rw [sub_pow_char_pow_of_commute (R := Module.End (ZMod 2) (F.normalSpace N hN))
          2 k (Commute.one_right T),hT,one_pow,sub_self]⟩
  have hfix (v : D.ker) (i : I) : v.val.val (F.blockPerm g i) = v.val.val i := by
    have hv : T v.val = v.val := sub_eq_zero.mp v.property
    have hi := congrArg (fun q : F.normalSpace N hN => q.val (F.blockPerm g i)) hv
    change v.val.val ((F.blockPerm g)⁻¹ (F.blockPerm g i)) = v.val.val (F.blockPerm g i) at hi
    simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using hi.symm
  let x : I := Classical.choice inferInstance
  let ev : D.ker →ₗ[ZMod 2] ZMod 2 := {
    toFun v := v.val.val x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hval (v : D.ker) (i : I) : v.val.val i = ev v := by
    let S : Subgroup F.blockPerm.range := {
      carrier := {u | ∀ j : I, v.val.val (u.val j) = v.val.val j}
      one_mem' _ := rfl
      mul_mem' := by
        intro a b ha hb j
        exact (ha (b.val j)).trans (hb j)
      inv_mem' := by
        intro a ha j
        have hj := (ha (a.val⁻¹ j)).symm
        change v.val.val (a.val⁻¹ j) = v.val.val j
        simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply] using hj }
    have hS : Subgroup.zpowers (F.blockPerm.rangeRestrict g) ≤ S := Subgroup.zpowers_le.mpr (hfix v)
    let : IsPretransitive (Subgroup.zpowers (F.blockPerm.rangeRestrict g)) I := ht
    obtain ⟨a,ha⟩ := exists_smul_eq (Subgroup.zpowers (F.blockPerm.rangeRestrict g)) x i
    change a.val.val x = i at ha
    rw [← ha]
    exact hS a.property x
  have hev : Function.Injective ev := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rw [hval u i,hval v i,huv]
  have hdim : Module.finrank (ZMod 2) D.ker ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hev
  obtain ⟨a,ha⟩ := exists_span_nilpotent_iterates D hD
  exact (F.normalGen_le_of_shift_generators N hN g a ha).trans hdim

open TreeSylowEight InnerOrderThirtyTwo

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (E : CyclicBlockCoordinates U 2 (Fin 8))

private theorem p332_rank_le_kernel_add_top (hU : IsPGroup 2 U) :
    Group.rank U ≤ normalGenerationNumber E.blockKernel + Group.rank E.blockPerm.range := by
  let f := E.blockPerm.rangeRestrict
  have hf := E.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  let : Group.IsNilpotent E.blockPerm.range := (hU.of_surjective f hf).isNilpotent
  rw [← normalGenerationNumber_top_eq_rank (G := U)]
  exact normalGenerationNumber_le_add_of_le f hf (⊤ : Subgroup U)
    (by rw [top_inf_eq, MonoidHom.ker_rangeRestrict])
    (by rw [Subgroup.map_top_of_surjective f hf, normalGenerationNumber_top_eq_rank])

theorem rank_five_order_thirty_two_models (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U)
    [IsPretransitive E.blockPerm.range (Fin 8)] (hcard : Nat.card E.blockPerm.range = 32) :
    (∃ p : Perm (Fin 8), (E.relabelBlocks p).blockPerm.range = ExtraspecialBlock.finBlock) ∨
      (∃ (p : Perm (Fin 8)) (H : Subgroup Element),
        (E.relabelBlocks p).blockPerm.range = H.map elementPermutation ∧
        IndexTwoCensus.members H = maskRow (112984386376317983100976908038895042645 : Mask) ∧
        2 ≤ normalGenerationNumber (E.relabelBlocks p).blockKernel) := by
  have hT := hU.of_surjective E.blockPerm.rangeRestrict E.blockPerm.rangeRestrict_surjective
  have hsum := E.p332_rank_le_kernel_add_top hU
  have hreindex (p : Perm (Fin 8)) :
      (E.relabelBlocks p).blockPerm.range = E.blockPerm.range.map (MulAut.conj p).toMonoidHom := by
    have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
      ext q i
      rfl
    unfold CyclicBlockCoordinates.relabelBlocks
    rw [CyclicBlockCoordinates.reindex_range_blockPerm, hconj]
  rcases inner_order_thirty_two_dispatch E.blockPerm.range hT hcard with htwo | ⟨hthree,t,ht⟩ | hE | hR
  · have hsq : ¬ ∀ g : U, (E.blockPerm g)^2 = 1 := by
      intro hs
      have hc := E.card_top_eq_eight_of_elementary hs
      omega
    have hK := E.normalGenerationNumber_le_card_div_four hU inferInstance hsq
      (N := E.blockKernel) le_rfl
    rw [Nat.card_fin] at hK
    omega
  · have hK := E.normalGen_le_one_of_transitive_cyclic_top hU E.blockKernel le_rfl t ht
    omega
  · obtain ⟨p,hp⟩ := hE
    exact Or.inl ⟨p,(hreindex p).trans hp⟩
  · obtain ⟨p,H,hp,hH⟩ := hR
    have htop := (hreindex p).trans hp
    have hsum' := (E.relabelBlocks p).p332_rank_le_kernel_add_top hU
    have ht := (Group.rank_congr (MulEquiv.subgroupCongr htop)).le.trans (canonical_rank_le_three hH)
    exact Or.inr ⟨p,H,htop,hH,by omega⟩

end Erdos1162.CyclicBlockCoordinates
end M332

section M335
namespace Erdos1162.ExtraspecialBinaryModule

open BinaryPermutationGeneration ExtraspecialBlock

private def cyclicSeed (i : Fin 15) : Option (Fin 256) :=
  ![some 0, some 255, some 60, some 51, some 15, none, some 86, some 85,
    some 3, none, some 20, some 17, some 5, none, some 1] i

private def cyclicCheck (i : Fin 15) : Prop :=
  match cyclicSeed i with
  | some a =>
    let ys := (orbitBasis a).2
    inMask (moduleMask i) (BitVec.ofFin a) = true ∧
      (ys.all fun w => blockWordMask.testBit w.val) = true ∧
      spanMask (ys.map fun w => actWord w (BitVec.ofFin a)) = moduleMask i
  | none =>
    (codedSpan (moduleBasis i)).Nodup ∧
      (codedSpan (augmentationBasis i)).Nodup ∧
      (codedSpan (moduleBasis i)).length = 4 * (codedSpan (augmentationBasis i)).length

private instance instDecidableCyclicCheck (i : Fin 15) : Decidable (cyclicCheck i) := by
  unfold cyclicCheck
  split <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cyclicCheck_all : ∀ i : Fin 15, cyclicCheck i := by
  decide +kernel

private theorem generated_of_encoded_basis
    (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable finBlock M)
    {n : ℕ} (a : Fin n → BitVec 8) (ha : ∀ j, vector (a j) ∈ M)
    (words : List (Fin 128 × Fin n))
    (hw : ∀ w ∈ words, w.1 ∈ actionWords)
    (hspan : ∀ b : BitVec 8, vector b ∈ M → b ∈ codedSpan
      (words.map fun w => actWord w.1 (a w.2))) :
    Generated finBlock M n := by
  let seed (j : Fin n) : M := ⟨vector (a j),ha j⟩
  let A := Submodule.span (ZMod 2) (Set.range fun p : finBlock × Fin n => shift p.1 (seed p.2).val)
  refine ⟨seed,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,j⟩,rfl⟩
    exact hM g _ (seed j).property
  · intro v hv
    obtain ⟨b,rfl⟩ := vector_surjective v
    apply codedSpan_mem A _ ?_ b (hspan b hv)
    intro c hc
    obtain ⟨⟨w,j⟩,hw',rfl⟩ := List.mem_map.mp hc
    let g : finBlock := ⟨TreeSylowEight.action (TreeSylowEight.word w),(mem_actionWords _).mp (hw (w,j) hw')⟩
    apply Submodule.subset_span
    refine ⟨(g⁻¹,j),?_⟩
    funext x
    change shift g⁻¹ (vector (a j)) x = vector (actWord w (a j)) x
    rw [shift_apply,inv_inv,vector_actWord]
    rfl

theorem generated_one_or_head_two (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) :
    Generated finBlock M 1 ∨ Nat.card M = 4 * Nat.card (binaryAugmentation finBlock M) := by
  obtain ⟨i,hi⟩ := exists_moduleMask M hM
  have hc := cyclicCheck_all i
  unfold cyclicCheck at hc
  cases hs : cyclicSeed i with
  | none =>
    right
    rw [hs] at hc
    obtain ⟨hnd,hndA,hcard⟩ := hc
    have hMcard := card_of_codedSpan M (moduleBasis i) hnd
      (fun a => (hi a).trans (inMask_span a _))
    have hA := augmentation_eq_submoduleOfCodes M i hi
    have hAcard := card_of_codedSpan (binaryAugmentation finBlock M) (augmentationBasis i) hndA
      (fun a => by rw [hA,mem_submoduleOfCodes])
    rw [hMcard,hAcard]
    exact hcard
  | some a =>
    left
    rw [hs] at hc
    obtain ⟨ha,hw,hspan⟩ := hc
    let words := (orbitBasis a).2.map fun w => (w,(0 : Fin 1))
    apply generated_of_encoded_basis M hM (fun _ : Fin 1 => BitVec.ofFin a)
      (fun _ => (hi _).mpr ha) words
    · intro w hw'
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw'
      exact List.mem_filter.mpr ⟨List.mem_finRange _,List.all_eq_true.mp hw v hv⟩
    · intro b hb
      have hm := (hi b).mp hb
      rw [← hspan,inMask_span] at hm
      simpa only [words,List.map_map,Function.comp_def] using hm

private def seedPairMask (i : Fin 3) : BitVec 256 :=
  (headTwoMasks[i.val]'(by exact i.isLt)).1

private def seedPair (i : Fin 3) : Fin 2 → BitVec 8 :=
  ![![15,51], ![3,85], ![5,17]] i

private def seedPairWords (i : Fin 3) : List (Fin 128 × Fin 2) :=
  ![[(0,0), (1,0), (0,1)],
    [(0,0), (1,0), (6,0), (7,0), (0,1)],
    [(0,0), (1,0), (24,0), (40,0), (41,0), (73,0), (0,1)]] i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem seedPair_check : ∀ i : Fin 3,
    (∀ j : Fin 2, inMask (seedPairMask i) (seedPair i j) = true) ∧
    ((seedPairWords i).all fun w => blockWordMask.testBit w.1.val) = true ∧
    spanMask ((seedPairWords i).map fun w => actWord w.1 (seedPair i w.2)) = seedPairMask i := by
  decide +kernel

theorem generated_two (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable finBlock M) :
    Generated finBlock M 2 := by
  rcases generated_one_or_head_two M hM with h | h
  · exact h.mono hM (by decide)
  · obtain ⟨row,hrow,hm,_⟩ := exists_headTwoMasks M hM h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hrow
    let j : Fin 3 := ⟨i,hi⟩
    have hm' (a : BitVec 8) : vector a ∈ M ↔ inMask (seedPairMask j) a = true := by
      change vector a ∈ M ↔ inMask (headTwoMasks[i]'hi).1 a = true
      rw [he]
      exact hm a
    obtain ⟨hseed,hw,hspan⟩ := seedPair_check j
    apply generated_of_encoded_basis M hM (seedPair j)
      (fun q => (hm' _).mpr (hseed q)) (seedPairWords j)
    · intro w hw'
      exact List.mem_filter.mpr ⟨List.mem_finRange _,List.all_eq_true.mp hw w hw'⟩
    · intro b hb
      have hmask := (hm' b).mp hb
      rw [← hspan,inMask_span] at hmask
      exact hmask

end Erdos1162.ExtraspecialBinaryModule
end M335

section M339
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction

theorem extraspecial_k13_derived_center {I : Type} [Finite I] {H : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates H 2 (Fin 8)) (hH : IsPGroup 2 H)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock) (hrank : 6 ≤ Group.rank H)
    (hcard : Nat.card E.blockKernel = 32) :
    Nat.card (commutator H) = 16 ∧ Nat.card (Subgroup.center H) ≤ 2 := by
  let : IsPretransitive E.blockPerm.range (Fin 8) := by
    rw [htop]
    exact ⟨ExtraspecialBlock.finBlock_transitive⟩
  obtain ⟨hhead, _, hderived⟩ := E.extraspecial_rank_six_card_profile hH htop hrank
  let D := relativeBurnsideDenominator E.blockKernel
  have hDK : D ≤ E.blockKernel := relativeBurnsideDenominator_le _
  have hR : E.normalSpace D hDK =
      binaryAugmentation ExtraspecialBlock.finBlock (E.normalSpace E.blockKernel le_rfl) := by
    rw [← htop]
    exact E.normalSpace_relativeDenominator_eq_augmentation E.blockKernel le_rfl
  have hSize := D.relIndex_mul_card E.blockKernel
  rw [inf_eq_left.mpr hDK, hcard] at hSize
  change (relativeBurnsideDenominator E.blockKernel).relIndex E.blockKernel * Nat.card D = 32 at hSize
  rw [relativeBurnside_relIndex_eq_pow_normalGen hH, hhead] at hSize
  rw [← hR, E.card_normalSpace_eq D hDK] at hderived
  refine ⟨by omega, ?_⟩
  have hsmall : 16 * Nat.card ((⊥ : Subgroup H) ⊓ E.blockKernel : Subgroup H) < Nat.card E.blockKernel := by
    rw [bot_inf_eq, Subgroup.card_bot, hcard]
    decide
  have hCK := E.center_preimage_le_kernel_of_large_section hH (⊥ : Subgroup H) hsmall
  apply E.card_center_le_two_of_le_blockKernel
  intro u hu
  apply hCK
  let q := QuotientGroup.mk' (⊥ : Subgroup H)
  change q u ∈ Subgroup.center (H ⧸ (⊥ : Subgroup H))
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup H) y
  simpa only [map_mul] using congrArg q (Subgroup.mem_center_iff.mp hu v)

end Erdos1162.CyclicBlockCoordinates
end M339

section M343
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

def affinePerm (p : Perm I) (b : I → ZMod 2) : Perm X :=
  F.coordinateEquiv.permCongr ((binaryFibreShift b).trans (p.prodCongr (Equiv.refl (ZMod 2))))

theorem affinePerm_coordinateEquiv (p : Perm I) (b : I → ZMod 2) (i : I) (x : ZMod 2) :
    F.affinePerm p b (F.coordinateEquiv (i,x)) = F.coordinateEquiv (p i,x + b i) := by
  rw [affinePerm,Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.trans_apply,binaryFibreShift_apply]
  rfl

theorem affinePerm_blockPerm_displacement (u : U) :
    F.affinePerm (F.blockPerm u) (F.displacement u) = (u : Perm X) := by
  apply Equiv.ext
  intro y
  obtain ⟨⟨i,x⟩,rfl⟩ := F.coordinateEquiv.surjective y
  rw [F.affinePerm_coordinateEquiv,F.apply_coordinateEquiv]

theorem affinePerm_injective {p q : Perm I} {b d : I → ZMod 2}
    (h : F.affinePerm p b = F.affinePerm q d) : p=q ∧ b=d := by
  have hp : p=q := by
    apply Equiv.ext
    intro i
    let fibre (j : I) : Set X := Set.range fun x : ZMod 2 => F.coordinateEquiv (j,x)
    have image_fibre (r : Perm I) (c : I → ZMod 2) :
        F.affinePerm r c '' fibre i = fibre (r i) := by
      ext y
      constructor
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact ⟨x + c i,(F.affinePerm_coordinateEquiv r c i x).symm⟩
      · rintro ⟨x,rfl⟩
        refine ⟨F.coordinateEquiv (i,x - c i),⟨_,rfl⟩,?_⟩
        rw [F.affinePerm_coordinateEquiv,sub_add_cancel]
    have hf : fibre (p i) = fibre (q i) := by
      rw [← image_fibre p b,h,image_fibre q d]
    have hm : F.coordinateEquiv (p i,0) ∈ fibre (q i) := hf ▸ ⟨0,rfl⟩
    obtain ⟨x,hx⟩ := hm
    exact (congrArg Prod.fst (F.coordinateEquiv.injective hx)).symm
  subst q
  have hShift : binaryFibreShift b = binaryFibreShift d := by
    have h' := F.coordinateEquiv.permCongr.injective h
    change p.prodCongr (Equiv.refl (ZMod 2)) * binaryFibreShift b =
      p.prodCongr (Equiv.refl (ZMod 2)) * binaryFibreShift d at h'
    exact mul_left_cancel h'
  refine ⟨rfl,?_⟩
  funext i
  simpa only [binaryFibreShift_apply,zero_add] using
    congrArg (fun u : Perm (I × ZMod 2) => (u (i,0)).2) hShift

private theorem offset_inv_eq_zero {u : U} (h : F.displacement u = 0) : F.displacement u⁻¹ = 0 := by
  funext i
  simp only [F.displacement_inv,h,Pi.zero_apply,neg_zero]

theorem affinePerm_mem_iff_of_zeroLiftTop (hzero : F.zeroLiftTop = ⊤) (p : Perm I) (b : I → ZMod 2) :
    F.affinePerm p b ∈ U ↔ p ∈ F.blockPerm.range ∧ b ∈ F.normalSpace F.blockKernel le_rfl := by
  constructor
  · intro h
    let u : U := ⟨F.affinePerm p b,h⟩
    have hu : F.affinePerm (F.blockPerm u) (F.displacement u) = F.affinePerm p b :=
      F.affinePerm_blockPerm_displacement u
    obtain ⟨hp,hb⟩ := F.affinePerm_injective hu
    have hT : F.blockPerm.rangeRestrict u ∈ F.zeroLiftTop := by rw [hzero]; trivial
    obtain ⟨v,hv,hv0⟩ := hT
    have hVu : F.blockPerm v = F.blockPerm u := congrArg Subtype.val hv
    have hk : v⁻¹*u ∈ F.blockKernel := by rw [MonoidHom.mem_ker,map_mul,map_inv,hVu,inv_mul_cancel]
    refine ⟨⟨u,hp⟩,?_⟩
    change ∃ k : F.blockKernel, F.displacement k = b
    refine ⟨⟨v⁻¹*u,hk⟩,?_⟩
    funext i
    change F.displacement (v⁻¹*u) i = b i
    rw [F.displacement_mul,F.offset_inv_eq_zero hv0,hb]
    exact add_zero _
  · rintro ⟨hp,hb⟩
    let t : F.blockPerm.range := ⟨p,hp⟩
    have hT : t ∈ F.zeroLiftTop := by rw [hzero]; trivial
    obtain ⟨v,hv,hv0⟩ := hT
    change ∃ k : F.blockKernel, F.displacement k=b at hb
    obtain ⟨k,hk⟩ := hb
    have he : F.blockPerm (v*k) = p := by
      rw [map_mul,show F.blockPerm k = 1 from k.property,mul_one]
      exact congrArg Subtype.val hv
    have hOffset : F.displacement (v*k) = b := by
      funext i
      rw [F.displacement_mul,hv0]
      have he' : F.displacement k i = b i := congrFun hk i
      exact (add_zero _).trans he'
    rw [← he,← hOffset,F.affinePerm_blockPerm_displacement]
    exact (v*k).property

theorem exists_with_top_offset_of_zeroLiftTop (hzero : F.zeroLiftTop = ⊤)
    (p : Perm I) (hp : p ∈ F.blockPerm.range) (b : I → ZMod 2)
    (hb : b ∈ F.normalSpace F.blockKernel le_rfl) : ∃ u : U, F.blockPerm u = p ∧ F.displacement u = b := by
  let u : U := ⟨F.affinePerm p b,(F.affinePerm_mem_iff_of_zeroLiftTop hzero p b).mpr ⟨hp,hb⟩⟩
  exact ⟨u,F.affinePerm_injective (F.affinePerm_blockPerm_displacement u)⟩

end Erdos1162.CyclicBlockCoordinates
end M343
