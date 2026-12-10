import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Mathlib
import Mathlib.Analysis.Calculus.BumpFunction.Basic

section

namespace B33OriginalRowGrouping

open Finset ArithmeticFunction B33MixedConductorForm B33FrozenData
open B33FineAtCommonRectangle B33FirstCauchyFine B33MobiusNormalization B33MovingBoundaryMass
open B33CenteredMixed
open scoped Classical
noncomputable section

def actualE (n q : ℕ) : Finset ℕ :=
  (Ioc 0 (U n)).filter (fun e => B33LowConductorSum.cutoff n < q*e)

def rowLam (n g : ℕ) (E : ℕ → Finset ℕ) (q d : ℕ) : ℂ :=
  if g*d ∈ E q ∧ common n (g*d)=g then (moebius (g*d):ℂ) else 0

def fixedGSource (n q g : ℕ) (E : ℕ → Finset ℕ) (D : Finset ℕ)
    (H j k : ℕ) : ℂ :=
  ∑ e ∈ (E q).filter (fun e => common n e=g ∧ e/g ∈ D),
    (moebius e:ℂ)*B33CoarseRectangleGRH.fineAt n q e H j k

theorem actualE_subset (n q : ℕ) : actualE n q ⊆ Ioc 0 (U n) := filter_subset _ _

theorem rowLam_norm_le (n g : ℕ) (E : ℕ → Finset ℕ) (q d : ℕ) :
    ‖rowLam n g E q d‖ ≤ 1 := by
  unfold rowLam
  split
  · rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact B33Kernel.moebius_abs_le _
  · simp only [norm_zero,zero_le_one]

theorem rowLam_support {n g q d : ℕ} (E : ℕ → Finset ℕ)
    (h : rowLam n g E q d≠0) : g*d ∈ E q ∧ common n (g*d)=g := by
  by_contra hn
  exact h (by simp only [rowLam,hn,ite_false])

theorem common_reindex (n g : ℕ) (hg : 0 < g) (E D : Finset ℕ) (f : ℕ → ℂ) :
    (∑ e ∈ E.filter (fun e => common n e=g ∧ e/g ∈ D),f e)=
      ∑ d ∈ D.filter (fun d => g*d ∈ E ∧ common n (g*d)=g),f (g*d) := by
  apply sum_bij (fun e _ => e/g)
  · intro e he
    obtain ⟨heE,hge,hed⟩ := mem_filter.mp he
    have hd : g∣e := hge ▸ Nat.gcd_dvd_right n e
    have hh : g*(e/g)=e := Nat.mul_div_cancel' hd
    exact mem_filter.mpr ⟨hed,by simpa only [hh] using And.intro heE hge⟩
  · intro e he e' he' hh
    have hgE : g∣e := (mem_filter.mp he).2.1 ▸ Nat.gcd_dvd_right n e
    have hgE' : g∣e' := (mem_filter.mp he').2.1 ▸ Nat.gcd_dvd_right n e'
    calc
      e = g*(e/g) := (Nat.mul_div_cancel' hgE).symm
      _ = g*(e'/g) := congrArg (fun d => g*d) hh
      _ = e' := Nat.mul_div_cancel' hgE'
  · intro d hd
    obtain ⟨hdD,hdE,hdg⟩ := mem_filter.mp hd
    refine ⟨g*d,mem_filter.mpr ⟨hdE,hdg,?_⟩,?_⟩
    · simpa only [Nat.mul_div_cancel_left _ hg] using hdD
    · exact Nat.mul_div_cancel_left _ hg
  · intro e he
    have hd : g∣e := (mem_filter.mp he).2.1 ▸ Nat.gcd_dvd_right n e
    rw [Nat.mul_div_cancel' hd]

theorem sum_by_common (n q : ℕ) (hn : 0 < n) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (H j k : ℕ) :
    (∑ e ∈ E q,(moebius e:ℂ)*B33CoarseRectangleGRH.fineAt n q e H j k)=
      ∑ g ∈ n.divisors,fixedGSource n q g E (Ioc 0 (U n/g)) H j k := by
  have hmaps (e : ℕ) (_he : e ∈ E q) : common n e ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n e,hn.ne'⟩
  rw [←sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro g _
  unfold fixedGSource
  apply sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨he,hge⟩
    have heU := mem_Ioc.mp (hE he)
    have hg : 0 < g := hge ▸ Nat.gcd_pos_of_pos_right n heU.1
    have hd : g∣e := hge ▸ Nat.gcd_dvd_right n e
    exact ⟨he,hge,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd heU.1 hd) hg,
      Nat.div_le_div_right heU.2⟩⟩
  · rintro ⟨he,hge,_⟩
    exact ⟨he,hge⟩

theorem fixedGSource_eq_row (n q g : ℕ) (hn : 1 ≤ n) (hg : 0 < g)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (D : Finset ℕ) (H j k : ℕ) :
    fixedGSource n q g E D H j k=
      (tau g:ℂ)*∑ p ∈ primeBox n q H j k,(vonMangoldt p:ℂ)*
        fineRow D (cofactorBox n g H j k) g (U n) (fun _ => n/g) (rowLam n g E) (q,p) := by
  let T := D.filter (fun d => g*d ∈ E q ∧ common n (g*d)=g)
  have hrow (d : ℕ) (hd : d ∈ T) :
      (moebius (g*d):ℂ)*B33CoarseRectangleGRH.fineAt n q (g*d) H j k=
        (tau g:ℂ)*(moebius (g*d):ℂ)*
          (∑ p ∈ primeBox n q H j k,∑ u ∈ cofactorBox n g H j k,
            (vonMangoldt p:ℂ)*shortWeight (U n) g u*B33UnitFineReference.unitFine q d (n/g) p u) := by
    obtain ⟨_,hdE,hdg⟩ := mem_filter.mp hd
    rw [fineAt_normalized hn hq (hE hdE) hdg,Nat.mul_div_cancel_left _ hg]
    ring
  calc
    _ = ∑ d ∈ T,(moebius (g*d):ℂ)*B33CoarseRectangleGRH.fineAt n q (g*d) H j k :=
      common_reindex n g hg (E q) D _
    _ = (tau g:ℂ)*∑ d ∈ T,(moebius (g*d):ℂ)*
        (∑ p ∈ primeBox n q H j k,∑ u ∈ cofactorBox n g H j k,
          (vonMangoldt p:ℂ)*shortWeight (U n) g u*B33UnitFineReference.unitFine q d (n/g) p u) := by
      rw [mul_sum]
      exact sum_congr rfl (fun d hd => by rw [hrow d hd]; ring)
    _ = (tau g:ℂ)*∑ d ∈ D,rowLam n g E q d*
        (∑ p ∈ primeBox n q H j k,∑ u ∈ cofactorBox n g H j k,
          (vonMangoldt p:ℂ)*shortWeight (U n) g u*B33UnitFineReference.unitFine q d (n/g) p u) := by
      congr 1
      dsimp only [T]
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : g*d ∈ E q ∧ common n (g*d)=g <;> simp [rowLam,hd]
    _ = _ := by
      congr 1
      unfold fineRow
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro u _
      ring

theorem original_cell_by_common (n q : ℕ) (hn : 1 ≤ n)
    (hq : q ∈ smallPrimes n) (H j k : ℕ) :
    (∑ e ∈ actualE n q,(moebius e:ℂ)*B33CoarseRectangleGRH.fineAt n q e H j k)=
      ∑ g ∈ n.divisors,(tau g:ℂ)*
        ∑ p ∈ primeBox n q H j k,(vonMangoldt p:ℂ)*
          fineRow (Ioc 0 (U n/g)) (cofactorBox n g H j k) g (U n)
            (fun _ => n/g) (rowLam n g (actualE n)) (q,p) := by
  rw [sum_by_common n q (lt_of_lt_of_le Nat.zero_lt_one hn) (actualE n) (actualE_subset n q)]
  apply sum_congr rfl
  intro g hg
  exact fixedGSource_eq_row n q g hn (Nat.pos_of_mem_divisors hg) hq
    (actualE n) (actualE_subset n q) (Ioc 0 (U n/g)) H j k

theorem rowLam_common_le_U {n g q d : ℕ} (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (hd : 0 < d) (h : rowLam n g E q d≠0) : g ≤ U n := by
  have he := (rowLam_support E h).1
  exact (Nat.le_mul_of_pos_right g hd).trans (mem_Ioc.mp (hE he)).2

theorem rowLam_q_coprime {n g q d : ℕ} (hg : 0 < g)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (h : rowLam n g E q d≠0) : q.Coprime d := by
  obtain ⟨he,hge⟩ := rowLam_support E h
  have hh := B33CoarseRectangleGRH.small_factor_coprime hq (hE he)
  simpa only [hge,Nat.mul_div_cancel_left _ hg] using hh

theorem rowLam_target_coprime {n g q d : ℕ} (hg : 0 < g)
    (hqN : q.Coprime n) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (h : rowLam n g E q d≠0) :
    (n/g).Coprime (q*d) := by
  obtain ⟨he,hge⟩ := rowLam_support E h
  have hh := B33MixedConductorForm.residue_coprime hqN (mem_Ioc.mp (hE he)).1
  simpa only [residue,modulus,hge,Nat.mul_div_cancel_left _ hg] using hh

end
end B33OriginalRowGrouping

end

section

namespace B33FixedMajorant

open scoped SchwartzMap
noncomputable section

def bump : ContDiffBump (0:ℝ) := ⟨5,6,by norm_num,by norm_num⟩

def majorant : 𝓢(ℝ,ℂ) :=
  (bump.hasCompactSupport.comp_left (show Complex.ofRealCLM (0:ℝ)=0 by rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

theorem majorant_apply (x : ℝ) : majorant x=(bump x:ℂ) := rfl

theorem majorant_re_nonneg (x : ℝ) : 0≤(majorant x).re := by
  rw [majorant_apply,Complex.ofReal_re]
  exact bump.nonneg

theorem majorant_norm_le (x : ℝ) : ‖majorant x‖≤1 := by
  rw [majorant_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bump.nonneg]
  exact bump.le_one

theorem majorant_im (x : ℝ) : (majorant x).im=0 := by
  rw [majorant_apply,Complex.ofReal_im]

theorem majorant_one {x : ℝ} (hx₀ : 0≤x) (hx₄ : x≤4) : majorant x=1 := by
  have hm : x∈Metric.closedBall (0:ℝ) bump.rIn := by
    rw [Metric.mem_closedBall]
    change dist x 0 ≤ 5
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx₀]
    linarith
  rw [majorant_apply,bump.one_of_mem_closedBall hm,Complex.ofReal_one]

theorem majorant_zero {x : ℝ} (hx : 6≤|x|) : majorant x=0 := by
  have hz : bump x=0 := bump.zero_of_le_dist (by
    change 6 ≤ dist x 0
    simpa only [Real.dist_eq,sub_zero] using hx)
  rw [majorant_apply,hz,Complex.ofReal_zero]

theorem scaled_one {Y u : ℝ} (hY : 0<Y) (hu₀ : 0≤u) (hu₄ : u≤4*Y) :
    B33WindowDilation.window majorant Y hY u=1 := by
  rw [B33WindowDilation.window_apply]
  exact majorant_one (div_nonneg hu₀ hY.le) ((div_le_iff₀ hY).2 hu₄)

theorem scaled_zero {Y u : ℝ} (hY : 0<Y) (hu : 6*Y≤|u|) :
    B33WindowDilation.window majorant Y hY u=0 := by
  rw [B33WindowDilation.window_apply]
  apply majorant_zero
  rw [abs_div,abs_of_pos hY]
  exact (le_div_iff₀ hY).2 hu

theorem scaled_re_nonneg (Y : ℝ) (hY : 0<Y) (u : ℝ) :
    0≤(B33WindowDilation.window majorant Y hY u).re := by
  rw [B33WindowDilation.window_apply]
  exact majorant_re_nonneg _

theorem scaled_norm_le (Y : ℝ) (hY : 0<Y) (u : ℝ) :
    ‖B33WindowDilation.window majorant Y hY u‖≤1 := by
  rw [B33WindowDilation.window_apply]
  exact majorant_norm_le _

end
end B33FixedMajorant

end

section

namespace B33TwoStageCompletion

open Finset Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Classical
noncomputable section

theorem weil {c : ℕ} [NeZero c] (a : ZMod c) (b : ℤ) :
    ‖completeKloosterman c a b‖ ≤
      (c.divisors.card:ℝ)*Real.sqrt (c.gcd (a.val.gcd b.natAbs):ℕ)*Real.sqrt c := by
  have h := completeKloosterman_weil_of_primitive_prime_power (fun p k _ u v hprim => by
    by_cases hp : p=2
    · subst p
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        completeKloosterman_two_power_primitive_weil k u v hprim
    · exact completeKloosterman_odd_prime_power_primitive_weil p k hp u v hprim) c (a.val:ℤ) b
  simpa only [Int.natAbs_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] using h

def restrictedMoment {m n : ℕ} [NeZero n] [NeZero (m*n)] (h : m.Coprime n)
    (r : ZMod m) (l c : ℤ) : ℂ :=
  ∑ y : (ZMod n)ˣ,
    ZMod.stdAddChar ((c:ZMod n)*(↑y⁻¹:ZMod n))*
      ZMod.stdAddChar ((l:ZMod (m*n))*(ZMod.chineseRemainder h).symm (r,y.val))

theorem restrictedMoment_eq {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)] (h : m.Coprime n)
    (r : ZMod m) (l c : ℤ) :
    restrictedMoment h r l c =
      ZMod.stdAddChar (((l*m.gcdB n:ℤ):ZMod m)*r)*
        completeKloosterman n ((l*m.gcdA n:ℤ):ZMod n) c := by
  rw [restrictedMoment,completeKloosterman_eq_sum_units,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [stdAddChar_crt m n h]
  simp only [map_mul,map_intCast,RingEquiv.apply_symm_apply,Prod.fst_mul,Prod.snd_mul,
    Prod.fst_intCast,Prod.snd_intCast,Int.cast_mul,AddChar.map_add_eq_mul]
  ring_nf

private theorem linearLift {m r : ℕ} [NeZero m] [NeZero r]
    (c : ℤ) (x : ZMod (m*r)) :
    ZMod.stdAddChar ((c:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) x) =
      ZMod.stdAddChar (((r:ZMod (m*r))*(c:ZMod (m*r)))*x) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast,mul_assoc,←Int.cast_mul,←Int.cast_mul,stdAddChar_mul_modulus]

def completedMoment {m n r : ℕ} [NeZero n] [NeZero (m*n)] [NeZero (m*r)] (h : m.Coprime n)
    (b l₁ l₂ c₁ c₂ : ℤ) : ℂ :=
  ∑ x : (ZMod (m*r))ˣ,
    ZMod.stdAddChar ((l₁:ZMod (m*r))*x.val+(c₁:ZMod (m*r))*(↑x⁻¹:ZMod (m*r)))*
      restrictedMoment h ((b:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) x.val) l₂ c₂

theorem completedMoment_eq {m n r : ℕ} [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
    (h : m.Coprime n) (b l₁ l₂ c₁ c₂ : ℤ) :
    completedMoment (r:=r) h b l₁ l₂ c₁ c₂ =
      completeKloosterman (m*r) ((l₁+(r:ℤ)*l₂*m.gcdB n*b:ℤ):ZMod (m*r)) c₁*
        completeKloosterman n ((l₂*m.gcdA n:ℤ):ZMod n) c₂ := by
  rw [completedMoment,completeKloosterman_eq_sum_units,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [restrictedMoment_eq h]
  have hl :
      ZMod.stdAddChar (((l₂*m.gcdB n:ℤ):ZMod m)*
        ((b:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) x.val)) =
      ZMod.stdAddChar ((((r:ℤ)*l₂*m.gcdB n*b:ℤ):ZMod (m*r))*x.val) := by
    rw [←mul_assoc,←Int.cast_mul,linearLift]
    push_cast
    ring_nf
  rw [hl]
  simp only [Int.cast_add,add_mul,add_assoc,AddChar.map_add_eq_mul]
  ring

theorem completedMoment_weil {m n r : ℕ} [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
    (h : m.Coprime n) (b l₁ l₂ c₁ c₂ : ℤ) :
    ‖completedMoment (r:=r) h b l₁ l₂ c₁ c₂‖ ≤
      ((m*r).divisors.card:ℝ)*n.divisors.card*
        (Real.sqrt ((m*r).gcd c₁.natAbs:ℕ)*Real.sqrt (m*r:ℕ))*
        (Real.sqrt (n.gcd c₂.natAbs:ℕ)*Real.sqrt n) := by
  rw [completedMoment_eq,norm_mul]
  have hbound {c : ℕ} [NeZero c] (a : ZMod c) (d : ℤ) :
      ‖completeKloosterman c a d‖ ≤
        (c.divisors.card:ℝ)*Real.sqrt (c.gcd d.natAbs:ℕ)*Real.sqrt c := by
    apply (weil a d).trans
    gcongr
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos c))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
  apply (mul_le_mul (hbound _ _) (hbound _ _) (norm_nonneg _) (by positivity)).trans_eq
  ring

theorem completedMoment_gcd_product {m n r G : ℕ}
    [NeZero m] [NeZero n] [NeZero r] [NeZero (m*n)] [NeZero (m*r)]
    (h : m.Coprime n) (b l₁ l₂ c₁ c₂ : ℤ)
    (hg : (m*r).gcd c₁.natAbs*n.gcd c₂.natAbs≤G) :
    ‖completedMoment (r:=r) h b l₁ l₂ c₁ c₂‖ ≤
      ((m*r).divisors.card:ℝ)*n.divisors.card*
        Real.sqrt (m*r:ℕ)*Real.sqrt n*Real.sqrt G := by
  apply (completedMoment_weil h b l₁ l₂ c₁ c₂).trans
  calc
    _ = ((m*r).divisors.card:ℝ)*n.divisors.card*Real.sqrt (m*r:ℕ)*Real.sqrt n*
          Real.sqrt (((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ):ℝ) := by
      have he : Real.sqrt (((m*r).gcd c₁.natAbs*n.gcd c₂.natAbs:ℕ):ℝ) =
          Real.sqrt ((m*r).gcd c₁.natAbs:ℕ)*Real.sqrt (n.gcd c₂.natAbs:ℕ) := by
        rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
      rw [he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hg)) (by positivity)

end
end B33TwoStageCompletion

end

section

namespace B33TwoStagePoisson

open Real Finset B33TwoStageCompletion B33ProgressionPoisson
open scoped FourierTransform SchwartzMap
noncomputable section

private theorem fourier_class {m : ℕ} [NeZero m] (h : ℤ) (x : ZMod m) :
    fourier h (↑((x.val:ℝ)/m) : UnitAddCircle)=ZMod.stdAddChar ((h:ZMod m)*x) := by
  have hcast : (h:ZMod m)*x=((h*(x.val:ℤ):ℤ):ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [fourier_coe_apply,hcast,ZMod.stdAddChar_coe]
  push_cast
  ring_nf

def progression (f : 𝓢(ℝ, ℂ)) (m : ℕ) (x : ZMod m) : ℂ :=
  ∑' k : ℤ,f ((x.val:ℝ)+m*(k:ℝ))

private def leftPhase {m r : ℕ} [NeZero (m*r)] (c : ℤ) (x : (ZMod (m*r))ˣ) : ℂ :=
  ZMod.stdAddChar ((c:ZMod (m*r))*(↑x⁻¹:ZMod (m*r)))

private def rightPhase {n : ℕ} [NeZero n] (c : ℤ) (x : (ZMod n)ˣ) : ℂ :=
  ZMod.stdAddChar ((c:ZMod n)*(↑x⁻¹:ZMod n))

private def fibre {m n r : ℕ} (h : m.Coprime n) (b : ℤ)
    (x : (ZMod (m*r))ˣ) (y : (ZMod n)ˣ) : ZMod (m*n) :=
  (ZMod.chineseRemainder h).symm ((b:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) x.val,y.val)

theorem double_completion {m n r : ℕ} [NeZero n] [NeZero (m*r)] [NeZero (m*n)]
    (h : m.Coprime n) (b c₁ c₂ : ℤ) (f g : 𝓢(ℝ, ℂ)) :
    (∑ x : (ZMod (m*r))ˣ,∑ y : (ZMod n)ˣ,
      (leftPhase c₁ x*progression f (m*r) x.val)*rightPhase c₂ y*
        progression g (m*n) (fibre h b x y)) =
      ∑' l₂ : ℤ,frequency g ((m*n:ℕ):ℝ) l₂ *
        ∑' l₁ : ℤ,frequency f ((m*r:ℕ):ℝ) l₁ *
          completedMoment (r:=r) h b l₁ l₂ c₁ c₂ := by
  have hn : (0:ℝ)<(m*n:ℕ) := by exact_mod_cast NeZero.pos (m*n)
  have hr : (0:ℝ)<(m*r:ℕ) := by exact_mod_cast NeZero.pos (m*r)
  rw [←Fintype.sum_prod_type']
  unfold progression
  rw [weighted_completion univ g
    (fun a : (ZMod (m*r))ˣ × (ZMod n)ˣ => ((fibre h b a.1 a.2).val:ℝ))
    (fun a => (leftPhase c₁ a.1*
      (∑' k : ℤ,f ((a.1.val.val:ℝ)+((m*r:ℕ):ℝ)*(k:ℝ))))*rightPhase c₂ a.2)
    _ hn]
  apply tsum_congr
  intro l₂
  congr 1
  have hInner (x : (ZMod (m*r))ˣ) :
      (∑ y : (ZMod n)ˣ,rightPhase c₂ y*
        fourier l₂ (↑(((fibre h b x y).val:ℝ)/(m*n:ℕ)) : UnitAddCircle)) =
      restrictedMoment h ((b:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) x.val) l₂ c₂ := by
    simp only [fourier_class,rightPhase,fibre,restrictedMoment]
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,←mul_sum,hInner]
  have hReorder :
      (∑ x : (ZMod (m*r))ˣ,leftPhase c₁ x*
        ((∑' k : ℤ,f ((x.val.val:ℝ)+((m*r:ℕ):ℝ)*(k:ℝ)))*
          restrictedMoment h ((b:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) x.val) l₂ c₂)) =
      ∑ x : (ZMod (m*r))ˣ,(leftPhase c₁ x*
        restrictedMoment h ((b:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) x.val) l₂ c₂)*
        ∑' k : ℤ,f ((x.val.val:ℝ)+((m*r:ℕ):ℝ)*(k:ℝ)) := by
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hReorder,weighted_completion univ f (fun x : (ZMod (m*r))ˣ => (x.val.val:ℝ))
    (fun x => leftPhase c₁ x*
      restrictedMoment h ((b:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) x.val) l₂ c₂)
    _ hr]
  apply tsum_congr
  intro l₁
  congr 1
  unfold completedMoment leftPhase
  simp only [fourier_class,AddChar.map_add_eq_mul]
  exact sum_congr rfl (fun _ _ => by ring)

end
end B33TwoStagePoisson

end

section

namespace B33PhysicalPeriodization

open Finset
open scoped Classical
noncomputable section

def residueCarry (M : ℕ) [NeZero M] : ZMod M × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun p => (p.1.val:ℤ)+(M:ℤ)*p.2) (by
    constructor
    · rintro ⟨a,k⟩ ⟨b,l⟩ he
      have hab : a=b := by
        have hh := congrArg (fun z : ℤ => (z:ZMod M)) he
        simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
          ZMod.natCast_self,zero_mul,add_zero] using hh
      subst b
      have hm : (M:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
      have hkl : k=l := mul_left_cancel₀ hm (add_left_cancel he)
      exact congrArg (fun k : ℤ => (a,k)) hkl
    · intro z
      obtain ⟨k,hk⟩ := (ZMod.intCast_eq_iff M z (z:ZMod M)).1 rfl
      exact ⟨((z:ZMod M),k),hk.symm⟩)

theorem residueCarry_apply (M : ℕ) [NeZero M] (a : ZMod M) (k : ℤ) :
    residueCarry M (a,k)=(a.val:ℤ)+(M:ℤ)*k := rfl

def period (f : ℤ → ℂ) (M : ℕ) (a : ZMod M) : ℂ :=
  ∑' k : ℤ,f ((a.val:ℤ)+(M:ℤ)*k)

theorem residue_formula (M : ℕ) [NeZero M] (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) (K : ZMod M → ℂ) :
    (∑' u : ℤ,K (u:ZMod M)*f u)=∑ a : ZMod M,K a*period f M a := by
  let E := residueCarry M
  have hs : Summable (fun u : ℤ => K (u:ZMod M)*f u) := by
    apply summable_of_hasFiniteSupport
    exact hf.subset (Function.support_mul_subset_right _ _)
  have hE : Summable (fun p : ZMod M × ℤ => K ((E p:ℤ):ZMod M)*f (E p)) :=
    hs.comp_injective E.injective
  calc
    _ = ∑' p : ZMod M × ℤ,K ((E p:ℤ):ZMod M)*f (E p) :=
      (E.tsum_eq (fun u : ℤ => K (u:ZMod M)*f u)).symm
    _ = ∑ a : ZMod M,∑' k : ℤ,K a*f ((a.val:ℤ)+(M:ℤ)*k) := by
      rw [hE.tsum_prod,tsum_fintype]
      apply sum_congr rfl
      intro a _
      apply tsum_congr
      intro k
      simp only [E,residueCarry_apply,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero]
    _ = _ := by simp only [period,tsum_mul_left]

theorem pair_residue_formula (M N : ℕ) [NeZero M] [NeZero N]
    (f g : ℤ → ℂ) (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (K : ZMod M → ZMod N → ℂ) :
    (∑' u : ℤ,f u*(∑' w : ℤ,K (u:ZMod M) (w:ZMod N)*g w)) =
      ∑ a : ZMod M,∑ b : ZMod N,K a b*period f M a*period g N b := by
  simp_rw [residue_formula N g hg]
  simp_rw [Finset.mul_sum]
  have hu (b : ZMod N) : Summable (fun u : ℤ => f u*(K (u:ZMod M) b*period g N b)) := by
    apply summable_of_hasFiniteSupport
    exact hf.subset (Function.support_mul_subset_left _ _)
  rw [Summable.tsum_finsetSum (fun b _ => hu b)]
  have he (b : ZMod N) :
      (∑' u : ℤ,f u*(K (u:ZMod M) b*period g N b)) =
        ∑ a : ZMod M,K a b*period f M a*period g N b := by
    calc
      _ = (∑' u : ℤ,K (u:ZMod M) b*f u)*period g N b := by
        rw [←tsum_mul_right]
        apply tsum_congr
        intro u
        ring
      _ = _ := by rw [residue_formula M f hf (fun a => K a b),Finset.sum_mul]
  simp_rw [he]
  exact sum_comm

theorem majorant_finite_support (Y : ℝ) (hY : 0 < Y) :
    (Function.support (fun u : ℤ => B33WindowDilation.window B33FixedMajorant.majorant Y hY (u:ℝ))).Finite := by
  let A : ℤ := ⌈6*Y⌉
  apply (Set.finite_Icc (-A) A).subset
  intro u hu
  have hu₀ : B33WindowDilation.window B33FixedMajorant.majorant Y hY (u:ℝ) ≠ 0 := hu
  have ha : |(u:ℝ)| < 6*Y := lt_of_not_ge (fun he => hu₀ (B33FixedMajorant.scaled_zero hY he))
  have hA : 6*Y ≤ (A:ℝ) := Int.le_ceil _
  have hb := (abs_lt.mp ha)
  constructor
  · exact_mod_cast (show -(A:ℝ) ≤ (u:ℝ) by linarith only [hb.1,hA])
  · exact_mod_cast (show (u:ℝ) ≤ (A:ℝ) by linarith only [hb.2,hA])

theorem period_schwartz (f : SchwartzMap ℝ ℂ) (M : ℕ) (a : ZMod M) :
    period (fun u : ℤ => f (u:ℝ)) M a=B33TwoStagePoisson.progression f M a := by
  unfold period B33TwoStagePoisson.progression
  apply tsum_congr
  intro k
  push_cast <;> rfl

end
end B33PhysicalPeriodization

end

section

namespace B33PhysicalCRTCompletion

open Finset B33PhysicalPeriodization
open scoped Classical SchwartzMap
noncomputable section

theorem unit_mul_moduli (u : ℤ) (a b : ℕ) :
    IsUnit (u:ZMod (a*b)) ↔ IsUnit (u:ZMod a) ∧ IsUnit (u:ZMod b) := by
  simp only [ZMod.isUnit_intCast_iff_isCoprime,Nat.cast_mul,IsCoprime.mul_left_iff]

theorem label_unit_mask (u : ℤ) (m t t' : ℕ) :
    (IsUnit (u:ZMod (m*t)) ∧ IsUnit (u:ZMod (m*t'))) ↔
      IsUnit (u:ZMod (m*(t*t'))) := by
  simp only [unit_mul_moduli]
  tauto

theorem actual_pair_mask (u w κ : ℤ) (m t t' v v' : ℕ)
    (hκ : IsUnit (κ:ZMod m)) :
    ((IsUnit (u:ZMod (m*t)) ∧ IsUnit (u:ZMod (m*t'))) ∧
      (IsUnit (w:ZMod (m*v)) ∧ IsUnit (w:ZMod (m*v'))) ∧
      (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)) ↔
      IsUnit (u:ZMod (m*(t*t'))) ∧ IsUnit (w:ZMod (v*v')) ∧
        (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) := by
  rw [label_unit_mask,label_unit_mask]
  constructor
  · rintro ⟨hu,hw,hc⟩
    exact ⟨hu,((unit_mul_moduli w m (v*v')).1 hw).2,hc⟩
  · rintro ⟨hu,hw,hc⟩
    have hum : IsUnit (u:ZMod m) := ((unit_mul_moduli u m (t*t')).1 hu).1
    have hwm : IsUnit (w:ZMod m) := by rw [hc]; exact hκ.mul hum
    exact ⟨hu,(unit_mul_moduli w m (v*v')).2 ⟨hwm,hw⟩,hc⟩

def fibre {m n r : ℕ} (h : m.Coprime n) (κ : ℤ)
    (a : ZMod (m*r)) (b : ZMod n) : ZMod (m*n) :=
  (ZMod.chineseRemainder h).symm
    ((κ:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) a,b)

def inversePhase (M : ℕ) [NeZero M] (c : ℤ) (a : ZMod M) : ℂ :=
  ZMod.stdAddChar ((c:ZMod M)*a⁻¹)

def kernel {m n r : ℕ} [NeZero n] [NeZero (m*r)] (h : m.Coprime n)
    (κ c₁ c₂ : ℤ) (a : ZMod (m*r)) (b : ZMod (m*n)) : ℂ :=
  if IsUnit a ∧ IsUnit ((ZMod.chineseRemainder h b).2) ∧
      (ZMod.chineseRemainder h b).1=
        (κ:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) a then
    inversePhase (m*r) c₁ a*inversePhase n c₂ (ZMod.chineseRemainder h b).2
  else 0

theorem kernel_int {m n r : ℕ} [NeZero n] [NeZero (m*r)] (h : m.Coprime n)
    (κ c₁ c₂ u w : ℤ) :
    kernel (r:=r) h κ c₁ c₂ (u:ZMod (m*r)) (w:ZMod (m*n)) =
      if IsUnit (u:ZMod (m*r)) ∧ IsUnit (w:ZMod n) ∧
          (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then
        inversePhase (m*r) c₁ (u:ZMod (m*r))*inversePhase n c₂ (w:ZMod n)
      else 0 := by
  simp only [kernel,map_intCast,Prod.fst_intCast,Prod.snd_intCast]

theorem sum_over_units (N : ℕ) [NeZero N] (F : ZMod N → ℂ) :
    (∑ a : ZMod N,if IsUnit a then F a else 0)=∑ u : (ZMod N)ˣ,F u.val := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun u _ => u.val)
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
  · intro u _ v _ huv
    exact Units.ext huv
  · intro a ha
    obtain ⟨u,hu⟩ := (mem_filter.mp ha).2
    exact ⟨u,mem_univ _,hu⟩
  · intro u _
    rfl

theorem restricted_residue_sum {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (a : ZMod m) (F : ZMod (m*n) → ℂ) :
    (∑ b : ZMod (m*n),if IsUnit (ZMod.chineseRemainder h b).2 ∧
        (ZMod.chineseRemainder h b).1=a then F b else 0) =
      ∑ y : (ZMod n)ˣ,F ((ZMod.chineseRemainder h).symm (a,y.val)) := by
  calc
    _ = ∑ z : ZMod m × ZMod n,if IsUnit z.2 ∧ z.1=a then
        F ((ZMod.chineseRemainder h).symm z) else 0 := by
      have he : (∑ z : ZMod m × ZMod n,
          if IsUnit (ZMod.chineseRemainder h ((ZMod.chineseRemainder h).symm z)).2 ∧
              (ZMod.chineseRemainder h ((ZMod.chineseRemainder h).symm z)).1=a then
            F ((ZMod.chineseRemainder h).symm z) else 0) =
          ∑ b : ZMod (m*n),if IsUnit (ZMod.chineseRemainder h b).2 ∧
            (ZMod.chineseRemainder h b).1=a then F b else 0 :=
        (ZMod.chineseRemainder h).symm.toEquiv.sum_comp
          (fun b : ZMod (m*n) => if IsUnit (ZMod.chineseRemainder h b).2 ∧
            (ZMod.chineseRemainder h b).1=a then F b else 0)
      simp only [RingEquiv.apply_symm_apply] at he
      exact he.symm
    _ = ∑ y : ZMod n,if IsUnit y then F ((ZMod.chineseRemainder h).symm (a,y)) else 0 := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply sum_congr rfl
      intro y _
      by_cases hy : IsUnit y <;> simp [hy]
    _ = _ := sum_over_units n _

theorem finite_kernel_formula {m n r : ℕ} [NeZero m] [NeZero n] [NeZero r]
    [NeZero (m*r)] [NeZero (m*n)] (h : m.Coprime n) (κ c₁ c₂ : ℤ)
    (F : ZMod (m*r) → ℂ) (G : ZMod (m*n) → ℂ) :
    (∑ a : ZMod (m*r),∑ b : ZMod (m*n),kernel h κ c₁ c₂ a b*F a*G b) =
      ∑ x : (ZMod (m*r))ˣ,∑ y : (ZMod n)ˣ,
        (inversePhase (m*r) c₁ x.val*F x.val)*inversePhase n c₂ y.val*
          G (fibre h κ x.val y.val) := by
  have hrow (a : ZMod (m*r)) :
      (∑ b : ZMod (m*n),kernel h κ c₁ c₂ a b*F a*G b) =
        if IsUnit a then (inversePhase (m*r) c₁ a*F a)*
          (∑ y : (ZMod n)ˣ,inversePhase n c₂ y.val*G (fibre h κ a y.val)) else 0 := by
    by_cases ha : IsUnit a
    · rw [if_pos ha]
      have hp (b : ZMod (m*n)) : kernel h κ c₁ c₂ a b*F a*G b =
          (inversePhase (m*r) c₁ a*F a)*
            (if IsUnit (ZMod.chineseRemainder h b).2 ∧
              (ZMod.chineseRemainder h b).1=
                (κ:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) a then
              inversePhase n c₂ (ZMod.chineseRemainder h b).2*G b else 0) := by
        by_cases hb : IsUnit (ZMod.chineseRemainder h b).2 ∧
            (ZMod.chineseRemainder h b).1=
              (κ:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) a
        · simp only [kernel,ha,true_and,hb,ite_true]
          ring
        · simp only [kernel,ha,true_and,hb,ite_false,zero_mul,mul_zero]
      simp_rw [hp]
      rw [←mul_sum]
      rw [restricted_residue_sum h
        ((κ:ZMod m)*ZMod.castHom (dvd_mul_right m r) (ZMod m) a)
        (fun b => inversePhase n c₂ (ZMod.chineseRemainder h b).2*G b)]
      simp only [fibre,RingEquiv.apply_symm_apply]
    · simp only [ha,ite_false,kernel,false_and,mul_zero,zero_mul,sum_const_zero]
  simp_rw [hrow]
  rw [sum_over_units]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

def physicalMoment {m n r : ℕ} [NeZero n] [NeZero (m*r)] (h : m.Coprime n)
    (κ c₁ c₂ : ℤ) (f g : ℤ → ℂ) : ℂ :=
  ∑' u : ℤ,f u*(∑' w : ℤ,kernel (r:=r) h κ c₁ c₂
    (u:ZMod (m*r)) (w:ZMod (m*n))*g w)

theorem physical_double_completion {m n r : ℕ} [NeZero m] [NeZero n] [NeZero r]
    [NeZero (m*r)] [NeZero (m*n)] (h : m.Coprime n) (κ c₁ c₂ : ℤ)
    (f g : SchwartzMap ℝ ℂ)
    (hf : (Function.support (fun u : ℤ => f (u:ℝ))).Finite)
    (hg : (Function.support (fun w : ℤ => g (w:ℝ))).Finite) :
    physicalMoment (r:=r) h κ c₁ c₂ (fun u => f (u:ℝ)) (fun w => g (w:ℝ)) =
      ∑' l₂ : ℤ,B33ProgressionPoisson.frequency g ((m*n:ℕ):ℝ) l₂*
        ∑' l₁ : ℤ,B33ProgressionPoisson.frequency f ((m*r:ℕ):ℝ) l₁*
          B33TwoStageCompletion.completedMoment (r:=r) h κ l₁ l₂ c₁ c₂ := by
  unfold physicalMoment
  rw [pair_residue_formula _ _ _ _ hf hg,finite_kernel_formula]
  simp only [period_schwartz]
  have he := B33TwoStagePoisson.double_completion (r:=r) h κ c₁ c₂ f g
  convert he using 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [inversePhase,ZMod.inv_coe_unit,fibre] <;> rfl

end
end B33PhysicalCRTCompletion

end

section

namespace B33CompletedPhaseGcd

private theorem gcd_congr {D E : ℤ} (c : ℕ) (h : (c:ℤ)∣D-E) :
    Int.gcd D c=Int.gcd E c := by
  suffices H : ∀ A B : ℤ,(c:ℤ)∣A-B → Int.gcd A c∣Int.gcd B c by
    exact Nat.dvd_antisymm (H D E h) (H E D (by simpa only [neg_sub] using Int.dvd_neg.mpr h))
  intro A B hAB
  have hc := Int.gcd_dvd_right A (c:ℤ)
  have ha := Int.gcd_dvd_left A (c:ℤ)
  have hb := dvd_sub ha (hc.trans hAB)
  rw [sub_sub_cancel] at hb
  exact Int.dvd_gcd hb hc

theorem gcd_cancel_unit (a h : ℤ) (x : ℕ) (ha : IsCoprime (x:ℤ) a) :
    Int.gcd (a*h) x=Int.gcd h x := by
  obtain ⟨u,v,hu⟩ := ha
  let k := Int.gcd (a*h) (x:ℤ)
  have hc : (k:ℤ)∣(x:ℤ) := Int.gcd_dvd_right _ _
  have ha' : (k:ℤ)∣a*h := Int.gcd_dvd_left _ _
  have hh : (k:ℤ)∣h := by
    have he : u*(x:ℤ)*h+v*(a*h)=h := by linear_combination h*hu
    rw [←he]
    exact dvd_add ((hc.mul_left u).mul_right h) (ha'.mul_left v)
  exact Nat.dvd_antisymm (Int.dvd_gcd hh hc)
    (Int.dvd_gcd ((Int.gcd_dvd_left h (x:ℤ)).mul_left a) (Int.gcd_dvd_right h (x:ℤ)))

theorem gcd_product_dvd (a b c : ℕ) : a.gcd (b*c)∣a.gcd b*a.gcd c := by
  let z := a.gcd (b*c)
  have h : z∣z.gcd b*z.gcd c := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right a _)
  refine h.trans (Nat.mul_dvd_mul ?_ ?_) <;>
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left a _)) (Nat.gcd_dvd_right _ _)

private theorem reduced_gcd_dvd (x y : ℕ) (a b h h' : ℤ)
    (ha : IsCoprime (x:ℤ) (a*(y:ℤ))) (hb : IsCoprime (y:ℤ) (b*(x:ℤ))) :
    Int.gcd (a*h*y-b*h'*x) (x*y:ℕ) ∣ Int.gcd h x*Int.gcd h' y := by
  let D : ℤ := a*h*y-b*h'*x
  have hx : Int.gcd D x = Int.gcd h x := calc
    _ = Int.gcd ((a*(y:ℤ))*h) x := by
      apply gcd_congr
      use -(b*h')
      dsimp only [D]
      ring
    _ = _ := gcd_cancel_unit _ _ _ ha
  have hy : Int.gcd D y = Int.gcd h' y := calc
    _ = Int.gcd ((-(b*(x:ℤ)))*h') y := by
      apply gcd_congr
      use a*h
      dsimp only [D]
      ring
    _ = _ := gcd_cancel_unit _ _ _ hb.neg_right
  rw [←hx,←hy]
  simpa only [Int.gcd_def,Int.natAbs_natCast] using gcd_product_dvd D.natAbs x y

theorem repeated_short_factor_dvd (s x y : ℕ) (a b h h' : ℤ)
    (ha : IsCoprime (x:ℤ) (a*(y:ℤ))) (hb : IsCoprime (y:ℤ) (b*(x:ℤ))) :
    Int.gcd (a*h*(s*y:ℕ)-b*h'*(s*x:ℕ)) ((s*x)*(s*y):ℕ) ∣
      s^2*(Int.gcd h x*Int.gcd h' y) := by
  let D : ℤ := a*h*y-b*h'*x
  have hD : a*h*(s*y:ℕ)-b*h'*(s*x:ℕ)=(s:ℤ)*D := by
    dsimp only [D]
    push_cast
    ring
  have hNat : s*x*(s*y)=s*(s*(x*y)) := by ring
  rw [hD,hNat]
  change ((s:ℤ)*D).natAbs.gcd ((↑(s*(s*(x*y))):ℤ).natAbs) ∣ _
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.gcd_mul_left]
  have hdvd : D.natAbs.gcd (s*(x*y))∣s*(Int.gcd h x*Int.gcd h' y) :=
    (gcd_product_dvd D.natAbs s (x*y)).trans
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (reduced_gcd_dvd x y a b h h' ha hb))
  simpa only [pow_two,mul_assoc] using Nat.mul_dvd_mul_left s hdvd

theorem coefficient_gcd_dvd (t v : ℕ) (a b h h' : ℤ)
    (ht : 0<t) (ha : IsCoprime (t:ℤ) a) (hb : IsCoprime (v:ℤ) b) :
    Int.gcd (a*h*v-b*h'*t) (t*v:ℕ) ∣
      (t.gcd v)^2*(Int.gcd h t*Int.gcd h' v) := by
  let s := t.gcd v
  let x := t/s
  let y := v/s
  have hs₁ : s*x=t := Nat.mul_div_cancel' (Nat.gcd_dvd_left t v)
  have hs₂ : s*y=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right t v)
  have hxt : x∣t := ⟨s,by rw [mul_comm,hs₁]⟩
  have hyv : y∣v := ⟨s,by rw [mul_comm,hs₂]⟩
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v ht)
  have hx : IsCoprime (x:ℤ) (a*(y:ℤ)) :=
    (ha.of_isCoprime_of_dvd_left (by exact_mod_cast hxt)).mul_right hxy.isCoprime
  have hy : IsCoprime (y:ℤ) (b*(x:ℤ)) :=
    (hb.of_isCoprime_of_dvd_left (by exact_mod_cast hyv)).mul_right hxy.symm.isCoprime
  have hsmall := repeated_short_factor_dvd s x y a b h h' hx hy
  rw [hs₁,hs₂] at hsmall
  have hd₁ : Int.gcd h x ∣ Int.gcd h t :=
    Int.dvd_gcd (Int.gcd_dvd_left _ _) ((Int.gcd_dvd_right _ _).trans (by exact_mod_cast hxt))
  have hd₂ : Int.gcd h' y ∣ Int.gcd h' v :=
    Int.dvd_gcd (Int.gcd_dvd_left _ _) ((Int.gcd_dvd_right _ _).trans (by exact_mod_cast hyv))
  exact hsmall.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hd₁ hd₂))

end B33CompletedPhaseGcd

end

section

namespace B33CompletedPhaseArithmetic

theorem crt_phase {m n r s p j k h : ℤ} (hm : m≠0) (hn : n≠0)
    (hmn : IsCoprime m n)
    (hr : p ≡ r [ZMOD m]) (hs : p ≡ s [ZMOD n])
    (hj : n*j ≡ 1 [ZMOD m]) (hk : m*k ≡ 1 [ZMOD n]) :
    ∃ z : ℤ, (h:ℚ)*p/((m:ℚ)*n) =
      (h:ℚ)*r*j/(m:ℚ)+(h:ℚ)*s*k/(n:ℚ)+z := by
  let w := r*j*n+s*k*m
  have hwm : w ≡ r [ZMOD m] := by
    have h₀ : s*k*m ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.2 (dvd_mul_left m (s*k))
    simpa only [w,mul_assoc,mul_comm j n,mul_one,add_zero] using (hj.mul_left r).add h₀
  have hwn : w ≡ s [ZMOD n] := by
    have h₀ : r*j*n ≡ 0 [ZMOD n] := Int.modEq_zero_iff_dvd.2 (dvd_mul_left n (r*j))
    simpa only [w,mul_assoc,mul_comm k m,mul_one,zero_add] using h₀.add (hk.mul_left s)
  obtain ⟨z,hz⟩ := hmn.mul_dvd
    (Int.modEq_iff_dvd.1 (hwm.trans hr.symm)) (Int.modEq_iff_dvd.1 (hwn.trans hs.symm))
  refine ⟨h*z,?_⟩
  have hz' : (p:ℚ)-((r:ℚ)*j*n+s*k*m)= (m:ℚ)*n*z := by
    exact_mod_cast hz
  have hm' : (m:ℚ)≠0 := by exact_mod_cast hm
  have hn' : (n:ℚ)≠0 := by exact_mod_cast hn
  push_cast
  field_simp
  linear_combination (h:ℚ)*hz'

def determinant (h h' t v t' v' : ℤ) : ℤ :=
  h*t'*v'-h'*t*v

theorem abs_determinant_le {h h' t v t' v' H T : ℤ}
    (hh : |h|≤H) (hh' : |h'|≤H)
    (ht : |t|≤T) (hv : |v|≤T) (ht' : |t'|≤T) (hv' : |v'|≤T) :
    |determinant h h' t v t' v'|≤2*H*T^2 := by
  have hH : 0≤H := (abs_nonneg h).trans hh
  have hT : 0≤T := (abs_nonneg t).trans ht
  unfold determinant
  apply (abs_sub_le (h*t'*v') 0 (h'*t*v)).trans
  simp only [sub_zero,zero_sub,abs_neg]
  simp only [abs_mul]
  have h₁ : |h| * |t'| * |v'|≤H*T*T := by gcongr
  have h₂ : |h'| * |t| * |v|≤H*T*T := by gcongr
  convert add_le_add h₁ h₂ using 1 <;> ring

theorem large_prime_detector {q a a' b h h' t v t' v' : ℤ}
    (hq : 0<q) (ha : IsCoprime q a) (hb : IsCoprime q b)
    (haa : a ≡ a' [ZMOD q])
    (hsize : |determinant h h' t v t' v'|<q) :
    q ∣ (a*h*t'*v'-a'*h'*t*v)*b ↔ determinant h h' t v t' v'=0 := by
  let D := determinant h h' t v t' v'
  have hmod : (a*h*t'*v'-a'*h'*t*v)*b ≡ D*(a*b) [ZMOD q] := by
    unfold D determinant
    have h₁ := (haa.symm.mul_right h').mul_right t |>.mul_right v
    convert (((Int.ModEq.refl (a*h*t'*v')).sub h₁).mul_right b) using 1 <;> ring
  have hh : q ∣ (a*h*t'*v'-a'*h'*t*v)*b ↔ q ∣ D*(a*b) := by
    simp only [←Int.modEq_zero_iff_dvd]
    exact ⟨fun h => hmod.symm.trans h,fun h => hmod.trans h⟩
  rw [hh]
  constructor
  · intro h
    have hd : q∣D := (ha.mul_right hb).dvd_of_dvd_mul_right h
    obtain ⟨j,hj⟩ := hd
    change |D|<q at hsize
    rw [hj,abs_mul,abs_of_pos hq] at hsize
    have hj₀ : j=0 := by
      by_contra hn
      have hpos : 0 < |j| := abs_pos.mpr hn
      have h₁ : 1 ≤ |j| := by omega
      exact (not_le_of_gt hsize) (le_mul_of_one_le_right hq.le h₁)
    change D=0
    rw [hj,hj₀,mul_zero]
  · intro h
    simp [D,h]

end B33CompletedPhaseArithmetic

end

section

namespace B33EffectiveCRT

open B33CompletedPhaseGcd B33CompletedPhaseArithmetic

def leftCoefficient (A A' h h' : ℤ) (t t' : ℕ) : ℤ :=
  A*h*(t':ℤ)-A'*h'*(t:ℤ)

private theorem prime_gcd {q : ℕ} (hq : q.Prime) {z : ℤ}
    (hz : ¬(q:ℤ)∣z) : Int.gcd z q=1 := by
  have hd : Int.gcd z q∣q := by exact_mod_cast Int.gcd_dvd_right z (q:ℤ)
  rcases (Nat.dvd_prime hq).mp hd with h₁ | h₂
  · exact h₁
  · have hg := Int.gcd_dvd_left z (q:ℤ)
    rw [h₂] at hg
    exact (hz hg).elim

theorem effective_prime_detector {q t v t' v' : ℕ} {A A' a a' h h' : ℤ}
    (hq : 0<q) (ha : IsCoprime (q:ℤ) a)
    (haa : a ≡ a' [ZMOD (q:ℤ)])
    (hA : A*(v:ℤ) ≡ a [ZMOD (q:ℤ)])
    (hA' : A'*(v':ℤ) ≡ a' [ZMOD (q:ℤ)])
    (hsize : |determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ)| < (q:ℤ))
    (hneq : determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ) ≠ 0) :
    ¬(q:ℤ)∣leftCoefficient A A' h h' t t' := by
  intro hd
  have hm : leftCoefficient A A' h h' t t'*(v:ℤ)*v' ≡
      a*h*(t':ℤ)*v'-a'*h'*(t:ℤ)*v [ZMOD (q:ℤ)] := by
    convert ((hA.mul_right (h*(t':ℤ)*v')).sub
      (hA'.mul_right (h'*(t:ℤ)*v))) using 1 <;>
      (try dsimp only [leftCoefficient]) <;> ring
  have hdiv : (q:ℤ)∣a*h*(t':ℤ)*v'-a'*h'*(t:ℤ)*v := by
    apply Int.modEq_zero_iff_dvd.1
    exact hm.symm.trans (Int.modEq_zero_iff_dvd.2 ((hd.mul_right _).mul_right _))
  have hOne : IsCoprime (q:ℤ) (1:ℤ) := ⟨0,1,by simp⟩
  exact hneq ((large_prime_detector (b:=1) (by exact_mod_cast hq) ha hOne haa hsize).mp
    (by simpa only [mul_one] using hdiv))

private theorem local_factors {h : ℤ} {t v : ℕ} (htv : t.Coprime v) :
    Int.gcd h t*Int.gcd h v∣Int.gcd h (t*v:ℕ) := by
  change h.natAbs.gcd t*h.natAbs.gcd v∣h.natAbs.gcd (t*v)
  exact Nat.dvd_gcd
    ((htv.gcd_both _ _).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

theorem effective_gcd_product_dvd {q S t v t' v' : ℕ}
    {A A' B B' a a' h h' z₁ z₂ : ℤ}
    (hq : q.Prime) (ht : 0<t) (hv : 0<v)
    (htv : t.Coprime v) (ht'v' : t'.Coprime v')
    (hAt : IsCoprime (t:ℤ) A) (hAt' : IsCoprime (t':ℤ) A')
    (hBv : IsCoprime (v:ℤ) B) (hBv' : IsCoprime (v':ℤ) B')
    (ha : IsCoprime (q:ℤ) a) (haa : a ≡ a' [ZMOD (q:ℤ)])
    (hA : A*(v:ℤ) ≡ a [ZMOD (q:ℤ)])
    (hA' : A'*(v':ℤ) ≡ a' [ZMOD (q:ℤ)])
    (hz₁ : IsCoprime (((q*S)*(t*t'):ℕ):ℤ) z₁)
    (hz₂ : IsCoprime ((v*v':ℕ):ℤ) z₂)
    (hsize : |determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ)| < (q:ℤ))
    (hneq : determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ) ≠ 0) :
    Int.gcd (z₁*leftCoefficient A A' h h' t t') ((q*S)*(t*t'):ℕ)*
      Int.gcd (z₂*leftCoefficient B B' h h' v v') (v*v':ℕ) ∣
        S*((t*v).gcd (t'*v'))^2*(Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ)) := by
  let D₁ := leftCoefficient A A' h h' t t'
  let D₂ := leftCoefficient B B' h h' v v'
  have hqD : Int.gcd D₁ q=1 :=
    prime_gcd hq (effective_prime_detector hq.pos ha haa hA hA' hsize hneq)
  have hshort₁ : Int.gcd D₁ (t*t':ℕ) ∣
      (t.gcd t')^2*(Int.gcd h t*Int.gcd h' t') :=
    coefficient_gcd_dvd t t' A A' h h' ht hAt hAt'
  have hshort₂ : Int.gcd D₂ (v*v':ℕ) ∣
      (v.gcd v')^2*(Int.gcd h v*Int.gcd h' v') :=
    coefficient_gcd_dvd v v' B B' h h' hv hBv hBv'
  have hdiv : Int.gcd D₁ ((q*S)*(t*t'):ℕ) ∣ S*Int.gcd D₁ (t*t':ℕ) := by
    change D₁.natAbs.gcd ((q*S)*(t*t')) ∣ S*D₁.natAbs.gcd (t*t')
    apply (gcd_product_dvd _ _ _).trans
    apply Nat.mul_dvd_mul_right
    have hd := gcd_product_dvd D₁.natAbs q S
    change D₁.natAbs.gcd q=1 at hqD
    rw [hqD,one_mul] at hd
    exact hd.trans (Nat.gcd_dvd_right _ _)
  have hg : t.gcd t'*v.gcd v'∣(t*v).gcd (t'*v') :=
    Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  change Int.gcd (z₁*D₁) ((q*S)*(t*t'):ℕ)*Int.gcd (z₂*D₂) (v*v':ℕ) ∣ _
  rw [gcd_cancel_unit _ _ _ hz₁,gcd_cancel_unit _ _ _ hz₂]
  apply (Nat.mul_dvd_mul (hdiv.trans (Nat.mul_dvd_mul_left _ hshort₁)) hshort₂).trans
  have hp : (S*((t.gcd t')^2*(Int.gcd h t*Int.gcd h' t')))*
      ((v.gcd v')^2*(Int.gcd h v*Int.gcd h' v')) =
      S*(t.gcd t'*v.gcd v')^2*
        ((Int.gcd h t*Int.gcd h v)*(Int.gcd h' t'*Int.gcd h' v')) := by ring
  rw [hp]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hg _))
    (Nat.mul_dvd_mul (local_factors htv) (local_factors ht'v'))

end B33EffectiveCRT

end

section

namespace B33ActualCRTArithmetic

open B33EffectiveCRT B33CompletedPhaseArithmetic
open scoped Classical
noncomputable section

def leftLift (m t v : ℕ) (a : ℤ) : ℤ := a*(m*t).gcdB v
def rightLift (m t v : ℕ) (b : ℤ) : ℤ := b*(m*t).gcdA v

def rowPoint {m t v : ℕ} (hc : (m*t).Coprime v) (a b U W : ℤ) : ℕ :=
  ((ZMod.chineseRemainder hc).symm ((a*U:ℤ),(b*W:ℤ))).val

theorem bezout_eq {m t v : ℕ} (hc : (m*t).Coprime v) :
    ((m*t:ℕ):ℤ)*(m*t).gcdA v+(v:ℤ)*(m*t).gcdB v=1 := by
  simpa only [hc.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab (m*t) v).symm

theorem bezout_residues {m t v : ℕ} (hc : (m*t).Coprime v) :
    (v:ℤ)*(m*t).gcdB v ≡ 1 [ZMOD ((m*t:ℕ):ℤ)] ∧
      ((m*t:ℕ):ℤ)*(m*t).gcdA v ≡ 1 [ZMOD (v:ℤ)] := by
  have he := bezout_eq hc
  have hz₁ : ((m*t:ℕ):ℤ)*(m*t).gcdA v ≡ 0 [ZMOD ((m*t:ℕ):ℤ)] :=
    Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
  have hz₂ : (v:ℤ)*(m*t).gcdB v ≡ 0 [ZMOD (v:ℤ)] :=
    Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
  constructor
  · simpa only [zero_add,he] using (hz₁.add (Int.ModEq.refl ((v:ℤ)*(m*t).gcdB v))).symm
  · have he' : (v:ℤ)*(m*t).gcdB v+((m*t:ℕ):ℤ)*(m*t).gcdA v=1 := by
      simpa only [add_comm] using he
    simpa only [zero_add,he'] using
      (hz₂.add (Int.ModEq.refl (((m*t:ℕ):ℤ)*(m*t).gcdA v))).symm

theorem rowPoint_residues {m t v : ℕ} [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b U W : ℤ) :
    (rowPoint hc a b U W:ℤ) ≡ a*U [ZMOD ((m*t:ℕ):ℤ)] ∧
      (rowPoint hc a b U W:ℤ) ≡ b*W [ZMOD (v:ℤ)] := by
  have hr : ZMod.chineseRemainder hc (rowPoint hc a b U W:ZMod ((m*t)*v))=
      ((rowPoint hc a b U W:ZMod (m*t)),(rowPoint hc a b U W:ZMod v)) :=
    map_natCast (ZMod.chineseRemainder hc) (rowPoint hc a b U W)
  simp only [rowPoint,ZMod.natCast_zmod_val,RingEquiv.apply_symm_apply] at hr
  constructor
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).1
    simpa only [Int.cast_natCast,rowPoint] using (congrArg Prod.fst hr).symm
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).1
    simpa only [Int.cast_natCast,rowPoint] using (congrArg Prod.snd hr).symm

theorem hit_inverse_class {c p u a U : ℤ}
    (hp : p*u ≡ a [ZMOD c]) (hu : u*U ≡ 1 [ZMOD c]) :
    p ≡ a*U [ZMOD c] := by
  calc
    p ≡ p*(u*U) [ZMOD c] := by simpa only [mul_one] using (hu.mul_left p).symm
    _ ≡ a*U [ZMOD c] := by simpa only [mul_assoc] using hp.mul_right U

theorem unit_inverse_representative {c : ℕ} [NeZero c] (x : (ZMod c)ˣ) :
    (x.val.val:ℤ)*((x⁻¹).val.val:ℤ) ≡ 1 [ZMOD (c:ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ c).1
  push_cast
  simp only [ZMod.natCast_zmod_val]
  simpa only [ZMod.inv_coe_unit] using ZMod.mul_inv_of_unit (x:ZMod c) x.isUnit

theorem unit_inverse_of_cast {c : ℕ} [NeZero c] (u : ℤ) (x : (ZMod c)ˣ)
    (hu : (u:ZMod c)=x.val) :
    u*((x⁻¹).val.val:ℤ) ≡ 1 [ZMOD (c:ℤ)] := by
  have hr : u ≡ (x.val.val:ℤ) [ZMOD (c:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ c).1
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hu
  exact (hr.mul_right ((x⁻¹).val.val:ℤ)).trans (unit_inverse_representative x)

theorem original_pair_residues {m t v t' v' : ℕ}
    {p p' u w a a' b b' U W : ℤ}
    (hU : u*U ≡ 1 [ZMOD ((m*t*t':ℕ):ℤ)])
    (hW : w*W ≡ 1 [ZMOD ((v*v':ℕ):ℤ)])
    (hp₁ : p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)])
    (hp₂ : p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)])
    (hp'₁ : p'*u ≡ a' [ZMOD ((m*t':ℕ):ℤ)])
    (hp'₂ : p'*w ≡ b' [ZMOD ((m*v':ℕ):ℤ)]) :
    p ≡ a*U [ZMOD ((m*t:ℕ):ℤ)] ∧ p ≡ b*W [ZMOD (v:ℤ)] ∧
      p' ≡ a'*U [ZMOD ((m*t':ℕ):ℤ)] ∧ p' ≡ b'*W [ZMOD (v':ℤ)] := by
  have hu₁ := hU.of_dvd (show ((m*t:ℕ):ℤ)∣((m*t*t':ℕ):ℤ) by
    exact_mod_cast dvd_mul_right (m*t) t')
  have hu₂ := hU.of_dvd (show ((m*t':ℕ):ℤ)∣((m*t*t':ℕ):ℤ) by
    use (t:ℤ)
    push_cast
    ring)
  have hw₁ := hW.of_dvd (show (v:ℤ)∣((v*v':ℕ):ℤ) by exact_mod_cast dvd_mul_right v v')
  have hw₂ := hW.of_dvd (show (v':ℤ)∣((v*v':ℕ):ℤ) by exact_mod_cast dvd_mul_left v' v)
  have hpv := hp₂.of_dvd (show (v:ℤ)∣((m*v:ℕ):ℤ) by exact_mod_cast dvd_mul_left v m)
  have hpv' := hp'₂.of_dvd (show (v':ℤ)∣((m*v':ℕ):ℤ) by exact_mod_cast dvd_mul_left v' m)
  exact ⟨hit_inverse_class hp₁ hu₁,hit_inverse_class hpv hw₁,
    hit_inverse_class hp'₁ hu₂,hit_inverse_class hpv' hw₂⟩

theorem pair_rational_identity {m t v t' v' : ℕ}
    (hm : 0 < m) (ht : 0<t) (hv : 0<v) (ht' : 0<t') (hv' : 0<v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (p p' a a' b b' U W h h' : ℤ)
    (hp₁ : p ≡ a*U [ZMOD ((m*t:ℕ):ℤ)])
    (hp₂ : p ≡ b*W [ZMOD (v:ℤ)])
    (hp'₁ : p' ≡ a'*U [ZMOD ((m*t':ℕ):ℤ)])
    (hp'₂ : p' ≡ b'*W [ZMOD (v':ℤ)]) :
    ∃ z : ℤ,(h:ℚ)*p/((m:ℚ)*t*v)-(h':ℚ)*p'/((m:ℚ)*t'*v')=
      (leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t':ℚ)*U/((m:ℚ)*t*t')+
        (leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v':ℚ)*W/((v:ℚ)*v')+z := by
  have hmt : ((m*t:ℕ):ℤ)≠0 := by exact_mod_cast (Nat.mul_pos hm ht).ne'
  have hmt' : ((m*t':ℕ):ℤ)≠0 := by exact_mod_cast (Nat.mul_pos hm ht').ne'
  have hv₀ : (v:ℤ)≠0 := by exact_mod_cast hv.ne'
  have hv'₀ : (v':ℤ)≠0 := by exact_mod_cast hv'.ne'
  obtain ⟨z,hz⟩ := crt_phase hmt hv₀ hc.isCoprime hp₁ hp₂
    (bezout_residues hc).1 (bezout_residues hc).2 (h:=h)
  obtain ⟨z',hz'⟩ := crt_phase hmt' hv'₀ hc'.isCoprime hp'₁ hp'₂
    (bezout_residues hc').1 (bezout_residues hc').2 (h:=h')
  refine ⟨z-z',?_⟩
  have hmQ : (m:ℚ)≠0 := by exact_mod_cast hm.ne'
  have htQ : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  have ht'Q : (t':ℚ)≠0 := by exact_mod_cast ht'.ne'
  have hvQ : (v:ℚ)≠0 := by exact_mod_cast hv.ne'
  have hv'Q : (v':ℚ)≠0 := by exact_mod_cast hv'.ne'
  push_cast at hz hz'
  dsimp only [leftCoefficient,leftLift,rightLift]
  push_cast
  calc
    _ = ((h:ℚ)*(a*U)*(m*t).gcdB v/((m:ℚ)*t)+(h:ℚ)*(b*W)*(m*t).gcdA v/v+z)-
        ((h':ℚ)*(a'*U)*(m*t').gcdB v'/((m:ℚ)*t')+(h':ℚ)*(b'*W)*(m*t').gcdA v'/v'+z') := by
      rw [hz,hz']
    _ = _ := by field_simp; ring

theorem rowPoints_rational_identity {m t v t' v' : ℕ}
    [NeZero ((m*t)*v)] [NeZero ((m*t')*v')]
    (hm : 0 < m) (ht : 0<t) (hv : 0<v) (ht' : 0<t') (hv' : 0<v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (a a' b b' U W h h' : ℤ) :
    ∃ z : ℤ,(h:ℚ)*(rowPoint hc a b U W)/((m:ℚ)*t*v)-
        (h':ℚ)*(rowPoint hc' a' b' U W)/((m:ℚ)*t'*v')=
      (leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t':ℚ)*U/((m:ℚ)*t*t')+
        (leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v':ℚ)*W/((v:ℚ)*v')+z := by
  simpa only [Int.cast_natCast] using pair_rational_identity hm ht hv ht' hv' hc hc' _ _ a a' b b' U W h h'
    (rowPoint_residues hc a b U W).1 (rowPoint_residues hc a b U W).2
    (rowPoint_residues hc' a' b' U W).1 (rowPoint_residues hc' a' b' U W).2

theorem leftLift_unit {m t v : ℕ} (hc : (m*t).Coprime v) {a : ℤ}
    (ha : IsCoprime ((m*t:ℕ):ℤ) a) : IsCoprime (t:ℤ) (leftLift m t v a) := by
  have hj : IsCoprime ((m*t:ℕ):ℤ) ((m*t).gcdB v) :=
    ⟨(m*t).gcdA v,v,by simpa only [mul_comm] using bezout_eq hc⟩
  have hd : (t:ℤ)∣((m*t:ℕ):ℤ) := by exact_mod_cast dvd_mul_left t m
  exact (ha.of_isCoprime_of_dvd_left hd).mul_right (hj.of_isCoprime_of_dvd_left hd)

theorem rightLift_unit {m t v : ℕ} (hc : (m*t).Coprime v) {b : ℤ}
    (hb : IsCoprime (v:ℤ) b) : IsCoprime (v:ℤ) (rightLift m t v b) := by
  have hk : IsCoprime (v:ℤ) ((m*t).gcdA v) :=
    ⟨(m*t).gcdB v,(m*t:ℕ),by simpa only [mul_comm,add_comm] using bezout_eq hc⟩
  exact hb.mul_right hk

theorem leftLift_residue {q m t v : ℕ} (hc : (m*t).Coprime v)
    (hq : q∣m*t) (a : ℤ) :
    leftLift m t v a*(v:ℤ) ≡ a [ZMOD (q:ℤ)] := by
  have hd : (q:ℤ)∣((m*t:ℕ):ℤ) := by exact_mod_cast hq
  have hj := (bezout_residues hc).1.of_dvd hd
  simpa only [leftLift,mul_assoc,mul_comm (v:ℤ) ((m*t).gcdB v),mul_one] using hj.mul_left a

theorem actual_gcd_product_dvd {q S t v t' v' : ℕ} {a a' b b' h h' : ℤ}
    (hq : q.Prime) (ht : 0<t) (hv : 0<v)
    (hc : ((q*S)*t).Coprime v) (hc' : ((q*S)*t').Coprime v')
    (ha : IsCoprime (((q*S)*t:ℕ):ℤ) a) (ha' : IsCoprime (((q*S)*t':ℕ):ℤ) a')
    (hb : IsCoprime (v:ℤ) b) (hb' : IsCoprime (v':ℤ) b')
    (haa : a ≡ a' [ZMOD (q:ℤ)])
    (hsize : |determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ)| < (q:ℤ))
    (hneq : determinant h h' (t:ℤ) (v:ℤ) (t':ℤ) (v':ℤ) ≠ 0) :
    Int.gcd (leftCoefficient (leftLift (q*S) t v a) (leftLift (q*S) t' v' a') h h' t t')
        ((q*S)*(t*t'):ℕ)*
      Int.gcd (leftCoefficient (rightLift (q*S) t v b) (rightLift (q*S) t' v' b') h h' v v')
        (v*v':ℕ) ∣
      S*((t*v).gcd (t'*v'))^2*(Int.gcd h (t*v:ℕ)*Int.gcd h' (t'*v':ℕ)) := by
  have hqt : q∣(q*S)*t := ⟨S*t,by ring⟩
  have hqt' : q∣(q*S)*t' := ⟨S*t',by ring⟩
  have haq : IsCoprime (q:ℤ) a := ha.of_isCoprime_of_dvd_left (by exact_mod_cast hqt)
  have htv : t.Coprime v := hc.coprime_dvd_left (dvd_mul_left t (q*S))
  have ht'v' : t'.Coprime v' := hc'.coprime_dvd_left (dvd_mul_left t' (q*S))
  have hunit (n : ℕ) : IsCoprime (n:ℤ) (1:ℤ) := ⟨0,1,by simp⟩
  have hd := effective_gcd_product_dvd (S:=S) hq ht hv htv ht'v'
    (leftLift_unit hc ha) (leftLift_unit hc' ha') (rightLift_unit hc hb) (rightLift_unit hc' hb')
    haq haa (leftLift_residue hc hqt a) (leftLift_residue hc' hqt' a')
    (hunit _) (hunit _) hsize hneq
  simpa only [one_mul] using hd

end
end B33ActualCRTArithmetic

end

section

namespace B33ActualCRTPhase

open B33ActualCRTArithmetic B33EffectiveCRT
open scoped Classical
noncomputable section

def e (x : ℚ) : ℂ := Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(x:ℂ))

theorem e_add (x y : ℚ) : e (x+y)=e x*e y := by
  simp only [e,Rat.cast_add,mul_add,Complex.exp_add]

theorem e_int (z : ℤ) : e (z:ℚ)=1 := by
  unfold e
  push_cast
  calc
    _ = Complex.exp ((z:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by congr 1; ring
    _ = 1 := Complex.exp_int_mul_two_pi_mul_I z

theorem e_int_shift (x : ℚ) (z : ℤ) : e (x+z)=e x := by
  rw [e_add,e_int,mul_one]

theorem e_star (x : ℚ) : star (e x)=e (-x) := by
  unfold e
  change (starRingEnd ℂ) (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)))=_
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_ratCast,Rat.cast_neg]
  ring

theorem e_mul_star (x y : ℚ) : e x*star (e y)=e (x-y) := by
  rw [e_star,←e_add]
  congr 1
  ring

theorem actual_pair_phase {m t v t' v' : ℕ}
    (hm : 0 < m) (ht : 0<t) (hv : 0<v) (ht' : 0<t') (hv' : 0<v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (p p' a a' b b' U W h h' : ℤ)
    (hp₁ : p ≡ a*U [ZMOD ((m*t:ℕ):ℤ)])
    (hp₂ : p ≡ b*W [ZMOD (v:ℤ)])
    (hp'₁ : p' ≡ a'*U [ZMOD ((m*t':ℕ):ℤ)])
    (hp'₂ : p' ≡ b'*W [ZMOD (v':ℤ)]) :
    e ((h:ℚ)*p/((m:ℚ)*t*v))*star (e ((h':ℚ)*p'/((m:ℚ)*t'*v')))=
      e ((leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t':ℚ)*U/((m:ℚ)*t*t'))*
        e ((leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v':ℚ)*W/((v:ℚ)*v')) := by
  obtain ⟨z,hz⟩ := pair_rational_identity hm ht hv ht' hv' hc hc'
    p p' a a' b b' U W h h' hp₁ hp₂ hp'₁ hp'₂
  rw [e_mul_star,hz,e_int_shift,e_add]

theorem rowPoints_phase {m t v t' v' : ℕ}
    [NeZero ((m*t)*v)] [NeZero ((m*t')*v')]
    (hm : 0 < m) (ht : 0<t) (hv : 0<v) (ht' : 0<t') (hv' : 0<v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (a a' b b' U W h h' : ℤ) :
    e ((h:ℚ)*(rowPoint hc a b U W)/((m:ℚ)*t*v))*
        star (e ((h':ℚ)*(rowPoint hc' a' b' U W)/((m:ℚ)*t'*v')))=
      e ((leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t':ℚ)*U/((m:ℚ)*t*t'))*
        e ((leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v':ℚ)*W/((v:ℚ)*v')) := by
  simpa only [Int.cast_natCast] using actual_pair_phase hm ht hv ht' hv' hc hc' _ _ a a' b b' U W h h'
    (rowPoint_residues hc a b U W).1 (rowPoint_residues hc a b U W).2
    (rowPoint_residues hc' a' b' U W).1 (rowPoint_residues hc' a' b' U W).2

theorem original_hits_pair_phase {m t v t' v' : ℕ}
    (hm : 0 < m) (ht : 0<t) (hv : 0<v) (ht' : 0<t') (hv' : 0<v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (p p' u w a a' b b' U W h h' : ℤ)
    (hU : u*U ≡ 1 [ZMOD ((m*t*t':ℕ):ℤ)])
    (hW : w*W ≡ 1 [ZMOD ((v*v':ℕ):ℤ)])
    (hp₁ : p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)])
    (hp₂ : p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)])
    (hp'₁ : p'*u ≡ a' [ZMOD ((m*t':ℕ):ℤ)])
    (hp'₂ : p'*w ≡ b' [ZMOD ((m*v':ℕ):ℤ)]) :
    e ((h:ℚ)*p/((m:ℚ)*t*v))*star (e ((h':ℚ)*p'/((m:ℚ)*t'*v')))=
      e ((leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t':ℚ)*U/((m:ℚ)*t*t'))*
        e ((leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v':ℚ)*W/((v:ℚ)*v')) := by
  obtain ⟨hr₁,hr₂,hr'₁,hr'₂⟩ := original_pair_residues hU hW hp₁ hp₂ hp'₁ hp'₂
  exact actual_pair_phase hm ht hv ht' hv' hc hc' p p' a a' b b' U W h h' hr₁ hr₂ hr'₁ hr'₂

theorem e_fraction {c : ℕ} [NeZero c] (z : ℤ) :
    e ((z:ℚ)/c)=ZMod.stdAddChar (z:ZMod c) := by
  rw [ZMod.stdAddChar_coe]
  unfold e
  push_cast
  congr 1
  ring

theorem e_fourier (h p : ℤ) (c : ℕ) :
    e ((h:ℚ)*p/c)=fourier h (↑((p:ℝ)/c) : UnitAddCircle) := by
  rw [fourier_coe_apply]
  unfold e
  push_cast
  congr 1
  ring

theorem inverse_phase {c : ℕ} [NeZero c] (C : ℤ) (x : (ZMod c)ˣ) :
    e ((C:ℚ)*((x⁻¹).val.val:ℚ)/c)=
      ZMod.stdAddChar ((C:ZMod c)*(↑x⁻¹:ZMod c)) := by
  simpa only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using
    e_fraction (c:=c) (C*((x⁻¹).val.val:ℤ))

theorem original_unit_pair_phase {m t v t' v' : ℕ}
    [NeZero (m*(t*t'))] [NeZero (v*v')]
    (hm : 0 < m) (ht : 0<t) (hv : 0<v) (ht' : 0<t') (hv' : 0<v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (p p' u w a a' b b' h h' : ℤ) (x : (ZMod (m*(t*t')))ˣ) (y : (ZMod (v*v'))ˣ)
    (hu : (u:ZMod (m*(t*t')))=x.val) (hw : (w:ZMod (v*v'))=y.val)
    (hp₁ : p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)])
    (hp₂ : p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)])
    (hp'₁ : p'*u ≡ a' [ZMOD ((m*t':ℕ):ℤ)])
    (hp'₂ : p'*w ≡ b' [ZMOD ((m*v':ℕ):ℤ)]) :
    e ((h:ℚ)*p/((m:ℚ)*t*v))*star (e ((h':ℚ)*p'/((m:ℚ)*t'*v')))=
      ZMod.stdAddChar
        ((leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t':ZMod (m*(t*t')))*
          (↑x⁻¹:ZMod (m*(t*t'))))*
      ZMod.stdAddChar
        ((leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v':ZMod (v*v'))*
          (↑y⁻¹:ZMod (v*v'))) := by
  have hU : u*((x⁻¹).val.val:ℤ) ≡ 1 [ZMOD ((m*t*t':ℕ):ℤ)] := by
    have he : ((m*t*t':ℕ):ℤ)=((m*(t*t'):ℕ):ℤ) := by push_cast; ring
    rw [he]
    exact unit_inverse_of_cast u x hu
  rw [original_hits_pair_phase hm ht hv ht' hv' hc hc' p p'
    u w a a' b b'
    ((x⁻¹).val.val:ℤ) ((y⁻¹).val.val:ℤ) h h'
    hU (unit_inverse_of_cast w y hw) hp₁ hp₂ hp'₁ hp'₂]
  have hl := inverse_phase
    (leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t') x
  have hr := inverse_phase
    (leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v') y
  simpa only [Nat.cast_mul,Int.cast_natCast,mul_assoc] using congrArg₂ (fun z w : ℂ => z*w) hl hr

end
end B33ActualCRTPhase

end

section

namespace B33OriginalPairKernel

open B33PhysicalCRTCompletion B33ActualCRTArithmetic B33ActualCRTPhase B33EffectiveCRT
open scoped Classical
noncomputable section

theorem kernel_original_hits {m t v t' v' : ℕ}
    [NeZero (m*(t*t'))] [NeZero (v*v')]
    (hm : 0 < m) (ht : 0 < t) (hv : 0 < v) (ht' : 0 < t') (hv' : 0 < v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (hcomplete : m.Coprime (v*v'))
    (p p' u w a a' b b' h h' κ : ℤ)
    (x : (ZMod (m*(t*t')))ˣ) (y : (ZMod (v*v'))ˣ)
    (hu : (u:ZMod (m*(t*t')))=x.val) (hw : (w:ZMod (v*v'))=y.val)
    (hshared : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m))
    (hp₁ : p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)])
    (hp₂ : p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)])
    (hp'₁ : p'*u ≡ a' [ZMOD ((m*t':ℕ):ℤ)])
    (hp'₂ : p'*w ≡ b' [ZMOD ((m*v':ℕ):ℤ)]) :
    kernel (r:=t*t') hcomplete κ
      (leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t')
      (leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v')
      (u:ZMod (m*(t*t'))) (w:ZMod (m*(v*v'))) =
      e ((h:ℚ)*p/((m:ℚ)*t*v))*star (e ((h':ℚ)*p'/((m:ℚ)*t'*v'))) := by
  have hum : IsUnit (u:ZMod (m*(t*t'))) := by rw [hu]; exact x.isUnit
  have hwm : IsUnit (w:ZMod (v*v')) := by rw [hw]; exact y.isUnit
  rw [kernel_int,if_pos ⟨hum,hwm,hshared⟩]
  unfold inversePhase
  rw [hu,hw,ZMod.inv_coe_unit,ZMod.inv_coe_unit]
  exact (original_unit_pair_phase hm ht hv ht' hv' hc hc' p p' u w a a' b b' h h'
    x y hu hw hp₁ hp₂ hp'₁ hp'₂).symm

end
end B33OriginalPairKernel

end

section

namespace B33ActualRowPoint

open B33ActualCRTArithmetic B33PhysicalCRTCompletion
open scoped Classical
noncomputable section

def inverseRep (M : ℕ) (u : ℤ) : ℤ := ((u:ZMod M)⁻¹).val

theorem inverseRep_class (M : ℕ) [NeZero M] (u : ℤ) (hu : IsUnit (u:ZMod M)) :
    u*inverseRep M u ≡ 1 [ZMOD (M:ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ M).1
  unfold inverseRep
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit (u:ZMod M) hu

def actualPoint {m t v : ℕ} (hc : (m*t).Coprime v) (a b u w : ℤ) : ℤ :=
  rowPoint hc a b (inverseRep (m*t) u) (inverseRep v w)

theorem actualPoint_hits {m t v : ℕ}
    [NeZero m] [NeZero v] [NeZero (m*t)] [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b u w κ : ℤ)
    (hu : IsUnit (u:ZMod (m*t))) (hw : IsUnit (w:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m))
    (hshared : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)) :
    actualPoint hc a b u w*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧
      actualPoint hc a b u w*w ≡ b [ZMOD ((m*v:ℕ):ℤ)] := by
  have hwv : IsUnit (w:ZMod v) := ((unit_mul_moduli w m v).1 hw).2
  have hp := rowPoint_residues hc a b (inverseRep (m*t) u) (inverseRep v w)
  have hpu : actualPoint hc a b u w*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] := by
    calc
      _ ≡ (a*inverseRep (m*t) u)*u [ZMOD ((m*t:ℕ):ℤ)] := hp.1.mul_right u
      _ ≡ a [ZMOD ((m*t:ℕ):ℤ)] := by
        convert (inverseRep_class (m*t) u hu).mul_left a using 1 <;> ring
  have hpwv : actualPoint hc a b u w*w ≡ b [ZMOD (v:ℤ)] := by
    calc
      _ ≡ (b*inverseRep v w)*w [ZMOD (v:ℤ)] := hp.2.mul_right w
      _ ≡ b [ZMOD (v:ℤ)] := by
        convert (inverseRep_class v w hwv).mul_left b using 1 <;> ring
  have hmdiv : (m:ℤ) ∣ ((m*t:ℕ):ℤ) := by exact_mod_cast dvd_mul_right m t
  have hpm := hpu.of_dvd hmdiv
  have hpm' : (actualPoint hc a b u w:ZMod m)*(u:ZMod m)=(a:ZMod m) := by
    have hh := (ZMod.intCast_eq_intCast_iff _ _ m).2 hpm
    simpa only [Int.cast_mul] using hh
  have hpwm : actualPoint hc a b u w*w ≡ b [ZMOD (m:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ m).1
    push_cast
    rw [hshared]
    calc
      _ = (κ:ZMod m)*((actualPoint hc a b u w:ZMod m)*(u:ZMod m)) := by ring
      _ = (κ:ZMod m)*(a:ZMod m) := by rw [hpm']
      _ = (b:ZMod m) := hba.symm
  have hmv : m.Coprime v := hc.coprime_dvd_left (dvd_mul_right m t)
  have hmv' : (m:ℤ).natAbs.Coprime (v:ℤ).natAbs := by simpa only [Int.natAbs_natCast] using hmv
  refine ⟨hpu,?_⟩
  have hh := (Int.modEq_and_modEq_iff_modEq_mul hmv').1 ⟨hpwm,hpwv⟩
  simpa only [Nat.cast_mul] using hh

theorem actualPoint_progression {m t v : ℕ}
    [NeZero m] [NeZero v] [NeZero (m*t)] [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b u w κ : ℤ)
    (hu : IsUnit (u:ZMod (m*t))) (hw : IsUnit (w:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m))
    (hshared : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)) (p : ℤ) :
    (p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧ p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)]) ↔
      p ≡ actualPoint hc a b u w [ZMOD (((m*t)*v:ℕ):ℤ)] := by
  have hp₀ := actualPoint_hits hc a b u w κ hu hw hba hshared
  have hr₀ := rowPoint_residues hc a b (inverseRep (m*t) u) (inverseRep v w)
  have hwv : IsUnit (w:ZMod v) := ((unit_mul_moduli w m v).1 hw).2
  constructor
  · rintro ⟨hp₁,hp₂⟩
    have hpu := hit_inverse_class hp₁ (inverseRep_class (m*t) u hu)
    have hdv : (v:ℤ) ∣ ((m*v:ℕ):ℤ) := by exact_mod_cast dvd_mul_left v m
    have hpw := hit_inverse_class (hp₂.of_dvd hdv) (inverseRep_class v w hwv)
    have hc' : ((m*t:ℕ):ℤ).natAbs.Coprime (v:ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using hc
    have hh := (Int.modEq_and_modEq_iff_modEq_mul hc').1
      ⟨hpu.trans hr₀.1.symm,hpw.trans hr₀.2.symm⟩
    simpa only [Nat.cast_mul,actualPoint] using hh
  · intro hp
    have hd₁ : ((m*t:ℕ):ℤ) ∣ (((m*t)*v:ℕ):ℤ) := by
      exact_mod_cast dvd_mul_right (m*t) v
    have hd₂ : ((m*v:ℕ):ℤ) ∣ (((m*t)*v:ℕ):ℤ) := by
      use (t:ℤ)
      push_cast
      ring
    exact ⟨((hp.of_dvd hd₁).mul_right u).trans hp₀.1,
      ((hp.of_dvd hd₂).mul_right w).trans hp₀.2⟩

end
end B33ActualRowPoint

end

section

namespace B33ActualRowPhase

open B33ActualRowPoint B33OriginalPairKernel B33ActualCRTArithmetic B33ActualCRTPhase
open B33PhysicalCRTCompletion
open B33EffectiveCRT
open scoped Classical
noncomputable section

def rowPhase (m t v : ℕ) (h a b u w : ℤ) : ℂ :=
  if hc : (m*t).Coprime v then
    if IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v)) then
      e ((h:ℚ)*actualPoint hc a b u w/((m:ℚ)*t*v)) else 0
  else 0

theorem rowPhase_pair_kernel {m t v t' v' : ℕ}
    [NeZero (m*(t*t'))] [NeZero (v*v')]
    (hm : 0 < m) (ht : 0 < t) (hv : 0 < v) (ht' : 0 < t') (hv' : 0 < v')
    (hc : (m*t).Coprime v) (hc' : (m*t').Coprime v')
    (hcomplete : m.Coprime (v*v'))
    (a a' b b' h h' κ u w : ℤ) (hκ : IsUnit (κ:ZMod m))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m))
    (hba' : (b':ZMod m)=(κ:ZMod m)*(a':ZMod m)) :
    (if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then
      rowPhase m t v h a b u w*star (rowPhase m t' v' h' a' b' u w) else 0) =
      kernel (r:=t*t') hcomplete κ
        (leftCoefficient (leftLift m t v a) (leftLift m t' v' a') h h' t t')
        (leftCoefficient (rightLift m t v b) (rightLift m t' v' b') h h' v v')
        (u:ZMod (m*(t*t'))) (w:ZMod (m*(v*v'))) := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero v := ⟨hv.ne'⟩
  letI : NeZero v' := ⟨hv'.ne'⟩
  letI : NeZero (m*t) := ⟨Nat.mul_ne_zero hm.ne' ht.ne'⟩
  letI : NeZero (m*t') := ⟨Nat.mul_ne_zero hm.ne' ht'.ne'⟩
  letI : NeZero ((m*t)*v) := ⟨Nat.mul_ne_zero (NeZero.ne (m*t)) hv.ne'⟩
  letI : NeZero ((m*t')*v') := ⟨Nat.mul_ne_zero (NeZero.ne (m*t')) hv'.ne'⟩
  by_cases hshared : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)
  · rw [if_pos hshared]
    by_cases hall :
        (IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v))) ∧
        (IsUnit (u:ZMod (m*t')) ∧ IsUnit (w:ZMod (m*v')))
    · have hmask := (actual_pair_mask u w κ m t t' v v' hκ).1
        ⟨⟨hall.1.1,hall.2.1⟩,⟨hall.1.2,hall.2.2⟩,hshared⟩
      obtain ⟨x,hx⟩ := hmask.1
      obtain ⟨y,hy⟩ := hmask.2.1
      have hp := actualPoint_hits hc a b u w κ hall.1.1 hall.1.2 hba hshared
      have hp' := actualPoint_hits hc' a' b' u w κ hall.2.1 hall.2.2 hba' hshared
      have hk := kernel_original_hits hm ht hv ht' hv' hc hc' hcomplete
        (actualPoint hc a b u w) (actualPoint hc' a' b' u w) u w a a' b b' h h' κ
        x y hx.symm hy.symm hshared hp.1 hp.2 hp'.1 hp'.2
      simpa only [rowPhase,dif_pos hc,dif_pos hc',if_pos hall.1,if_pos hall.2] using hk.symm
    · have hmask : ¬(IsUnit (u:ZMod (m*(t*t'))) ∧ IsUnit (w:ZMod (v*v')) ∧
          (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)) := by
        intro hh
        have horig := (actual_pair_mask u w κ m t t' v v' hκ).2 hh
        exact hall ⟨⟨horig.1.1,horig.2.1.1⟩,⟨horig.1.2,horig.2.1.2⟩⟩
      rw [kernel_int,if_neg hmask]
      rcases not_and_or.mp hall with hl | hr
      · simp only [rowPhase,dif_pos hc,dif_pos hc',if_neg hl,zero_mul]
      · simp only [rowPhase,dif_pos hc,dif_pos hc',if_neg hr,star_zero,mul_zero]
  · rw [if_neg hshared,kernel_int,if_neg (fun hh => hshared hh.2.2)]

end
end B33ActualRowPhase

end

section

namespace B33PhysicalFiberCount

open Finset
open scoped Classical
noncomputable section

theorem int_interval_fibres {M : ℕ} [NeZero M] {lo hi : ℤ}
    (B : Finset ℤ) (hB : B ⊆ Icc lo hi) (a : ZMod M) :
    (B.filter (fun w : ℤ => (w:ZMod M)=a)).card ≤ 1+((hi-lo).toNat+1)/M := by
  let f : ℤ → ℕ := fun w => (w-lo).toNat+1
  let T := B.filter (fun w : ℤ => (w:ZMod M)=a)
  have he (w : ℤ) (hw : w ∈ B) : (f w:ℤ)=w-lo+1 := by
    dsimp only [f]
    rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg (by
      exact sub_nonneg.mpr (mem_Icc.mp (hB hw)).1)]
  have hinj : Set.InjOn f (B:Set ℤ) := by
    intro u hu w hw huw
    have hh := congrArg (fun n : ℕ => (n:ℤ)) huw
    rw [he u hu,he w hw] at hh
    omega
  have hcast (w : ℤ) (hw : w ∈ B) :
      (f w:ZMod M)=(w:ZMod M)-(lo:ZMod M)+1 := by
    have hh := congrArg (fun z : ℤ => (z:ZMod M)) (he w hw)
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_sub,Int.cast_one] using hh
  have hImage : B.image f ⊆ Ioc 0 ((hi-lo).toNat+1) := by
    intro n hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    have hh := mem_Icc.mp (hB hw)
    dsimp only [f]
    simp only [mem_Ioc]
    omega
  have hsub : T.image f ⊆ (B.image f).filter
      (fun n => (n:ZMod M)=a-(lo:ZMod M)+1) := by
    intro n hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    obtain ⟨hwB,hwa⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_image_of_mem f hwB,by rw [hcast w hwB,hwa]⟩
  have hinjT : Set.InjOn f (T:Set ℤ) := by
    intro u hu w hw heq
    exact hinj (mem_filter.mp hu).1 (mem_filter.mp hw).1 heq
  change T.card ≤ _
  rw [←card_image_of_injOn hinjT]
  exact (card_le_card hsub).trans
    (B33CharacterFibers.interval_fibers (B.image f) hImage _)

def fibreCount (A B : Finset ℤ) (M : ℕ) (κ : ZMod M) : ℕ :=
  ∑ u ∈ A,(B.filter (fun w : ℤ => (w:ZMod M)=κ*(u:ZMod M))).card

theorem fibre_count {M : ℕ} [NeZero M] {lo hi : ℤ}
    (A B : Finset ℤ) (hB : B ⊆ Icc lo hi) (κ : ZMod M) :
    fibreCount A B M κ ≤ A.card*(1+((hi-lo).toNat+1)/M) := by
  unfold fibreCount
  calc
    _ ≤ ∑ _u ∈ A,(1+((hi-lo).toNat+1)/M) :=
      sum_le_sum (fun u _ => int_interval_fibres (M:=M) B hB (κ*(u:ZMod M)))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; norm_cast

theorem real_fibre_count {M : ℕ} [NeZero M] {lo hi : ℤ}
    (A B : Finset ℤ) (hB : B ⊆ Icc lo hi) (κ : ZMod M)
    {Z D : ℝ} (hZ : 0 ≤ Z) (hD : 0 < D) (hDM : D ≤ M)
    (hA : (A.card:ℝ) ≤ Z) (hLen : (((hi-lo).toNat+1:ℕ):ℝ) ≤ Z) :
    (fibreCount A B M κ:ℝ) ≤ Z*(1+Z/D) := by
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have hNat := fibre_count A B hB κ
  have hReal : (fibreCount A B M κ:ℝ) ≤
      (A.card:ℝ)*(1+((((hi-lo).toNat+1)/M:ℕ):ℝ)) := by exact_mod_cast hNat
  have hfrac : ((((hi-lo).toNat+1)/M:ℕ):ℝ) ≤ Z/D := calc
    _ ≤ (((hi-lo).toNat+1:ℕ):ℝ)/(M:ℝ) := Nat.cast_div_le
    _ ≤ Z/(M:ℝ) := div_le_div_of_nonneg_right hLen hm.le
    _ ≤ Z/D := div_le_div_of_nonneg_left hZ hD hDM
  exact hReal.trans (mul_le_mul hA (add_le_add le_rfl hfrac) (by positivity) hZ)

def physicalBox (Y : ℝ) : Finset ℤ := Icc (-⌈6*Y⌉) ⌈6*Y⌉

theorem majorant_outside_box {Y : ℝ} (hY : 0 < Y) (u : ℤ)
    (hu : u ∉ physicalBox Y) :
    B33WindowDilation.window B33FixedMajorant.majorant Y hY (u:ℝ)=0 := by
  let A : ℤ := ⌈6*Y⌉
  have hA : 6*Y ≤ (A:ℝ) := Int.le_ceil _
  have hh : ¬(-A ≤ u ∧ u ≤ A) := by simpa only [physicalBox,mem_Icc] using hu
  have hout : u < -A ∨ A < u := by omega
  apply B33FixedMajorant.scaled_zero hY
  rcases hout with hl | hr
  · have hr' : (u:ℝ) < -(A:ℝ) := by exact_mod_cast hl
    exact (show 6*Y ≤ -(u:ℝ) by linarith only [hr',hA]).trans (neg_le_abs _)
  · have hr' : (A:ℝ) < (u:ℝ) := by exact_mod_cast hr
    exact (hA.trans hr'.le).trans (le_abs_self _)

theorem physical_box_budget {Y : ℝ} (hY : 1 ≤ Y) :
    ((physicalBox Y).card:ℝ) ≤ 15*Y ∧
      ((((⌈6*Y⌉-(-⌈6*Y⌉)).toNat+1:ℕ):ℝ) ≤ 15*Y) := by
  let A : ℤ := ⌈6*Y⌉
  have hA₀ : 0 ≤ A := Int.ceil_nonneg (by linarith)
  have hA : (A:ℝ) < 6*Y+1 := Int.ceil_lt_add_one _
  have hLen : (((A-(-A)).toNat+1:ℕ):ℝ)=2*(A:ℝ)+1 := by
    have he := Int.toNat_of_nonneg (show 0 ≤ A-(-A) by omega)
    have hr := congrArg (fun z : ℤ => (z:ℝ)) he
    push_cast at hr
    push_cast
    linarith only [hr]
  have hCard : ((physicalBox Y).card:ℝ)=2*(A:ℝ)+1 := by
    rw [physicalBox,Int.card_Icc]
    have he := Int.toNat_of_nonneg (show 0 ≤ A+1-(-A) by omega)
    have hr := congrArg (fun z : ℤ => (z:ℝ)) he
    push_cast at hr
    change (((A+1-(-A)).toNat:ℕ):ℝ)=_
    linarith only [hr]
  constructor
  · rw [hCard]
    linarith only [hA,hY]
  · change (((A-(-A)).toNat+1:ℕ):ℝ) ≤ 15*Y
    rw [hLen]
    linarith only [hA,hY]

theorem physical_fibre_count {M : ℕ} [NeZero M] {Y D : ℝ}
    (hY : 1 ≤ Y) (hD : 0 < D) (hDM : D ≤ M) (κ : ZMod M) :
    (fibreCount (physicalBox Y) (physicalBox Y) M κ:ℝ) ≤
      225*Y*(1+Y/D) := by
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY
  have hB := physical_box_budget hY
  have hh := real_fibre_count (physicalBox Y) (physicalBox Y) (by intro u hu; exact hu) κ
    (by positivity : 0 ≤ 15*Y) hD hDM hB.1 hB.2
  apply hh.trans
  have h : 15*Y ≤ 225*Y := by nlinarith only [hY]
  calc
    _ = 15*Y+225*Y^2/D := by ring
    _ ≤ 225*Y+225*Y^2/D := add_le_add h le_rfl
    _ = _ := by ring

end
end B33PhysicalFiberCount

end

section

namespace B33PhysicalMomentNorm

open Finset B33PhysicalFiberCount B33PhysicalCRTCompletion
open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Classical
noncomputable section

theorem kernel_norm {m n r : ℕ} [NeZero n] [NeZero (m*r)]
    (h : m.Coprime n) (κ c₁ c₂ u w : ℤ) :
    ‖kernel (r:=r) h κ c₁ c₂ (u:ZMod (m*r)) (w:ZMod (m*n))‖ ≤
      if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then (1:ℝ) else 0 := by
  rw [kernel_int]
  by_cases hc : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)
  · rw [if_pos hc]
    split
    · simp only [inversePhase,norm_mul,stdAddChar_norm,one_mul,le_refl]
    · norm_num
  · rw [if_neg hc,if_neg (fun hh => hc hh.2.2),norm_zero]

theorem physical_moment_box {m n r : ℕ} [NeZero n] [NeZero (m*r)]
    (h : m.Coprime n) (κ c₁ c₂ : ℤ) (Y : ℝ) (hY : 0 < Y) :
    let f := B33WindowDilation.window B33FixedMajorant.majorant Y hY
    physicalMoment (r:=r) h κ c₁ c₂ (fun u => f (u:ℝ)) (fun w => f (w:ℝ)) =
      ∑ u ∈ physicalBox Y,∑ w ∈ physicalBox Y,
        f (u:ℝ)*(kernel (r:=r) h κ c₁ c₂ (u:ZMod (m*r)) (w:ZMod (m*n))*f (w:ℝ)) := by
  dsimp only
  let f := B33WindowDilation.window B33FixedMajorant.majorant Y hY
  change physicalMoment (r:=r) h κ c₁ c₂ (fun u => f (u:ℝ)) (fun w => f (w:ℝ)) = _
  have hout (u : ℤ) (hu : u ∉ physicalBox Y) : f (u:ℝ)=0 := majorant_outside_box hY u hu
  unfold physicalMoment
  rw [tsum_eq_sum (s:=physicalBox Y) (fun u hu => by
    change f (u:ℝ)*_ = 0
    rw [hout u hu,zero_mul])]
  apply sum_congr rfl
  intro u _
  rw [tsum_eq_sum (s:=physicalBox Y) (fun w hw => by
    change _*f (w:ℝ)=0
    rw [hout w hw,mul_zero])]
  rw [mul_sum]

theorem physical_moment_norm {m n r : ℕ} [NeZero m] [NeZero n] [NeZero r]
    [NeZero (m*r)] [NeZero (m*n)] (h : m.Coprime n) (κ c₁ c₂ : ℤ)
    {Y D : ℝ} (hY : 1 ≤ Y) (hD : 0 < D) (hDM : D ≤ m) :
    let hY₀ : 0 < Y := zero_lt_one.trans_le hY
    let f := B33WindowDilation.window B33FixedMajorant.majorant Y hY₀
    ‖physicalMoment (r:=r) h κ c₁ c₂ (fun u => f (u:ℝ)) (fun w => f (w:ℝ))‖ ≤
      225*Y*(1+Y/D) := by
  dsimp only
  let hY₀ : 0 < Y := zero_lt_one.trans_le hY
  let f := B33WindowDilation.window B33FixedMajorant.majorant Y hY₀
  change ‖physicalMoment (r:=r) h κ c₁ c₂ (fun u => f (u:ℝ)) (fun w => f (w:ℝ))‖ ≤ _
  have hn (u : ℤ) : ‖f (u:ℝ)‖ ≤ 1 := B33FixedMajorant.scaled_norm_le Y hY₀ _
  have he : physicalMoment (r:=r) h κ c₁ c₂ (fun u => f (u:ℝ)) (fun w => f (w:ℝ)) =
      ∑ u ∈ physicalBox Y,∑ w ∈ physicalBox Y,
        f (u:ℝ)*(kernel (r:=r) h κ c₁ c₂ (u:ZMod (m*r)) (w:ZMod (m*n))*f (w:ℝ)) := by
    exact physical_moment_box h κ c₁ c₂ Y hY₀
  have hp (u w : ℤ) :
      ‖f (u:ℝ)*(kernel (r:=r) h κ c₁ c₂ (u:ZMod (m*r)) (w:ZMod (m*n))*f (w:ℝ))‖ ≤
        if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then (1:ℝ) else 0 := by
    rw [norm_mul,norm_mul]
    have hk := kernel_norm (r:=r) h κ c₁ c₂ u w
    have hz : 0 ≤ (if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then (1:ℝ) else 0) := by positivity
    have hh := mul_le_mul (hn u)
      (mul_le_mul hk (hn w) (norm_nonneg _) hz) (by positivity) (by norm_num : (0:ℝ) ≤ 1)
    simpa only [one_mul,mul_one] using hh
  rw [he]
  calc
    _ ≤ ∑ u ∈ physicalBox Y,∑ w ∈ physicalBox Y,
        if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then (1:ℝ) else 0 := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro u _
      exact (norm_sum_le _ _).trans (sum_le_sum (fun w _ => hp u w))
    _ = (fibreCount (physicalBox Y) (physicalBox Y) m (κ:ZMod m):ℝ) := by
      unfold fibreCount
      push_cast
      apply sum_congr rfl
      intro u _
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := physical_fibre_count hY hD hDM (κ:ZMod m)

end
end B33PhysicalMomentNorm

end

section

namespace B33CorrelationExpansion

open Finset
open scoped Classical
noncomputable section

def corr {ι Ω : Type*} (J : Finset ι) (grid : Finset Ω)
    (weight : Ω → ℝ) (a : ι → ℂ) (phase : ι → Ω → ℂ) : ℝ :=
  ∑ z ∈ grid,weight z*‖∑ j ∈ J,a j*phase j z‖^2

def pairMoment {ι Ω : Type*} (grid : Finset Ω) (weight : Ω → ℝ)
    (phase : ι → Ω → ℂ) (j k : ι) : ℂ :=
  ∑ z ∈ grid,(weight z:ℂ)*phase j z*star (phase k z)

theorem corr_expansion {ι Ω : Type*} (J : Finset ι) (grid : Finset Ω)
    (weight : Ω → ℝ) (a : ι → ℂ) (phase : ι → Ω → ℂ) :
    (corr J grid weight a phase:ℂ) =
      ∑ j ∈ J,∑ k ∈ J,a j*star (a k)*pairMoment grid weight phase j k := by
  have hs (z : Ω) : ((‖∑ j ∈ J,a j*phase j z‖^2:ℝ):ℂ) =
      (∑ j ∈ J,a j*phase j z)*star (∑ j ∈ J,a j*phase j z) := by
    simpa only [Complex.ofReal_pow,starRingEnd_apply] using
      (Complex.mul_conj' (∑ j ∈ J,a j*phase j z)).symm
  unfold corr pairMoment
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [hs,star_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro z _
  rw [star_mul]
  ring

theorem corr_le_pair_norms {ι Ω : Type*} (J : Finset ι) (grid : Finset Ω)
    (weight : Ω → ℝ) (a : ι → ℂ) (phase : ι → Ω → ℂ)
    (ha : ∀ j ∈ J,‖a j‖ ≤ 1) :
    corr J grid weight a phase ≤
      ∑ j ∈ J,∑ k ∈ J,‖pairMoment grid weight phase j k‖ := by
  have he := congrArg Complex.re (corr_expansion J grid weight a phase)
  rw [Complex.ofReal_re] at he
  rw [he]
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  rw [norm_mul,norm_mul,norm_star]
  have hc : ‖a j‖*‖a k‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (ha j hj) (ha k hk)
      (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end
end B33CorrelationExpansion

end
