import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceOscillation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.CenteredEnergy
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GridEnergy
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GridShell

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MeshSupport (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open NumberField Finset CMGold MaynardTruncated MaynardOrderPartition MaynardQuantitativeBrun
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {w u l B : ℝ} {Y H z Z : ℕ} {t : ℤ} {r : Ideal (𝓞 K) → ℕ}

def meshLeft (w : ℝ) (t : ℤ) := (1+w)^((t:ℝ)-1)

theorem meshLeft_pos (hw : 0 < w) (t : ℤ) : 0 < meshLeft w t := by
  unfold meshLeft
  positivity

theorem normCode_iff_mesh (hw : 0 < w) {F : Ideal (𝓞 K)} (hf : F ≠ 0) (t : ℤ) :
    normCode w F = t ↔ meshLeft w t < F.absNorm ∧
      (F.absNorm:ℝ) ≤ meshLeft w t * (1+w) := by
  have hbase : 1 < 1+w := by linarith
  have hn : 0 < (F.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hf))
  have he : meshLeft w t * (1+w) = (1+w)^(t:ℝ) := by
    rw [meshLeft,← Real.rpow_add_one (by positivity : 1+w ≠ 0),sub_add_cancel]
  rw [he,meshLeft,← Real.lt_logb_iff_rpow_lt hbase hn,← Real.logb_le_iff_le_rpow hbase hn]
  exact Int.ceil_eq_iff

theorem mesh_fiber (K : Type) [Field K] [NumberField K] (hw : 0 < w)
    (hy : meshLeft w t * (1+w) ≤ Y) (z : ℕ) :
    ((idealBall K Y).filter fun F => (primorial z).Coprime F.absNorm).filter
        (fun F => normCode w F = t) = screenedWindow K z (meshLeft w t) w := by
  ext F
  rw [mem_filter,mem_filter,mem_idealBall,mem_screenedWindow K (meshLeft_pos hw t).le hw.le]
  exact ⟨fun h => ⟨h.1.1.1,h.1.2,(normCode_iff_mesh hw h.1.1.1 t).mp h.2⟩,
    fun h => ⟨⟨⟨h.1,Nat.cast_le.mp (h.2.2.2.trans hy)⟩,h.2.1⟩,(normCode_iff_mesh hw h.1 t).mpr h.2.2⟩⟩

def centeredWeight (A : Finset (Ideal (𝓞 K))) (W : Ideal (𝓞 K) → E) (F : Ideal (𝓞 K)) :=
  W F - ((A.card:ℝ)⁻¹ • ∑ D ∈ A, W D)

theorem centered_fiber (B : Finset (Ideal (𝓞 K))) (p : Ideal (𝓞 K) → ℤ) (z : ℕ)
    (q : Ideal (𝓞 K) → ℝ) (hq : ∀ D ∈ B, q D ≠ 0 → (primorial z).Coprime D.absNorm)
    (t : ℤ) (W : Ideal (𝓞 K) → E) :
    let A := (B.filter fun D => (primorial z).Coprime D.absNorm).filter fun D => p D = t
    (∑ D ∈ B with p D = t, (q D-columnMean B p z q D) • W D) =
      ∑ D ∈ A, q D • centeredWeight A W D := by
  intro A
  let R := B.filter fun D => (primorial z).Coprime D.absNorm
  have hs : (B.filter fun D => p D = t).filter (fun D => (primorial z).Coprime D.absNorm) = A := by
    ext D
    simp only [A,mem_filter]
    tauto
  rw [← sum_filter_of_ne (p:=fun D => (primorial z).Coprime D.absNorm),hs]
  · let m := (∑ D ∈ A, q D)/(A.card:ℝ)
    have he (D) (hd : D ∈ A) : columnMean B p z q D = m := by
      obtain ⟨hd,ht⟩ := mem_filter.mp hd
      rw [columnMean,roughWeight,ite_eq_left (mem_filter.mp hd).2,fiberMean,ht]
      have hf : ∀ [d : DecidableEq ℤ], R.filter (fun F => p F = t) = A := by
        intro d
        ext F
        simp only [R,A,mem_filter]
      exact congrArg (fun U : Finset (Ideal (𝓞 K)) => (∑ F ∈ U, q F) / (U.card:ℝ))
        (@hf (Classical.typeDecidableEq ℤ))
    calc
      _ = ∑ D ∈ A, (q D-m) • W D := sum_congr rfl fun D hd => by rw [he D hd]
      _ = _ := by
        simp only [sub_smul,centeredWeight,smul_sub,sum_sub_distrib,←smul_sum,←sum_smul,
          smul_smul,m,div_eq_mul_inv,←sum_mul]
  · intro D hd hz
    by_contra h
    have hzero : q D = 0 := by_contra fun hq' => h (hq D (mem_filter.mp hd).1 hq')
    exact hz (by simp [columnMean,roughWeight,h,hzero])

def rankPosition (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (m : WithTop ℕ) :=
  ((S ∪ T).filter fun J => first U r J < m).card

def crossPrimeBlock (S U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (B : ℝ) (i j : ℕ)
    (V : Finset (Ideal (𝓞 K))) :=
  (extending U r B V).filter fun P => rankPosition S (crossed U r B) U r (r P) ∈ left i j

def bandPrimeBlock (S : Finset (Ideal (𝓞 K))) (H : ℕ) (l u : ℝ) (r : Ideal (𝓞 K) → ℕ) (i j : ℕ) :=
  (bandColumns K H l u).filter fun P =>
    rankPosition S (bandColumns K H l u) (primePool K H u) r (r P) ∈ left i j

def blockPrimes (A : Finset (Ideal (𝓞 K))) (d : Ideal (𝓞 K)) (w : ℝ) (t : ℤ) :=
  A ∩ primeWindow K (meshLeft w t / d.absNorm) w

def primeContrast (A G : Finset (Ideal (𝓞 K))) (d : Ideal (𝓞 K)) (W : Ideal (𝓞 K) → E) :=
  (∑ P ∈ A, W (P*d)) - ((A.card:ℝ)/G.card) • ∑ D ∈ G, W D

omit [NumberField K] in
theorem primeContrast_eq (A G : Finset (Ideal (𝓞 K))) (d : Ideal (𝓞 K)) (W : Ideal (𝓞 K) → E) :
    primeContrast A G d W = ∑ P ∈ A, centeredWeight G W (P*d) := by
  simp only [primeContrast,centeredWeight,sum_sub_distrib,sum_const,div_eq_mul_inv,
    ←smul_smul,Nat.cast_smul_eq_nsmul]

private theorem sum_crossing_smul (hr : Set.InjOn r ↑(pool K H z u))
    (f : Ideal (𝓞 K) → WithTop ℕ → E) :
    let U := pool K H z u
    (∑ D ∈ crossed U r B, parity U D • f D (first U r D)) =
      ∑ V ∈ smallSets K H z u B, (-1:ℝ)^(V.card+1) •
        ∑ P ∈ extending U r B V, f (P*modulus V) (r P) := by
  intro U
  rw [←sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  simp only [map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero]
  exact sum_crossing_primes hr (fun D m => φ (f D m))

theorem mem_blockPrimes {A : Finset (Ideal (𝓞 K))} {d P : Ideal (𝓞 K)}
    (hw : 0 < w) (hd : d ≠ 0) (t : ℤ) :
    P ∈ blockPrimes A d w t ↔ P ∈ A ∧ Prime P ∧ normCode w (P*d) = t := by
  have hs : 0 < (d.absNorm:ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd))
  rw [blockPrimes,mem_inter,mem_primeWindow K (div_nonneg (meshLeft_pos hw t).le hs.le) hw.le,
    div_lt_iff₀ hs,div_mul_eq_mul_div,le_div_iff₀ hs]
  by_cases hp : Prime P
  · rw [normCode_iff_mesh hw (mul_ne_zero hp.ne_zero hd),map_mul,Nat.cast_mul]
  · simp [hp]

omit [NumberField K] in
private theorem column_sum_weight (S T U G : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (i j : ℕ) (W : Ideal (𝓞 K) → E) :
    (∑ D ∈ G, windowWeight (columnSet S T U r i j) g D • W D) =
      ∑ D ∈ T, g D • (if D ∈ G ∧ rankPosition S T U r (first U r D) ∈ left i j then W D else 0) := by
  calc
    _ = ∑ D ∈ G with D ∈ T, if firstPosition S T U r D ∈ left i j then g D • W D else 0 := by
      simp only [sum_filter,windowWeight,columnSet,mem_filter,ite_and,ite_smul,zero_smul]
    _ = _ := by
      rw [show G.filter (fun D => D ∈ T) = T.filter (fun D => D ∈ G) by ext; simp [and_comm],
        sum_filter]
      simp only [ite_and,smul_ite,smul_zero]
      rfl

theorem centered_column_fiber (hw : 0 < w) (hy : meshLeft w t * (1+w) ≤ Y)
    (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ) (i j : ℕ)
    (hc : ∀ D ∈ T, (primorial Z).Coprime D.absNorm) (W : Ideal (𝓞 K) → E) :
    let G := screenedWindow K Z (meshLeft w t) w
    (∑ D ∈ idealBall K Y with normCode w D = t,
      centered S T U (idealBall K Y) r g (normCode w) Z i j D • W D) =
    ∑ D ∈ T, g D • (if D ∈ G ∧ rankPosition S T U r (first U r D) ∈ left i j then
      centeredWeight G W D else 0) := by
  intro G
  let q := windowWeight (columnSet S T U r i j) g
  have hq (D) (_h : D ∈ idealBall K Y) (hne : q D ≠ 0) : (primorial Z).Coprime D.absNorm := by
    by_cases hd : D ∈ T
    · exact hc _ hd
    · exact (hne (by simp [q,windowWeight,columnSet,hd])).elim
  refine (centered_fiber _ (normCode w) Z q hq t W).trans ?_
  rw [mesh_fiber K hw hy]
  exact column_sum_weight S T U G r g i j (centeredWeight G W)

private theorem screened_block_iff {P d : Ideal (𝓞 K)} (hp : Prime P) (hd : d ≠ 0)
    (hc : (primorial Z).Coprime (P*d).absNorm) (hw : 0 < w) (t : ℤ) :
    P*d ∈ screenedWindow K Z (meshLeft w t) w ↔ normCode w (P*d) = t := by
  rw [mem_screenedWindow K (meshLeft_pos hw t).le hw.le,and_iff_right (mul_ne_zero hp.ne_zero hd),
    and_iff_right hc,normCode_iff_mesh hw (mul_ne_zero hp.ne_zero hd)]

theorem centered_crossing_sum (hw : 0 < w) (hy : meshLeft w t * (1+w) ≤ Y)
    (hr : Set.InjOn r ↑(pool K H z u)) (S : Finset (Ideal (𝓞 K))) (i j : ℕ)
    (hc : ∀ D ∈ crossed (pool K H z u) r B, (primorial Z).Coprime D.absNorm)
    (W : Ideal (𝓞 K) → E) :
    let U := pool K H z u
    let T := crossed U r B
    let G := screenedWindow K Z (meshLeft w t) w
    (∑ D ∈ idealBall K Y with normCode w D = t,
      centered S T U (idealBall K Y) r (parity U) (normCode w) Z i j D • W D) =
    ∑ V ∈ smallSets K H z u B, (-1:ℝ)^(V.card+1) •
      primeContrast (blockPrimes (crossPrimeBlock S U r B i j V) (modulus V) w t) G (modulus V) W := by
  intro U T G
  let f := fun D m => if D ∈ G ∧ rankPosition S T U r m ∈ left i j then centeredWeight G W D else 0
  apply (centered_column_fiber hw hy S T U r (parity U) i j hc W).trans
  apply (sum_crossing_smul (B:=B) hr f).trans
  apply sum_congr rfl
  intro V hv
  apply congrArg (_ • ·)
  have hd := modulus_ne_zero (mem_powerset.mp (mem_filter.mp hv).1)
  rw [primeContrast_eq]
  let L := extending U r B V
  have heq : blockPrimes (crossPrimeBlock S U r B i j V) (modulus V) w t =
      L.filter fun P => P*modulus V ∈ G ∧ rankPosition S T U r (r P) ∈ left i j := by
    ext P
    rw [mem_blockPrimes hw hd,crossPrimeBlock,mem_filter,mem_filter]
    by_cases hp : P ∈ L
    · have hP := prime_of_pool (mem_filter.mp hp).1
      obtain ⟨hT,_,he,_⟩ := extend_mem hv hp
      have hm : P*modulus V ∈ T := mem_image.mpr ⟨_,hT,he⟩
      rw [show G = _ from rfl,screened_block_iff hP hd (hc _ hm) hw t]
      tauto
    · exact ⟨fun h => (hp h.1.1).elim,fun h => (hp h.1).elim⟩
  rw [heq,sum_filter]

theorem centered_band_sum (hw : 0 < w) (hy : meshLeft w t * (1+w) ≤ Y)
    (S : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (i j : ℕ)
    (hc : ∀ D ∈ bandColumns K H l u, (primorial Z).Coprime D.absNorm)
    (W : Ideal (𝓞 K) → E) :
    let U := primePool K H u
    let T := bandColumns K H l u
    let G := screenedWindow K Z (meshLeft w t) w
    (∑ D ∈ idealBall K Y with normCode w D = t,
      centered S T U (idealBall K Y) r (fun _ => 1) (normCode w) Z i j D • W D) =
    primeContrast (blockPrimes (bandPrimeBlock S H l u r i j) 1 w t) G 1 W := by
  intro U T G
  apply (centered_column_fiber hw hy S T U r (fun _ => 1) i j hc W).trans
  have hprime (P) (hp : P ∈ U) : Prime P := by
    obtain ⟨h₀,hh,_⟩ := (mem_primePool K H u P).mp hp
    exact Ideal.prime_of_isPrime h₀ hh
  have heq : blockPrimes (bandPrimeBlock S H l u r i j) 1 w t =
      T.filter fun P => P ∈ G ∧ rankPosition S T U r (first U r P) ∈ left i j := by
    ext P
    rw [mem_blockPrimes hw one_ne_zero,bandPrimeBlock,mem_filter,mul_one]
    conv_rhs => rw [mem_filter]
    by_cases hp : P ∈ T
    · have hPu := (mem_filter.mp hp).1
      have hP := hprime P hPu
      have hm : P ∈ G ↔ normCode w P = t := by
        rw [mem_screenedWindow K (meshLeft_pos hw t).le hw.le,and_iff_right hP.ne_zero,
          and_iff_right (hc _ hp),normCode_iff_mesh hw hP.ne_zero]
      rw [hm,first_prime U r hprime hPu]
      tauto
    · exact ⟨fun h => (hp h.1.1).elim,fun h => (hp h.1).elim⟩
  rw [primeContrast_eq,heq]
  conv_rhs => rw [sum_filter]
  simp only [mul_one,one_smul]
  rfl

end
end MaynardBilinear

namespace MaynardBilinear

open NumberField Finset CMGold MaynardTruncated MaynardOrderPartition MaynardQuantitativeBrun
open MaynardPreSieve
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {w u l B : ℝ} {H z : ℕ} {r : Ideal (𝓞 K) → ℕ}
variable {A U V : Finset (Ideal (𝓞 K))} {d P Q R : Ideal (𝓞 K)}

def PrimeInterval (A : Finset (Ideal (𝓞 K))) : Prop :=
  (∀ P ∈ A, Prime P) ∧
  ∀ P ∈ A, ∀ R ∈ A, ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Prime →
    P.absNorm < Q.absNorm → Q.absNorm < R.absNorm → Q ∈ A

def BlockEndpoints (A : Finset (Ideal (𝓞 K))) (d : Ideal (𝓞 K)) (w : ℝ) (lo hi : ℤ) : Prop :=
  lo ≤ hi ∧
  (∀ t : ℤ, (blockPrimes A d w t).Nonempty → lo ≤ t ∧ t ≤ hi) ∧
  (∀ t : ℤ, lo < t → t < hi →
    (primeWindow K (meshLeft w t / d.absNorm) w).filter (fun P => P.absNorm.Prime) ⊆
      blockPrimes A d w t)

omit [NumberField K] in
private theorem rankPosition_mono (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) :
    Monotone (rankPosition S T U r) := by
  intro m n h
  exact card_le_card fun _ hm => mem_filter.mpr
    ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.trans_le h⟩

private theorem left_between {i j m n k : ℕ} (hm : m ∈ left i j) (hn : n ∈ left i j)
    (h₁ : m ≤ k) (h₂ : k ≤ n) : k ∈ left i j := by
  cases i <;> rw [left,mem_Ico] at hm hn ⊢ <;> exact ⟨hm.1.trans h₁,h₂.trans_lt hn.2⟩

private theorem ranked_between (S T : Finset (Ideal (𝓞 K))) (hr : ranked U r)
    (hp : P ∈ U) (hq : Q ∈ U) (hR : R ∈ U)
    (h₁ : P.absNorm < Q.absNorm) (h₂ : Q.absNorm < R.absNorm) {i j : ℕ}
    (hl : rankPosition S T U r (r P) ∈ left i j)
    (hu : rankPosition S T U r (r R) ∈ left i j) :
    rankPosition S T U r (r Q) ∈ left i j :=
  left_between hl hu
    (rankPosition_mono S T U r (WithTop.coe_le_coe.mpr (hr.2 P hp Q hq h₁).le))
    (rankPosition_mono S T U r (WithTop.coe_le_coe.mpr (hr.2 Q hq R hR h₂).le))

theorem crossPrimeBlock_interval (hr : ranked (pool K H z u) r) (S : Finset (Ideal (𝓞 K)))
    (B : ℝ) (i j : ℕ) (V : Finset (Ideal (𝓞 K))) :
    PrimeInterval (crossPrimeBlock S (pool K H z u) r B i j V) := by
  refine ⟨fun _ h => prime_of_pool (mem_filter.mp (mem_filter.mp h).1).1,?_⟩
  intro P hp R hR Q hQ hq hpq hqr
  obtain ⟨hpe,hpl⟩ := mem_filter.mp hp
  obtain ⟨hre,hrl⟩ := mem_filter.mp hR
  obtain ⟨hpu,_,hpB⟩ := mem_filter.mp hpe
  obtain ⟨hru,hrv,_⟩ := mem_filter.mp hre
  have hm : Q ∈ pool K H z u := by
    have hlow : (z:ℝ) < P.absNorm :=
      rough_of_norm_coprime K (Z:=(z:ℝ)) (Nat.cast_nonneg _)
        (by simpa using (mem_pool.mp hpu).2.2.2) (prime_of_pool hpu) (dvd_refl P)
    have hzQ : z < Q.absNorm := (Nat.cast_lt.mp hlow).trans hpq
    refine mem_pool.mpr ⟨hQ.ne_zero,Ideal.isPrime_of_prime hQ,
      (Nat.cast_le.mpr hqr.le).trans (mem_pool.mp hru).2.2.1,?_⟩
    rw [Nat.coprime_comm,hq.coprime_iff_not_dvd,hq.dvd_primorial_iff]
    exact hzQ.not_ge
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,?_,?_⟩,
    ranked_between S _ hr hpu hm hru hpq hqr hpl hrl⟩
  · exact fun F hf => (hr.2 Q hm R hru hqr).trans (hrv F hf)
  · exact hpB.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpq.le) (Nat.cast_nonneg _))

theorem bandPrimeBlock_interval (hr : ranked (primePool K H u) r) (S : Finset (Ideal (𝓞 K)))
    (l : ℝ) (i j : ℕ) : PrimeInterval (bandPrimeBlock S H l u r i j) := by
  constructor
  · intro P hp
    obtain ⟨h0,hpr,_⟩ := (mem_primePool K H u P).mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact Ideal.prime_of_isPrime h0 hpr
  intro P hp R hR Q hQ _ hpq hqr
  obtain ⟨hpe,hpl⟩ := mem_filter.mp hp
  obtain ⟨hre,hrl⟩ := mem_filter.mp hR
  obtain ⟨hpu,hlo⟩ := mem_filter.mp hpe
  have hru := (mem_filter.mp hre).1
  have hm : Q ∈ primePool K H u := (mem_primePool K H u Q).mpr
    ⟨hQ.ne_zero,Ideal.isPrime_of_prime hQ,(Nat.cast_le.mpr hqr.le).trans
      ((mem_primePool K H u R).mp hru).2.2⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hlo.trans (Nat.cast_lt.mpr hpq)⟩,
    ranked_between S _ hr hpu hm hru hpq hqr hpl hrl⟩

private theorem norm_lt_of_code (hw : 0 < w) (hd : d ≠ 0) (hq : Prime Q)
    (h : normCode w (P*d) < normCode w (Q*d)) : P.absNorm < Q.absNorm := by
  by_contra! hle
  have hq0 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero hq.ne_zero hd))
  apply h.not_ge
  apply Int.ceil_mono
  apply Real.logb_le_logb_of_le (by linarith : 1 < 1+w) (Nat.cast_pos.mpr hq0)
  rw [map_mul,map_mul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ hle)

theorem PrimeInterval.endpoints (ha : PrimeInterval A) (hw : 0 < w) (hd : d ≠ 0) :
    ∃ lo hi : ℤ, BlockEndpoints A d w lo hi := by
  rcases A.eq_empty_or_nonempty with h | h
  · subst A
    exact ⟨0,0,le_rfl,by simp [blockPrimes],fun t hl hu => (hl.not_ge hu.le).elim⟩
  let f := fun P : Ideal (𝓞 K) => normCode w (P*d)
  obtain ⟨P,hp,hlo⟩ := A.exists_min_image f h
  obtain ⟨R,hr,hhi⟩ := A.exists_max_image f h
  refine ⟨f P,f R,hlo R hr,?_,?_⟩
  · rintro t ⟨Q,hq⟩
    obtain ⟨hm,_,ht⟩ := (mem_blockPrimes hw hd t).mp hq
    exact ⟨(hlo Q hm).trans_eq ht,ht.symm.trans_le (hhi Q hm)⟩
  intro t hl hu Q hq
  obtain ⟨hm,hN⟩ := mem_filter.mp hq
  have hprime := ((mem_primeWindow K (div_nonneg (meshLeft_pos hw t).le (Nat.cast_nonneg _))
    hw.le Q).mp hm).1
  have ht : f Q = t := ((mem_blockPrimes (A:={Q}) hw hd t).mp
    (mem_inter.mpr ⟨mem_singleton_self _,hm⟩)).2.2
  exact mem_inter.mpr ⟨ha.2 P hp R hr Q hprime hN
    (norm_lt_of_code hw hd hprime (hl.trans_eq ht.symm))
    (norm_lt_of_code hw hd (ha.1 R hr) (ht.trans_lt hu)),hm⟩

theorem crossPrimeBlock_endpoints (hr : ranked (pool K H z u) r) (S : Finset (Ideal (𝓞 K)))
    (B : ℝ) (i j : ℕ) (hv : V ⊆ pool K H z u) (hw : 0 < w) :
    ∃ lo hi : ℤ, BlockEndpoints (crossPrimeBlock S (pool K H z u) r B i j V) (modulus V) w lo hi :=
  (crossPrimeBlock_interval hr S B i j V).endpoints hw (modulus_ne_zero hv)

theorem bandPrimeBlock_endpoints (hr : ranked (primePool K H u) r) (S : Finset (Ideal (𝓞 K)))
    (l : ℝ) (i j : ℕ) (hw : 0 < w) :
    ∃ lo hi : ℤ, BlockEndpoints (bandPrimeBlock S H l u r i j) 1 w lo hi :=
  (bandPrimeBlock_interval hr S l i j).endpoints hw one_ne_zero

theorem BlockEndpoints.at_boundary {lo hi t : ℤ} (he : BlockEndpoints A d w lo hi)
    (hne : (blockPrimes A d w t).Nonempty)
    (hp : ¬ (primeWindow K (meshLeft w t / d.absNorm) w).filter (fun P => P.absNorm.Prime) ⊆
      blockPrimes A d w t) : t = lo ∨ t = hi := by
  obtain ⟨hl,hu⟩ := he.2.1 t hne
  by_cases ht : t = lo
  · exact Or.inl ht
  by_cases ht' : t = hi
  · exact Or.inr ht'
  exact (hp (he.2.2 t (lt_of_le_of_ne hl (Ne.symm ht)) (lt_of_le_of_ne hu ht'))).elim

theorem BlockEndpoints.partial_card {lo hi : ℤ} (he : BlockEndpoints A d w lo hi) (T : Finset ℤ) :
    (T.filter (fun t => (blockPrimes A d w t).Nonempty ∧
      ¬ (primeWindow K (meshLeft w t / d.absNorm) w).filter (fun P => P.absNorm.Prime) ⊆
        blockPrimes A d w t)).card ≤ 2 := by
  apply le_trans _ (card_le_two (a:=lo) (b:=hi))
  apply card_le_card
  intro t ht
  obtain ⟨_,hne,hp⟩ := mem_filter.mp ht
  simpa only [mem_insert,mem_singleton] using he.at_boundary hne hp

end
end MaynardBilinear

namespace MaynardGridMoment

open Finset Filter NumberField CMGold MaynardClassOrbit MaynardBilinear MaynardMaximal
open MaynardArchGrid MaynardIntegralCoordinates MaynardKernelReduction
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n θ : ℕ}

section Relative

variable (I : (Ideal (𝓞 K))⁰) (d : Ideal (𝓞 K))

def relativeSubgroup : AddSubgroup ↥I.val :=
  (d*I.val).toAddSubgroup.addSubgroupOf I.val.toAddSubgroup

abbrev RelativeClass := ↥I.val ⧸ relativeSubgroup I d

def relativeClass (x : ↥I.val) : RelativeClass I d := QuotientAddGroup.mk x

omit [NumberField K] in
theorem relativeClass_eq (x y : ↥I.val) :
    relativeClass I d x = relativeClass I d y ↔ x.val-y.val ∈ d*I.val :=
  QuotientAddGroup.eq_iff_sub_mem

theorem relativeClass_card : Nat.card (RelativeClass I d) = d.absNorm := by
  change (d*I.val).toAddSubgroup.relIndex I.val.toAddSubgroup = _
  apply Nat.mul_right_cancel (Ideal.absNorm_pos_of_nonZeroDivisors I)
  rw [←map_mul,Ideal.absNorm_eq_index I.val,Ideal.absNorm_eq_index (d*I.val)]
  exact AddSubgroup.relIndex_mul_index (show (d*I.val).toAddSubgroup ≤ I.val.toAddSubgroup
    from fun _ h => Ideal.mul_le_right h)

def classRep (u : RelativeClass I d) : ↥I.val := Quotient.out u

omit [NumberField K] in
theorem relativeClass_rep (u : RelativeClass I d) : relativeClass I d (classRep I d u) = u :=
  Quotient.out_eq u

omit [NumberField K] in
theorem classRep_injective : Function.Injective (classRep I d) :=
  Function.LeftInverse.injective (relativeClass_rep I d)

def relativeCount (Y : Finset ↥I.val) (r : ↥I.val) (F : Ideal (𝓞 K)) : ℝ :=
  ((Y.filter fun y => quotientIdeal I y = F ∧ y.val-r.val ∈ d*I.val).card:ℝ)

omit [NumberField K] in
theorem sum_weight_relative (Y : Finset ↥I.val) (r : ↥I.val)
    (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ) :
    (∑ y ∈ Y with y.val - r.val ∈ d*I.val, weight I T g y) =
      ∑ F ∈ T, g F * relativeCount I d Y r F := by
  have he (F : Ideal (𝓞 K)) : g F * relativeCount I d Y r F =
      ∑ y ∈ Y with y.val-r.val ∈ d*I.val, if quotientIdeal I y = F then g F else 0 := by
    rw [←sum_filter,filter_filter]
    have hs : Y.filter (fun y => y.val-r.val ∈ d*I.val ∧ quotientIdeal I y = F) =
        Y.filter (fun y => quotientIdeal I y = F ∧ y.val-r.val ∈ d*I.val) := by
      ext y
      simp only [mem_filter,and_comm]
    rw [hs,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp_rw [he]
  rw [sum_comm]
  simp only [weight,sum_ite_eq]

end Relative

theorem gridModulus_ne_zero {q : ℕ} (hq : 0 < q) : spanI (q:𝓞 K) ≠ 0 :=
  mt spanI_eq_zero.mp (Nat.cast_ne_zero.mpr hq.ne')

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)

include hn E in
theorem gridModulus_norm (q : ℕ) : (spanI (q:𝓞 K)).absNorm = q^n := by
  have hdeg : deg K = n :=
    (deg_eq K).trans (E.toLinearEquiv.finrank_eq.symm.trans (MaynardPureNorm.radical_finrank hn θ))
  rw [absNorm_spanI,nrm_natCast,hdeg]

theorem castVector_congr {q : ℕ} {x y : ↥I.val} (h : x.val-y.val ∈ spanI (q:𝓞 K)*I.val) :
    castVector q (coordinates hn E x.val) = castVector q (coordinates hn E y.val) := by
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp h
  apply (coeffResidues_eq_iff q _ _).mpr
  exact ⟨coordinates hn E z,by rw [←map_sub,←hz,←nsmul_eq_mul,map_nsmul]⟩

def residueReps (q : ℕ) (hq : 0 < q) (t : Fin n → ZMod q) : Finset ↥I.val :=
  let d := spanI (q:𝓞 K)
  let : Finite (RelativeClass I d) := Nat.finite_of_card_ne_zero
    ((relativeClass_card I d).trans (gridModulus_norm hn E q) ▸ pow_ne_zero _ hq.ne')
  let : Fintype (RelativeClass I d) := Fintype.ofFinite _
  (univ.image (classRep I d)).filter fun x => castVector q (coordinates hn E x.val) = t

theorem residueReps_card (q : ℕ) (hq : 0 < q) (t : Fin n → ZMod q) :
    (residueReps hn E I q hq t).card ≤ q^n := by
  let d := spanI (q:𝓞 K)
  have he := (relativeClass_card I d).trans (gridModulus_norm hn E q)
  let : Finite (RelativeClass I d) := Nat.finite_of_card_ne_zero (he ▸ pow_ne_zero _ hq.ne')
  let : Fintype (RelativeClass I d) := Fintype.ofFinite _
  apply (card_le_card (filter_subset ..)).trans
  apply card_image_le.trans
  rw [card_univ,← Nat.card_eq_fintype_card]
  exact he.le

theorem mem_residueReps (q : ℕ) (hq : 0 < q) (t : Fin n → ZMod q) (x : ↥I.val) :
    x ∈ residueReps hn E I q hq t ↔
      classRep I (spanI (q:𝓞 K)) (relativeClass I (spanI (q:𝓞 K)) x) = x ∧
      castVector q (coordinates hn E x.val) = t := by
  let d := spanI (q:𝓞 K)
  have he := (relativeClass_card I d).trans (gridModulus_norm hn E q)
  let : Finite (RelativeClass I d) := Nat.finite_of_card_ne_zero (he ▸ pow_ne_zero _ hq.ne')
  let : Fintype (RelativeClass I d) := Fintype.ofFinite _
  unfold residueReps
  dsimp only
  rw [mem_filter,mem_image]
  apply and_congr_left'
  constructor
  · rintro ⟨u,_,rfl⟩
    rw [relativeClass_rep]
  · intro h
    exact ⟨_,mem_univ _,h⟩

theorem sum_residueReps {β : Type*} [AddCommMonoid β] (q : ℕ) (hq : 0 < q)
    (t : Fin n → ZMod q) (Y : Finset ↥I.val) (f : ↥I.val → β) :
    (∑ y ∈ Y with castVector q (coordinates hn E y.val) = t, f y) =
      ∑ r ∈ residueReps hn E I q hq t, ∑ y ∈ Y with y.val-r.val ∈ spanI (q:𝓞 K)*I.val, f y := by
  let d := spanI (q:𝓞 K)
  let g := fun y => classRep I d (relativeClass I d y)
  have hc (y : ↥I.val) : y.val-(g y).val ∈ d*I.val :=
    (relativeClass_eq I d _ _).mp (relativeClass_rep I d _).symm
  have hmap (y) (hy : y ∈ Y.filter fun y => castVector q (coordinates hn E y.val) = t) :
      g y ∈ residueReps hn E I q hq t :=
    (mem_residueReps hn E I q hq t _).mpr ⟨by unfold g d; rw [relativeClass_rep],
      (castVector_congr hn E I (hc y)).symm.trans (mem_filter.mp hy).2⟩
  rw [← sum_fiberwise_of_maps_to (g:=g) hmap]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr',hcast⟩ := (mem_residueReps hn E I q hq t r).mp hr
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  rw [filter_filter,mem_filter,mem_filter]
  apply and_congr_right'
  constructor
  · exact fun h => h.2 ▸ hc y
  · intro h
    exact ⟨(castVector_congr hn E I h).trans hcast,
      (congrArg (classRep I d) ((relativeClass_eq I d y r).mpr h)).trans hr'⟩

def gridFiber (H : ℕ) (A C D : ℝ) (z : Fin n → ℤ) : Finset ↥I.val :=
  (insideBall hn E I A C H).filter fun y =>
    grid ((H:ℝ)/A) H D (coordinates hn E y.val) = z

theorem gridWeight_eq (H : ℕ) (A C D : ℝ) (q : ℕ) (hq : 0 < q)
    (t : Label n q) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ) :
    gridWeight hn E I H A C T g D q t =
      ∑ r ∈ residueReps hn E I q hq t.2,
        ∑ F ∈ T, g F * relativeCount I (spanI (q:𝓞 K)) (gridFiber hn E I H A C D t.1) r F := by
  have he : (insideBall hn E I A C H).filter (fun y => columnLabel hn E I H A D q y = t) =
      (gridFiber hn E I H A C D t.1).filter
        (fun y => castVector q (coordinates hn E y.val) = t.2) := by
    ext y
    simp only [gridFiber,columnLabel,label,mem_filter,Prod.ext_iff,and_assoc]
  rw [gridWeight,he,sum_residueReps hn E I q hq]
  exact sum_congr rfl fun r _ => sum_weight_relative _ _ _ r T g

end
end MaynardGridMoment

namespace MaynardBilinear

open Finset Filter NumberField CMGold MaynardMaximal MaynardIntegralCoordinates
  MaynardArchIntersection MaynardClassOrbit MaynardGridShell MaynardGridMoment
  MaynardTruncated MaynardPreSieve MaynardArchGrid
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n θ H q : ℕ}
  {w X τ B A C D u l : ℝ} {t : ℤ} {P d : Ideal (𝓞 K)}
  {V S : Finset (Ideal (𝓞 K))} {r : Ideal (𝓞 K) → ℕ} {i j : ℕ}

private theorem mesh_before (hw : 0 < w) {s t : ℤ} (hst : s < t) :
    meshLeft w s ≤ meshLeft w t/(1+w) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+w),meshLeft,meshLeft,
    ←Real.rpow_add_one (by positivity : 1+w ≠ 0),sub_add_cancel]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hw.le)
    (by exact_mod_cast (show s ≤ t-1 by omega))

theorem sum_meshLeft_mul (hw : 0 < w) (hX : 0 ≤ X) (T : Finset ℤ)
    (hT : ∀ t ∈ T, meshLeft w t ≤ X) :
    w * ∑ t ∈ T, meshLeft w t ≤ (1+w)*X := by
  induction T using Finset.strongInductionOn generalizing X with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty,mul_zero]; positivity
    let t := T.max' h
    have ht : t ∈ T := T.max'_mem h
    have hp := meshLeft_pos hw t
    have hl := ih (T.erase t) (erase_ssubset ht)
      (by positivity : 0 ≤ meshLeft w t/(1+w))
      (fun _ hs => mesh_before hw (T.lt_max'_of_mem_erase_max' h hs))
    rw [mul_div_cancel₀ _ (by positivity : 1+w ≠ 0)] at hl
    rw [←sum_erase_add _ _ ht,mul_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hT t ht) (by positivity : 0 ≤ 1+w))
    rw [add_mul,one_mul]
    exact add_le_add_left hl _

theorem sum_meshLeft_le (hw : 0 < w) (hw' : w ≤ 1) (hX : 0 ≤ X) (T : Finset ℤ)
    (hT : ∀ t ∈ T, meshLeft w t ≤ X) :
    ∑ t ∈ T, meshLeft w t ≤ 2*X/w := by
  rw [le_div_iff₀ hw,mul_comm]
  exact (sum_meshLeft_mul hw hX T hT).trans (mul_le_mul_of_nonneg_right (by linarith) hX)

theorem meshLeft_div_lower (hw : 0 < w) (hw' : w ≤ 1) (hH : 2 ≤ (H:ℝ)^(τ/2))
    (hd : P*d ≠ 0) (ht : normCode w (P*d) = t) (hP : (H:ℝ)^τ ≤ P.absNorm) :
    (H:ℝ)^(τ/2) ≤ meshLeft w t/d.absNorm := by
  have hdn : 0 < (d.absNorm:ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (right_ne_zero_of_mul hd)))
  have hH' : 0 < (H:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg H)] at hH
    by_cases e : τ/2 = 0
    · rw [e,Real.rpow_zero] at hH; norm_num at hH
    · rw [Real.zero_rpow e] at hH; norm_num at hH
  have hu := ((normCode_iff_mesh hw hd t).mp ht).2
  rw [map_mul,Nat.cast_mul] at hu
  have hle : (H:ℝ)^(τ/2)*(1+w) ≤ (P.absNorm:ℝ) := by
    apply le_trans _ hP
    apply (mul_le_mul_of_nonneg_left (by linarith : 1+w ≤ (H:ℝ)^(τ/2)) (by positivity)).trans_eq
    rw [←Real.rpow_add hH',add_halves]
  rw [le_div_iff₀ hdn]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+w)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hle hdn.le).trans hu

theorem blockPrimes_mesh_lower {U : Finset (Ideal (𝓞 K))}
    (hw : 0 < w) (hw' : w ≤ 1) (hH : 2 ≤ (H:ℝ)^(τ/2)) (hd : d ≠ 0)
    (hp : (blockPrimes U d w t).Nonempty) (hl : ∀ P ∈ U, (H:ℝ)^τ ≤ P.absNorm) :
    (H:ℝ)^(τ/2) ≤ meshLeft w t/d.absNorm := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨hu,hP,ht⟩ := (mem_blockPrimes hw hd t).mp hp
  exact meshLeft_div_lower hw hw' hH (mul_ne_zero hP.ne_zero hd) ht (hl P hu)

theorem crossPrimeBlock_norm (hP : P ∈ crossPrimeBlock S (pool K H ⌊(H:ℝ)^τ⌋₊ u) r B i j V) :
    (H:ℝ)^τ < P.absNorm ∧ B < ((P*modulus V).absNorm:ℝ) := by
  obtain ⟨hU,_,hB⟩ := mem_filter.mp (mem_filter.mp hP).1
  rw [map_mul,Nat.cast_mul]
  exact ⟨rough_of_norm_coprime K (by positivity : 0 ≤ (H:ℝ)^τ)
    (mem_pool.mp hU).2.2.2 (prime_of_pool hU) (dvd_refl P),hB⟩

theorem crossing_mesh_lower (hw : 0 < w) (hw' : w ≤ 1) (hH : 2 ≤ (H:ℝ)^(τ/2))
    (hV : V ∈ smallSets K H ⌊(H:ℝ)^τ⌋₊ u B)
    (hp : (blockPrimes (crossPrimeBlock S (pool K H ⌊(H:ℝ)^τ⌋₊ u) r B i j V)
      (modulus V) w t).Nonempty) :
    (H:ℝ)^(τ/2) ≤ meshLeft w t/(modulus V).absNorm :=
  blockPrimes_mesh_lower hw hw' hH (modulus_ne_zero (mem_powerset.mp (mem_filter.mp hV).1))
    hp (fun _ hP => (crossPrimeBlock_norm hP).1.le)

theorem band_mesh_lower (hw : 0 < w) (hw' : w ≤ 1) (hH : 2 ≤ (H:ℝ)^(τ/2))
    (hH' : 1 ≤ (H:ℝ)) (hl : τ ≤ l)
    (hp : (blockPrimes (bandPrimeBlock S H l u r i j) 1 w t).Nonempty) :
    (H:ℝ)^(τ/2) ≤ meshLeft w t := by
  have h := blockPrimes_mesh_lower hw hw' hH one_ne_zero hp
    (fun _ hP => (Real.rpow_le_rpow_of_exponent_le hH' hl).trans
      (mem_filter.mp (mem_filter.mp hP).1).2.le)
  rwa [map_one,Nat.cast_one,div_one] at h

def insideScale (n θ : ℕ) (I : (Ideal (𝓞 K))⁰) (C : ℝ) : ℝ :=
  (max 1 (θ:ℝ)*columnScale n I C)^n

theorem insideScale_ge_one (hn : 0 < n) (θ : ℕ) (I : (Ideal (𝓞 K))⁰) (hC : 1 ≤ C) :
    1 ≤ insideScale n θ I C :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_max_left ..) (columnScale_ge_one hn I hC))

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)

theorem inside_norm_le (hC : 1 ≤ C) (hA : 0 < A)
    (y : ↥I.val) (hy : y ∈ insideBall hn E I A C H) :
    ((quotientIdeal I y).absNorm:ℝ) ≤ insideScale n θ I C * ((H:ℝ)/A)^n := by
  have hdeg : deg K = n := (deg_eq K).trans
    (E.toLinearEquiv.finrank_eq.symm.trans (MaynardPureNorm.radical_finrank hn θ))
  have hI : 1 ≤ (I.val.absNorm:ℝ) := by
    exact_mod_cast (show 1 ≤ I.val.absNorm from Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hcoord := (MaynardCell.mem_coordinateBall hn E I _ y).mp hy
  have hC' := zero_lt_one.trans_le hC
  have hemb := emb_of_coordinates hn E y.val (by positivity) hcoord
  calc
    _ ≤ (nrm y.val:ℝ) := by
      rw [quotient_norm]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hI
    _ ≤ ‖emb y.val‖ ^ deg K := nrm_upper_of_emb_le (norm_nonneg _) (fun v => norm_le_pi_norm _ v)
    _ ≤ _ := by
      rw [hdeg,insideScale,←mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) (hemb.trans_eq ?_)
      unfold columnScale
      ring

theorem inside_mesh_le (hC : 1 ≤ C) (hA : 0 < A) (hw : 0 < w)
    (y : ↥I.val) (hy : y ∈ insideBall hn E I A C H) (hy0 : y.val ≠ 0) :
    meshLeft w (normCode w (quotientIdeal I y)) ≤ insideScale n θ I C * ((H:ℝ)/A)^n :=
  ((normCode_iff_mesh hw ((quotient_ne I y).mpr hy0) _).mp rfl).1.le.trans
    (inside_norm_le hn E I hC hA y hy)

theorem gridWeight_mesh_upper {g : Ideal (𝓞 K) → ℝ} {z : Label n q}
    (hC : 1 ≤ C) (hA : 0 < A) (hw : 0 < w)
    (hS : ∀ F ∈ S, g F ≠ 0 → F ≠ 0 ∧ normCode w F = t)
    (hg : gridWeight hn E I H A C S g D q z ≠ 0) :
    meshLeft w t ≤ insideScale n θ I C * ((H:ℝ)/A)^n := by
  obtain ⟨y,hy,hy'⟩ := exists_ne_zero_of_sum_ne_zero hg
  unfold weight at hy'
  split_ifs at hy' with hmem
  · obtain ⟨hne,ht⟩ := hS _ hmem hy'
    rw [←ht]
    exact inside_mesh_le hn E I hC hA hw y (mem_filter.mp hy).1 ((quotient_ne I y).mp hne)
  · exact (hy' rfl).elim

theorem relativeCount_mesh_upper {z : Fin n → ℤ} {F : Ideal (𝓞 K)} {v : ↥I.val}
    (hC : 1 ≤ C) (hA : 0 < A) (hw : 0 < w)
    (hf : F ≠ 0) (ht : normCode w F = t)
    (hcnt : relativeCount I d (gridFiber hn E I H A C D z) v F ≠ 0) :
    meshLeft w t ≤ insideScale n θ I C * ((H:ℝ)/A)^n := by
  unfold relativeCount at hcnt
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hcnt))
  obtain ⟨hY,he,_⟩ := mem_filter.mp hy
  subst F
  rw [←ht]
  exact inside_mesh_le hn E I hC hA hw y (mem_filter.mp hY).1 ((quotient_ne I y).mp hf)

open MaynardQuantitativeBrun in
theorem primeContrast_mesh_upper {z : Fin n → ℤ} {v : ↥I.val} {a : Ideal (𝓞 K)}
    {U : Finset (Ideal (𝓞 K))} {Z : ℕ}
    (hC : 1 ≤ C) (hA : 0 < A) (hw : 0 < w) (hd : d ≠ 0)
    (hp : primeContrast (blockPrimes U d w t) (screenedWindow K Z (meshLeft w t) w) d
      (relativeCount I a (gridFiber hn E I H A C D z) v) ≠ 0) :
    meshLeft w t ≤ insideScale n θ I C * ((H:ℝ)/A)^n := by
  by_contra hh
  let f := relativeCount I a (gridFiber hn E I H A C D z) v
  have hf (F : Ideal (𝓞 K)) (hne : F ≠ 0) (heq : normCode w F = t) : f F = 0 :=
    by_contra fun h => hh (relativeCount_mesh_upper hn E I hC hA hw hne heq h)
  have h₁ : (∑ P ∈ blockPrimes U d w t, f (P*d)) = 0 := by
    apply sum_eq_zero
    intro P hP
    obtain ⟨_,hprime,heq⟩ := (mem_blockPrimes hw hd t).mp hP
    exact hf _ (mul_ne_zero hprime.ne_zero hd) heq
  have h₂ : (∑ F ∈ screenedWindow K Z (meshLeft w t) w, f F) = 0 := by
    apply sum_eq_zero
    intro F hF
    obtain ⟨h₀,_,hm⟩ := (mem_screenedWindow K (meshLeft_pos hw t).le hw.le F).mp hF
    exact hf F h₀ ((normCode_iff_mesh hw h₀ t).mpr hm)
  exact hp (by unfold primeContrast; rw [h₁,h₂,smul_zero,sub_zero])

end
end MaynardBilinear
