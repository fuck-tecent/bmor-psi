import Conjectures.Erdos.Oai14Beal.JetBoundsPart04
import Conjectures.Erdos.Oai14Beal.JetsPart02
import Conjectures.Erdos.Oai14Beal.JetsPart03
import Conjectures.Erdos.P364.BaseState

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QPeriods.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution
open NeutralSubstitution (logBand logBand_lo logBand_hi prime_pos prime_log_pos)
open Real Filter
open scoped Topology

private def Close (δ L x y : ℝ) : Prop :=
  ∃ n : ℤ, |x - y - n * L| ≤ δ

private lemma add_period (hpnt : PrimeEstimate.Result) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (d R : ℝ) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧ ∀ i, Close δ (L i) (log p.val) d := by
  obtain ⟨c, hc, hc'⟩ := hpnt.exists_prime
  have herr : ∀ᶠ x : ℝ in atTop, exp (-c * √x) ≤ δ / 2 := by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_le_const (half_pos hδ)
  have hfact (i) : Fact (0 < L i) := ⟨hL i⟩
  let a (i) : AddCircle (L i) := (1 : ℝ)
  have hrec := (mapClusterPt_zero_atTop_nsmul a).frequently
    (p := fun x => ‖x‖ < δ / 2)
    (continuous_norm.continuousAt.eventually (gt_mem_nhds <| by simpa using half_pos hδ))
  obtain ⟨n, hn, ⟨p, hp, hp'⟩, he, hR⟩ := (hrec.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d)).eventually
      (hc'.and <| herr.and (eventually_ge_atTop R)))).exists
  refine ⟨p, hR.trans hp.le, fun i => ?_⟩
  have hi := (norm_le_pi_norm _ i).trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  exact ⟨round ((L i)⁻¹ * n), abs_le.mpr (by constructor <;> linarith [(abs_le.mp hi).1,
    (abs_le.mp hi).2])⟩

private lemma mesh {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x/d ∧ |n*d - x| ≤ d := by
  have hlo := Nat.floor_le (div_nonneg hx hd.le)
  have hhi := Nat.lt_floor_add_one (x/d)
  exact ⟨_, hlo, abs_le.mpr (by
    constructor
    · linarith [(div_lt_iff₀ hd).mp hhi]
    · linarith [(le_div_iff₀ hd).mp hlo])⟩

private lemma tune {d δ L y t x D : ℝ} {n : ℕ}
    (hx : Close d L x (y - t)) (hD : Close δ L D d)
    (hδ : n * δ ≤ d) (hn : |n*d - x| ≤ d) :
    Close (3*d) L (t + n*D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  refine ⟨k + n * m, ?_⟩
  push_cast
  calc
    _ = |(x - (y-t) - k*L) + n * (D - d - m*L) + (n*d - x)| := by congr 1; ring
    _ ≤ |x - (y-t) - k*L| + |(n:ℝ) * (D - d - m*L)| + |n*d - x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by
      rw [abs_mul, Nat.abs_cast]
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]

private lemma approx_crt (hpnt : PrimeEstimate.Result) (R : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin N → Nat.Primes, (∀ i, R ≤ log (P i).val) ∧
      ∃ T ≥ (0 : ℝ), ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, Close ε (log (P i).val) x (y i) := by
  induction N generalizing ε with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ N ih =>
    let d := ε / 3
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨P, hP, T, hT, hc⟩ := ih hd
    let δ := d / (T/d + 1)
    obtain ⟨q, hq, hq'⟩ := add_period hpnt (δ := δ) (by unfold δ; positivity)
      (fun i => log (P i).val) (fun _ => prime_log_pos _) d R
    let D := log q.val
    have hD : 0 < D := prime_log_pos _
    refine ⟨Fin.cons q P, ?_, D + (T/d)*D, by positivity, ?_⟩
    · simpa [Fin.forall_fin_succ] using And.intro hq hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD (y 0) 0).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + k * D
    change t ∈ Set.Ico 0 D at hk
    obtain ⟨x, hx, hxy⟩ := hc (fun i => y i.succ - t)
    obtain ⟨n, hn, hn'⟩ := mesh hx.1 hd
    have hnT := hn.trans (div_le_div_of_nonneg_right hx.2 hd.le)
    have hδ : (n : ℝ) * δ ≤ d := by
      unfold δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ d]
      exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le
    refine ⟨t + n * D, ⟨add_nonneg hk.1 (by positivity),
      (add_le_add) hk.2.le (mul_le_mul_of_nonneg_right hnT hD.le)⟩, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · refine ⟨k + n, ?_⟩
      dsimp [t, D]
      push_cast
      ring_nf
      simpa using hε.le
    · intro i
      rw [show ε = 3 * d by unfold d; ring]
      exact tune (hxy i) (hq' i) hδ hn'


open scoped Classical




 
private lemma dense_joint (hpnt : PrimeEstimate.Result) (R : ℝ)
    {J : Type} [Fintype J] {N : J → ℕ} (f : ∀ j, Fin (N j) → ℝ)
    (A : J → ℝ → Prop) (h : ∀ j, ∀ᶠ t in atTop, ∃ i, A j (t + f j i))
    {e ε : ℝ} (he : 0 < e) (hε : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ j B y, ∃ t ≥ B, A j t ∧ Close ε (e * log p.val) t y := by
  let U := ∀ j : J, Fin (N j)
  let b := Fintype.equivFin U
  obtain ⟨P,hP,_,_,hc⟩ := approx_crt hpnt R (Fintype.card U) (div_pos hε he)
  by_contra! hbad
  choose a B y hy using (fun i => hbad _ (hP i))
  let r i := f (a i) (b.symm i (a i))
  have ht : ∀ᶠ t in atTop, ∀ i, B i ≤ t + r i := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (B i - r i)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((eventually_all.mpr h).and ht)
  obtain ⟨x,hx,hxy⟩ := hc (fun i => (y i - r i - t) / e)
  obtain ⟨ha,hb⟩ := ht (t + e*x) (le_add_of_nonneg_right (mul_nonneg he.le hx.1))
  choose u hu using ha
  let i := b u
  have hi : A (a i) (t + e*x + r i) := by
    simpa only [r, i, Equiv.symm_apply_apply] using hu (a i)
  apply hy i _ (hb i) hi
  obtain ⟨k,hk⟩ := hxy i
  refine ⟨k, ?_⟩
  rw [le_div_iff₀ he, ← abs_of_pos he, ← abs_mul, abs_of_pos he] at hk
  convert hk using 2
  field_simp
  <;> ring

def CoversPower (p : Nat.Primes) (e : ℕ) {ι : Type} (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^((e:ℤ)*n) * u ∈ D i

lemma CoversPower.scale {p : Nat.Primes} {e : ℕ} {ι : Type} {D : ι → Band}
    (h : CoversPower p e D) {c : ℝ} (hc : 0 < c) :
    CoversPower p e (fun i => (D i).scale c hc) := by
  intro u hu
  obtain ⟨i,n,hn⟩ := h (u/c) (div_pos hu hc)
  exact ⟨i,n,by simpa [Band.mem_scale, mul_div_assoc] using hn⟩

lemma covering_joint (hpnt : PrimeEstimate.Result) {e : ℕ} (he : 0 < e)
    {J : Type} [Fintype J] [Nonempty J] {N : J → ℕ} (f : ∀ j, Fin (N j) → ℝ)
    {g : J → ℝ} (hg : ∀ j, 0 < g j) (A : J → ℝ → Prop)
    (h : ∀ j, ∀ᶠ t in atTop, ∃ i, A j (t + f j i)) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
      ∀ B : ℝ, ∃ t : J → Fin m → ℝ, (∀ j i, B ≤ t j i ∧ A j (t j i)) ∧
        ∀ j, CoversPower p e (fun i => logBand (hg j) (t j i)) := by
  obtain ⟨j₀,_,hj⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  let d := g j₀ / 8
  have hd : 0 < d := div_pos (hg _) (by norm_num)
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  refine ⟨e/d + 1, by positivity, fun R => ?_⟩
  obtain ⟨p,hp,hc⟩ := dense_joint hpnt (max R 1) f A h he' hd
  let L := (e:ℝ) * log p.val
  have hl : 1 ≤ log p.val := le_trans (le_max_right ..) hp
  have hL : 0 < L := mul_pos he' (zero_lt_one.trans_le hl)
  let m := ⌊L / d⌋₊ + 1
  refine ⟨p, le_trans (le_max_left ..) hp, m, ?_, ?_⟩
  · rw [add_mul,div_mul_eq_mul_div,one_mul]
    simpa [m,L] using add_le_add (Nat.floor_le (div_pos hL hd).le) hl
  intro B
  choose t ht ha ht' using fun (j : J) (i : Fin m) => hc j B ((i.val:ℝ)*d - g j/2)
  refine ⟨t, fun j i => ⟨ht j i,ha j i⟩,fun j => ?_⟩
  intro u hu
  obtain ⟨k,hk⟩ := (existsUnique_add_zsmul_mem_Ico hL (log u) 0).exists
  rw [zsmul_eq_mul,zero_add] at hk
  obtain ⟨n,hn,hn'⟩ := mesh hk.1 hd
  let i : Fin m := ⟨n,Nat.lt_succ_iff.mpr (Nat.le_floor (hn.trans
    (div_le_div_of_nonneg_right hk.2.le hd.le)))⟩
  obtain ⟨l,hl'⟩ := ht' j i
  refine ⟨i,k+l,?_⟩
  have hpos := mul_pos (zpow_pos (prime_pos p) ((e:ℤ)*(k+l))) hu
  rw [Band.mem_iff,logBand_lo,logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos,log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow,Int.cast_mul,Int.cast_natCast,Int.cast_add]
  rw [abs_le,show i.val = n from rfl] at hl'
  rw [abs_le] at hn'
  dsimp [d,L] at hl' hn'
  have := hj j (Finset.mem_univ j)
  constructor <;> linarith [hg j]

end OAI.NumberTheory.Beal.QNeutralSubstitution
end
end
end
end

/- QCovers.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {I : Sector}

variable [IsGalois ℚ K] [Profiles]

open QNeutralSubstitution (CoversPower)

theorem realizesProfile_iter_for (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) {f : ℝ → ℝ} (hf : Window 0 f)
    (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (n : ℕ) (hx : L.RealizesProfile W c f (frob v ^ n • x)) :
    L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) x := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    simp_rw [pow_succ, mul_assoc]
    have h := prime_gt v.resPrime
    have hp := pow_pos (one_pos.trans h) n
    apply (realizesProfile_frob_iff lower hk hu (hf.dilate hp) ?_).mpr
    · apply ih
      rwa [← mul_smul, ← pow_succ]
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos hp hr))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))

variable {t : ℝ}
theorem covers_for (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {ι : Type} [Finite ι] {D : Gal(K/ℚ) → ι → Band} (ht : 0 ≤ t)
    (cover : ∀ σ, CoversPower v.resPrime (Fintype.card Gal(K/ℚ)) (D σ))
    (low : ∀ σ i, t * (D σ i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D σ i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  classical
  let e := Fintype.card Gal(K/ℚ)
  have he : 0 < e := Fintype.card_pos
  have : Nonempty ι := (cover 1 1 one_pos).nonempty
  let := Fintype.ofFinite ι
  let F (j : Gal(K/ℚ) × ι) := D j.1 j.2
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun i => (F i).lo) Finset.univ_nonempty
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image (fun i => (F i).hi) Finset.univ_nonempty
  have hp := prime_gt v.resPrime
  have pp := one_pos.trans hp
  let R := Strip.period v.resPrime _ (div_pos (F a).pos pp)
  have hi : R.hi = (F a).lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((F z).hi / R.lo) hp
  rw [div_lt_iff₀ R.pos] at hN
  refine period_at lower hk hu (D := R) (I := I) rfl ht ?_ ?_
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (F a).lt.le ht).trans (low a.1 a.2)
  intro σ
  let f (j : ι × Fin (N+1)) (r : ℝ) :=
    (D σ j.1).up 0 t ((v.resPrime.val:ℝ)^(e*j.2.val) * r)
  have hf j : Window 0 (f j) :=
    ((D σ j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i, n⟩ _
    refine realizesProfile_iter_for lower hk hu ((D σ i).window_up ..) ?_ (e*n.val) (by
      rw [pow_mul, show frob v ^ e = 1 from pow_card_eq_one, one_pow, one_smul]
      exact hx σ i)
    intro r hr
    by_cases hd : r ∈ D σ i
    · rw [(D σ i).up_of_mem _ _ hd, max_eq_right ht, mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans (low σ i)
    · rw [(D σ i).up_of_notMem _ _ hd, mul_zero]
      exact mul_nonneg hk.le (log_prime_pos _).le
  intro r hr
  by_cases hr' : r ∈ R
  · obtain ⟨i, n, hn⟩ := cover σ r hr
    change (v.resPrime.val:ℝ)^((e:ℤ)*n) * r ∈ D σ i at hn
    have hn₀ : 0 ≤ n := by
      by_contra! h
      have lt : r < (D σ i).lo :=
        (hr'.2.trans_eq hi).trans_le (ha (σ,i) (Finset.mem_univ _))
      exact lt.not_ge (hn.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hp.le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le))))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [← Nat.cast_mul,zpow_natCast] at hn
    have lt : n < N := by
      by_contra! ge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le (ge.trans (Nat.le_mul_of_pos_left _ he))) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz (σ,i) (Finset.mem_univ _))))
    refine ⟨⟨i, n, lt.trans (Nat.lt_succ_self _)⟩, Finset.mem_univ _, ?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D σ i).up_of_mem _ _ hn).ge
  · exact ⟨(a.2,0), Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

end OAI.NumberTheory.Beal.Jets

end
end
end
end

/- RelativeLower.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build

namespace Build

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}

private def reindex (v : FinPlace K) : Gal(K/ℚ) ≃ (K →+* ℂ_[v.resPrime]) :=
  Equiv.ofBijective (emb v) (by
    classical
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩
    · apply inv_injective
      ext x
      apply v.embedding.injective
      exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
    · rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank])

variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

private def ghost (s : Slot v.resPrime K) (I : Sector) (g : Strip b) :
    BProbe Z.series I (X Z b) :=
  if hs : s.1 ≤ b.shifts then
    ((high Z hκ b hs).heights I g).pull
      (fun j => (listen Z b s.1 ((reindex v).symm s.2) j).toAddMonoidHom)
  else ⊥

variable {Z hκ b}
variable {s : Slot v.resPrime K}

private lemma ghost_tracks (hs : s.1 ≤ b.shifts) (I : Sector) :
    Tracks ((ghost Z hκ b) s I) := by
  unfold ghost
  simp only [dite_eq_left hs]
  exact ((high Z hκ b hs).tracks I).pull _

private lemma ghost_le (hs : s.1 ≤ b.shifts) (I : Sector) (g : Strip b) :
    (ghost Z hκ b) s I g ≤ (mainProbe Z hκ b) I g := by
  refine BProbe.le_iff.mpr fun W x hx => ?_
  obtain ⟨ht,hb⟩ := has_main.mp hx
  rw [ghost, dite_eq_left hs, BProbe.has_pull]
  let τ := (reindex v).symm s.2
  refine ⟨ht, (World.has_sum (d := Finset.univ) (fun i _ =>
    (high Z hκ b hs).has_mul (fun j => branch Z b τ j (Over.basis K i))
      (has_late Z hκ b hs g (hb i)))).congr
    (Eventually.of_forall fun j => funext fun ω => ?_)⟩
  change _ = listen Z b _ _ _ _
  rw [Finset.sum_apply, Finset.sum_apply, listen_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}

private lemma ghost_killed (hC : Placed Z b C) (hs : s.1 ≤ b.shifts)
    (I : Sector) (g : Strip b) :
    ((ghost Z hκ b) s I g).pull (C.act (P.eta s)) = ⊥ := by
  rw [ghost, dite_eq_left hs, BProbe.pull_pull]
  let τ := (reindex v).symm s.2
  have he : emb v τ = s.2 := (reindex v).apply_symm_apply _
  have h := hC.eta s.1 τ
  rw [he, Prod.mk.eta] at h
  refine (BProbe.pull_congr _ (h.mono fun j hj x => ?_)).trans (BProbe.pull_zero _)
  change listen Z b s.1 τ j (C.rep _ j * x) = 0
  rw [map_mul, hj, zero_mul]

variable (hκ)

private def assemble (hC : Placed Z b C) : Frame Z.series P b where
  X := X Z b
  literal := lit Z b
  C := C
  compatible := hC.compatibility
  F := (mainProbe Z hκ b)
  cap_F _ _ := cap_main
  ceil_F _ _ := tracks_main.ceil
  sup_F _ := tracks_main.sup
  cool_F _ := tracks_main.cool
  interp_F _ := tracks_main.curved
  saturate _ _ _ _ hD hg _ := saturate_main hD hg
  stable _ _ := stable_main
  teich := teich_main hC
  gate a := gate_main a
  ghost := (ghost Z hκ b)
  ghost_le := ghost_le
  ghost_killed := ghost_killed hC
  sup_ghost hs I := (ghost_tracks hs I).sup
  interp_ghost hs I := (ghost_tracks hs I).curved
  cap_ghost_le hs I g := by
    rw [ghost, dite_eq_left hs]
    apply (BProbe.cap_pull_le ..).trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg _ := by
    rw [ghost, dite_eq_left hs]
    exact le_cap_high Z hκ b hs I hD hg _

private lemma realized (hC : Placed Z b C) : Realized (assemble hκ hC) := by
  intro n hn τ g W c x ht ha
  let l (j : Z.ι) (z : 𝓞 K) := lit Z b j (modO _ z)
  let y := τ⁻¹ • x
  let z : W.Val Z.R := fun j ω => Z.glob j (y j ω)
  change W.Has (((ghost Z hκ b) (n, emb v τ) c.J g).raw.focus c.I 0) (fun j ω => l j (x j ω)) ↔ _
  have ty : W.Typed c.I y := ht.map (fun _ => (τ⁻¹ • ·))
  have ay : W.At 0 y := ha.map (fun _ => (τ⁻¹ • ·))
  have em : (reindex v).symm (emb v τ) = τ := (reindex v).symm_apply_apply τ
  rw [ghost, dite_eq_left (show (n, emb v τ).1 ≤ b.shifts from hn), em, BProbe.raw_pull,
      ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right (World.has_tap.mpr ⟨ht.map l, ha.map l⟩)]
  have e : (fun j ω => (listen Z b n τ j).toAddMonoidHom (l j (x j ω))) =
      fun j ω => (Red.mk _).toAddMonoidHom (z j ω) := by
    funext j ω
    change listen _ _ _ _ _ (lit _ _ _ (modO _ _)) = _
    rw [lit_modO, listen_r, branch_def]
    rfl
  rw [e]
  have hp := (high Z hκ b hn).has_focus c g z
  rw [and_iff_right (World.has_tap.mpr ⟨ty.map _,ay.map _⟩)] at hp
  rw [← hp]
  exact ⟨fun h => ⟨ty,ay,h⟩, fun h => h.has⟩

end Build

open scoped TensorProduct

structure Prism.Transfer {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    (P : Prism p K) : Prop where
  det [DecidableEq (K →+* ℂ_[p])] (m : ℕ) (x : (K →+* ℂ_[p]) → P.R) :
    ‖(Matrix.of fun σ τ => P.ev (m,σ) (x τ)).det‖^2 ≤ ‖(discr K : ℂ_[p])‖
  shift (m : ℕ) (g : Gal(K/ℚ)) (x : P.R) :
    ∃ y, ∀ σ : K →+* ℂ_[p], P.ev (m,σ) y = P.ev (m,σ.comp g.toRingHom) x

lemma Fontaine.transfer {p : Nat.Primes} (F : Fontaine p) (K : Type)
    [Field K] [NumberField K] [IsGalois ℚ K] : (F.prism K).Transfer where
  det m x := F.ev_det_bound m x
  shift m g x := by
    change ∃ y, ∀ σ : K →+* ℂ_[p], F.ev m σ y = F.ev m (σ.comp g.toRingHom) x
    change F.A ⊗[ℤ] 𝓞 K at x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      exact ⟨a ⊗ₜ[ℤ] (g • b), fun σ => rfl⟩
    | add x y hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v, fun σ => by rw [map_add,hu,hv,map_add]⟩

theorem relative_lower (hpr : Profiles) {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (v : FinPlace K) : ∃ P : Prism v.resPrime K, Available v P ∧ P.Transfer := by
  obtain ⟨F⟩ := nonempty_fontaine v.resPrime
  refine ⟨_, ?_, F.transfer K⟩
  intro κ Z hκ b
  obtain ⟨_,hC⟩ := place Z b (F.lifts K)
  exact ⟨_, realized hκ hC⟩

end OAI.NumberTheory.Beal.Jets
end
end
end

/- QTile.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open NeutralSubstitution (prime_pos prime_log_pos tapped_conj)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

private lemma refocus {W : World L.series} {c : Cut} {g : ℝ → ℝ}
    {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  refine ⟨ht, hx.floor, ?_⟩
  rw [ScaledModel.view_full, ← L.view_res (c := c)]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩

private abbrev play {n : ℕ} : ModO K n → 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K)

variable {ι : Type} [Fintype ι]

private def tile (I : Sector) (t : ℝ) (D : Gal(K/ℚ) → ι → Band) (n : ℕ) :
    Test K (Env.atom I (ModO K n)) :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D σ i) t

variable {I : Sector} {t : ℝ} {D : Gal(K/ℚ) → ι → Band} {n : ℕ} [NeZero n]

private lemma sees_tile {W : World L.series} {x : W.Val (fun _ => ModO K n)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO K n)) x) :
    W.Sees ((tile I t D n).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D σ i).up 0 t) (σ • (fun j ω => play (x j ω))) := by
  simp only [tile, Test.read_sum, World.sees_finset_sup, ha, true_and, Finset.mem_univ,
    forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker _ _ _) rfl, Band.lid_zero]
  rfl

private lemma tile_lower [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : PriceSystem K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (hc : ∀ σ, CoversPower v.resPrime (Fintype.card Gal(K/ℚ)) (D σ))
    [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * log v.resPrime.val ≤
      P.C.cost (tile I t D v.resPrime.val) := by
  obtain ⟨κ, hk, low⟩ : ∃ κ > 0, ∀ σ i, t * (D σ i).hi ≤ κ * log v.resPrime.val := by
    obtain ⟨M, hM⟩ := (Set.finite_range (fun i : Gal(K/ℚ) × ι => t * (D i.1 i.2).hi / log v.resPrime.val)).bddAbove
    exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun σ i =>
      (div_le_iff₀ (prime_log_pos _)).mp ((hM (Set.mem_range_self (σ,i))).trans (le_max_right ..))⟩
  apply le_trans _ (P.dom v hk (by simp [tile, Test.Pure, Win.marker]))
  refine TestPrice.transferLE (P.W_transfer v hk) (fun oracle => I.mass * t * ↑(Module.finrank ℚ K) * log ↑↑v.resPrime) (fun oracle => oracle.cost (tile I t D ↑v.resPrime)) (TestPrice.Aff.const (I.mass * t * ↑(Module.finrank ℚ K) * log ↑↑v.resPrime)) (TestPrice.Aff.cost (tile I t D ↑v.resPrime)) ?_
  intro L
  have he : I.mass * t * Module.finrank ℚ K * log v.resPrime.val =
      I.mass * t * log (Nat.card (ModO K v.resPrime.val)) := by
    rw [ModO.card, Nat.cast_pow, log_pow]
    ring
  rw [← Asymptotic.const_le (u := L.U), he, L.const_testPrice, ← Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  have lo : Jets.Lower K := by
    intro w
    obtain ⟨P,ha,_⟩ := Jets.relative_lower inferInstance w
    exact ⟨P,ha⟩
  have got := Jets.covers_for lo hk hu ht hc low ((sees_tile hx.assigns).mp hx)
  simpa [play] using got

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

def HasWindows (L : ScaledModel v κ) (D : Gal(K/ℚ) → ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile W c ((D σ i).up 0 t) (σ • (fun j ω => f (x j ω)))

omit [Finite X] [Nonempty X] in
private lemma sum_typed (hf : A.Typed c.I f) (n : ℕ) :
    (A.prod (Env.atom c.J (ModO K n))).Typed c.I (fun x => f x.1 + play x.2) := by
  intro x y h
  simp only [hf h.1, h.2 c.le]

private lemma decouple [L.WindowLaws] (hf : A.Typed c.I f) (hw : HasWindows c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tile c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO K n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + play x.2)).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 play) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_left, World.sees_tapMod (sum_typed c hf n), World.sees_right]
    rintro ⟨⟨ha, ht⟩, -, hs⟩
    have hy := (World.assigns_prod.mp ha).2
    refine ⟨ha, (sees_tile hy).mpr fun σ i => ?_⟩
    refine refocus ?_ ((World.assigns_atom.mp hy).1.map fun _ y => σ • play y)
    have hprofile := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D σ i)
    exact (hprofile.sub (hw W _ ht σ i)).congr (.of_forall fun j => funext fun ω => by simp)
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_left,
      World.sees_tapMod (sum_typed c hf n), World.sees_right,
      World.sees_tapMod (Env.typed_atom.mono c.le), World.sees_left, Test.read_add,
      World.sees_sup, Test.read_tap, Tap.sees_read]
    rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
    exact ⟨ha, ht, (World.assigns_prod.mp ha).1,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩

lemma increment [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : PriceSystem K) (hf : A.Typed c.I f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {ι : Type} [Fintype ι] {D : Gal(K/ℚ) → ι → Band}, (∀ σ, CoversPower v.resPrime (Fintype.card Gal(K/ℚ)) (D σ)) →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε)
  refine ⟨N, fun {v} hu hv {ι} _ {D} hc T hw => ?_⟩
  have hp : N ≤ v.resPrime.val := by
    exact_mod_cast hv.trans (log_le_self (prime_pos _).le)
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let cap := c.J.mass * t * Module.finrank ℚ K * log v.resPrime.val
  have lo : cap ≤ P.C.cost (tile c.J t D v.resPrime.val) := tile_lower P ht hu hc
  suffices P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) + P.C.cost (tile c.J t D v.resPrime.val)
      ≤ P.C.cost T + (cap + ε / log v.resPrime.val) by linarith
  refine TestPrice.transferLE (PriceSystem.C_transfer P) (fun oracle => oracle.cost (T + Test.tap { cut := c, x := f, typed := hf, m := 0 } t) + oracle.cost (tile c.J t D ↑v.resPrime)) (fun oracle => oracle.cost T + (cap + ε / log ↑↑v.resPrime)) (TestPrice.Aff.add (id (TestPrice.Aff.cost (T + Test.tap { cut := c, x := f, typed := hf, m := 0 } t))) (id (TestPrice.Aff.cost (tile c.J t D ↑v.resPrime)))) (TestPrice.Aff.add (id (TestPrice.Aff.cost T)) (id (TestPrice.Aff.const (cap + ε / log ↑↑v.resPrime)))) ?_
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  refine (decouple c hf (hw L)).trans ?_
  simpa only [sup_bot_eq, Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end
