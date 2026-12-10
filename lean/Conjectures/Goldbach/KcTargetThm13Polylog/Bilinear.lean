import Conjectures.Goldbach.KcTargetThm13Polylog.Moment

/- Adapted from adnxuic’s Apache-2.0 KcTargetThm113Powers proofs at ad2e3d3.
The seven marks use base 2800. The dyadic cover may retain its original ceiling. -/

noncomputable section
open Filter Finset KcThm26 Complex
namespace GoldbachPowers113

def boxTerm2800 (N a b u v : ℕ) (g c : ℕ → ℂ) (m n : ℕ) : ℂ :=
  clipped N a b muC m * clipped N u v g n * ∑ A ∈ divisorMarks N 7 (markLam2800 N) (N-m*n), c ((N-m*n)/A)

theorem mode_identity2800 {N M a b u v : ℕ} (hL : 0 < Real.log (N:ℝ)) (g c : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTerm2800 N a b u v g c m n*(phase t m*phase t n) =
    (((Real.log (N:ℝ))^(99/100:ℝ):ℝ):ℂ) *
      bilinearSum N 7 (markLam2800 N) (Ioc a b) (Ioc u v)
        (roughMobiusCoeff N M a b (sharpCut N) 0 t) (normalizedBeta N u v t g) c := by
  let w := (Real.log (N:ℝ))^(99/100:ℝ)
  have hw : (w:ℂ)*(((Real.log (N:ℝ))^(-(99/100):ℝ):ℝ):ℂ)=1 := by
    rw [←ofReal_mul,←Real.rpow_add hL]; norm_num
  unfold bilinearSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [rough_alpha]
  unfold boxTerm2800 normalizedBeta
  change _ = (w:ℂ)*_
  linear_combination -(clipped N a b muC m * clipped N u v g n * (∑ A ∈ divisorMarks N 7 (markLam2800 N) (N-m*n), c ((N-m*n)/A)) * (phase t m*phase t n))*hw

end GoldbachPowers113
end

noncomputable section
open Finset Filter KcThm26
namespace GoldbachPowers113

theorem uniform_modes2800 (hmo : sevenMoment2800) {G : ℝ} (hG : 0<G) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1≤A → A≤N → InA N 7 (markLam2800 N) A → 2≤A ∧ A≤2^markScales N) →
    ∀ a b u v : ℕ, Ranges N (3/100) (1/32) a u a b u v →
    ∀ g c : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) →
    (∀ q, ‖c q‖ ≤ ArithmeticFunction.vonMangoldt q) →
    ∀ t : ℝ, |t|≤(Real.log N)^G →
      ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTerm2800 N a b u v g c m n*(phase t m*phase t n)‖ ≤
        K*N*(Real.log (N:ℝ))^(-(11/10):ℝ) := by
  obtain ⟨K,hK,he⟩ := seven_blocks2800 hmo (δ:=3/100) (ηc:=1/32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let κ := Real.sqrt ((Real.log 4+4)*K)
  have hk : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ,hk,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hA1 : 0<sevenTwist := by norm_num [sevenTwist,majorTwist]
  have hs := small_twists (δ:=3/100) (A₀:=869/200) (A₁:=sevenTwist) (G₀:=G) (ζ:=99/100)
      (by norm_num) (by norm_num) (by norm_num) hA1 hG (by norm_num) (by norm_num)
  filter_upwards [he,hs,marked_prime_twists2800,family_seven2800,mark_scales_upper (by norm_num : (0:ℝ)<1/100),
      hl.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hb hS hP hFam hJ hL hN
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
  intro hA a b u v hr g c hg hc t ht
  obtain ⟨had,hud,hmin,hmax,haa,hb',huu,hv',hprod⟩ := hr
  have hu1 : (1:ℝ) ≤ u := (Real.one_le_rpow (by exact_mod_cast (by omega : 1≤N)) (by norm_num : (0:ℝ) ≤ 3/100)).trans hud
  have haN : a≤N := by exact_mod_cast ((by nlinarith only [mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg a)] : (a:ℝ)≤a*u).trans hmax)
  let α := roughMobiusCoeff N a a b (sharpCut N) 0 t
  let β := normalizedBeta N u v t g
  have hco := mode_coeffs (M:=a) (a:=a) (b:=b) hL g hg t
  have hcm := hS a a b had haN haa hb' t 0 ht le_rfl zero_le_one
  have hP' : HypP N (869/200) sevenTwist (markLam2800 N 1) := by simpa [markLam2800] using hP
  have hq := hb _ hFam a u a b u v ⟨had,hud,hmin,hmax,haa,hb',huu,hv',hprod⟩
      α β hco.1 hco.2 hcm hP'
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m*n<N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans_lt (by nlinarith only [hN'] : (1-(1/32:ℝ))*N<N))
  have hh := scale_sum (N:=N) (k:=7) (J:=markScales N) (lam:=markLam2800 N)
      (α:=α) (β:=β) (E:=26/5) hN hK.le hc hmn hA (by
    intro j hj hAY
    have hh := hq (2^j) (Nat.one_le_pow _ _ (by decide)) hAY
    exact hh.trans (by gcongr))
  rw [mode_identity2800 (M:=a) hp, norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  apply (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le _)).trans
  change L^(99/100:ℝ)*((markScales N:ℝ)*(κ*N*L^((1-26/5)/2:ℝ))) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (by positivity)) (Real.rpow_nonneg hp.le _)).trans
  change L^(99/100:ℝ)*(L^(1/100:ℝ)*(κ*N*L^((1-26/5)/2:ℝ))) ≤ κ*N*L^(-(11/10):ℝ)
  have he : L^(99/100:ℝ)*L^(1/100:ℝ)*L^((1-26/5)/2:ℝ)=L^(-(11/10):ℝ) := by
    rw [←Real.rpow_add hp,←Real.rpow_add hp]; norm_num
  exact le_of_eq (by linear_combination κ*N*he)

end GoldbachPowers113
end

noncomputable section
open Finset Filter KcThm26
namespace GoldbachPowers113

theorem divisor_count_bound2800 {N j : ℕ} {L : ℝ} (hL : 0 < L)
    (hA : ∀ a, 1≤a → a≤N → InA N 7 (markLam2800 N) a → (a:ℝ) ≤ L^(6300000000:ℝ)) :
    ((divisorMarks N 7 (markLam2800 N) j).card:ℝ) ≤ L^(6300000000:ℝ) := by
  classical
  let X := L^(6300000000:ℝ)
  have hs : divisorMarks N 7 (markLam2800 N) j ⊆ Icc 1 ⌊X⌋₊ := by
    intro a ha
    obtain ⟨ht,hm,_⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr ⟨h1,Nat.le_floor (hA a h1 h2 hm)⟩
  have hc := card_le_card hs
  have hcn : (divisorMarks N 7 (markLam2800 N) j).card ≤ ⌊X⌋₊ := by simpa [Nat.card_Icc] using hc
  exact (by exact_mod_cast hcn : ((divisorMarks N 7 (markLam2800 N) j).card:ℝ)≤⌊X⌋₊).trans
      (Nat.floor_le (Real.rpow_nonneg hL.le _))

theorem term_sup2800 {N a b u v : ℕ} (hL : 0<Real.log (N:ℝ))
    (hA : ∀ A, 1≤A → A≤N → InA N 7 (markLam2800 N) A → (A:ℝ) ≤ (Real.log N)^(6300000000:ℝ))
    (g : ℕ → ℂ) (hg : ∀ n ∈ Ioc u v, ‖g n‖≤Real.log N) {m n : ℕ} (hn : n∈Ioc u v) :
    ‖boxTerm2800 N a b u v g primeLog m n‖ ≤ (Real.log (N:ℝ))^(6300000002:ℝ) := by
  classical
  let L := Real.log (N:ℝ)
  have hm' : ‖clipped N a b muC m‖ ≤ 1 := by
    by_cases hh : supported N a b m
    · simpa only [clipped,if_pos hh] using muC_norm m
    · simp [clipped,hh]
  have hn' : ‖clipped N u v g n‖ ≤ L := by
    by_cases hh : supported N u v n
    · simpa only [clipped,if_pos hh] using hg n hn
    · simp [clipped,hh,L,Real.log_natCast_nonneg]
  let S := divisorMarks N 7 (markLam2800 N) (N-m*n)
  have hq (A : ℕ) : ‖primeLog ((N-m*n)/A)‖ ≤ L := by
    let q := (N-m*n)/A
    have hqN : q ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
    by_cases hp : q.Prime
    · change ‖primeLog q‖ ≤ _
      rw [primeLog,if_pos hp,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg q)]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hqN)
    · change ‖primeLog q‖ ≤ _
      rw [primeLog,if_neg hp,norm_zero]; exact hL.le
  have hs := (norm_sum_le S (fun A => primeLog ((N-m*n)/A))).trans (sum_le_sum (fun A (_ : A∈S) => hq A))
  simp only [sum_const,nsmul_eq_mul] at hs
  have hcount := divisor_count_bound2800 (j:=N-m*n) hL hA
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hcount hL.le)
  rw [boxTerm2800,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul hm' hn' (norm_nonneg _) zero_le_one) hs' (norm_nonneg _) (by dsimp [L]; positivity)).trans
  change 1*L*(L^(6300000000:ℝ)*L) ≤ L^(6300000002:ℝ)
  have he : L^(1:ℝ)*(L^(6300000000:ℝ)*L^(1:ℝ))=L^(6300000002:ℝ) := by
    have hp : 0 < L := hL
    rw [←Real.rpow_add hp,←Real.rpow_add hp]; norm_num
  simpa using he.le

theorem central_boxes2800 (hmo : sevenMoment2800) : ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1≤A → A≤N → InA N 7 (markLam2800 N) A →
      2≤A ∧ (A:ℝ) ≤ (Real.log N)^(6300000000:ℝ)) →
    ∀ a b u v : ℕ, Ranges N (3/100) (1/32) a u a b u v →
    ∀ g : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖≤Real.log N) →
    ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, (if N≤4*(m*n) ∧ 4*(m*n)≤3*N then
      boxTerm2800 N a b u v g primeLog m n else 0)‖ ≤ K*N*(Real.log (N:ℝ))^(-(109/100):ℝ) := by
  let d : ℝ := 6300000002
  obtain ⟨K,hK,hm⟩ := uniform_modes2800 hmo (G:=3*d+28) (by norm_num [d])
  refine ⟨K+32,by linarith,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hm,PerronBoundary.box_with_height (d:=d) (by norm_num [d]),hl.eventually_ge_atTop 1] with N hmode hbox hL
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  intro hA a b u v hr g hg
  have hms := hmode (fun A h1 h2 hh => ⟨(hA A h1 h2 hh).1,mark_scales_cover N hp (hA A h1 h2 hh).2⟩)
    a b u v hr g primeLog hg primeLog_bound
  obtain ⟨_,_,_,hmax,_,hb,_,hv,hprod⟩ := hr
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m*n≤N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans (by nlinarith only [Nat.cast_nonneg N (α:=ℝ)] : (1-(1/32:ℝ))*N ≤ N))
  have hc : (((Ioc a b).card:ℕ):ℝ)*((Ioc u v).card:ℕ) ≤ 4*N := by
    simp only [Nat.card_Ioc]
    have h₁ : ((b-a:ℕ):ℝ) ≤ 2*a := by exact_mod_cast (Nat.sub_le b a).trans hb
    have h₂ : ((v-u:ℕ):ℝ) ≤ 2*u := by exact_mod_cast (Nat.sub_le v u).trans hv
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans (by nlinarith only [hmax])
  have h := hbox (Ioc a b) (Ioc u v) _ (K*N*L^(-(11/10):ℝ)) (by positivity)
    (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1) (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1)
    hmn hc (fun m _ n hn => term_sup2800 hp (fun A h1 h2 h3 => (hA A h1 h2 h3).2) g hg hn) hms
  apply h.trans
  have he : L^(1/100:ℝ)*L^(-(11/10):ℝ)=L^(-(109/100):ℝ) := by rw [←Real.rpow_add hp]; norm_num
  have he' := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-7:ℝ)≤ -(109/100))
  change L^(1/100:ℝ)*(K*N*L^(-(11/10):ℝ))+32*N*L^(-7:ℝ) ≤ (K+32)*N*L^(-(109/100):ℝ)
  calc _ = K*N*(L^(1/100:ℝ)*L^(-(11/10):ℝ))+32*N*L^(-7:ℝ) := by ring
       _ ≤ _ := by rw [he]; nlinarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ 32*(N:ℝ) by positivity)]

end GoldbachPowers113
end

namespace GoldbachPreparation.TypeIIBoxes
open Classical Finset Filter TypeICombined GoldbachPowers113
noncomputable section

def centerBoxTerm2800 (N a b u v : ℕ) (g c : ℕ → ℂ) (d r : ℕ) : ℂ :=
  if N ≤ 4*(d*r) ∧ 4*(d*r) ≤ 3*N then boxTerm2800 N a b u v g c d r else 0

private theorem clip_eq2800 {N a b x y n : ℕ} (g : ℕ → ℂ) (hs : n∈Ioc a b) (hb : n∈Ioc x y) :
    clipped N a b g n=clipped N x y g n := by
  simp only [clipped,supported,(mem_Ioc.mp hs).1,(mem_Ioc.mp hs).2,(mem_Ioc.mp hb).1,(mem_Ioc.mp hb).2,
    true_and]

theorem centerBoxTerm_on_side2800 {N a b u v d r : ℕ} (g c : ℕ → ℂ)
    (hd : d∈Ioc (Ucut N) N) (hr : r∈Ioc (Vcut N) N) (hd' : d∈Ioc a b) (hr' : r∈Ioc u v) :
    centerBoxTerm2800 N (Ucut N) N (Vcut N) N g c d r = centerBoxTerm2800 N a b u v g c d r := by
  unfold centerBoxTerm2800 boxTerm2800
  rw [clip_eq2800 muC hd hd',clip_eq2800 g hr hr']

/-- The central Vaughan ranges are covered by actual spectral boxes. Their
single logarithmic multiplicity reduces the exponent 1.09 to 0.09. -/
theorem center_spectral_sum2800 : ∀ᶠ N : ℕ in atTop, ∀ (K : ℝ), 0≤K → ∀ (g c : ℕ → ℂ),
    (∀ a b u v : ℕ, b≤N → v≤N → KcThm26.Ranges N (3/100) (1/32) a u a b u v →
      ‖∑ d∈Ioc a b,∑ r∈Ioc u v,centerBoxTerm2800 N a b u v g c d r‖ ≤
        K*N*(Real.log (N:ℝ))^(-(109/100):ℝ)) →
    ‖∑ d∈Ioc (Ucut N) N,∑ r∈Ioc (Vcut N) N,centerBoxTerm2800 N (Ucut N) N (Vcut N) N g c d r‖ ≤
      (256*(1/Real.log 2+1)*K)*N*(Real.log (N:ℝ))^(-(9/100):ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [spectral_ranges,hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with N hs hL hN
  intro K hK g c hb
  let L := Real.log (N:ℝ)
  change 1≤L at hL
  have hp : 0<L := by linarith
  have hπ : L/Real.log 2+1 ≤ (1/Real.log 2+1)*L := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]; linarith
  have hb' (p : Box) (hp : p∈boxes N) :
      ‖∑ d∈side (Ucut N) N p.1,∑ r∈side (Vcut N) N p.2,centerBoxTerm2800 N (Ucut N) N (Vcut N) N g c d r‖ ≤
      K*N*L^(-(109/100):ℝ) := by
    obtain ⟨hd,hr,hp'⟩ := hs p hp
    have he : (∑ d∈side (Ucut N) N p.1,∑ r∈side (Vcut N) N p.2,centerBoxTerm2800 N (Ucut N) N (Vcut N) N g c d r) =
      ∑ d∈side (Ucut N) N p.1,∑ r∈side (Vcut N) N p.2,centerBoxTerm2800 N
        (leftEnd (Ucut N) p.1) (rightEnd N p.1) (leftEnd (Vcut N) p.2) (rightEnd N p.2) g c d r := by
      apply sum_congr rfl; intro d hd'
      apply sum_congr rfl; intro r hr'
      exact centerBoxTerm_on_side2800 g c (mem_filter.mp hd').1 (mem_filter.mp hr').1 (hd ▸ hd') (hr ▸ hr')
    rw [he,hd,hr]
    exact hb _ _ _ _ (min_le_left ..) (min_le_left ..) hp'
  have hsum := sum_norm_le hN (centerBoxTerm2800 N (Ucut N) N (Vcut N) N g c)
    (fun _ _ _ _ hn => ite_eq_right hn) (by positivity) hb'
  apply hsum.trans
  change 256*(L/Real.log 2+1)*(K*N*L^(-(109/100):ℝ)) ≤ _
  calc _ ≤ 256*((1/Real.log 2+1)*L)*(K*N*L^(-(109/100):ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) (by positivity)
       _ = (256*(1/Real.log 2+1)*K)*N*(L*L^(-(109/100):ℝ)) := by ring
       _ = _ := by
         congr 1
         conv_lhs => lhs; rw [←Real.rpow_one L]
         rw [←Real.rpow_add hp]; norm_num [L]

theorem seven_mark_cap2800 : ∀ᶠ N : ℕ in atTop, ∀ a, 1≤a → a≤N → KcThm26.InA N 7 (markLam2800 N) a →
    2≤a ∧ (a:ℝ) ≤ (Real.log (N:ℝ))^(768639200:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [family_seven2800,hl.eventually_ge_atTop 1,eventually_ge_atTop (3:ℕ)] with N hF hL hN
  intro a ha _ hA
  have hd : ∀ i j : Fin 7, i≠j → Disjoint (KcThm26.markSet N 7 (markLam2800 N) i) (KcThm26.markSet N 7 (markLam2800 N) j) :=
    fun i j hij => KcThm26.MinRed.markSet_disjoint hF (by norm_num) hN hij
  obtain ⟨f,hf,hfa⟩ := (KcThm26.MinRed.inA_iff_prod hd a).mp hA
  have hmark (i : Fin 7) := KcThm26.MinRed.mem_markSet.mp (hf i)
  have hlow := (hmark 0).2.1.two_le.trans (Nat.le_of_dvd ha (hfa ▸ dvd_prod_of_mem f (mem_univ 0)))
  refine ⟨hlow,?_⟩
  let L := Real.log (N:ℝ)
  change 1≤L at hL
  have hp := zero_lt_one.trans_le hL
  let e (i : Fin 7) := 2*(7:ℝ)^(i:ℕ)*(2800)
  have hup (i : Fin 7) : (f i:ℝ) ≤ L^(e i) := by
    apply (hmark i).2.2.2.2.trans
    rw [Real.rpow_def_of_pos hp]
    apply le_of_eq; congr 1
    simp only [markLam2800,Nat.add_sub_cancel,e,L]; ring
  rw [hfa,Nat.cast_prod]
  calc _ ≤ ∏ i : Fin 7,L^(e i) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hup i)
       _ = L^(∑ i : Fin 7,e i) := (Real.rpow_sum_of_pos hp ..).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num [e,Fin.sum_univ_succ,Fin.val_succ])

theorem center_sum_of_moment2800 (hmo : GoldbachPowers113.sevenMoment2800) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ g : ℕ → ℂ, (∀ n≤N, ‖g n‖ ≤ Real.log N) →
      ‖∑ d∈Ioc (Ucut N) N,∑ r∈Ioc (Vcut N) N,centerBoxTerm2800 N (Ucut N) N (Vcut N) N g primeLog d r‖ ≤
        C*N*(Real.log (N:ℝ))^(-(9/100):ℝ) := by
  obtain ⟨K,hK,hboxes⟩ := central_boxes2800 hmo
  refine ⟨256*(1/Real.log 2+1)*K,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hboxes,seven_mark_cap2800,center_spectral_sum2800,hl.eventually_ge_atTop 1] with N hb hc hs hL
  intro g hg
  have coarse (a : ℕ) (h₁ : 1≤a) (h₂ : a≤N) (h₃ : KcThm26.InA N 7 (markLam2800 N) a) :
      2≤a ∧ (a:ℝ) ≤ (Real.log (N:ℝ))^(6300000000:ℝ) := by
    obtain ⟨ha, hb⟩ := hc a h₁ h₂ h₃
    refine ⟨ha,hb.trans ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  exact hs K hK.le g primeLog (fun a b u v _ hv hr => hb coarse a b u v hr g (fun n hn => hg n ((mem_Ioc.mp hn).2.trans hv)))

end
end GoldbachPreparation.TypeIIBoxes
