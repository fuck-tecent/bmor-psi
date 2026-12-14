import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenPrimeBlock
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.UniformSparseTotal
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.SparseAbsoluteTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Finset CofactorDensity
namespace SignedArcs

theorem eventual_frozen_cofactor_candidates :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ X : ℕ in atTop, ∀ K : ℝ,
      Real.exp ((Real.log (X:ℝ))^(1/5:ℝ)/2)≤K →
      K≤Real.exp ((Real.log (X:ℝ))^(1/5:ℝ)) → 3≤K^(3/20:ℝ) →
      ∃ F : Finset ℕ, (X:ℝ)/K^(1/10:ℝ)≤(F.card:ℝ) ∧ ∀ n∈F,
        Even n ∧ 9*X≤10*n ∧ 10*n≤11*X ∧
        (∑' q : {q : ℕ // Squarefree q ∧ frozenQ X<q}, SignedRamanujan.coeff n q.val)≤
          -d/(Real.log (frozenY X))^(10000:ℕ) ∧
        (∑' q : ℕ, ‖SignedRamanujan.coeff n q‖)≤68*Real.exp 1 ∧
        (∑' q : {q : ℕ // Squarefree q ∧ ⌊Real.sqrt K⌋₊<q}, ‖SignedRamanujan.coeff n q.val‖)≤
          32*Real.exp 1*(⌊K^(1/4:ℝ)⌋₊:ℝ)^(-(1/2:ℝ)) + 34*Real.exp 1/(K-1) := by
  obtain ⟨b,d,hb,hd,hneg⟩ := SignedRamanujan.logarithmic_negative_tail_family 10000 (by decide)
  have hbr : 0<b := by linarith
  have hBr := eventual_frozenPrimeBlock_bounds b hb
  have hB' : ∀ᶠ X : ℝ in atTop,
      ∀ p∈frozenPrimeBlock b X, p.Prime ∧ (p:ℝ)≤b*(Real.log X)^(1/10:ℝ) :=
    hBr.mono (fun _ h => h.2.2.1)
  have hc := prime_block_cofactor_budget (9/20) (11/20) (1/10) (3/20) b
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbr
    (frozenPrimeBlock b) hB'
  have hnat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨d,hd,?_⟩
  filter_upwards [hnat.eventually hBr, hnat.eventually hc, hnat.eventually eventual_count_fits_cofinal_K,
    hnat.eventually (eventual_cofactor_scale_fit b hbr),
    hnat.eventually (frozenQ_tendsto.eventually hneg),
    hnat.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with
    X hBr hc hcount hfit hneg hL
  intro K hKlo hKhi hK3
  let U := frozenPrimeBlock b (X:ℝ)
  let M := ∏ p∈U,p
  let A := (Ioc ⌊(9/20:ℝ)*((X:ℝ)/M)⌋₊ ⌊(11/20:ℝ)*((X:ℝ)/M)⌋₊).filter Nat.Prime
  let F := A.image (fun l => 2*M*l)
  obtain ⟨hy,h2,hBp,hw,hM1,hMs⟩ := hBr
  have hM1' : 0<M := hM1
  have hMr : (0:ℝ)<M := by exact_mod_cast hM1'
  have ht := target_family_card_and_range X M hM1'
  change F.card=A.card ∧ _ at ht
  have hcnt : (X:ℝ)/K^(1/10:ℝ)<(F.card:ℝ) := by
    rw [ht.1]
    apply hcount K _ hKlo
    simpa only [A,M,U,Nat.cast_prod] using hc
  refine ⟨F,hcnt.le,fun n hn => ?_⟩
  have hnT := ht.2 n hn
  obtain ⟨l,hl,hlEq⟩ := mem_image.mp hn
  have hlP := (mem_filter.mp hl).2
  have hl0 := (mem_Ioc.mp (mem_filter.mp hl).1).1
  have hlo := (Nat.floor_lt (by positivity : 0≤(9/20:ℝ)*((X:ℝ)/M))).1 hl0
  have hMreal : (M:ℝ)≤Real.exp ((Real.log (X:ℝ))^(3/20:ℝ)/4) := hMs
  obtain ⟨hMK,hlK,hlY⟩ := hfit K M l hKlo hKhi hMr hMreal hlo
  have hK1 : 1≤K := (Real.one_le_exp (by positivity)).trans hKlo
  have hK1' : 1<K := by
    have hh : 0<(Real.log (X:ℝ))^(1/5:ℝ)/2 := by
      exact half_pos (Real.rpow_pos_of_pos (by linarith) _)
    exact (Real.one_lt_exp_iff.2 hh).trans_le hKlo
  have hL' : (b+1)*frozenY X≤((l-1:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left (frozenY_le_log_scale (by linarith)) (by linarith)).trans hlY
  have hl2 : l≠2 := by
    intro h
    subst l
    norm_num at hL'
    nlinarith only [hy,hb,hL',mul_nonneg (show 0≤b-1 by linarith) (show 0≤frozenY X - 3 by linarith)]
  have hBl : l∉U := by
    intro hlU
    have hc := (hBp l hlU).2
    have hle : ((l-1:ℕ):ℝ)≤(l:ℝ) := by exact_mod_cast Nat.sub_le l 1
    have hp : 0<(Real.log (X:ℝ))^(1/10:ℝ) := Real.rpow_pos_of_pos (by linarith) _
    linarith only [hlY,hc,hle,hp]
  change 2∉U at h2
  have hnEq : (∏ p∈insert 2 (insert l U),p)=n := by
    have h2' : 2∉insert l U := by simp [hl2.symm,h2]
    rw [prod_insert h2',prod_insert hBl,← hlEq]
    unfold M
    ring
  refine ⟨hnT.1,hnT.2.1,hnT.2.2,?_,?_,?_⟩
  · have h := hneg 0 l hlP hL'
    change (∑' q : {q : ℕ // Squarefree q ∧ frozenQ X<q},
      SignedRamanujan.coeff (∏ p∈insert 2 (insert l U),p) q.val)≤_ at h
    rwa [hnEq] at h
  · have h := SignedRamanujan.sparse_absolute_total U l (fun p hp => (hBp p hp).1)
      h2 hlP hl2 hBl hw
    rwa [hnEq] at h
  · have hR : 0<⌊K^(1/4:ℝ)⌋₊ := Nat.floor_pos.mpr (Real.one_le_rpow hK1 (by norm_num))
    have hTail := SignedRamanujan.sparse_absolute_tail U l ⌊Real.sqrt K⌋₊ ⌊K^(1/4:ℝ)⌋₊
      (fun p hp => (hBp p hp).1) h2 hlP hl2 hBl hw hR
      (sparse_infinite_tail_floor_cutoff hK1 hMK hK3)
    rw [hnEq] at hTail
    exact hTail.trans (add_le_add_right (div_le_div_of_nonneg_left (show 0≤34*Real.exp 1 by positivity)
      (sub_pos.mpr hK1') (by linarith only [hlK])) _)

end SignedArcs
