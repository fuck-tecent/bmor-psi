import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

private theorem zelWitness (m k : ℕ) (S : Finset ℕ)
    (h : ∀ p ∈ S, m ≤ p ∧ p % 3 = 2 ∧ Nat.Prime p) (hc : S.card = k)
    (hl : 2 * (∏ p ∈ S, (p-1)) < ∏ p ∈ S, p) :
    ∃ R : ℕ, (1 < R ∧ Squarefree R ∧ 2*R.totient < R ∧
      ∀ p ∈ R.primeFactors, m ≤ p ∧ p % 3 = 2) ∧ R.primeFactors.card = k := by
  have hp : 0 < ∏ p ∈ S, (p-1) :=
    Finset.prod_pos fun p hmem => Nat.sub_pos_of_lt (h p hmem).2.2.one_lt
  have hr : 1 < ∏ p ∈ S, p := by omega
  have hf := Nat.primeFactors_prod (s := S) fun p hmem => (h p hmem).2.2
  have hs := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
  rw [hf] at hs
  refine ⟨∏ p ∈ S, p, ⟨hr, hs, ?_, ?_⟩, ?_⟩
  · rw [Nat.totient_eq_div_primeFactors_mul, hf, Nat.div_self (by omega), one_mul]
    exact hl
  · rw [hf]
    exact fun p hmem => ⟨(h p hmem).1, (h p hmem).2.1⟩
  · rw [hf, hc]

open Finset

private def ratioZ (p : ℕ) : ℚ := p / ((p - 1 : ℕ) : ℚ)

private lemma ratioMonoZ {a b : ℕ} (ha : 2 ≤ a) (h : a ≤ b) : ratioZ b ≤ ratioZ a := by
  have hb : 2 ≤ b := ha.trans h
  have ha' : (0:ℚ) < ↑(a-1:ℕ) := by exact_mod_cast (show 0 < a-1 by omega)
  have hb' : (0:ℚ) < ↑(b-1:ℕ) := by exact_mod_cast (show 0 < b-1 by omega)
  apply (div_le_div_iff₀ hb' ha').2
  rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  rw [mul_sub, mul_sub, mul_one, mul_one, mul_comm (b:ℚ)]
  exact sub_le_sub_left (by exact_mod_cast h) _

private lemma ratioBoundZ (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, ratioZ p) ≤ 2 ↔ (∏ p ∈ S, p) ≤ 2 * ∏ p ∈ S, (p-1) := by
  have hp : 0 < ∏ p ∈ S, (p-1) := Finset.prod_pos fun p h => Nat.sub_pos_of_lt (hs p h)
  simp only [ratioZ, prod_div_distrib, ← Nat.cast_prod]
  rw [div_le_iff₀ (by exact_mod_cast hp : (0:ℚ) < ↑(∏ p ∈ S, (p-1)))]
  have he : (∏ p ∈ S, (p:ℚ)) = ((∏ p ∈ S, p : ℕ) : ℚ) := by rw [Nat.cast_prod]
  rw [he]
  norm_cast

private lemma compareZ {k : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, 2 ≤ p) (hc : S.card ≤ k)
    (T : Finset ℕ) (b : ℕ) (hb : 2 ≤ b) (ht : T.card = k)
    (hr : ∀ p ∈ T, 2 ≤ p ∧ p ≤ b)
    (hm : (∏ p ∈ T, p) ≤ 2 * ∏ p ∈ T, (p-1))
    (hcov : ∀ p ∈ S, p < b → p ∈ T) :
    (∏ p ∈ S, p) ≤ 2 * ∏ p ∈ S, (p-1) := by
  have hnn : ∀ p, 0 ≤ ratioZ p := fun p => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : 1 ≤ ratioZ b := by
    unfold ratioZ
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < b-1 by omega) : (0:ℚ) < ↑(b-1:ℕ)), one_mul]
    exact_mod_cast Nat.sub_le b 1
  have hd : (S \ T).card ≤ (T \ S).card := card_sdiff_le_card_sdiff_iff.mpr (by omega)
  have hdiff : (∏ p ∈ S \ T, ratioZ p) ≤ ∏ p ∈ T \ S, ratioZ p := by
    calc
      _ ≤ ∏ _p ∈ S \ T, ratioZ b := prod_le_prod₀ (fun p _ => hnn p) fun p hp =>
        ratioMonoZ hb (le_of_not_gt fun h => (mem_sdiff.mp hp).2 (hcov p (mem_sdiff.mp hp).1 h))
      _ ≤ ∏ _p ∈ T \ S, ratioZ b := by
        rw [prod_const, prod_const]
        exact pow_le_pow_right₀ h1 hd
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hnn b) fun p hp =>
        ratioMonoZ (hr p (mem_sdiff.mp hp).1).1 (hr p (mem_sdiff.mp hp).1).2
  apply (ratioBoundZ S hs).mp
  refine le_trans ?_ ((ratioBoundZ T fun p hp => (hr p hp).1).mpr hm)
  rw [← prod_inter_mul_prod_sdiff S T, ← prod_inter_mul_prod_sdiff T S, inter_comm T S]
  exact mul_le_mul_of_nonneg_left hdiff (prod_nonneg fun p _ => hnn p)



-- For our intervals it suffices to test the possible divisors below 90.
private def fastPrimeZ (p : ℕ) : Decidable p.Prime :=
  if hp : p < 90*90 then
    decidable_of_iff (2 ≤ p ∧ ∀ d ∈ List.range 90, 2 ≤ d → d*d ≤ p → ¬ d ∣ p) (by
      rw [Nat.prime_def_le_sqrt]
      constructor
      · rintro ⟨h, ht⟩
        exact ⟨h, fun d h2 hd => ht d (List.mem_range.mpr (hd.trans_lt (Nat.sqrt_lt.mpr hp)))
          h2 (Nat.le_sqrt.mp hd)⟩
      · rintro ⟨h, ht⟩
        exact ⟨h, fun d _ h2 hd => ht d h2 (Nat.le_sqrt.mpr hd)⟩)
  else Nat.decidablePrime p

private def admissibleZ (m b : ℕ) : Finset ℕ :=
  letI : DecidablePred Nat.Prime := fastPrimeZ
  (Ico m b).filter fun p => p % 3 = 2 ∧ Nat.Prime p

private def valuesZ (m b : ℕ) : ℕ × ℕ × ℕ :=
  let S := admissibleZ m b
  (S.card, ∏ p ∈ S, p, ∏ p ∈ S, (p-1))

private def combineZ (x y : ℕ × ℕ × ℕ) := (x.1+y.1,x.2.1*y.2.1,x.2.2*y.2.2)

private theorem splitZ {m c b : ℕ} (h : m ≤ c) (h' : c ≤ b) :
    valuesZ m b = combineZ (valuesZ m c) (valuesZ c b) := by
  let _ : DecidablePred Nat.Prime := fastPrimeZ
  have hd : Disjoint (admissibleZ m c) (admissibleZ c b) :=
    (Ico_disjoint_Ico_consecutive m c b).mono (filter_subset _ _) (filter_subset _ _)
  have hu : admissibleZ m b = admissibleZ m c ∪ admissibleZ c b := by
    unfold admissibleZ
    rw [← filter_union, Ico_union_Ico_eq_Ico h h']
  simp only [valuesZ, hu, card_union_of_disjoint hd, prod_union hd, combineZ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block5 : valuesZ 5 311 =
    (32, 5948656695984112827812549733419666155317670327794897377704017595, 2978988369766482781034091880895696804607382613760409600000000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block11 : valuesZ 11 311 =
    (31, 1189731339196822565562509946683933231063534065558979475540803519, 744747092441620695258522970223924201151845653440102400000000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block311 : valuesZ 311 611 =
    (25, 2337793591992672204087221529350380448837713385178745564372955623673, 2209373362375097632661166914494975762043939296937306950205440000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block611 : valuesZ 611 911 =
    (21, 2381024869872501723142844806539233695124406430305863020106699, 2314807163209953061573731875759331667176812499064324096000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block911 : valuesZ 911 1211 =
    (22, 2601965941707439232364313753691661502456104941024157395664173720539, 2547512577750185742592684975581541189774661842825356771328000000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block1211 : valuesZ 1211 1511 =
    (22, 826222098373775005146280814631057198614591500976552937358235042238763, 812900251345079484682820516045459245409117291593675148615483392000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block1511 : valuesZ 1511 1811 =
    (17, 3926807692968795573806507502762995540730622372426357979, 3885937217577904124635849029707210759216612088217600000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block1811 : valuesZ 1811 2111 =
    (22, 2651877630354726527571138529260807321408218619265667917441778775870997267, 2622222070600840815138010360432072395461283569690530182009387483136000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block2111 : valuesZ 2111 2411 =
    (19, 5734941535002030298965302419064491567285790733928146629282818463, 5687057125488011917135576751300158476832027353812818513100800000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block2411 : valuesZ 2411 2711 =
    (20, 140120680994405560099941282731424321042924289910197295285521364652379, 139026942499529954568603554657486040032271377106482875954993561600000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block2711 : valuesZ 2711 3011 =
    (21, 3723983921425370653335849838736984201199770688830957999110369800757613567, 3696685580595430704499632947563075754255751513745887672884469642035200000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block3011 : valuesZ 3011 3311 =
    (15, 30143657117787605289741299947235709837351747416819471, 30000479151744249175556355979123403878479953920000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block3311 : valuesZ 3311 3611 =
    (18, 4817504656569200059986507336829061072759610478562835554592236503, 4792430489355714398079764934770943382430051212749209463685120000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block3611 : valuesZ 3611 3911 =
    (17, 5823754038967608957306868780300787478989786903820689922254639, 5797426665413753650966131485268869628610166381137100800000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block3911 : valuesZ 3911 4211 =
    (18, 77636981821883006020827720018143777470643421438058012786177977487, 77290638829982646721151378205850631327756494340236146796134400000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block4211 : valuesZ 4211 4511 =
    (21, 25044295315336372009673380948580824067797868213210340722277323446670902550027, 24923515659057582194178726751257624972515674764285594562411874379366400000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block4511 : valuesZ 4511 4811 =
    (17, 240277550077684485191007308248735439220709414880405395491819473, 239404495293085297841308098706309305613503420651021323468800000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block4811 : valuesZ 4811 5111 =
    (18, 3452511851504592116583413631389704402702319570042192819102152229821, 3440033484252017711611054112810055572024110603638168126226432000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block5111 : valuesZ 5111 5411 =
    (18, 10255152516070953130412631332341240653702876392568527474620137252973, 10220259673593125393148511078689122352609612874464295571685376000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block5411 : valuesZ 5411 5711 =
    (16, 811756535405855251677258331770282914460041293300212912733333, 809419466873639661304118331164116960636182244360192000000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block5711 : valuesZ 5711 6011 =
    (18, 64345785596653192209624513754851313598463802419385200320030235206941, 64148060286101387156150161231009698884456738124457445794250752000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block6011 : valuesZ 6011 6311 =
    (18, 162936184245141443886827355667416391086791225414578181125740943990069, 162460649807685643346345140919583807529107247496950791379773030400000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block6311 : valuesZ 6311 6611 =
    (16, 8924234652171377475321205492036049018225058496247423125458127, 8902112286656567128757583774749351867772540042197598208000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block6611 : valuesZ 6611 6911 =
    (16, 19800604317383410457794217851542191185324073628894541182426913, 19753905853178258768558810551314098889543991996197445304320000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block6911 : valuesZ 6911 7211 =
    (19, 12776149001952527430044707747771648599105221167359440983121176130724412481, 12741719857825381348109800160157845932277985165017379728882296422400000000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block7211 : valuesZ 7211 7511 =
    (14, 1362712450946666212297058059851724653116940153857299933, 1360121570613919634039624114162511030768643656908800000) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block7511 : valuesZ 7511 7811 =
    (18, 7541585611640364069886319516084941076814718404866680056126991926960391, 7523794821880202173372198046704515687267537368043570099561362253414400) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem block7811 : valuesZ 7811 8087 =
    (16, 239870767110363869440931827257110884950695850817195560613858087, 239386637124781802318836869343238417901094838963927787765760000) := by decide +kernel

private theorem resultZ (m k b : ℕ) (hm : 2 ≤ m) (hb : m ≤ b)
    (hp : b.Prime) (hr : b % 3 = 2)
    (test : let v := valuesZ m b
            v.1 = k ∧ v.2.1 ≤ 2*v.2.2 ∧ 2*v.2.2*(b-1) < v.2.1*b) :
    let ok := fun (R : ℕ) => 1 < R ∧ Squarefree R ∧ 2*R.totient < R ∧
      ∀ p ∈ R.primeFactors, m ≤ p ∧ p % 3 = 2
    (∀ R, ok R → k+1 ≤ R.primeFactors.card) ∧
      ∃ R, ok R ∧ R.primeFactors.card = k+1 := by
  let S := admissibleZ m b
  have mem : ∀ p, p ∈ S ↔ (m ≤ p ∧ p < b) ∧ p % 3 = 2 ∧ Nat.Prime p := by
    intro p
    simp only [S, admissibleZ, mem_filter, mem_Ico]
  obtain ⟨hc, hle, hlt⟩ := test
  change S.card = k at hc
  change 2*(∏ p ∈ S, (p-1))*(b-1) < (∏ p ∈ S, p)*b at hlt
  constructor
  · rintro R ⟨hR, hsq, hφ, ha⟩
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self (by omega : 0 < R), one_mul] at hφ
    by_contra! h
    apply hφ.not_ge
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine compareZ (k := k) (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)
      (by omega) S b (hm.trans hb) hc ?_ hle ?_
    · intro p h
      exact ⟨hm.trans ((mem p).mp h).1.1, ((mem p).mp h).1.2.le⟩
    · intro p h hh
      exact (mem p).mpr ⟨⟨(ha p h).1, hh⟩, (ha p h).2, Nat.prime_of_mem_primeFactors h⟩
  · have hn : b ∉ S := fun h => (lt_irrefl b) ((mem b).mp h).1.2
    refine zelWitness m (k+1) (insert b S) ?_ (by rw [card_insert_of_notMem hn, hc]) ?_
    · intro p h
      rcases mem_insert.mp h with rfl | h
      · exact ⟨hb, hr, hp⟩
      exact ⟨((mem p).mp h).1.1, ((mem p).mp h).2⟩
    · rw [prod_insert hn, prod_insert hn, mul_comm (b-1), ← mul_assoc, mul_comm b]
      exact hlt

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.OddPerfect.ZelinskyZ04 : (open scoped Classical in
let ok := fun (m R : ℕ) => 1 < R ∧ Squarefree R ∧ 2*R.totient < R ∧
 ∀ p ∈ R.primeFactors, m ≤ p ∧ p % 3 = 2
∀ m k : ℕ, (m = 5 ∧ k = 33) ∨ (m = 11 ∧ k = 514) →
 (∀ R, ok m R → k ≤ R.primeFactors.card) ∧
 ∃ R, ok m R ∧ R.primeFactors.card = k) := by
  intro ok
  rintro m k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · apply resultZ 5 32 311 (by decide) (by decide) (by norm_num) (by decide)
    rw [block5]
    decide
  · apply resultZ 11 513 8087 (by decide) (by decide) (by norm_num) (by decide)
    rw [splitZ (c := 311) (by decide) (by decide), block11]
    rw [splitZ (c := 611) (by decide) (by decide), block311]
    rw [splitZ (c := 911) (by decide) (by decide), block611]
    rw [splitZ (c := 1211) (by decide) (by decide), block911]
    rw [splitZ (c := 1511) (by decide) (by decide), block1211]
    rw [splitZ (c := 1811) (by decide) (by decide), block1511]
    rw [splitZ (c := 2111) (by decide) (by decide), block1811]
    rw [splitZ (c := 2411) (by decide) (by decide), block2111]
    rw [splitZ (c := 2711) (by decide) (by decide), block2411]
    rw [splitZ (c := 3011) (by decide) (by decide), block2711]
    rw [splitZ (c := 3311) (by decide) (by decide), block3011]
    rw [splitZ (c := 3611) (by decide) (by decide), block3311]
    rw [splitZ (c := 3911) (by decide) (by decide), block3611]
    rw [splitZ (c := 4211) (by decide) (by decide), block3911]
    rw [splitZ (c := 4511) (by decide) (by decide), block4211]
    rw [splitZ (c := 4811) (by decide) (by decide), block4511]
    rw [splitZ (c := 5111) (by decide) (by decide), block4811]
    rw [splitZ (c := 5411) (by decide) (by decide), block5111]
    rw [splitZ (c := 5711) (by decide) (by decide), block5411]
    rw [splitZ (c := 6011) (by decide) (by decide), block5711]
    rw [splitZ (c := 6311) (by decide) (by decide), block6011]
    rw [splitZ (c := 6611) (by decide) (by decide), block6311]
    rw [splitZ (c := 6911) (by decide) (by decide), block6611]
    rw [splitZ (c := 7211) (by decide) (by decide), block6911]
    rw [splitZ (c := 7511) (by decide) (by decide), block7211]
    rw [splitZ (c := 7811) (by decide) (by decide), block7511]
    rw [block7811]
    decide +kernel
