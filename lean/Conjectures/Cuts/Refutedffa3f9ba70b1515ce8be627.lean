import Mathlib

namespace Escape
def rank (w x : ℕ) : ℕ :=
  if 10853 ≤ x ∧ x ≤ 21987 ∧ x % 2 = 1 then (w >>> ((x-10853)/2*8)) % 256 else 0

def cost (w x y : ℕ) : ℕ := if rank w y + 1 < rank w x then 1 else 0

def side (w x d : ℕ) : Prop :=
    cost w x (x-(d-1)) + cost w x (x-(d+1)) +
    cost w x (x+(d-1)) + cost w x (x+(d+1)) ≤ 1

def check (w x : ℕ) : Bool :=
  if rank w x = 0 then true else
    let a := x.minFac
    let b := (32876-x).minFac
    decide (a ≠ x ∨ b ≠ 32876-x) &&
      (a == x || decide (cost w x (x-(a-1)) + cost w x (x-(a+1)) +
        cost w x (x+(a-1)) + cost w x (x+(a+1)) ≤ 1)) &&
      (b == 32876-x || decide (cost w x (x-(b-1)) + cost w x (x-(b+1)) +
        cost w x (x+(b-1)) + cost w x (x+(b+1)) ≤ 1))

def verify (w : ℕ) : ℕ → ℕ → Bool
  | 0, x => check w x
  | d+1, x => verify w d x && verify w d (x+2^d)

lemma get {w d a : ℕ} (v : verify w d a = true) (x : ℕ)
    (l : a ≤ x) (r : x < a+2^d) : check w x = true := by
  induction d generalizing a with
  | zero =>
    rw [show x=a by norm_num at r; omega]
    exact v
  | succ d ih =>
    rw [verify,Bool.and_eq_true] at v
    rw [pow_succ] at r
    by_cases h : x < a+2^d
    · exact ih v.1 l h
    · exact ih v.2 (by omega) (by omega)

def dest (x d i : ℕ) : ℕ :=
  let t := if i % 2 = 0 then d-1 else d+1
  if i % 4 < 2 then x-t else x+t

lemma pair {w x d : ℕ} (s : side w x d) (i j : ℕ) (hi : i < 4) (hj : j < 4)
    (ne : i ≠ j) (li : rank w (dest x d i) + 1 < rank w x)
    (lj : rank w (dest x d j) + 1 < rank w x) : False := by
  have a : cost w x (dest x d i) = 1 := ite_eq_left li
  have b : cost w x (dest x d j) = 1 := ite_eq_left lj
  unfold side at s
  clear li lj
  interval_cases i <;> interval_cases j <;> norm_num [dest] at a b ne <;> omega

def domain := (Finset.Icc 3 (32876-3 : ℕ)).filter Odd
def good (x : ℕ) := Nat.Prime x ∧ Nat.Prime (32876-x)
def source (x i : ℕ) := if i<4 then x else 32876-x
def move (x i : ℕ) :=
  let z := source x i
  let y := dest x z.minFac i
  if Nat.Prime z ∨ y ∉ domain then x else y

lemma readMove {x i : ℕ} (h : move x i ≠ x) :
    ¬ Nat.Prime (source x i) ∧ move x i ∈ domain ∧
    move x i = dest x (source x i).minFac (i % 4) := by
  have eq : ∀ d, dest x d (i % 4) = dest x d i := by
    intro d
    simp only [dest,Nat.mod_mod,Nat.mod_mod_of_dvd i (by decide : 2 ∣ 4)]
  unfold move at h ⊢
  dsimp only at h ⊢
  rw [eq]
  split <;> simp_all


theorem lower (w : ℕ) (cert : ∀ x, 10853 ≤ x → x ≤ 21987 → check w x = true)
    (h : ℕ → ℕ) (step : ∀ x ∈ domain, ¬good x →
      ∃ i j : ℕ, i < 8 ∧ j < 8 ∧ i / 4 = j / 4 ∧ move x i ≠ move x j ∧
        h (move x i) < h x ∧ h (move x j) < h x)
    (x : ℕ) (hx : x ∈ domain) : rank w x ≤ h x := by
  induction x using (measure h).wf.induction with
  | h x ih =>
    by_contra! bad
    have r0 : rank w x ≠ 0 := by omega
    have inside : 10853 ≤ x ∧ x ≤ 21987 ∧ x % 2=1 := by
      by_contra he
      simp [rank,he] at r0
    have c := cert x inside.1 inside.2.1
    simp only [check,r0,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,
      Bool.or_eq_true,beq_iff_eq] at c
    have ng : ¬good x := fun g => c.1.1.elim (fun e => e g.1.minFac_eq) (fun e => e g.2.minFac_eq)
    obtain ⟨i,j,hi,hj,eq,ne,li,lj⟩ := step x hx ng
    have a := readMove (x:=x) (i:=i) (fun e => li.ne (congrArg h e))
    have b := readMove (x:=x) (i:=j) (fun e => lj.ne (congrArg h e))
    have si : side w x (source x i).minFac := by
      have na := a.1
      unfold source at na ⊢
      by_cases hi4 : i < 4 <;> simp only [hi4,↓reduceIte] at na ⊢
      · exact c.1.2.resolve_left (fun he => na (Nat.prime_def_minFac.mpr ⟨by omega,he⟩))
      · exact c.2.resolve_left (fun he => na (Nat.prime_def_minFac.mpr ⟨by omega,he⟩))
    have vi := ih _ li a.2.1
    have vj := ih _ lj b.2.1
    have same : source x j = source x i := by unfold source;split_ifs <;> first | rfl | omega
    have ei := a.2.2
    have ej := b.2.2
    rw [same] at ej
    have ij : i ≠ j := fun t => ne (congrArg (move x) t)
    apply pair si (i % 4) (j % 4) (by omega) (by omega) (by omega)
    · rw [← ei]; omega
    · rw [← ej]; omega

def data : ℕ := 0x1010001010102020001010102010001010000000000010102000202030304020302020100030201010201030004030302030101010201010203030302040102030300050505040606060607050606040504030404000504060407070708070007060606060505060607050607070607080809000a090909080a08090908080808090009090a0a0b0b0b0c000b0c0c0b0b0d0a0b000c0b0c0c0b0b000c0c0d0c0b0d0e0d0d0c0c0a0b000c0b0b0b0b0c0c0d070e0e0e0d0d0d0d0e0e0f0f0d0e0e0f0f100f0d0e000f0e0e0f0f00100f0f0f1010101100111211111111111112121312061212131300121212131212001110121213131400131215131314141313001413131400151414131414141313121313141300131312141515161616171615161716171617171818161817181700181918181818181918191918001919191a1a19001a1819181a1b1b1b1c1a1b1a1b181a191b1a1a1a191a001a1a1b1a001a1a1a1b1a191a1b1a1a19191a1a1c1b1b1c1c1b1d00001c191c1c1b1c1c1d1d1c1e1d1e1b1d1f1d1e1f1c201f1f1e001f1f1e202120202020002022212100222121222023222222212123232422232222222223232322221c23242524262625262524242300242524242526262627272228232728282929272700282829292a282928272728002928282726272727002626252627262727262827272727272728262929282a2a2b2b2c252c2d2d2d2e2d2d002f302f2f302f312f32323333333433303233323300343433333334323333313200340000353635350034343435003433333434340035343434333534343434353536363536333534370038383938373839393a393838393638373736370036373736363636370038373737383a3839003a393b393a3a003b3a3c3c3b3c3d3d3d3c3d3c3c003c3b3e3a3b3a3b3a3c3c3d3d3b3c393c3d3d3d3e003d3d3d3c3c3c3c3d003c3c3e3b3a3d3b3c3e3b3d3d3c3d3e003c3f3b3e3f3f403f3f404041403f3f3f00403f3f403d413f40403c3f3f3e3f4040413e41414242414341424142424142414041414142414200414242430043434244434543444643454544444045454446474748484647460045444543464646474546464646470048484749494949004a4a49494949494a4a004b4a4a4a4a4849494a00494a4a4b4a4849004a494b4b4c4c4a4b4c4c4d4a4c4b4b4b4c4b4b494c4d4d4d4e4d4c4d4d4b4c4c4c4d4d4c4c4c4d4d4e004f4e4e4e4e4d4f504f4f4e4f4e4e004f4e4f5050505050505151505100515251514f504f515050504f4e4f4e004f4e4e4f4f5050505151524e5352525152515251535354545353520052515252005353535253535452535152005353535455545400535252535354545354545455555454545354555556535554545555005656565657555656575758565757585859595a5900585959585800575758585757565756565757585800595859595a58595857575800595a59595a595959595a5a59595800595858575758585900595a595b5a5b5b5c005b5c5c5b5d5d5d5c5c565d5d5d5d5e5e5e5d5e5e5c5d5d5b5d5c5c5d5d005d5e5e5f5d5f5e5f00605f5f5e5e5e5f5e5f5e5f5e005e5d5f605f61606060605f60605f6161606060616162006161616261606161006262626361636463636360626262626161616262616161616162626161626263006463636361626262616162606362636164646500656464646565656666656566006767686867686869696868676665686766686661696a69696a6b6b6c6c006b6c6c6d6d6b6c6c6d6d6e646e6d6d6c006d6c6c6b6b6a6b006c6d6d6c6a6b6c6b6c696d696c6c6c6b6e69696a6a6b6a6c6b6b6b6c006d6e6d6d6e6d6e006f706f6f6d6e6f006f6f706f6f6f707071706e6f6f006e6d6f6c6e706f6e707071716f7271717070717100727171717271706e736f6f0070706f71707273727272727373747273737474717573747273727073737374757474757573747374757476757575750076757777767675750074747373730074737573747600767677767677737876767777787779787872777678797979787a00787a77797978790078777a7879797a797a797a7a7b7b767b7c7b7b767b7b7a7c757b7b7b7a007a7a7a7b007b7c7c7c7d7d7b7c7c7b7a7a7b7b7c7b7d7c7c7c7b7a007a7e797d7e7c7d7d7e7d7f7a7f7f7e7f8080817e807f7f7f7e807e7f7d7e7d007d7c7c7d7e7d7d7e7d7d7c007d7c7e7f7f7e7e7f7d8081808281817c8181828200838282828281818080818100818182828282828382828300838483858484848485008384838383848400858685858586868686868786888787858585868686858286848583848400848585868585858686848585858600878887878388868787878686868700888787888789008989898a8a89008a888989890089898a8a8a8b8a008a8b8b8c008b8a8a8a8b8b898a008989888989008a898988888a8889898889898a8a008a8b8b8b8c8a8b8b8d8a8c8c8d8d8e87888e8e8f8f908f0090908f9090919192919392940093939494009594949593940000930094939394938c919592939494949494959696959696969596969797989697969596960096969597969800979796969695979798989699989a989999999a999899979898009899999a989b9b9a9a999a949a9b9b9c9c9b9b9c9c9b9d9c9c9c9c9d9c009b9c9b9d9c9c9c9b9b9c9b009c9d9c9e9e9f9f9fa0a0a100a0a09f9f009f9f9e9e9e9e9e9e9e9e9f9e9a9f9fa0a09ea19fa09f9f9f009fa0a0a1a19fa2a1a1a1a0a0a0a09f9fa0a09fa000a1a2a1a1a0a2a0a100a2a3a3a4a3a1a3a2a2a2a2a2a2a3a3a39da4a5a4a4a3a3a4a200a3a3a4a3a3a400a4a5a5a69fa5a5a6a5a5a5a6a6a7a6a4a500a5a6a6a5a5a7a2a8a7a8a800a9a8a8a8a8a7a8a4a9a9aaa9a9a9a9aaa900a8a8a8a9a9a9a9a9aaaaabaaa7a800a9aaa9a9a8a8a8a7aaa6ababaaa5acaaa9aba9a9aaa9aaaaabab00aaa9aaaaababaca9acaaab00abacababacacadadadadaeaeaeafadae00adaaababacacabacacacacad00aeadadacadaeaeabaeaeafafb0af00aeaeaeaeafadafaeb0b0b1b0afb0b0b1b000b0b0b1b1b2b1b3b2b2afb1b4b1b2adb2b3b3b2b1b2b2b2b2b3b200b1b2b1b2b1b1b1b2b2b3b3b3b2b200b2b2b4b2b4b5b5b6b6b4b7b6b6b6b6b6b5b5b5b6b4b6b5b5b0b6b5b7b6b7b6b700b8b9b8b8b7b6b7b7b700b7b7b6b8b8b9b900bab9babababbbbbab9b9bab8b9b800b9b8b8b9b8bab7babcbbbb00bcbbbbbcb4bdbabcbcbbbcbcbdbcbbbbbb00babbbababbbab9bbbcbcbdbcbcbcbdbdbdbdbcbebdbdbd00bcbbbdbabbbebcbdbebebfbfc0bf00bebebebebebfbfc0bcbfbebebdbdbdbebfbebebe00bfbfbec0c1c0c0c1c0c0c100c1c1c1c1c1c2c2c200c3c3c2c4c4c3c3c3c2c2c2c2c3c2c100c2c2c3c300c4c4c4c5c2c6c4c5c5c4c4c4c4c3c2c3c2c3c3c4c4c4c500c5c5c5c4c5c6c6c700c7c6c6c6c6c7c7c8c7c8c800c8c9c8c8c8c9c8c900c9cac9c9c900cac9c9c9c8cac9c9c9cacacacacb00cbcbcacccccbcbc8cbcbcbcacccccbcbca00cbcbcccccbcdcbcccacbcb00cacbcacccdcdcecccdcbcccdcccecececfcfcecece00cfcecfcecdcecececdcfd0d0cfcfcf00d0cfcfcfd0d0d1d1d2cdd1d0d0cfcfcfcfd0cfd0cfcfce00cecfcfd0d0d1d0d0d0d1d1d200d3d2d2d2d2d3d3d1d4d4d5d3d4d4ced4d5d4d6d6d6d7d6d6d7cfd7d0d2d6d4d3d7d5d7d6d700d8d8d7d8d7d600d7d7d6d8d9d8d8d9d8d8d8d0d8d8d9d7dad9dbdadbdadadad9d9d9d9d9d7d8d8dcd9d9d9dadad9dbdadb00dcdcdcdcdcdddddbdedddddddddcdc00dddededfdfdcdedddbdedcdd00dedfdfdedddddededfdce0e0e0e1e1e2e1e0dfde00dedddfdcdededddedededfde00dcdcdcdcdddddddcdcdcdcdcdddcdc00dcdbdcdadbdbda00daddd9d9d7dadadadbdbdbdbdbdcdcdbdadad8dbd9d9d9dad9d9dad9d8d9d8d6d7d600d7d7d9d8d9d800d7d7d8d6d8d4d5d7d3d1d8d0d8d7d7d8d7d7d7d5d6d5d4d5d5d4d6d5d5d2d4d4d3d3d3d3d400d3d2d2d1d1d1d2d1d1d0d0cfcfd0d0d1d0d1d1d0d0d0d0d1d1d2ced3d2d2d1d1cfd0d0d100d0d0d1d1cfd0cdcfcecececfcfcfd000cfcfcfd0d0cfcfcfcdcecdcccecccecdcdcdcbcccc00cccccdcdcecdcccccccacb00cccdcccdcccbcccccbcbcccccdcccacbcb00cccbcbcacacacacbcacacacac9c900c8c7cbc8c9c8cacac9cac9c8c9c800c9c9c8c8c3c7c6c7c7c7c800c7c6c6c5c4c5c5c5c1c6c5c5c5c5c5c3c4c4c5c5c6c6c7c6c6c5c7c4c6c5c5c400c4c4c3c300c2c3c3c3c3c2c3c3c4c4c5c4c2c3c300c2c3c3c2c3c2c2c2c2c3c2c1c2c1c0c1c0bfbfc000bfbfbfc0bfbebebebfbfc0bdc1c0c0bfbfbfbfbf00c0c1c0c0bfbfbebebfbdbdbfbebf00c0bfbfbfbec0c1c0c0bfbfc0c0bfbfbebabebebdbfbdbe00bebdbdbebebdbdbcbdbdbbbeb5bdbcbcbd00bcbcbdbcb9bcbabbbab9ba00babbbabcbcbbbdbcbcbbbbbbbabb00bab9b9b8b7b8b800b9b9b8b8b8b7bab8b700b7b7b9b8b7b6b7b5b7b7b8b7b7b7b6b7b7b8b8b6b9b7b6b8b6b7b6b6b3b5b4b400b3b4b4b4b5b3b4b3b3b3b4b2b3b300b4b5b4b4b3b3b2b3b3b4b4b4b3b5b4b4b1b4b2b3b2b2b3b4b1b200b1b1b2b2b1b3b2b2b1b0b1aeb0afafafaf00b0b1b0b1b0b0aeafafafafafb0af00afaeaeaeaeadadadabacacaeabafaeb0afafafaeaeaeaeacadacadacad00adacaeabadadadacacabaa00aaabababaaacaaacacababada8abacaaa9a8a8a9a9aaaaaaabaa00a9a8aaabaaaaaaaaa9aaaaa9a9a900aaabaaababaaacababa5aaa9a9a9a9aaa9a9aaa9a8a9a3a8a7a6a8a6a700a6a6a8a6a6a7a7a6a6a6a6a7a1a7a6a6a500a5a4a4a5a4a500a4a5a5a5a6a6a7a69fa5a5a5a4a4a4a3a3a3a4a4a5a5a5a2a100a2a2a3a3a3a3a4a300a2a1a1a1a0a0a1a1a1a1a2a2a2a3a0a2a1a1a09f00a0a0a1a1a0a2a0a1a0a0a19fa0a09e9f9f9f9f9f9f9fa0a000a1a1a2a200a3a2a2a1a1a1a0a09e9f9e009d9d9c9e9d9d9d9e9c9d9c009d9e9d9d9c9f9b999e9e9d9d9d9d9c9c9b959b9b9c9c9d9c9a9b999a9900999a9999959b9a9a9a9a9b9a9a9a97999998989697979798980098969796969700979696979897999898979796979797969797969595959595949396928a9495949495009400009595969595960095959494009593949293929291919190918e909190908f8f8b8a8f8b8e8d8d8e8d8b8b8c8c8c8c8d8c008b8c8c8c8d8c8c8b8c8c8a8d8b8c008b8b8c8b8b008a8b8b8a8a8b898a008a898988008989898a8a8a8b008c8b8b8b8a898589898a888900898989898a8988888988898589898a89868887888700878686868786888787868686858600868685878687848887878787878687878886878887878686878787868581848584848485848385858685858583848400848383838382828381828282838200818282838383848300828281817d8181828180807f7f7f808081807d7e007e7f7e7f7d7e7d7e7e7e7f007e7f7e7f7f807f808080817f828181807f80807b807e7f7e7e7d7f7e7b7f7c7c7c7d7d7d7d7e007d7c7c7b7b7c7d7d7c7e7e7d7d7d7c7b7c7b7b7a007b7c7c7c767d7b7b7c777c7c7d7c797c7c7b7b797b7a7b7a7a7b7a7a7900797879797a7a7a007b797a797a7978797378787978787878797779747877777876777277757476747573747474757500767677777878767700767576767775767574750076767575757474747472737473757476007575747472757474737373737473717270717000707174717272737270717000717172717073717072727171706f716f6d706e6e006f6f6e70717070706f7071707000706f6e6f706f6f006e6d6e6e6e6f6e006d6c6c6c6c6b6b6b6a6a6a6f6c6d6d6d696e6a6d6c6d6c6b6d6e6e6d006c6b6c6c6d6d6e006d6d6d6e656f6e6e6d6d6d6e6e6c6d6c006d6d6c6c6b6a6a6b6a62696868676967676869696a6a69696869696868006766666766666666656565650066656563646463616362636263636164646465006463636262636362626262626363626262636363636164646465646264636363006262616362626162006362626161616262606161606061616162615f60605d5e5d5f605f605f5e5f5f60606100605f605f605f5e5f005e5e5d5e5e5c5f5f5e605f5f5f5f5f5e5e5e5e575e5f5e5e5e5c5d5d5d005d5c5c5b5c5a5b5a005a5959585859595a005a595a5b5b5a5a5a5a5b5a5b59590058585a595a595b5a5a595a0059595858575758005858595958580059595a5a5a005b5a5a5a5a59595859005858575656575657575800575656555656575556545455555556565555555455555454555354545555565553545300535454555454545354545300535353530054545455555454535352535253535451535252504f514f504f504f0050505050515151524f5150525253525152515252515151505151504f500050504f4f505051504f4e4f4e4e4f004e4d4d4d4d4d4d4e4c4d4d4c4e4e4d4e4f4e4e4e4d494d4d4e4d4c4c4d4b4e4d4d4c4c4d4d4c4b4a4b004a494b4a4a4a4a484b4a4a494b4b4b4b4c004b4b4a4a4a4a4a4b4b004a4a4a494848490048474747464647464646444745460047484748474746464445443b44444545434644434543444243420043424242004241424141424243423c42424242414341424141413f414040003e3e3f3d3f3f3f403e3f3d3e3e003f3f4040413e403f3f3f40403f3a413b00403c3c3c3c3c3d3d3d3d3c3c3d3d3e003f3e3e3e3d3e3e3e003f3e3e3e3d3b3d3e3e3f3e3e3c3d3b3c3b3f3c3d003c3c3d3c3e3d3e3d3c3d3d3b3c373b3a3a3b3a3b003a393a393838383900383737373738383700383738383937393a393b3a3a393938393a3939353836360037363735363635343535363535343600003536353534343234333533333636373634353400343333342b3534343435350034333433003435343433333332313031302f302f2e2e2e2f2d2e2e2d272d2c2c2b2b292a2a28292827282828282927282727282725262600272727262728282900292a292a292b292a2a2a29002827282929282825272328282727272626262625002625272728262726252625241f232324242423222322232224232321212222222321232222230022222321202121202220211f201f001f20201f1d1f1f1e1f1e1c1e1d1e1c1d1d1e1d1f1e1e1a1d00001e1d1d1d1d1d001c1b1c1c1a1d1b1c1b1b1c1b1b1c001b1c1b1b001b191a1a1a1b191a18191a1b1a1c1b1b1b1c191b1a1b001a19191a191a00191a1a19191818181919171800171817181618171817171817171717171816171715161513141400141514141313131414141314141500141313140014141515141416131400151414131311120013141313121300141413130712131212111111120f1210100011101011100f0f10000f0e0f0f10000f0e101110100f0f0e10100f0f0e0e0e0f0e0f0f080e0d0d0c0c0c0c0c000c0b0d0d0d0e0c0d0d0d0e0c0d000c0c0d0c0c0d090d0e0d0d0d0c0c0b0a0c0c0b0b0a08090900090a090a0a0b0b090c0a0a0b0b0a000a090908080808080809080707070808070707000708070708070605050004040305060507070608070707070406050603040404010502040304030303030202030303040405030404030404050500040505060405040405040003040303020102010202030303040303000303030202020202000100010100000000000200000001000001

theorem block0 : verify data 10 10853 = true := by decide +kernel
theorem block1 : verify data 10 11877 = true := by decide +kernel
theorem block2 : verify data 10 12901 = true := by decide +kernel
theorem block3 : verify data 10 13925 = true := by decide +kernel
theorem block4 : verify data 10 14949 = true := by decide +kernel
theorem block5 : verify data 10 15973 = true := by decide +kernel
theorem block6 : verify data 10 16997 = true := by decide +kernel
theorem block7 : verify data 10 18021 = true := by decide +kernel
theorem block8 : verify data 10 19045 = true := by decide +kernel
theorem block9 : verify data 10 20069 = true := by decide +kernel
theorem block10 : verify data 10 21093 = true := by decide +kernel
theorem checked (x : ℕ) (l : 10853 ≤ x) (h : x ≤ 21987) : check data x = true := by
  by_cases q0 : x < 11877
  · exact get block0 x (by omega) (by norm_num; omega)
  by_cases q1 : x < 12901
  · exact get block1 x (by omega) (by norm_num; omega)
  by_cases q2 : x < 13925
  · exact get block2 x (by omega) (by norm_num; omega)
  by_cases q3 : x < 14949
  · exact get block3 x (by omega) (by norm_num; omega)
  by_cases q4 : x < 15973
  · exact get block4 x (by omega) (by norm_num; omega)
  by_cases q5 : x < 16997
  · exact get block5 x (by omega) (by norm_num; omega)
  by_cases q6 : x < 18021
  · exact get block6 x (by omega) (by norm_num; omega)
  by_cases q7 : x < 19045
  · exact get block7 x (by omega) (by norm_num; omega)
  by_cases q8 : x < 20069
  · exact get block8 x (by omega) (by norm_num; omega)
  by_cases q9 : x < 21093
  · exact get block9 x (by omega) (by norm_num; omega)
  by_cases q10 : x < 22117
  · exact get block10 x (by omega) (by norm_num; omega)
  omega

theorem peak : rank data 16427 = 226 := by decide +kernel

end Escape

theorem Conjectures.Cuts.Refutedffa3f9ba70b1515ce8be627 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := (Finset.Icc 3 (n-3)).filter Odd
      let good := fun x : ℕ => Nat.Prime x ∧ Nat.Prime (n-x)
      let jump := fun x i : ℕ =>
        let z := if i < 4 then x else n-x
        let d := Nat.minFac z
        let h := if i % 2 = 0 then d-1 else d+1
        let y := if i % 4 < 2 then x-h else x+h
        if Nat.Prime z ∨ y ∉ I then x else y
      ∃ h : ℕ → ℕ, (∀ x ∈ I, h x ≤ k^2) ∧
        ∀ x ∈ I, ¬ good x →
          ∃ i j : ℕ, i < 8 ∧ j < 8 ∧ i / 4 = j / 4 ∧
            jump x i ≠ jump x j ∧ h (jump x i) < h x ∧ h (jump x j) < h x) := by
  intro H
  obtain ⟨h,cap,step⟩ := H 32876 (by decide) (by decide)
  have hm : 16427 ∈ Escape.domain := by
    rw [Escape.domain,Finset.mem_filter,Finset.mem_Icc]
    decide
  have a := Escape.lower Escape.data Escape.checked h step 16427 hm
  rw [Escape.peak] at a
  have b : h 16427 ≤ 225 := cap _ hm
  omega
